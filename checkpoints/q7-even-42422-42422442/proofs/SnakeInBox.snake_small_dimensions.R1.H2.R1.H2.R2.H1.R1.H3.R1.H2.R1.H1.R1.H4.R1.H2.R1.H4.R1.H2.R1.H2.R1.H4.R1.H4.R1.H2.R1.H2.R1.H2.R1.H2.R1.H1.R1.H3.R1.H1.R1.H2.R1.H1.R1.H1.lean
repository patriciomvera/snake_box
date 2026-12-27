import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s38542 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 8560172032700990390284) (lf 57349)) (node (lf 188431) (lf 7526956208386795044880) (lf 134156257230956) (lf 188431)) (node (lf 141300197728441) (lf 9371810766343270563868) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547845) (lf 8855355995265201438784) (lf 16443547845) (lf 16443547845))) (node (node (lf 40133315338245) (lf 3211631) (lf 134150351650836) (lf 40133315338245)) (node (lf 59926672416805) (lf 819734305340571664) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249052438445024641036) (lf 123157516910646) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 69826438291503) (lf 1080987064193646688) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745239183) (lf 918841536568459288) (lf 9076843009546522525732) (lf 11745239183)) (node (lf 64325255864371) (lf 8855211858086892765208) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804653068487) (lf 864785694777147436) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421719) (lf 1130511269615927332) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615582834835) (lf 878307492533633076) (lf 118759604551736) (lf 100615582834835)) (node (lf 105565532897432) (lf 1008889887736987672) (lf 105565532897432) (lf 105565532897432)) (node (lf 8389369885) (lf 9371765743541136310324) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 1099005862830047336) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3293509) (lf 9076897039547911536652) (lf 1597579)) (node (lf 4362313745) (lf 8264843985735028801552) (lf 1153051262549065832) (lf 4362313745)) (node (lf 46734412161093) (lf 1080949679992766492) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 1144019866925105216) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3187075) (lf 972859988790083606) (lf 1138699)) (node (lf 1062952877763674252) (lf 918813494458548240) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097415308) (lf 16107044936) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9372026984762366017710) (lf 1044920334828765192) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 79724190736521) (lf 878307490923020316) (lf 17181229094) (lf 79724190736521)) (node (lf 101716973625493) (lf 810731500642664472) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401625) (lf 9371909854331165917228) (lf 5973401625) (lf 5973401625)) (node (lf 7986815033) (lf 108862053597232) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759301653) (lf 963877535526600768) (lf 9076897063737167347768) (lf 31337759301653)) (node (lf 1564843) (lf 10469998620) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 7896125296833490157620) (lf 17114587351) (lf 17114587351)) (node (lf 3293455) (lf 9002686722688942260232) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 108861181181966) (lf 10000343173)) (node (lf 810742502000967812) (lf 6420241635954756255760) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821732469624815622) (lf 105564659515436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638249700) (lf 1144037459110920264) (lf 15638249700) (lf 15638249700))) (node (node (lf 81000833945388945089052676) (lf 684626310546522128) (lf 134150485868566) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 6641530511643681980440) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 14362312790) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990184) (lf 1044920335097200652) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7748434236364146507923) (lf 13087637548) (lf 1107994367903711280) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 9371765728147973521432) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778333) (lf 8264961095818015064110) (lf 778333) (lf 778333)) (node (lf 14020088513050675347548) (lf 1130522266879852612) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5973155865) (lf 139651063988296) (lf 9002983993249698086980) (lf 5973155865)) (node (lf 8389107765) (lf 7084333436405832597532) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 864791188845625398) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 7969876220142187741192) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3408225) (lf 9076897040647423164430) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 8855220860888101011472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532535098123534404) (lf 11677958190) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 132507057873101) (lf 9372026965513663807564) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112710479093893) (lf 1143993478645571600) (lf 91270471270436) (lf 112710479093893)) (node (lf 62126769446929) (lf 112160387203096) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426915254295) (lf 7084360466799689891884) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852433461) (lf 10403086356) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190661) (lf 1597564) (lf 1108013059601662000) (lf 99516071190661)) (node (lf 1515577) (lf 918817892505059352) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 1080959575597416494) (lf 1728715) (lf 1728715)) (node (lf 9445881521099734106302) (lf 14496784472) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7969822186296669536392) (lf 1144031961552699459) (lf 9003056051943247773766) (lf 7969822186296669536392)) (node (lf 8523341879) (lf 810733703155580956) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 9371864823832450269238) (lf 7852597349) (lf 7852597349)) (node (lf 3506477) (lf 1153040260990173192) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 127552744914956) (lf 286731)) (node (lf 237593) (lf 8855121781696298680336) (lf 135256305746036) (lf 237593)) (node (lf 140750441922748) (lf 1008892084880998428) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892455) (lf 1008911876090396736) (lf 1892455) (lf 1892455))) (node (node (lf 9740205138888510980100) (lf 3375473) (lf 9002983966861419020308) (lf 9740205138888510980100)) (node (lf 90673421238059478307651620) (lf 864770298930003984) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124504285601103884) (lf 12885491776) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13503584176538450182190) (lf 698134917183275016) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1187857) (lf 83571205496856) (lf 11140464678) (lf 1187857)) (node (lf 64325255864357) (lf 6715398552731947221016) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571222) (lf 94566322077740) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323383) (lf 1044925283906158628) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782161559) (lf 98964368547892) (lf 135252279214136) (lf 118209782161559)) (node (lf 499755) (lf 1143997876692549656) (lf 499755) (lf 499755)) (node (lf 123160135041180) (lf 8265006135112823734324) (lf 123160135041180) (lf 123160135041180)) (node (lf 3514795) (lf 1130538762775740532) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3260743) (lf 1098956382188994574) (lf 1089541)) (node (lf 319523) (lf 95667175669776) (lf 1153055660864077932) (lf 319523)) (node (lf 97926681115941660810297348) (lf 8855401011470265925660) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 1080976068271767624) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3416479) (lf 9002839852772854530070) (lf 13624254603)) (node (lf 26941189316623) (lf 1008885487811330064) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966907023) (lf 117661435084876) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913457) (lf 698136016963354636) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731948684) (lf 918820090991370268) (lf 1044936275599491120) (lf 9731948684)) (node (lf 6936804533563976614036) (lf 8264952076524132401176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385289) (lf 1080958476891324460) (lf 5973385289) (lf 5973385289)) (node (lf 7852466233) (lf 129752774836272) (lf 7852466233) (lf 7852466233))) (node (node (lf 5972893719) (lf 105561438314560) (lf 8560181070686570725444) (lf 5972893719)) (node (lf 1466523) (lf 6715389547731715719196) (lf 1466523) (lf 1466523)) (node (lf 141302345490649) (lf 9371864822732938641460) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277077) (lf 9127198728) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 127552879132686) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 774698305577123856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503777927) (lf 117659287601196) (lf 15503777927) (lf 15503777927)) (node (lf 16040960235) (lf 1008918473160163404) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720907) (lf 9663963152) (lf 8707836062781040951318) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 7526974227183351070744) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 139653010145376) (lf 48933972254741) (lf 48933972254741)) (node (lf 1990771) (lf 1098963530625744908) (lf 1990771) (lf 1990771))) (node (node (lf 29139004497941) (lf 12886237248) (lf 15838576688) (lf 29139004497941)) (node (lf 135802102669479) (lf 7896071238244798824472) (lf 135802102669479) (lf 135802102669479)) (node (lf 778315) (lf 8855301942174068244526) (lf 778315) (lf 778315)) (node (lf 114852565098911132447113276) (lf 1130537660042870852) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 101715094462613) (lf 1008918473160097859) (lf 1153049061109858372) (lf 101715094462613)) (node (lf 12953559221) (lf 8264925057125391384604) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 8265006136212335362102) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 108860778528776) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 101165002326036) (lf 9597689991)) (node (lf 11745468587) (lf 810727102596153360) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 112162266251316) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 117656066375764) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7526974222789667537028) (lf 10939990040) (lf 101166076067876) (lf 7526974222789667537028)) (node (lf 11216124835161333661712) (lf 131951596797976) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 103367511432038939215151126) (lf 7896017206044386557996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443654324) (lf 882790749182656534) (lf 16443654324) (lf 16443654324))) (node (node (lf 810731505810817156) (lf 810742495423397932) (lf 1108019656671526960) (lf 810731505810817156)) (node (lf 3825655833) (lf 918817895189413912) (lf 3825655833) (lf 3825655833)) (node (lf 1663131) (lf 9371909855430677545006) (lf 1663131) (lf 1663131)) (node (lf 141304358904033) (lf 15838961772) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1269907) (lf 131949717749827) (lf 127557845188696) (lf 1269907)) (node (lf 12953575607) (lf 819740899725983772) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 8855401025763917086774) (lf 7315693637) (lf 7315693637)) (node (lf 3178801) (lf 9076897037348888281096) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 17181016076) (lf 1138821)) (node (lf 204817) (lf 6346382602065745772560) (lf 9076843038133824847960) (lf 204817)) (node (lf 581699) (lf 918820091528314908) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 8265105220901695832128) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432583) (lf 3482023) (lf 1153051256911921172) (lf 84122371432583)) (node (lf 130303739125925) (lf 9371810759746200797200) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 123158187999296) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114734831) (lf 85221278351368) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973577) (lf 1144021517937393688) (lf 107763280150566) (lf 1140973577)) (node (lf 93091568025198314593337364) (lf 783709903683698712) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 918828890305691692) (lf 1777753) (lf 1777753)) (node (lf 1144050111280234678) (lf 1130537657895387172) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 963853893275631750) (lf 1144014369366499382) (lf 9002983986652628320312) (lf 963853893275631750)) (node (lf 417835) (lf 100066027552796) (lf 417835) (lf 417835)) (node (lf 794719) (lf 918833285130944564) (lf 794719) (lf 794719)) (node (lf 3260681) (lf 78074452492296) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3424585) (lf 9002839848374808018958) (lf 4630585349)) (node (lf 1400995) (lf 9664266256) (lf 1400995) (lf 1400995)) (node (lf 112163408068740) (lf 1008892086760243228) (lf 112163408068740) (lf 112163408068740)) (node (lf 15503777959) (lf 131948912214088) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3539325) (lf 7969876227838769135638) (lf 1155085)) (node (lf 61026049777679) (lf 1008885489690476560) (lf 61026049777679) (lf 61026049777679)) (node (lf 122059348295822) (lf 139651667968076) (lf 122059348295822) (lf 122059348295822)) (node (lf 1657386792662171696) (lf 1130493675819008012) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1543675923) (lf 1008892084880957468) (lf 140749836845104) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 7084369463003828371480) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288921) (lf 7084360467899201519662) (lf 6510288921) (lf 6510288921)) (node (lf 1693418338862694456) (lf 16845832248) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1677893641) (lf 112155286896707) (lf 127556503011396) (lf 1677893641)) (node (lf 9224227824150015983770) (lf 774704903452196892) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1153045214564942040) (lf 1144013269855010868) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424537) (lf 7231952413996934955016) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 17181032462) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 774698309066784784) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 139649520484396) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 8265105227498765598796) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093899) (lf 878307490117713936) (lf 1153040261929697302) (lf 112710479093899)) (node (lf 26941189365777) (lf 8855139800492854706200) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762089264516544363790356) (lf 7084333445201925619756) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880275) (lf 16845488142) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 1335380) (lf 2097200) (lf 46732801187861)) (node (lf 135802505322663) (lf 9371810764144247308312) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 963865983540854830) (lf 1810643) (lf 1810643)) (node (lf 14093884496544365527102) (lf 16845946950) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 119309428007063) (lf 112163273277516) (lf 127556637229126) (lf 119309428007063)) (node (lf 12685058205) (lf 6715425576528734748700) (lf 12685058205) (lf 12685058205)) (node (lf 1892515) (lf 963870381587365942) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 118756383326216) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3342691) (lf 107762072190996) (lf 10134610055)) (node (lf 15772016811) (lf 8855247882485865283600) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 131953475846196) (lf 15772262603) (lf 15772262603)) (node (lf 1080994218402152620) (lf 131949717749844) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7527046286980976582788) (lf 810731499300347928) (lf 118758262374436) (lf 7527046286980976582788)) (node (lf 12148170899) (lf 6641602569237720039448) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 9371756731943835041836) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800691) (lf 1130533258909286422) (lf 8523800691) (lf 8523800691))) (node (node (lf 1677910035) (lf 918828892922937388) (lf 107764488110136) (lf 1677910035)) (node (lf 11511056563710617616408) (lf 1080947480969510936) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510321741) (lf 9372026949020989390894) (lf 6510321741) (lf 6510321741)) (node (lf 141304291786976) (lf 16375832692) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 10478164998020038557708) (lf 5756068777307456864272) (lf 135254426697816) (lf 10478164998020038557708)) (node (lf 17114325175) (lf 9371765730346996776988) (lf 17114325175) (lf 17114325175)) (node (lf 6778560549) (lf 9372026953419035902006) (lf 6778560549) (lf 6778560549)) (node (lf 3375413) (lf 90169349013516) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 8707908114877520871436) (lf 1204359)) (node (lf 794641) (lf 7084252365015470014480) (lf 9076897081329353392216) (lf 794641)) (node (lf 1630403) (lf 918820094212669468) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 1008911877969543232) (lf 7986798663) (lf 7986798663))) (node (node (lf 79174032212100) (lf 3424633) (lf 9076545764274534137878) (lf 79174032212100)) (node (lf 130304812884109) (lf 1008885487811231760) (lf 130304812884109) (lf 130304812884109)) (node (lf 990904631520952460) (lf 13690830920) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943791) (lf 891797947497889800) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175837705) (lf 878296495806578716) (lf 127554489745446) (lf 26939175837705)) (node (lf 101716973740181) (lf 783709906368053272) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106603545) (lf 94566322176044) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986913385) (lf 16845684774) (lf 7986913385) (lf 7986913385))) (node (node (lf 963870385950048390) (lf 918841539252813888) (lf 9076843020541638803512) (lf 963870385950048390)) (node (lf 1548459) (lf 10469670940) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 1080962874132201524) (lf 15101321431) (lf 15101321431)) (node (lf 3244301) (lf 7969660047360073564168) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 7969876223440722624526) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 123154966773776) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 1144000075715805212) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 117656066375752) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42333143965709) (lf 3441023) (lf 118757322850326) (lf 42333143965709)) (node (lf 91277957943850287122137102) (lf 1143993478646038544) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978770662473870) (lf 1015892) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 141303419363565) (lf 882790748511567884) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161191059) (lf 107212853706780) (lf 1098986069003108400) (lf 14161191059)) (node (lf 65424767508519) (lf 7896026202248525037592) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159866687640) (lf 8855247898978539700270) (lf 123159866687640) (lf 123159866687640)) (node (lf 1040507) (lf 1130512371275055172) (lf 1040507) (lf 1040507))) (node (node (lf 48929945329673) (lf 117660831105096) (lf 135253084520516) (lf 48929945329673)) (node (lf 4362575901) (lf 774704906136551452) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 1008905280899776564) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 8560117987306438590472) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 8707908115977032499214) (lf 2617319431)) (node (lf 819750800901554310) (lf 783705504831881232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745221) (lf 11677630510) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930605) (lf 8855446073854818779212) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293082253) (lf 79170474893328) (lf 9003074039953478221846) (lf 95118293082253)) (node (lf 62125695688721) (lf 98966247473176) (lf 62125695688721) (lf 62125695688721)) (node (lf 102762974726248130400518164) (lf 8264925065921484406828) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007157) (lf 698140415546802196) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 15033172035) (lf 1108004263508508720) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 1008889885857742872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 7896125293534955274286) (lf 1827027) (lf 1827027)) (node (lf 141304358953151) (lf 1071965573368102982) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 119309428007049) (lf 131948912214083) (lf 135253218738246) (lf 119309428007049)) (node (lf 532543) (lf 810733700471226396) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 1144014369366540342) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 134149546344456) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3342697) (lf 8560181044298291658772) (lf 13355901063)) (node (lf 26941055131661) (lf 819734301850910736) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 12214403126) (lf 1679437) (lf 1679437)) (node (lf 1080994217999302828) (lf 1008923972597448790) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 96216999387275) (lf 89620398800920) (lf 134151425392676) (lf 96216999387275)) (node (lf 16308920467) (lf 7527046284777389129752) (lf 16308920467) (lf 16308920467)) (node (lf 119311441649815) (lf 7527136367765052981292) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 1130494776941264932) (lf 8523800631) (lf 8523800631))) (node (node (lf 5838659603) (lf 1080971124496269356) (lf 7969885253729721565240) (lf 5838659603)) (node (lf 106115288703129) (lf 8855401009271242670104) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369941) (lf 7527091336166825705524) (lf 8389369941) (lf 8389369941)) (node (lf 141303352131776) (lf 2097307) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 990878240020267148) (lf 6641512492847125954576) (lf 134155988795496) (lf 990878240020267148)) (node (lf 4362575929) (lf 7896071240443822080028) (lf 4362575929) (lf 4362575929)) (node (lf 15638241445) (lf 105561438355520) (lf 15638241445) (lf 15638241445)) (node (lf 3359031) (lf 1098955282677366796) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 108861046964236) (lf 90117)) (node (lf 516119) (lf 684626313834856464) (lf 135255768875116) (lf 516119)) (node (lf 106115624304824) (lf 918820090991411228) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 918839885421969472) (lf 16443547813) (lf 16443547813))) (node (node (lf 40133852274697) (lf 3244399) (lf 135249863294996) (lf 40133852274697)) (node (lf 59926672416781) (lf 9371765723749927010320) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124496039062568972) (lf 131953610063926) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 110621361578709332567834670) (lf 9372026976508780085344) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11745222795) (lf 83568521404440) (lf 9003074047650059616292) (lf 11745222795)) (node (lf 29140480991253) (lf 774702707113295896) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 9371810775139363586092) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421687) (lf 11007123492) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118207768879251) (lf 107214463893556) (lf 127555697705016) (lf 118207768879251)) (node (lf 105565532881048) (lf 9371954879332323426328) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101305037) (lf 7527136372163099492404) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 1108013062084804712) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3162439) (lf 90169483231246) (lf 1335443)) (node (lf 4362280977) (lf 702640715028725776) (lf 9076897090125446414440) (lf 4362280977)) (node (lf 55531042086981) (lf 85770229153820) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257863) (lf 112155823800392) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 3219847) (lf 1107967979624464406) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 8855355968876922372112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040681671) (lf 1015880) (lf 16040681671) (lf 16040681671)) (node (lf 1974385) (lf 1130531058946473992) (lf 1974385) (lf 1974385))) (node (node (lf 79724123619464) (lf 89620667236380) (lf 882806686598234160) (lf 79724123619464)) (node (lf 134702591025317) (lf 7527082313574408159256) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287332425) (lf 8855446056262632734764) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986683961) (lf 1269808) (lf 7986683961) (lf 7986683961))) (node (node (lf 48929945346069) (lf 1008911876090257472) (lf 1153055657374416952) (lf 48929945346069)) (node (lf 1564827) (lf 139648446742556) (lf 1564827) (lf 1564827)) (node (lf 2089183) (lf 8265060178308352278580) (lf 2089183) (lf 2089183)) (node (lf 3326223) (lf 1153003977105915912) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 7969885230639977381902) (lf 11074084997)) (node (lf 1026919682631049378) (lf 6641602564839673528336) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027736550504384708614) (lf 11543314476) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16108036326) (lf 131949717749832) (lf 16108036326) (lf 16108036326))) (node (node (lf 81000834017446539126980612) (lf 878285499884830736) (lf 135249997512726) (lf 81000834017446539126980612)) (node (lf 855780147877691534) (lf 6715317487938654404632) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309182611) (lf 139652339056726) (lf 16309182611) (lf 16309182611)) (node (lf 140753663541484) (lf 1062934733606715404) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1220629) (lf 11678277678) (lf 140750776483888) (lf 1220629)) (node (lf 101717107957927) (lf 864774696171208728) (lf 101717107957927) (lf 101717107957927)) (node (lf 761939) (lf 7527136368864564609070) (lf 761939) (lf 761939)) (node (lf 14020088513050675347516) (lf 1044942876092203076) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 48932092846089) (lf 112155823800387) (lf 9076770969544670511172) (lf 48932092846089)) (node (lf 4094009373) (lf 783712101901647900) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 7527136373262611120182) (lf 1925349) (lf 1925349)) (node (lf 3178785) (lf 8560172030501967134728) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2617434119) (lf 3440993) (lf 6789077440436839301140) (lf 2617434119)) (node (lf 1400875) (lf 9371729694952907980816) (lf 1400875) (lf 1400875)) (node (lf 12101460469257547055112) (lf 100067638165556) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 132507057873069) (lf 1144026463994871884) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552835717) (lf 1144021517400522768) (lf 11006246948) (lf 112711552835717)) (node (lf 11216124826914795126800) (lf 10201235480) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 65426780905495) (lf 810742495758942252) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 1071941933398343700) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339626117) (lf 17046986878) (lf 1099008059235991600) (lf 99516339626117)) (node (lf 31339772813337) (lf 7896125281440327368728) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056403) (lf 95665833803822) (lf 2056403) (lf 2056403)) (node (lf 9445881521099733975230) (lf 16846094424) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 972878684850667656) (lf 1080987063388209187) (lf 1153049061244076102) (lf 972878684850667656)) (node (lf 516143) (lf 9371756723147742019612) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 1008906378532257846) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 9003056017858387312648) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 129751768203276) (lf 286739)) (node (lf 237585) (lf 684626316519211024) (lf 17181868148) (lf 237585)) (node (lf 140750441922744) (lf 1080949679992668188) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449944167) (lf 1080969471202066496) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205143286557491204) (lf 3408241) (lf 1153040261795479572) (lf 9740205143286557491204)) (node (lf 90673421238059478307651596) (lf 8265006115321614434320) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871749) (lf 112163071557696) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194347) (lf 698139315229851656) (lf 16175194347) (lf 16175194347))) (node (node (lf 9346855575561) (lf 83571205759000) (lf 972868784883105830) (lf 9346855575561)) (node (lf 64325255864341) (lf 7084333434206809341976) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076770979996205891734) (lf 918828887621337132) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310192311) (lf 1062939682415673380) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782145171) (lf 100066497462326) (lf 17181376568) (lf 118209782145171)) (node (lf 1007677) (lf 94568469331996) (lf 1007677) (lf 1007677)) (node (lf 1826911) (lf 8855301945472603127860) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 140754334679156) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3293511) (lf 7231952417295469838350) (lf 872488965)) (node (lf 352291) (lf 98965710602256) (lf 1153056760912593012) (lf 352291)) (node (lf 97926681115943859833552900) (lf 963856090486456348) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 112158508154952) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3441021) (lf 1153022669743390742) (lf 11476787339)) (node (lf 61026184060967) (lf 1080943082922999824) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040648847) (lf 123158993305676) (lf 16040648847) (lf 16040648847)) (node (lf 62129722695729) (lf 698139315498287116) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9731948680) (lf 85767544659996) (lf 1062950674377408560) (lf 9731948680)) (node (lf 9002857885867424759972) (lf 8855247886883911794712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972287513) (lf 9372026947921477763116) (lf 48933972287513) (lf 48933972287513)) (node (lf 7047159865) (lf 882806692436803640) (lf 7047159865) (lf 7047159865))) (node (node (lf 31337759301641) (lf 107215269625920) (lf 9002902928456405270596) (lf 31337759301641)) (node (lf 2056371) (lf 7084324429206577840156) (lf 2056371) (lf 2056371)) (node (lf 141302345474265) (lf 963869282075836468) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162391) (lf 972852292208689160) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 129751902421006) (lf 13221601413)) (node (lf 1368103) (lf 7527046280379342618640) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 123156845821996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 1080976068271833164) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743115) (lf 10939924496) (lf 8781623039076013375510) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 702645110390882328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 16107143280) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913395) (lf 1107970729880502284) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190542357) (lf 13087801408) (lf 15972810800) (lf 46731190542357)) (node (lf 135802102669463) (lf 8265006119719660945432) (lf 135802102669463) (lf 135802102669463)) (node (lf 680011) (lf 864786794288775214) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 1130538759554515012) (lf 2089087) (lf 2089087))) (node (node (lf 119307280507029) (lf 1080976068271767619) (lf 1153055658179723332) (lf 119307280507029)) (node (lf 12953559213) (lf 8855220867485170778140) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 8855301946572114755638) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 7969885227341442498568) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 7969822183543728963604) (lf 10134560903)) (node (lf 11611234443) (lf 7527082309176361648144) (lf 11611234443) (lf 11611234443)) (node (lf 7181279307) (lf 12080283700) (lf 7181279307) (lf 7181279307)) (node (lf 132507057627309) (lf 1080987063388209236) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7527046280383705464964) (lf 13087473688) (lf 9002839860469435924516) (lf 7527046280383705464964)) (node (lf 1466419) (lf 10201563160) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 8264952087519248678956) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 134706416615604) (lf 891797948437413910) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 810733704834072708) (lf 878300894926897196) (lf 140753863868464) (lf 810733704834072708)) (node (lf 4362543157) (lf 9371864807339775852568) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 8855446057362144362542) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358904001) (lf 16846258284) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1269899) (lf 131954482577520) (lf 129756868477016) (lf 1269899)) (node (lf 12953575599) (lf 7896026204447548293148) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 963870384137617462) (lf 7315693605) (lf 7315693605)) (node (lf 3211569) (lf 1153055654153191432) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 8560262104693537964044) (lf 1204357)) (node (lf 532505) (lf 6420169578360718196752) (lf 1153049062452035672) (lf 532505)) (node (lf 614467) (lf 7896125283639350624284) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 8855401031261475225664) (lf 7986864231) (lf 7986864231))) (node (node (lf 84122371432581) (lf 3252619) (lf 1153055654958497812) (lf 84122371432581)) (node (lf 103915460010125) (lf 918813493921644560) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 131954281152576) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735727) (lf 1130504670667014152) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 26939175854089) (lf 10940022812) (lf 8560172046994641551398) (lf 26939175854089)) (node (lf 93091568025196665124454420) (lf 7895990173451506008088) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348821) (lf 9371864818334892130348) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 1130538757407031332) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963870386017198226) (lf 105557948653632) (lf 9076770962947600744504) (lf 963870386017198226)) (node (lf 11585104751533025017898) (lf 105563585773596) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8523604055) (lf 98961684234292) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 9002650693891923230728) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 9076626824669780443150) (lf 1409392645)) (node (lf 1466531) (lf 112159850332176) (lf 1466531) (lf 1466531)) (node (lf 1026932878448541828) (lf 9371954881531346681884) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266164902) (lf 8322187336) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143932939) (lf 3359103) (lf 108861718052886) (lf 42333143932939)) (node (lf 91276186993368266130636814) (lf 9371954874934276915216) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130855441318030) (lf 14362001492) (lf 130855441318030) (lf 130855441318030)) (node (lf 1657386792662138928) (lf 747682759690207244) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3422740499) (lf 1008913529384468508) (lf 13153894448) (lf 3422740499)) (node (lf 9002857885867424645268) (lf 819738699897421848) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973286937) (lf 7527082325669036064814) (lf 5973286937) (lf 5973286937)) (node (lf 1693418338057388088) (lf 1130537659237564472) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 3825410069) (lf 5637734467) (lf 129755526299716) (lf 3825410069)) (node (lf 1548349) (lf 7895981168451274506268) (lf 1548349) (lf 1548349)) (node (lf 140752589668572) (lf 8265105214304626065460) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391773) (lf 7305739390291907379208) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3490135) (lf 8560262105793049591822) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 9371720687753653223440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 100067235512366) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 8855401037858544992332) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720901) (lf 89619861930000) (lf 8707908120375079010326) (lf 86321394720901)) (node (lf 62125695688749) (lf 702645113075236888) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400632852) (lf 7527055302971760164908) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 1044920335231418382) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980732527781374738436) (lf 14362632278) (lf 1044953867785797680) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 918817891968155672) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 1008901980485648430) (lf 1810635) (lf 1810635)) (node (lf 115457101795695841518534718) (lf 972886381565771846) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 101715094446217) (lf 1144026463994478659) (lf 129755660517446) (lf 101715094446217)) (node (lf 12684992669) (lf 7084360458003596869660) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 1008906378532159542) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 127552476479496) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 7969876226739257507860) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 810727106085814288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 12080611380) (lf 13758980235) (lf 13758980235)) (node (lf 8855504637150434525356) (lf 1144046255204073556) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1171471) (lf 864780748853870616) (lf 127554355527716) (lf 1171471)) (node (lf 16308936883) (lf 6715389545532692463640) (lf 16308936883) (lf 16308936883)) (node (lf 122610110881991) (lf 7084369473998944649260) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986896983) (lf 1130534358420930582) (lf 7986896983) (lf 7986896983))) (node (node (lf 3691192343) (lf 918841537910636588) (lf 8560172056890246201400) (lf 3691192343)) (node (lf 106115288719541) (lf 83571205898264) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 1144009971320455214) (lf 8389402717) (lf 8389402717)) (node (lf 141304291786944) (lf 16846323828) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 103914386137229) (lf 83572547584016) (lf 17181638744) (lf 103914386137229)) (node (lf 17114325167) (lf 864776895194464284) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 1144014369366966326) (lf 15906709733) (lf 15906709733)) (node (lf 3391797) (lf 7969732107153134878732) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 9003056020057410568204) (lf 1335431)) (node (lf 794689) (lf 702640711539064848) (lf 1153055659521900632) (lf 794689)) (node (lf 1663171) (lf 9371864809538799108124) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 9371954901322555981888) (lf 7986798631) (lf 7986798631))) (node (node (lf 83572078723204) (lf 3449251) (lf 882787994900496406) (lf 83572078723204)) (node (lf 846771849111306380) (lf 1080943082922901520) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062962225558880396) (lf 688200) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718439) (lf 1130512367248523272) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 783715955829489692) (lf 129753513033766) (lf 3288473613)) (node (lf 134702591025331) (lf 9371729699350954491928) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510288983) (lf 1144008871808499756) (lf 6510288983) (lf 6510288983)) (node (lf 7986913369) (lf 1044926383417786406) (lf 7986913369) (lf 7986913369))) (node (node (lf 1253401) (lf 105558753960000) (lf 9003074058645175894072) (lf 1253401)) (node (lf 1548443) (lf 117658213859356) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 98964368588852) (lf 1843423) (lf 1843423)) (node (lf 3260685) (lf 1153002877594271752) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3440973) (lf 8560172033800502018062) (lf 4630683653)) (node (lf 99517413499013) (lf 131951059927056) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687899719) (lf 95669054717996) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957033582820) (lf 1144031961552699464) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 42334217707533) (lf 3473791) (lf 127553416003606) (lf 42334217707533)) (node (lf 96218744414351) (lf 85772107743256) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 17046683732) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 891797947766325260) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013723795) (lf 1144000075715338268) (lf 140750642249776) (lf 12013723795)) (node (lf 65424633159703) (lf 8264961083723387158552) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564376728) (lf 810743598760230958) (lf 14564376728) (lf 14564376728)) (node (lf 2089211) (lf 13154607172) (lf 2089211) (lf 2089211))) (node (node (lf 48932092846101) (lf 131948912115779) (lf 17181474884) (lf 48932092846101)) (node (lf 8389140541) (lf 9371720694350722990108) (lf 8389140541) (lf 8389140541)) (node (lf 876645) (lf 9371954894725486215220) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 1153022668803866632) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3473755) (lf 9003056021156922195982) (lf 4764803079)) (node (lf 1035927981531652258) (lf 7527055287578597376016) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166948361) (lf 117659421818926) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722466349) (lf 1008918475039309900) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112710479126669) (lf 1080943082922860560) (lf 1153051257046138902) (lf 112710479126669)) (node (lf 35737416605713) (lf 100065759117336) (lf 35737416605713) (lf 35737416605713)) (node (lf 1761367) (lf 8855220876281263800364) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 1130493676355878932) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516339626131) (lf 15033983072) (lf 140751984590896) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 1080947480969412632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 8265060175009817395246) (lf 1827019) (lf 1827019)) (node (lf 141304358887647) (lf 1098987171132375110) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 828746454143238280) (lf 8322187331) (lf 17181491270) (lf 828746454143238280)) (node (lf 8523358271) (lf 7896017197248293535772) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 918834385179476022) (lf 1990819) (lf 1990819)) (node (lf 3375405) (lf 135249057988616) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 118757188632596) (lf 13356032135)) (node (lf 24741897609229) (lf 7527091316375616405520) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710789) (lf 112162400469046) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 9371954913417183887446) (lf 1957999) (lf 1957999))) (node (node (lf 9731956875) (lf 83567716098072) (lf 135250937036836) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 774702704428941336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415255) (lf 864785692092792876) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 90170355744804) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838659591) (lf 94566322036780) (lf 8560181064089500958776) (lf 5838659591)) (node (lf 105565532897460) (lf 963853891463200792) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820701) (lf 819754093865517108) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 2097403) (lf 3162371) (lf 3162371))) (node (node (lf 990895282651873428) (lf 6715299469142098378768) (lf 135255500439656) (lf 990895282651873428)) (node (lf 4362543153) (lf 8265006121918684200988) (lf 4362543153) (lf 4362543153)) (node (lf 16443613413) (lf 918839882737614912) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 101164465455116) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3440955) (lf 8560181039900245147660) (lf 90119)) (node (lf 778255) (lf 7895891089861657165840) (lf 17181802604) (lf 778255)) (node (lf 1153027620231151800) (lf 85767544700956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 9371864829330008408128) (lf 15369543845) (lf 15369543845))) (node (node (lf 9739988966106397196292) (lf 3285391) (lf 17181081620) (lf 9739988966106397196292)) (node (lf 59926403915789) (lf 864770298124697616) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285601153036) (lf 12214829110) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13503521126143666995246) (lf 1144037459111149664) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745222791) (lf 1008913529116033048) (lf 9076897052742051069988) (lf 11745222791)) (node (lf 64324987412517) (lf 9371720692151699734552) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571270) (lf 918828887084433452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805995245751) (lf 16845668388) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615582834823) (lf 98961684193332) (lf 129754720993336) (lf 100615582834823)) (node (lf 516157) (lf 1080947481775046680) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 864790090139303988) (lf 15101304989) (lf 15101304989)) (node (lf 3449251) (lf 1130534364192292972) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3211591) (lf 91268994875406) (lf 1597587)) (node (lf 10625756967207180632080) (lf 9371648630159615164432) (lf 1153055660595642472) (lf 10625756967207180632080)) (node (lf 46734412128261) (lf 1144000075715477532) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 963882476215304264) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3375485) (lf 101165136543766) (lf 9597722763)) (node (lf 1062952877763625100) (lf 918813497142902800) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13624729743) (lf 17046683720) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946281) (lf 1071941932593037320) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724123619464) (lf 85766739353628) (lf 12348489776) (lf 79724123619464)) (node (lf 134702591025301) (lf 810731501447970840) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288981) (lf 1008900882853265452) (lf 6510288981) (lf 6510288981)) (node (lf 7852597337) (lf 2056240) (lf 7852597337) (lf 7852597337))) (node (node (lf 1677910025) (lf 1008913531800387648) (lf 108864805060676) (lf 1677910025)) (node (lf 2056383) (lf 6420241642551826022428) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 8855355988668131672116) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 90169080578056) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 8560181040999756775438) (lf 13221568645)) (node (lf 1026915284114751620) (lf 6715389541134645952528) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503909063) (lf 112161729380396) (lf 15503909063) (lf 15503909063)) (node (lf 16108036324) (lf 139646433460296) (lf 16108036324) (lf 16108036324))) (node (node (lf 81000834017453136398098442) (lf 702640711203520528) (lf 17181098006) (lf 81000834017453136398098442)) (node (lf 1071961176664260774) (lf 7084252369413516525592) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1089988771729391762) (lf 131956428636256) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140753663541480) (lf 1130533258238197772) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 15944596496403) (lf 12080930868) (lf 14496235568) (lf 15944596496403)) (node (lf 105015777091751) (lf 7527136356769936703512) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 864786791604420654) (lf 761931) (lf 761931)) (node (lf 14020088513050675216444) (lf 1130531062973005892) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 84628054252196339615170568) (lf 112163272949836) (lf 8781695121958818873412) (lf 84628054252196339615170568)) (node (lf 8389107757) (lf 783712102706954268) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 864791189650931766) (lf 1990885) (lf 1990885)) (node (lf 3277089) (lf 9002893888271801679880) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 90169885884436) (lf 4764917767)) (node (lf 3154485291) (lf 6715425569931664982032) (lf 3154485291) (lf 3154485291)) (node (lf 12101532526851584983048) (lf 105565196386356) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 130307900154029) (lf 1008923970718318676) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552966797) (lf 702645109250031640) (lf 972867685371478052) (lf 112711552966797)) (node (lf 91882494649641645491191824) (lf 117657945423896) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511432038939215151174) (lf 7527082324569524437036) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443654372) (lf 1130537656821645332) (lf 16443654372) (lf 16443654372))) (node (node (lf 702645114753925252) (lf 17047249022) (lf 140753326932016) (lf 702645114753925252)) (node (lf 3825655861) (lf 8265060162915189489688) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 1144009971320127534) (lf 1728667) (lf 1728667)) (node (lf 9445881521099197104318) (lf 15570526312) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 972878684850651272) (lf 1080987063388209219) (lf 9076897071433748742214) (lf 972878684850651272)) (node (lf 8523341871) (lf 7084369465202851627036) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 100063880314934) (lf 7047258149) (lf 7047258149)) (node (lf 3408175) (lf 9076842994153359736840) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 134149814779916) (lf 77978150488493595035746308)) (node (lf 532509) (lf 9371630615761105649680) (lf 17181884534) (lf 532509)) (node (lf 140750441906360) (lf 85770229055516) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986815079) (lf 105561438453824) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205143287027277830) (lf 3441009) (lf 9003056024455457079316) (lf 9740205143287027277830)) (node (lf 90673421238057828838834188) (lf 8855301925681393827856) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 12885590080) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735783) (lf 698140414741495816) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1140973581) (lf 107212585271320) (lf 101166210285606) (lf 1140973581)) (node (lf 64324987297813) (lf 783709902878392344) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 7896125292435443646508) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144050111280365782) (lf 1130533259848810532) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 118209782145159) (lf 107214598111286) (lf 8560262128882793775160) (lf 118209782145159)) (node (lf 516147) (lf 95667980976156) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 864790092823658548) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 76974940848136) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 7969822180245194080270) (lf 1409359877)) (node (lf 1351843) (lf 100065222246416) (lf 1351843) (lf 1351843)) (node (lf 125907840311429) (lf 9371909845535072895004) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781959) (lf 117653516222536) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3473789) (lf 7305793441184017317910) (lf 13624270987)) (node (lf 61026184060943) (lf 79173159387152) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040845455) (lf 131955086458956) (lf 16040845455) (lf 16040845455)) (node (lf 1657386792662171752) (lf 698140415009931276) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731932296) (lf 107212853379100) (lf 1098979471933243440) (lf 9731932296)) (node (lf 9002857885867424759956) (lf 810731504132325400) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385241) (lf 1144008871808827436) (lf 5973385241) (lf 5973385241)) (node (lf 1693418338862825560) (lf 1130511270958104632) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 48929945346057) (lf 1144019866924638272) (lf 1153030369411907652) (lf 48929945346057)) (node (lf 1400987) (lf 774704902646890524) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942040) (lf 1008905279020630068) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227927) (lf 1098953083654111240) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 130851414065166) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 774698306382430224) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964805) (lf 131952938975276) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726059) (lf 112158508220492) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787531) (lf 13087408144) (lf 9002983967960930648086) (lf 112709673787531)) (node (lf 8781505959233624260750) (lf 7895909108658213191704) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 139654083887216) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 85221681004558) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801155093) (lf 1335368) (lf 16375513136) (lf 46732801155093)) (node (lf 135801968418983) (lf 8855301930079440338968) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696389844770111562) (lf 9371810776238875213870) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 14093884496544902529086) (lf 140750642962500) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101715094462601) (lf 1080976073842098252) (lf 1153056757691367492) (lf 101715094462601)) (node (lf 12953559197) (lf 783712105391308828) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 864791192335286326) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 8560181037701221892104) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3195235) (lf 9002839851673342902292) (lf 11208302727)) (node (lf 15772000427) (lf 810727103401459728) (lf 15772000427) (lf 15772000427)) (node (lf 5167996939) (lf 117659824472116) (lf 5167996939) (lf 5167996939)) (node (lf 130307497500845) (lf 123153624596564) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7527046286980976582794) (lf 774702703288090648) (lf 107763145932836) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 139648178307096) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 8855247897879028072492) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443539636) (lf 10403102742) (lf 16443539636) (lf 16443539636))) (node (node (lf 810733705035423876) (lf 878307491996762156) (lf 140753998102576) (lf 810733705035423876)) (node (lf 3825639449) (lf 963853888913047576) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 1008901982364893230) (lf 1810525) (lf 1810525)) (node (lf 141304358772929) (lf 15973179502) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1286173) (lf 1144046255204073539) (lf 130856380121176) (lf 1286173)) (node (lf 17114341567) (lf 8264961085922410414108) (lf 17114341567) (lf 17114341567)) (node (lf 7852564549) (lf 1008906380411404342) (lf 7852564549) (lf 7852564549)) (node (lf 3244337) (lf 78074720927756) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 8707836057283482812428) (lf 1597573)) (node (lf 794649) (lf 6641530507245635469328) (lf 9003074076237361938520) (lf 794649)) (node (lf 680003) (lf 8265060165114212745244) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 963875881695756352) (lf 7449927751) (lf 7449927751))) (node (node (lf 684626317392527492) (lf 3375481) (lf 90170020102166) (lf 684626317392527492)) (node (lf 130304812884133) (lf 79170474934288) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 12885917760) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 882790748243132424) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473615) (lf 13087506460) (lf 108862791794726) (lf 3288473615)) (node (lf 93091568025198314593222676) (lf 8264925054926368129048) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106603593) (lf 1008900880974118956) (lf 48934106603593) (lf 48934106603593)) (node (lf 1144050110474928310) (lf 891803996086911014) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 7896026202252887867526) (lf 107215269199936) (lf 1153040264211398712) (lf 7896026202252887867526)) (node (lf 1564861) (lf 10469572636) (lf 1564861) (lf 1564861)) (node (lf 778327) (lf 963869282075738164) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 6789068426640514777096) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3539273) (lf 7305793436785970806798) (lf 2483134469)) (node (lf 1351717) (lf 9664364560) (lf 1351717) (lf 1351717)) (node (lf 125357547602052) (lf 1080949680798302236) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908841) (lf 139646433132616) (lf 1908841) (lf 1908841))) (node (node (lf 42334217674763) (lf 3383707) (lf 7969885235038023893014) (lf 42334217674763)) (node (lf 91277957880799342247591950) (lf 1080943083728535568) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130856783528078) (lf 15033172052) (lf 130856783528078) (lf 130856783528078)) (node (lf 1657386792527921200) (lf 85221546786828) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10134659219) (lf 1080949679992627228) (lf 972885277557686320) (lf 10134659219)) (node (lf 1499191) (lf 7527091320773662916632) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 810743596075876398) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693417238545760312) (lf 1130538758749208632) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 5972893717) (lf 13086916680) (lf 130855037943876) (lf 5972893717)) (node (lf 4362575925) (lf 8264916049926136627228) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668568) (lf 963869284625989684) (lf 140752589668568) (lf 140752589668568)) (node (lf 3490077) (lf 101164197019656) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 9002983963562884136974) (lf 1006706695)) (node (lf 100617059360903) (lf 6641611572038928285712) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964745) (lf 105564793733166) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129722712141) (lf 963882478765523020) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 95117487743109) (lf 79169669586960) (lf 9003056025554968707094) (lf 95117487743109)) (node (lf 35737416622097) (lf 9371648634557661675544) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974708232082422267924) (lf 783720898799976492) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16309182643) (lf 1130533258372415502) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840614172431630340) (lf 14362001475) (lf 1062968266563715120) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 83568521445400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 95665833705518) (lf 2056413) (lf 2056413)) (node (lf 141304358953199) (lf 1044943975603830854) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 119307280490633) (lf 117653516222531) (lf 130855172161606) (lf 119307280490633)) (node (lf 1564735) (lf 810733699665920028) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 1080963973643829302) (lf 1925315) (lf 1925315)) (node (lf 3260711) (lf 129751499767816) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 8560172037099036901396) (lf 13355835527)) (node (lf 1417261) (lf 9371756716550672252944) (lf 1417261) (lf 1417261)) (node (lf 1925323) (lf 139650057355316) (lf 1925323) (lf 1925323)) (node (lf 1080994218401956012) (lf 139646433460308) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 3154255887) (lf 864774695835664408) (lf 129753378816036) (lf 3154255887)) (node (lf 12282388627) (lf 7084324427007554584600) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 8264961094718503436332) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 1130537656955863062) (lf 8523800679) (lf 8523800679))) (node (node (lf 5838675991) (lf 94563637682220) (lf 1153029269094957112) (lf 5838675991)) (node (lf 101717107974297) (lf 1143997876692221976) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321693) (lf 7084369478396991160372) (lf 6510321693) (lf 6510321693)) (node (lf 141304291655872) (lf 16510050422) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 121506572181645) (lf 6346364587667236257808) (lf 129757942218856) (lf 121506572181645)) (node (lf 1144019871287656622) (lf 7527136358968959959068) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16443580645) (lf 105558754000960) (lf 16443580645) (lf 16443580645)) (node (lf 3424565) (lf 9395634188) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 9003074034455920082956) (lf 1597575)) (node (lf 1946361873) (lf 7526974222785304559632) (lf 1153056759033544792) (lf 1946361873)) (node (lf 1728707) (lf 963856087936303132) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1080969472007602240) (lf 6912794663) (lf 6912794663))) (node (node (lf 83572548509830) (lf 3473785) (lf 891795194289455126) (lf 83572548509830)) (node (lf 1062952877763674276) (lf 79173159288848) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464460) (lf 14362001480) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911023) (lf 10402988040) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473609) (lf 810733699330375708) (lf 130853024677926) (lf 3288473609)) (node (lf 99517816152213) (lf 6715425574329711493144) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348761) (lf 8265105209906579554348) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986913337) (lf 1130533259983028262) (lf 7986913337) (lf 7986913337))) (node (node (lf 1677910037) (lf 107215269298240) (lf 1153051259327840312) (lf 1677910037)) (node (lf 2056381) (lf 123155772080156) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 1144013269854912564) (lf 17114603743) (lf 17114603743)) (node (lf 3244303) (lf 6789077433839769534472) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 8707745986390446866446) (lf 4630814725)) (node (lf 125906229502117) (lf 9664692240) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664485213765386246) (lf 98967589650476) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 131957033582820) (lf 1080987063388209224) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 42334217674757) (lf 3506559) (lf 129752439291926) (lf 42334217674757)) (node (lf 131403384971431) (lf 6346382606463792283672) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 123159664394326) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347177) (lf 10403020812) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161207443) (lf 1144021518205829148) (lf 13288128560) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 8855256894083166552088) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866687640) (lf 9371756733043346669614) (lf 123159866687640) (lf 123159866687640)) (node (lf 2056435) (lf 16845930564) (lf 2056435) (lf 2056435))) (node (node (lf 3825410057) (lf 8322089027) (lf 8560262135479863541828) (lf 3825410057)) (node (lf 4094074925) (lf 6641611578635998052380) (lf 4094074925) (lf 4094074925)) (node (lf 827459) (lf 1080962874937835572) (lf 827459) (lf 827459)) (node (lf 3440927) (lf 7305793433487435923464) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3318163) (lf 9076842997451894620174) (lf 1543626759)) (node (lf 1035923583015338118) (lf 783705505637187600) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 123156980039726) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 9371954907919625748556) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552868493) (lf 79173159247888) (lf 9076897045045469675542) (lf 112711552868493)) (node (lf 62126769446957) (lf 105563317338136) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426915254343) (lf 9371729710346070769708) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566517) (lf 1130504671472320532) (lf 8389566517) (lf 8389566517))) (node (node (lf 86321931657349) (lf 16107462768) (lf 1062977062656868400) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 83571205799960) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 918829989817319470) (lf 2056415) (lf 2056415)) (node (lf 140204310388927) (lf 1107994370387132486) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 972861642219094152) (lf 139646433132611) (lf 8560262136579375169606) (lf 972861642219094152)) (node (lf 4228309039) (lf 8264952078723155656732) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 7896125297933001785398) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 17180983304) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 127553281785876) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 819734302656217104) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 12214501430) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574827) (lf 9372026971011221946454) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 96216999387271) (lf 107212584845336) (lf 17181212708) (lf 96216999387271)) (node (lf 1482805) (lf 7895981166252251250712) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 8265006130714777223212) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 1130504672546062372) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 107213927448620) (lf 9002902921859335503928) (lf 5838921751)) (node (lf 864792845495992472) (lf 9371909843336049639448) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369933) (lf 8264961099116549947444) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 1044953871208480856) (lf 3187075) (lf 3187075))) (node (node (lf 990895282651873420) (lf 7084234350616960499728) (lf 17181769832) (lf 990895282651873420)) (node (lf 11806208975238779568176) (lf 8855301932278463594524) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 7896125303430559924288) (lf 15906676933) (lf 15906676933)) (node (lf 3522871) (lf 9002839847275296391180) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286727) (lf 3473723) (lf 118756651761676) (lf 286727)) (node (lf 1288081174635397134) (lf 8264825971336519286800) (lf 17181818990) (lf 1288081174635397134)) (node (lf 1153027620231151800) (lf 963856087936204828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 963875879145603136) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79791760533807327459983364) (lf 3342703) (lf 8707836061681529323540) (lf 79791760533807327459983364)) (node (lf 90671650296583557193433100) (lf 7527136352371890192400) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 139650191573046) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503584177088541540398) (lf 1144046255204171888) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 783705509597364358) (lf 1080947480969371672) (lf 1153055656032239652) (lf 783705509597364358)) (node (lf 31339638464533) (lf 6641611576436974796824) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 1080958476085690412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310323415) (lf 1130522264732368932) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118207768879239) (lf 98966986260532) (lf 134152767569976) (lf 118207768879239)) (node (lf 499763) (lf 9372026936926361485336) (lf 499763) (lf 499763)) (node (lf 14832738461) (lf 7896071253637961613364) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 1130537662727225452) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 9529851918) (lf 7158066364012550996100)) (node (lf 303139) (lf 94567664025616) (lf 1153056760107286632) (lf 303139)) (node (lf 97926681079912863791333380) (lf 8265105201110486532124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 1008918473160097864) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 3391869) (lf 7969822184643240591382) (lf 11476770955)) (node (lf 1433647) (lf 9371864802941729341456) (lf 1433647) (lf 1433647)) (node (lf 16040681615) (lf 13690896460) (lf 16040681615) (lf 16040681615)) (node (lf 62129856946225) (lf 1130537656016338952) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 79724123619464) (lf 107212853280796) (lf 972878680487821360) (lf 79724123619464)) (node (lf 103915996881045) (lf 7896017195049270280216) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287332377) (lf 9371954890327439704108) (lf 53332287332377) (lf 53332287332377)) (node (lf 7852597305) (lf 127553751547952) (lf 7852597305) (lf 7852597305))) (node (node (lf 3825410071) (lf 1080969471201927232) (lf 7969885260326791331908) (lf 3825410071)) (node (lf 1466539) (lf 6641602571436743295004) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348696) (lf 918833288352202804) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195157) (lf 91268592222216) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 118756785979406) (lf 10000375941)) (node (lf 1026919682161262724) (lf 7084324422609508073488) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14430036103) (lf 11543412780) (lf 14430036103) (lf 14430036103)) (node (lf 7449976939) (lf 963882476215369804) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017453136398098436) (lf 878287698908119056) (lf 8560262110191096102934) (lf 81000834017453136398098436)) (node (lf 1071952929991475342) (lf 702645109585575960) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610181) (lf 15033401440) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753663525096) (lf 1071941932861472780) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 46732801122323) (lf 12215148598) (lf 15570108464) (lf 46732801122323)) (node (lf 101717107859607) (lf 864774696976515096) (lf 101717107859607) (lf 101717107859607)) (node (lf 778323) (lf 8265006131814288850990) (lf 778323) (lf 778323)) (node (lf 14020088513050138345532) (lf 1071964473856475204) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 84122774184073) (lf 963882476215304259) (lf 9003056050843736145988) (lf 84122774184073)) (node (lf 8389107741) (lf 7895990175650529263644) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 7896071254737473241142) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 1153029265873731592) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 91269397528596) (lf 4765048839)) (node (lf 3154468875) (lf 7084360451406527102992) (lf 3154468875) (lf 3154468875)) (node (lf 12101532535098123517960) (lf 12080185396) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 132507057823949) (lf 1080981565829988436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 6346382602072256233604) (lf 878287699444989976) (lf 1098968476816900132) (lf 6346382602072256233604)) (node (lf 11216124835161333678096) (lf 123155503644696) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103366625961301253300994070) (lf 810742496564248620) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706416615604) (lf 1130493676490096662) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 810733705035423890) (lf 810742501865848876) (lf 140753461166128) (lf 810733705035423890)) (node (lf 4362543159) (lf 8855355973274968883224) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 8265105211006091182126) (lf 2056395) (lf 2056395)) (node (lf 9408965512754617893054) (lf 16846225512) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1286299) (lf 1144037459110920259) (lf 1153055658313941062) (lf 1286299)) (node (lf 1040447) (lf 819740898920677404) (lf 1040447) (lf 1040447)) (node (lf 7852630117) (lf 8265105215404137693238) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 1153049057083326472) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 135249326424076) (lf 1106053)) (node (lf 794653) (lf 85771570872336) (lf 9003056061838852423768) (lf 794653)) (node (lf 565315) (lf 1144000075715379228) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1144019866924777536) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205143287027277828) (lf 3457393) (lf 9076843000750429503508) (lf 9740205143287027277828)) (node (lf 95119232770189) (lf 864770301614358544) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 117660629778496) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194343) (lf 738675560167014408) (lf 16175194343) (lf 16175194343))) (node (node (lf 26939175854093) (lf 1143997876692082712) (lf 9002839861568947552294) (lf 26939175854093)) (node (lf 93091568025198314593337380) (lf 7527055291976643887128) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 8265060173910305767468) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050111280365750) (lf 1130534359360454692) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 819738705199775878) (lf 100066497888310) (lf 8707836081472738623544) (lf 819738705199775878)) (node (lf 516139) (lf 98966515908636) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 9371810779537410097204) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 8559919828922833928200) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3408201) (lf 8560117990604973473806) (lf 2483101701)) (node (lf 1368227) (lf 105562780467216) (lf 1368227) (lf 1368227)) (node (lf 125358017388738) (lf 8855446047466539712540) (lf 125358017388738) (lf 125358017388738)) (node (lf 16577781927) (lf 123151745450056) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 107762206408726) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 1143993478645710864) (lf 61026049810471) (lf 61026049810471)) (node (lf 130856783528134) (lf 13691224140) (lf 130856783528134) (lf 130856783528134)) (node (lf 13577312605488510992432) (lf 738675560435449868) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1204243) (lf 963856087936163868) (lf 1107986671322202160) (lf 1204243)) (node (lf 9002839869819446395028) (lf 9371756720948718764056) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288969) (lf 6715425586424339398702) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338862825528) (lf 1130512370469748792) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 48932092846103) (lf 1144021520621748288) (lf 118760409858116) (lf 48932092846103)) (node (lf 2056363) (lf 7527046286976412385308) (lf 2056363) (lf 2056363)) (node (lf 123709958095064) (lf 98964368687156) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277079) (lf 140746615554056) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 135249460641806) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 8855211853688846254096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 11543740460) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 1144026463994544204) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049483) (lf 774698305241579536) (lf 9076770944255903072278) (lf 95118293049483)) (node (lf 35737416622125) (lf 8264843990133075312664) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632900) (lf 17046683772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662547) (lf 10403037198) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190509573) (lf 13691805772) (lf 16509747248) (lf 46731190509573)) (node (lf 135801968418967) (lf 864774699660869656) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 95663149350958) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902398014) (lf 13288824902) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 119307280507017) (lf 112158508154947) (lf 118760544075846) (lf 119307280507017)) (node (lf 12685058221) (lf 9371729701549977747484) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 9371810780636921724982) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 1153030365385375752) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 1153022669609173012) (lf 13355786375)) (node (lf 11745452171) (lf 8264952072126085890064) (lf 11745452171) (lf 11745452171)) (node (lf 1679563) (lf 123157382692916) (lf 1679563) (lf 1679563)) (node (lf 1080994218402152652) (lf 1144037459110920276) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7527046286980775231620) (lf 878296495538143256) (lf 108862657576996) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 6420241640352802766872) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415315) (lf 810742499248603180) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 1044920335768289302) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 94562832375852) (lf 7305793459875714990136) (lf 1237015)) (node (lf 4362543129) (lf 1008889885857841176) (lf 4362543129) (lf 4362543129)) (node (lf 6510321749) (lf 9371954891426951331886) (lf 6510321749) (lf 6510321749)) (node (lf 141303419248833) (lf 16846274670) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1946329101) (lf 139646433460291) (lf 134154915053656) (lf 1946329101)) (node (lf 12819292335) (lf 819740902410338332) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 9371954895824997842998) (lf 7852564517) (lf 7852564517)) (node (lf 3309873) (lf 82472767504396) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 9002983962463372509196) (lf 1138823)) (node (lf 532497) (lf 6715317483540607893520) (lf 9076870059731589120088) (lf 532497)) (node (lf 1614019) (lf 8855355975473992138780) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 9371909865326282195008) (lf 7449927719) (lf 7449927719))) (node (node (lf 684626317392527492) (lf 3408249) (lf 91269531746326) (lf 684626317392527492)) (node (lf 130303739076749) (lf 963849490866438160) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464516) (lf 139650862661696) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718443) (lf 1130511267736879112) (lf 17114718443) (lf 17114718443))) (node (node (lf 1140957193) (lf 774704902311346204) (lf 118758396592166) (lf 1140957193)) (node (lf 101716973740197) (lf 8855220865286147522584) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401685) (lf 1080958476085788716) (lf 5973401685) (lf 5973401685)) (node (lf 9372058511608756486326) (lf 11141341222) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870386017198214) (lf 918839882200670272) (lf 9003056044246666379320) (lf 963870386017198214)) (node (lf 1548467) (lf 112160655638556) (lf 1548467) (lf 1548467)) (node (lf 1040479) (lf 1008905279020531764) (lf 1040479) (lf 1040479)) (node (lf 3195149) (lf 81372987424776) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 107761669537806) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 117657408552976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026932878448541828) (lf 9372026939125384740892) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584161865) (lf 1080981565829988424) (lf 7584161865) (lf 7584161865))) (node (node (lf 24740957921293) (lf 3408255) (lf 8560181045397803286550) (lf 24740957921293)) (node (lf 91277957943850287122169870) (lf 9372026932528314974224) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130856783495310) (lf 16107044948) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507192107241) (lf 828747552983023628) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013707411) (lf 85770229014556) (lf 1044942872669356080) (lf 12013707411)) (node (lf 31339772698647) (lf 819738700702728216) (lf 31339772698647) (lf 31339772698647)) (node (lf 15034163414) (lf 8264952088618760306734) (lf 15034163414) (lf 15034163414)) (node (lf 1024123) (lf 891820488761327684) (lf 1024123) (lf 1024123))) (node (node (lf 31337759285257) (lf 117653516124227) (lf 134153572876356) (lf 31337759285257)) (node (lf 4362575917) (lf 8855211860285916020764) (lf 4362575917) (lf 4362575917)) (node (lf 140752589652184) (lf 9371909858729212428340) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522845) (lf 7969822176946659196936) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 9076770939857856561166) (lf 1543577607)) (node (lf 127005875364007) (lf 7084333429808762830864) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 11677532206) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930637) (lf 9371909871923351961676) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112709673787525) (lf 107212047974416) (lf 9076843001849941131286) (lf 112709673787525)) (node (lf 62126769446959) (lf 94568200896536) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726246480931749908) (lf 7895990184446622285868) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9224480056519836713138) (lf 1130537656418992142) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657363) (lf 15033720928) (lf 1098997064119550000) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 963853888912949272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 918829987132964910) (lf 1810587) (lf 1810587)) (node (lf 141304358953183) (lf 1130531063107223622) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 119309428007061) (lf 123151745450051) (lf 134153707094086) (lf 119309428007061)) (node (lf 4362592303) (lf 7527082315773431414812) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 100063880216630) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 130851011411976) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 108861583835156) (lf 11208417415)) (node (lf 26941055131685) (lf 7084369458605781860368) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663115) (lf 105565330604086) (lf 1663115) (lf 1663115)) (node (lf 1067481769849749676) (lf 8855446079352376918102) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9961448974183116652550) (lf 878307490654584856) (lf 130852890460196) (lf 9961448974183116652550)) (node (lf 16308953267) (lf 774702703623634968) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415303) (lf 819749698503360556) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 747687708499165220) (lf 8523800663) (lf 8523800663))) (node (node (lf 47832447000599) (lf 1008900880973979692) (lf 108863999754296) (lf 47832447000599)) (node (lf 106115288719513) (lf 8265105198911463276568) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241820749) (lf 819754093060210740) (lf 6241820749) (lf 6241820749)) (node (lf 1157564758318907584) (lf 16846340214) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 846763051944411276) (lf 6420151563962208682000) (lf 130857453863016) (lf 846763051944411276)) (node (lf 1581121) (lf 864776895999770652) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 1008911876090298432) (lf 15638241477) (lf 15638241477)) (node (lf 3522869) (lf 972854491231944716) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 1153051256375050252) (lf 1204363)) (node (lf 6509797401) (lf 702640712344371216) (lf 9003074085033454960744) (lf 6509797401)) (node (lf 1613893) (lf 1008892084881096732) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 9372026958916594040896) (lf 16040927463) (lf 16040927463))) (node (node (lf 83572548509828) (lf 3539321) (lf 10066722838) (lf 83572548509828)) (node (lf 1062944631225090188) (lf 1143993478645612560) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 15033172040) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718383) (lf 16845438984) (lf 17114718383) (lf 17114718383))) (node (node (lf 10035244958226898321416) (lf 864776894858919964) (lf 135251071254566) (lf 10035244958226898321416)) (node (lf 103916265447589) (lf 7084360455804573614104) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401673) (lf 963864886579478572) (lf 5973401673) (lf 5973401673)) (node (lf 7986815065) (lf 107762541953072) (lf 7986815065) (lf 7986815065))) (node (node (lf 13745439023113) (lf 963875879145463872) (lf 9003083065844430651448) (lf 13745439023113)) (node (lf 1564851) (lf 131951865233436) (lf 1564851) (lf 1564851)) (node (lf 1827031) (lf 918833285667848244) (lf 1827031) (lf 1827031)) (node (lf 3260687) (lf 82472499068936) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9002893891570336563214) (lf 9463472261)) (node (lf 125906229436549) (lf 139647641436176) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736542807803314182) (lf 100067101294636) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131957033582820) (lf 123153624596552) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 42334217805837) (lf 3539327) (lf 130851950936086) (lf 42334217805837)) (node (lf 131403384971407) (lf 6420169582758764707864) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 131955757547606) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011731837160) (lf 16845471756) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161436819) (lf 11544059948) (lf 972886377069330480) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 819738703387082776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15034163352) (lf 819750794525327406) (lf 15034163352) (lf 15034163352)) (node (lf 2056427) (lf 972885282054144068) (lf 2056427) (lf 2056427))) (node (node (lf 5972893705) (lf 139646433034307) (lf 8707836088069808390212) (lf 5972893705)) (node (lf 4094074909) (lf 6715398554930970476572) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 1144013269855338548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 107761266884616) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 9003074035555431710734) (lf 2617368583)) (node (lf 1035927981061849222) (lf 8264925050528321617936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745161) (lf 131953073193006) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016382146554406048989228) (lf 1080976069077368908) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95118293049477) (lf 107212048400400) (lf 1153055655092715542) (lf 95118293049477)) (node (lf 62125695672337) (lf 10201137176) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 6715425585324827770924) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 882790749048438804) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516339658901) (lf 1335420) (lf 1099005860212703280) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 1143997876692123672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 1008901980485746734) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106334) (lf 140750777180230) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 972878684850667668) (lf 117656066375747) (lf 9002983994349209714758) (lf 972878684850667668)) (node (lf 516151) (lf 8855247889082935050268) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 8265060179407863906358) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 8560262102494514708488) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3309933) (lf 129752305074196) (lf 1122313)) (node (lf 26941055082509) (lf 8264961079325340647440) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124504285601153092) (lf 117659958689846) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 69826572574767) (lf 1144031961553010774) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9731956871) (lf 918817891968114712) (lf 8707836070477622345764) (lf 9731956871)) (node (lf 31339638579237) (lf 8264916047727113371672) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211661586583) (lf 8855301941074556616748) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 882795697320525860) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84023517546404981246148614) (lf 1008901984982138926) (lf 1153030368606601272) (lf 84023517546404981246148614)) (node (lf 101717040857240) (lf 8855446045267516456984) (lf 101717040857240) (lf 101717040857240)) (node (lf 6241755165) (lf 819754096549871668) (lf 6241755165) (lf 6241755165)) (node (lf 3227907) (lf 1071984265065775208) (lf 3227907) (lf 3227907))) (node (node (lf 8117414155484147122316) (lf 684626313029550096) (lf 130857722298476) (lf 8117414155484147122316)) (node (lf 141300197744825) (lf 864776898684125212) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 8265060184905422045248) (lf 15906676901) (lf 15906676901)) (node (lf 3178809) (lf 107761535320076) (lf 3178809) (lf 3178809)))))))
set_option maxRecDepth 524288 in
private def p38542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e163028248a707029407353818422085c5a6537b87de0d5282dd05b26f54dfe09a8190a6fb17042e186a0a6f740b481787252061416e82d872b0e4e415282dd0530e52416a920c55d0961406e15b87392481405e4058878a027406c80b87272025406e395872920354de69bc91f923d21ca48c14237844e00d41428236a6f34de48f7872723014de63958725230d4dde09a8168a6a34d447f6811b204d4dd60528106a6e7167c2b55371814a03aa9b7c73b0ee91c5636686ea8e231c442e68714a6db45248a586a5228d10de24a8436a6d7160c979416d82da08741058ad0a6d30fac95953598a9e4d629b3c59b0b5e4d662a984ae8b6f08649ac45b58b6e153c2da53658b0a4bca9b1c8bf10130e4c40b8808a6c30cfc45c87fb91361fea9afc6fd0dee2d029aec6270eaa1c3a9adc4170c0210da9acc21104162b3a9abc2190422085c5a541fd83ce07f29aac3eb0d414d4e10b821104162b129a8c115021a3fd29a7c0a501d144be0f581e701d144a68979128a69b08c41358026a64b4684992808ca64f016c993534b867209429a4c3eb08054d1e07f812aa68b208c8d053438c3a4686208843e885f105c2175193a3421c9c3929192a34346843959218a683105c0228436a67f0bbc1d8533d822e4022973c1cf25cd463638e871b23194cee02781648f071f5c3c1882b08854ce611481a50676021499bc251266b490c3c65333827a13c426253318b3612c2997d32f14e61b6c536532f8dba1b84556532d81121f263e488a30f1d1fb644987eca65718e4127924310e54ca645087e8a6474c3c9918088a64f104421f8089264b208c991c8a10f1922ce45988b510814c861078a0ea63f09a41614ee59e660c1c772531d80d212c298dc4cf263322ac422c89b10894c5e34f810709614c5620b9313808a10d2988c5dd0e7a1b442b5530f882208a43e7882304a21bf4220530d841a28ba985c1ef0066031a984c04f08694c1e1eb83fc913322ac39887858f0a2262982c5730e814c0e2078426a603228441152ff844e08da5f9cbf304262b1a3a1c7370e854bf608b811d1fe9418e0d881a5037a418a777c20d13f93b66034806f09613b4e77782011da51d0639b87409d1b28140be89fa9d173b64746819d1d153b660d881a51db14bee39b83c10e854be630f863aa5e31b9439e92f0a5ef2b9c2968cb4a5eb17ec37252f38b3616ba978c6cf0ad54bbe13480ab020d03c609a816481db03b400880f0a5d71cec2d0870b0ec515161e2865d0e8d12262ce92ea8907120c2a28488a5db15bc29185a6a47715f432b923aa5d71cec3b692e987da1d92206d29b0f7905b61088ad082cf059c009816c881710341ca840a813f027c007809ca5cf01ac04e52e5809e10c28b0d23510bd1ec644d87b0a253454c894872322c144be89791270e424562897c72b0e3e44ba971c3f30ecd4b862fb842ea5bf179411b52dd845e0d1c12f52db89ee112a96cc22f0c4a097296bc0ab0576041a96ac62d0d9a0d2c38952d385ee0ec2968c2ef06ad47c60278168a0bb41748c091830e3e462282ed05d23d21c8c8fd505d8e561c848f85057826a0652819d2d120ba415c3959032a5a34b44829872120594b46391871f205d1d9e39d8766a59f105c1168051004d4b362fe8491086d4b2e302805108654b2642e8820a58f228c3e452c58d9a1c4a961c4c916a94b0609b83b0815f07ac05752bf8b064af62378498a57718bc12f52b98276063a95bc135031d1ed62c287b4a56b174c37352b384d20b2294cc1e725314ac639d85a30d3e1d92957c22f0c620982956c3cd08114aae44987989c034aac3b687691c014aae72c876b1bfd4a5e0f39296a553207c44287a890fb224c43e52a78b0a3062952c6cd0dc91fde2c184988f171e2c3fb52a38c62097a950c85f109b22d442647dd91521f7294fc8a710c14a7642688b51149214e4348852a5371e1442852998b0e4a5e1e681fca52b208442e87cca5270f2c938522f8b0e48ba3b0c73b0ec14a4640d88a310e94a3e36e83c10e894a363248670a517222435852898fea226c4555287862222cc45a87f0a50b09a416246458b821c3a321c6430b821912941c789115d223e313870e911322cc45a88888f0f1e1c447525f8786497a940d235114949fe45b88a724d549f61058a9ea4f70f2c201526b877e49aa93cc379246149de1c3833e859b0e9c166527581c207f2939c23104660ec2938c269054149be1b58d9ca4b3496454d82db1a0d49b6239856aa4931cdc924526b8e6e160436e87448f6722a43d95269a4aa0ff2933c3bb076e34223f9c8a90fe5235e20d841d0ad5234e46b88d3004d499628b84bd09a5498e25e84e8a47348e435a52618cb20a2a92fc5810cb21d1a92ec2ef24b709a41e783b0a4b30b741708a48a4af1cdc1b586dd07fa1d0c92ac8a7101d494e1e8925182be07ea927c217153549360fe81f907a205a2925c2ed067d49262c08744a48f180421a52458f8e490e45087ce90d722fc1fe88158f1620523bec77d10d616fa920c75111761f9e44887e6a47f0adc44487e3916a1f8a91ec135004d48ee35887472473222c453c8a9114d1ee645a87b8a46f22f43e0c8690f8148d645a88b2a4670e5c1ab52318792100a406c8b3116a2032917c1e701ca1ed61e981fc8f131e243da41fb83ce07ea916c475095d) (ReplayFast.packedGroup 6 0x5056a0a8a3101262b7aa34c71d21f10b96874816f05ca438419b9466811b18840465467a1d2438c1fd8c7928c23222a2dc3a705850b96877945b1fe243a4a2b90ed006e1894117825d054e104432186410d4617cc87a847d084e208442e87ef21c60a0c1fd82e4a8cb1c7487d545b807e43a4a2d94152129517e12782e726534ca43e75415a766517ca0a90f0a8c70624386546187d20d541cb8402a8bf4ecc39190f0a8bb4fe487b545b9462516609093e2a8af1894a14545580761324098842902fe206445087aa887b4f4c21e534b8c46510c87685e9269643d2a29c33704a110de20b8436a8a313ec1a58192a89f0c641d8544d88de12d2047c229011d512e323865ea89304c40bf53a38c4610649d153fb88324feaa23c04b086951162e785d1004d4f66208833b276e501c9ec882a886f012c21b543b892612342b554118bee18ea9f9c4fd0ad54fae27d8194a687187420883350696501c84a87d909be202c4168440a5b7133487c46158832188496d45bda1ee18548d0443da1e616f421e5323a82e43d22f3d44321d916f62de943b0bcd0d361a683510761179e87785b9282116f687a85e921da510c2dc90ef00b616f4312862121c243ec9ff93228b7b016c87a85e921da179c87c85df0b7a16e4a2290f127e61e54405882d27d643ec3669342a7e706fc00053438b7a16e43ca87931016217441687d708824fcc26d84df26864382a22c05b082e01fc78193ff2866022421a92e120ca1e54025880b1fe220b422084db0a6e160c0fc81ef025a286aa21c6232851510607b93c6a87f000c07b543d864a1baa9f7c1b120c9021e9f78086a84f007c077443da1e610f4a13943b8c464d2aa1cc5f30c79508e87b84ab20454d2e2f99422811f186c9a5408d8e4643ea000c08d0002023aa1bc34904bd50d626d84df212a415e0e49056a84f43cca13843ca867105c9845427a1de509c87093ff285d50c635e863ca85f1874993542da79e19baa13c5f30c4a508e31e94178d7a43f29a1c71306a6425221ed0f321ea10f49a190f1282e438402c942321d250b4a135425a84a0aac87b542d8f1e228c40d8623285a5086a1090faa85b1c54a15d0ed285317dc3204715881e1c52a13c41901124fee014803127f643b29e6c251049a185ca1290f68e2b00c421493cd09921c5487c832520c9509625590230552438aa11d34321e201640e1808d0f2621743eb80590e461ca487e90fb21f217d4a118337283a140c84a54238452188c128861721ee1aec31d5417a1ea4d0c8788623045e505c874825f069243ec31194218e364eb487c5417a82e43d2a0fc10102555076311941b8832112aa0cc1f302d51c5601893cd21f217d438a5417a68643c439194158e5243ec87c94138bea4a929a1c6230832112c27c84f7212a43ec02b94010f2a1e4c405885d110e1f5c9a190e10452186c19d8250a81b0cd495153438c46106422584f721f608bc12e8643054e1a8c34a90f70c8e184c342443da1de43cc02d93ff01121e4c42e87d726860cd4a0390e10c4a1e54405882d0822503484a93b721f6504c30a90f721fa1d5435d863d0b8a10f426d870ca82743cca08d3ff264d503e1fd8370a81b016c9ff80890f2621743eb9343066a501c870940321f6186499353f18b7e1aec9f8540784521874128534380b64ffc0448795101620b4a039342a817189496e5343a6864382a04d0f70eaa43f2a03c625280b08bc12f54038c4a08bc1a9825ea80302249ffc029006243b49fec41727f717dc21a5337845206ac19b933701194fe635d90fca7ef0aa412753f588221c4c9ae84db21ee185422053f3882208a430e825108820cd426d8712a7e3191c87b53ef8f2a4fb6405882d26854fae208861909ba11029ebd3cb27ad491e007801d248d4fa696290f8a7cf01ac03493e5a12a4f8e1009022a7974f2c3ec53e1801e00649efc32502d14f760989064a7b71c44389862709114f6642e87d68d93156c24b46558452113c20786390d461a9487b90fd27ae1f443ec88a3101621b440d882d084e11049db865509b643ec2df86270eaa1b2438653d7845209449dd824f066a43ec15386270eaa4d74992c5d30d4113d603b90e100f243bc30e806b1f4a1154038902300a606fc088932489e313d4278856aa7ab4c0443953d3823a438a9e8c2ab049d4f3e2e986e4a79b103c2f684c708514f2e405882d23414f261858154a6271ca487c450d88324c4a285c50b0ab214329e3c10120454f162648428a787015481153c1881e019422784e3276e0ccc0bf53bf8c024c529dec417248d4eee19d93aaa77300bc0158ff086670ccc41453b78c32138c22053b590ba1e4a9d9c1cf276301ac04d435d8c5a01bc225435b86b60e7c1ae53af807e04849b853ad8bea19029d5c22927394ea63e993a791261e729d2c5d90b9a4e8e27c844aa743004c007818ea73f003c0c8539d8c22018c128539b82fe4e663ea8333910a1eba197c333072e0cba951c07b25454e5e2cd85b2a72b168c348875ea5630fcc9585393a72236341e28ce0a7230eec1da83b719dd065e01f8095002e03aa0c9c1970032064a376c22d00920902374c46f096119e637685c50dd119d633c85c30ce94e3e39b857d0176151432e828b271b22b43efc8910fbd4e2e36e86e11c194e2625b84af015a041a9c3c265056d)) (q (ReplayFast.packedGroup 6 0x8a4a2f4037806e43ba9fcc1d527d7010404d53e78c8e206e12786850fff1f6440588868f4f17dca19443d882e511a1b8d0f3010e1144a15408f8bee43b42ef92a9007610aa01bd0f3011e17d487c803704c24f9c7d290e9087a5192047c26127ce3e9401b81cf21c243a4871861d00ce08a420890f3011e408c154824f0fb21f3c40588a1105a1fa41b894010c76188422184db0326064409d835707d20fbc1fd8b0b26fe519a1b8c109021e025c01f8ff0811f09849f38fa5006e073c87090e921c643cc7828f03011e04d4020842906e21f3c45087e927f218ec2e785d1004e02b49bf84f121fa16ac29f437180ce4faa047c26127ce3e9401b81cf21c243a4871806721e6419421e90fb0672023c3ec87cf1016228441687e90ffe1e9c9fc863b07f606cc2e683710e3a0bf437390f88f4f025c009861d00ce10440c884db088510f60e784fb0a7505563b4809d8b3a16ca01bc26127ce3e9487090e921c6019c20890f3212a0cdc21e87d10f9e228c450881b0f4e1ffc0aa85df0bee17d42f990ed21f243d404e906508524f8c0908ff1034e0fec01b847d06e21b84215409d8bea43e42fb90ed03424aa401d809c82ab0984870806721d2425421e87d9101620b430e841102aa43ec271844282ab0984870806721d2438c84a843d0f9e22843f490f30c4218ec0aa902305520454a00c6a307f60b9a0aad0f30c4218ec13090e100ce43a48719095087a1f3c45087ff0fd20cdc9f38fa527f210a483281a102aa43b49df90f90616503a0aad09521d209849f38fa521e643848718067087a1f3c45087e90c4218ec9fc842902a94fe6351810902423fc41fd82e705d20aac141946d21ed0556879826121c2019c8749095087a1f4445187a720ca068401d8131282605529f3d0e121d2438c033808721e611448768643082e17dc35186410c3e188487b90fb0556023c3e788a10fd210d41fd804b05ce04647f84261a1e608bc312878f21e2098402d806500c23e9484a9023039e4f2612e88018202027a3c7c08721e61134a2b90ec84c343a4879878f27ca43cc87482610f1f1e3c87d88010bea51a2400d0f30c4a19023c8c8b510020e4a3c7d40321e51c560cd853a8c3343ec9d694688b731ebc442879084c3438c8798625045e43a4130864104ba4eb42f982bb21f243d430c8041007e16e230cd0f30be643d487c90e321d2026404d812103aa16e67f8829f20ca0cbc14192a90616339a130d09521e6189411790e9010e3e9422893ff035643b420b85f70c761a8c08e80850f261e3442e88a10fde1eac21a943300963fc42dc833504c20a9ca0b861905c516e684a9065026243a47d281ab02fe136c0ed853a813b04c49e44087a1e60274043947300ea408c0378fa500f2425403d90e100a6438ca0090f1035a044c9f3800106761e3c3c990fb1146217440d87d727ee16e430b871521ee43b49fc9470a803438c114862302260aa4a00879310ba1f5c9fb824d0c36185c19a90fb21ee13dc38887130d22171431d547380f201bc03d8fa500a601d481190e121d242540d5833727ce438aa38c62328214f9e11481130552000499a824c810f02749f38086a8b30fb43b58408903f4c548764087a1e602747d2881f21c243bc30e808728b2438aa37c5cb0c795166038902300a6044c9fb87cf11421e34a005421a1ee191c87a53f784524fda043cfa5212a069404353d3823a0002043cfa527a63e949ff881f21de43840298086a5b71b3438652c38e26171432052a98bee17d496d90ec903f01dc40f909482ab43e418584cd02a9207e03993e2887b0cdca034153a552054a214c1d527d9027621e8fa50852027240ec0672586501a214c109013200fc7f8811b21c5027621e8fa521e610a404e47a9845e4a8a214c6230832112c21493a30a0650848784799838e026a214c623212a51649d694430c86190487c90ed0d46177c2f9840f21ea1ea404d8029008200fc8328ff1099a11f42148821103a2174449887f0f32207c14190e2903f197c06186470146508a3d4d0ed081e43e40cd81d903a643c483284c700762a54214881f110a1ea41008153204604847f85459a1d2188c32085f521f25164a35c72921e1516687c90e90c2a51929f6c04101294b0e9f687d885cb0f2c14d409da1de10f47d290f305ca027496190950336026c020906528b206d48785459a816438404d861d00ce1044a0a8441105621743eb9459066a4e82a2cc067280d4b0e0cd809b008220960ce9064813b43cc21e8fa505ca027487744cb8d764be20a9c037026213240f78152813b132c04c809d008a01040ec90ed20ca43c42648a948997132c84a81cd01360114020803f1049186614190f489971864870861d00ce51647f884cb013601140208825a1da419441292c321e120968328ff11e0607bc56381f90b0a14fa265c41103b2074c04990f120ca137c098803303de110441288a30f4e054c26584c921f243b42fa93f1882e10d230cc643082208bc31292dd04be19049d69095066a0d242ef85f321f2019487d90f50d96186427193b7104a20a4451888510da1ebc0bf800b27e243f2172d0e928d60b92a36c6b721e951ae0cd809b0082519e0d99064a7d7501c047833527d643eaa0ac4db0a750b9617285df21d21904312862121c243ec19c941528cd0b9687482e5212a) (q (ReplayFast.packedGroup 6 0xfdc153811d21ee1aa41734827800e43bc30784111f4a115c02d87d309b611040d284b2904318bca1b47d3903643a48778fa510421f4c84a48219f4a069487787ff1f4a001c22b8ade903743bc7d2881b212a06f402d800708ae12cc393872121f243ec87e86cd0c5e0d4c9fa481b80b6001c22b860f082206ac21f47ff9f4a016c00384570c1e10440cd843e8fd3001c393872121f243ec87e86cd0c5e1c343aa90f70d5232843b485368fa71fa41a381d100ee1f4a3f4c05b000e115c3078411087f12cc21f47d3832a04d49f747d1823a02223d1c5fb0f3b192433747958f2a405c31c478f8e3243e2344c6f916bd179e34f92e289ff075c29d44b3800e115c41181a391421e349e940378d5618e2004c131034605fa003d0f3006e188c0048fa500de4eb487c8007212a1eb49d190fb0e3643c2003c00700c6438c27f90f3006e188c25980091f4a1904037808720ca4aa432186a3000e08a462c869521fa43dc41086171035021e0e993ea801343cc01b80870012425403c93a30bcd17b699a8084801714049f94009a1e600dc0438009000e0cec87d800b0bcd13fe0039425006d002e004833521e600dc31184f7258500268798037010e510c876845b21e2438c27f8037001601d4811808721e6510c876845b21e200c432186a3000e0164004811321f6186c99c400b8016438a27fd095096f01e49d1400b810e43cc00585f721da116c878800700b208a401b861521f6186c25b82508017001c02c822921e600dc3118419010e3c14781868921f6186c12887cf11421e342f690f108b643b4005909500f2112c9fd859f09fe4c2483281b9010a044c08c90231fe21294025856b092610ca005c08708b643b4003822900b2186c12887d5110a1ebc01b841909c206b400544a9895215aa2f6c0070452016434490fb0c3609443e788a10f1a1f44451886d21e600dc311863b09664ffc3c7807900ea42548118113010a066c0cf906527c21e9c87c90ed0d9617b420788288f1f001c11480590d1243ec30d825121e600dc9d19095096f069487993ff0f9e22843c6800700b212da344c08721e600dc311863b0d46001c02c82290f5a425400490f108b606b4876868900ea408c154824d0f9e1f4c3ea88a1112622143c6879d0f5e1e8a344c03721e6188c3d69095000e08a43c787af110a1f549e64009800e0164114803721e6185400480750d1209323d6c41900f2140c22547a3810e116c876800700b200dc0d6878f00ea408c08982a9287e02123c7d0f3006e188c20c844b09b6002e0bf930927b900263e788a10fd21e34003805921e600dc30a93ff00ea408c08982a905ce084c0424007a1c21e3c7d284b321e600dc31193ad21f201ec117825f069243ec365833504ba0a9c20c844b09b64b7484a94570c8619049a590ed0d461a542f9840f21ee43d430986470d0a220444188871146224c405886d0f5a1e8c2df80070012002c0bf819b013e0424a20478f806e01ec879862309664b7484a8057010e4eb487c822f04be0d2487d86cb066a097415384190896136ca2186430c824d2c87686a30d2a17cc20790f721ea184c32386851102220c44388a31126202c43687ad0f4616fc004800b02fe020c07b93c7119112ce25990f121d21e3c98946198556508a259d0f3006e186403784b28d130aa481146198c3243847d28059006e43cc413807900ea4254811887f0bee43b4018868921f6186c08893388d13021c87985f721da116c87885f321ea171487490950c32438419b902300b200dc31184f70e1a1d2ca0482290c2e0ac432382510ffe1a2243fc03721e621ee3118640904f43a47d290f3006e021c3c790f90e3a43ec30a85e78bce43c23c7c03721e6188c9d64619806e43cc311807b21d219042fa90f928d643cc25980368bcf116c2f344b3a1d2188c30a8618806f00dc02990ef082243cc3c78fa500d601b4034909521c2408c114861d104e187c31090f721f60ac4271833b0965209e871878f1f4a43cc87786410be643d4321803700d2408c03690e100d64254029945d05521874114841110f6220c44988270fa6110c0be825290f7191c3538684905316fc87e88218d761af4a10478f806e021c877845121da43cc2fb801d001e10d23c1c8a310f512de08e808489671e0c129437188de15aa047c4b30ab612da01bd0ef0822021c8798037011e43c422a844d0f1e3e9487690e1008a50a4033861d013618840cd81cd03a643ec84a906509ba04c419d817f0f5e22144148442811f104487990e306e2076432193f901361a8c8328013008a00fc8768ff1011e1824312861f0c42438487b90fb04520aac4108067212a21fc12987d1114621ec99193e7850617a423e944a90ff0cd40c7482184520194098833b09c6094c3ea88850f5e06740bf408fa1e6190c35186410bbe17cc87a828308fa023c410885d10fe197c323945c86e3438c04390f31f4a016c22893ff21da1e9c83283710c12189430f90e121ee08a4155824f0f9e22843c6811d03620212046c05b033e04c4046437186e23e929cdd32905c509860e89450811b0cec271939b280d00de877803721d243c4879808d010e43cc878844d21da17dc31d86a304c24384871861d00ce500c08d8ff1086e43d4a2e861d00ce08a415593e6a80743a487183fb0d465004155945ca803) (ReplayFast.packedGroup 6 0x1c6487d834b09f6415a0cac333000e183c20887270e4243e487d90fd0d9a0b9c87a8195212a1f443ec880b105a21e4220863909b61a9430c90f6832b0ccc04581d5000e183c035813509f6065430c88a121ee21cc87947cf811609842dec06d27f110fe003872121f61c9c87c86cd21fa183c208844109b618642de42518e4243ec31784fb06a610fa0cac22908221f3c411825108820cd426d81948d0711cc24e435186860ec2199c08b000e177c2f1881e84c3001c877906506a24b0c870826108a61c7c39290fb21f243f43668609000e114c3078411066a0d2c84a84df00120ccc2204609800e4d7487b90e30452183c20886a905564cac12785bb0fb2202c4168887088218243414261a58643841a890ef000e43c49e2844f21da18dc871800701164efc87c90fd0e3243ec0ec906504c2425409893c7066a4eac3ea88850f5e50540bf53c7a0ca04c404581d9000e183c9e393d10fb2202c41680070c1e10440be84428c13136c30453d1811608a412782ab21ee4d742e29314a79b11bc24e53c7a7562cf43ea88850f5e05fc26d87110ed214f29e2c08b06a243c40ec8ade8c33189c30c532b84520aac354932aa78301149d953458c9248b2961c351000e022c036882121f64b0c045835103b201b441090fb045e419400390ef1e0a3c0c38c90f9277e43b49a2909502624f0419a825906fe0e041e4831b07d60ec415d93e2a68b001c045806d104243ec38c90f903b208bc7828f03068e096412f837f070218ac1e4831b07d63e961d882bb011d0d461a88fa4a5771cac87847e9800e183c9a24351a1d2001c877808b06a2113c87693bf0fd10d46874800721de183c1a8909525764384114872121f64f2c1288335000e1c9c87c86cd09f610fc9e1c5c10dc94aee0458351212a001c03590e910521956117835325750d46874906521de022c32a90e100da2b7c83290e9000e1954870872106a243ea9d1c6ab19250d4600390e921c60fec644822f0c5e097c1a8872724f219e487c4655800e183c04593d90fa21c9c87d87d921f2202c9df887921da178c01d865526970b9c87a53238ac2143a989c34700ee4ada984c34703254b0e38f90f0a55311bc2574821845e2082923c4f90a75210e4548842a34317ec37350f38d4a18e280bc40f0bc64f127d2c4b321e1253609c856a91934c943864893864a19e23d6c62d0f59220e20c807b0c62112a413c22904a11f46114861128a51eae30086e48c331d5438646098e961c42045c08b21c510fe003872727d10b9e2fd92a4834720b4003860f2341022e7d282e7011618240d19095000e136c21f90ef0a061eaa0d1c00709b610fc87787d121c2224c22f81ad034513fe3d58006896713fc003443f800e117c208860f00b611040df84b28117001c7d282e708be10fc3048893104e425403c886d21c218643e788a10f1a022c832905706961eaa436c22f1105209e449800708be06b43e890e1034718640d187ce8c33001c3088229049e21fc30c47d1800e08bc95183490f55022e01681b901151eae38f90fa89eb040c013443f800e3e94173845f21de1044307805b0c1210fc003845f193a137487d84df212a0d2c27a9434887f41940dc843e8c13001c17384ff8e5643a221ac22927a10b9e17390f11f4a001c3e8845d21da209c27f84db09ee13e487d9095034a224c20c843520ca00b409880070c1a047499c808521c21e3411792a311420cd43d5817e886b001c02784350c021e3a27fc8271f4a43c427f906503623e94878882709fe419401682e71126182484a879383a214ea304c419023a02143c9885d0fae21b422586090c5a18c487d933921c121b6003807b00ea438443f9022904f001c17390f121d221b47d280070fa2117487682e721d210640038827089618b44144827800e491c3f4c72721f11f4617390f11f4a001c4139065005a1fa487488930fa2136c27b84f921f642540cf813101161e4c3c6885d114225343eb87ab277605fca0690e08fa33e94173882720ca1fa487481b10fa1224e02c8893045e43823e8cadf05ce43c47d2800703a2425408e805700021e4c42e87d70fa243ec9dd8a3121c204ac31887fe8fa318b43e890e1045e0d2495147e9a1e2001c43681b70fd2425408e8001202e43ec31688c90ffe4f0a80bc721000d232631687d121c208bc1a992a28fd3001c41481b7005a015c04590f10c5a1f443f490e091031394428c54d10a2226c42c482785ce43c47d2882721d2232427c9095034a2202464d0f1104e13fc87447d1800e18443c9885d0fae1ffc3e8489380b2015c870909511070d1c951488183ae2b7a43fc61127ed209e17390f1000e21b441382e710fe01e49bf487f85ce001c39090fb0c5a1ffc9f2482785ce43c47d280070396425408e93e5104e1ffc436c4f710531c8487d482780ae1824318933721c11ffe03a941a8fa7178c30586a90c710b9e17390f08fa34fdc81142e79f4a43bc02d800708ae183c20887ff05ce43843e990e9104e136c220882b104612cc42e88a10fae1e34a03833506fe069484a84fb21f61c6487c832520ca00b43e84827a1de1ffc29d481b8d9a1804a1e47d39f4a43bc3ff800708ae06f456f42e7a1de1ffc7d2805b000e115c3078411045e206c87487d309b61104415885d0fde209c84a8077068e097c1c082590c56)))) (q (q (ReplayFast.packedGroup 6 0x8943d7879a90e716140fc487181ee4ea4127486f8d76190a434c6a30c85219e979859b04a12176315825c90b7166c37448599696083456748578c62506a42ac0572671212639b923a907f079c926483d8c224caa41cc627119120ce1e2938e90630f14930482b83ae4f7a414c6a727cd209603393d890471c648c64817844e4b7a2a2c7370a89202e2c392748e931cdc3a44239844e08e2215c40f0855094e1148252849b08a4126424f8452093a3a6c7390e991d4e39c87528e9f1ce43a748078e6e497a402c737251d1d1639b87448887104422147478e6e1d1a3a8c7390ea11ff640b87fc8f6f205c3db480390d2219a400c86910911fe6434883e8ec721743b147f590ba20aa3d0c85d0f411fa6448883c8fb3224441947a591221e923eac89b10611f4644d87f48f0322a43c0477b91521dea3e2c8a910711e3e45a878e8f6b22d43fc47af910a1f123cbc8a30f2d1d9645087648b7f21c42df47a390de16fa2a6c8590a991e7e42d854c8f1f21542a6478190ae15321c9c80507251dfe40383928ef7200c1c9400d8efe00323b2c77b00191d8e3c0800c8ebf174c33846d780f24e921aec41906b91a1e1169384846f17ac11b4685883a4cca32ac73b2729194620b92e48c130fac93d45e78e764ba22ddc4172599140620b92e089ff01dc96e44c580e64b5a259c1e70f69112e2c192a6828307a40a044418e7a1b5a139c23104e510fe39d875e88671cec3b144318e761d9212ec22f04b9096e117825a83ef079c0fb41f983ce07e20ffc1e703fd09261168248848f08b41234243845a090a122c22d048909661178258884f105c21843338e7e194217dc23305f50c6e20e84c4848308b412042a5878e492214fc4170865098603b86548347168c2f3419580ee502a0bfc3f125d5022e03d92ae80cb105c9654037874e0e841ab400986fe0f241c0400780ca001c877803700ce4384045800900d6068c87483472742026a032c00721de00dc03390e10012022c0e681a321d1001e0458009000e43c40e79246800f0024003872b0e3e1c9487490fb21f2140c96a4009801243a40459095000e0654032817f21dd097e14f8399054909462a984b4832b00dc045800921d2001c0bfc17f04a243c20bfc0090965054e34a86c0825f050c0ef400981160024036909502a6098409741538116054c87881d9001201b4117909500ca017487790230c624f22097c08b02a643c40ec800900da08bc84a8037083218c4951825d066a021c04d809f08960a9c4009065007e042426d902302623fc40bf80a30f5e04bc07b4153811600243e784fe825f22143cf4009a12a438412f812f21e206a484a90e104be04bc878808b00c600dc20c80070c2208a47818f05032a0c6c0e9906502a6438c100902300120cec87d835d0a0213f425284ab0ad643dc35482ab049e1f6440588870d0a16ec323932b21ea116496690ec8013018c114800927324e720a9c08b008a00fc19990ed02a63fc2199c08b000e00a402290ed08b2405a18dc12f21e2022c03180370832001c30882291e063c1418d833b21f60d7428084fd21c6080481184a5095615ac87b86a90556093c3ec880b10f2221c34285bb0c8e18e487a845921da0114966431b80c604bc8788037032a022c0378007010e026c832804521da103c2f1845928a904be0458063006e01bc09782618116021c412412f8116018c01b803b21f60cec0ec800721c64eac3ec87d51016221444387af04c205fc097813120ca01049ef878e84c3001c045803b21f601bc20c861109b6112c31490f70d520aac37b868684bf001c874825f2575065620c81950115097e84a90e121d2001c03180370116094601d8828832b136c270835d21f505de00f80e68077106427b835c806f022c00390ef02ee00dc229844f21e24f04876403782ee43bc045800704a243a401b90f10e3e1c9487d90f921fa1f3c1a586cd0c12438201bd0e302ee094487487d120ca0ccc00390ef0c1e1044045826121f61c6487c93bf21da00ec0ca90e126564c3c87b88a1103221cc21380370c7211e487a86a30f4506560bb825121d2022c003871921f243f4035819503363c14781822f068e0e041bf825904be0ffc200831b0c563e92130c33304a243a40bb800721de183c04587cf09f60d2c870871126565022128c177032a001c877860f06d2068c87093cb280d068e003872b04a243c20bbc195212a2094871808b008206540cd90ef000e3c14781817708a6113c87890ed082e4efc87c87e9086105de84a826121c20ccc8778007032a183c20881a310161f64a038177088220ac42e8877104643f2130c08b000e098487487cf21f61c6444990f884c3001c877860f04c24f5419980070e4e1c8401b90f9269643ea130d0ef087e0984874482d8a9e154c25844378bfa10da410c3ef24b9098604587cf21f606540cd800721de183c2088441276e136c9849094832b43bc0458007032a43c4229872b0e3e1c9487490fb21f243f43e786cd21c24d0c304419584c243bc04580071e0a3c0c0ea8195089e43b420b93bf25ca43e43f4c53b0a7e160c38c859921f613bc1b847cf80da20820cac261066643bc3e790e1032a43a43e8909521fa1fa4450887321c6208e003860f265618e487b86a327ad207e40587d88fa3022c0ea8041000e01ac09a93df21f2) (q (ReplayFast.packedGroup 6 0x3644711c14306592a4e2cb83e711a60f2c91794230b0a07ec0ae8157019e057ca4b876f152618241bb8e2919464a2ca5088b7114e388c1e08c66a9430fac134875128ce19ec4c6898b26d20b1403980269c533754a3b8e28a93f51dc71342b785b203d415b549d8cfe2962714ce311c523664721857710092a4e4699497079616140fd815f0ede508c06c922f1526328462b82d91461526e29a9499888e061c28541f5863607d2a15c5c52855525e4698585079607ec20581d7291f166c2d84a939942165c1f38ca318ae523c33f8a92a91f165c1f38c5701ea19fc3a888b71176229c3f382b70712388c945c6db0dba364a711c7430e8a195c2bc8e2291a7234c56f4e3d8b0a524a344c6db0d112fce45788030b4d1a265af868928f6519a542d4670db622dc453930491a7066c1098209042a523c4698bf3150a38f464f527786d21be4a3386db0a5a51ea71ec19b0ede10241d08e3d1deb03645ca4e3d825204b414d806928952a6633580dd05412a16542922f01ba302c6048a9907ce165c945812901e61d4445b88bd114e1f04103817317ce48c46028bd5181a389e2bc8804950b38f46018a851c4d38f677a8e3d24ee2a1460552778b2e0f9ca4b943f2516165c1f38751116e22e445387fb2932100c1f48c0d17ce15f432b817306d21be493b8746a9330f9c1b08c0d0afa195c402874717aa0e1c9188be702e61be419f54978ada16146028c0d0cae4a2c3a888b7114e524636d8740a51719ec33f8bc302024da271ec74b03363024a1f80d90a9e154c0fb8e2f1c7e38f43b8853f0db614b4449921a9c7b38f42cb83e70336100c30483a107d2354c150829b1ba619fc02685ff02e61d4433788bd0c921f0410380f30246026c03784b897e72fcca4885851bed3bd664f8a99a90a303c542c0d928452966945875091a708441048a1b042a2a6425980cf0336523c2c281fb008e084c54281e7290a2a7ca498a9b292e19ec33f8a5926d209a41f5810511a6025c09a813702b60ec433c932f1d4f3a9c0d28ef4a92f521454f859707ce48bc549ca930ea22a7445b857d0cae229c3a086db152952563e28484a9271dbc9cb5491a91e2fcca1f9491168608445425491842e084c4ff548f87960f4c5f9cbf3041a08245a1548d8dba05448495289a5120c42a45c8b7114e2012a44c3a70539521e1d0829ca90b0fb43b68408a90715e436d8744a9031b6c152547f8cba30d2a3ed2810e8951ee39894798f0a22e2a3bd28128cd51d642284cea8e70fac204547187d60b22a36c4bd09c951ae2c290e2a8d31bfc3a7546787c2519637c874ea8bf09ec189545d85da1e42a2bc3bd0aee02fca2ac15103e1514e940874ea8a31e14455544b8086026a429c8531179511e3fc88aea88322ac3c28734a87f03640fe543d853609b43375437809e221aa1ac5fb0dce50ae2e9866ea4630fa41b99230a84b013412054238b0a4a5aa10c209181550662c281fca82f0fa41bb8406a82b17c401a540f838e4dfaa06c5f92817010c122540980aa044c0425407808e05a20fac04702d6079c0fa856aa47b01c491e54038f1e210426b532d806a0464996477f856e1f9c3bf52cb80e64b2a9ffc7910fb60a2a9fdc60500a209129fac04904894fce2f7830d010a1f2411c53ef808e50629f5c25d104250129f4c84f09c9124e24993e78096109a2f2c5e500694f961f492788f2b183c22b802f0bca1e52327c64f04e54f8e27c8856a7c30c8c12347958f2a02229efc60500a24fc29eec4f309da15aa9ecc04f277912a625284a8886b185c21a53d78642091a9eac5f1260511c62388332a7a70bbc1ac53d180964ff29e5c089266a093a9e4c63104b94a460ec809a8c734c0c948863890e3017c4384035806a09fc97f53c780864eca9e2c063066e209a438c0a3021e21c29dbc8450a994ea63018246a74f0bbc1f78358a74b153c284539d8bf221ea9ccc0dd09354e560c18140a71f17e41225385a58e21d431c534b839a4ec29a1c03f25bd4ce6021825ea6671814123417182e21d92995c3cb08064c3e1d082a0a613011421352eb80860902974c06d01294b960378098a5c3010404c52df80d2026296ec15f07a2161c0fd52d782424dd2250c7790ee20ffc3b3449b8936154c25052d58cd61b02966d2bd08de153c25752cb85822172961c4c30da6050295dc377080547c609a91f0a55f0bbc19452a78c5e0972138c2710bb94a8e16483a704de009c0a085598ab2158425a528f8282009a93ac55f0ad212c2930c5cb0cdd497e327925d814e09ca926c61f116949261f883b0a4771b4430c4a058a62146c502518d8b06125a87ec09b21f700fc09450f9872a0d7a006c00d01ed43de02290f58bee0a7a879c55b0b6521c61548870a1e3170498a50ef80da026a876c6210c8143a6037809aa1c70f340fd481d866e2072870c4b508de425605480e8a0cb0bc40a050578d2a190a811c06d0131405e31092da9fe30bd40a0400da74e00327d2c55b0b5d3c162fe93cc9123011403788909e0701bca0e48c9808a4ff245ac5f30d6e18fa29ec59b0a7922a628d853116ad228e23b84b490ff017c43f48a18c22093a44dc62928352246a0d85c127e1221e2fe829e910b15642b084b090f31ebc32148778192009a3d7c76f08151e6e45b88a7100d03062d4856a8067028c0f780330182) (ReplayFast.packedGroup 6 0x4e5c1e1858316a62d5405f94572a222c845868b5b879251ca344c2b72a6654dc5ad86891806082457b8b5f0786548ca2c815516ba2d4c1e4856d0cba54b49458b550e924a0ca2b4c038ede16d45d68c0f0912548ca2c8155181a1a4c60183b3079215b439b8bc30cba54b4945853b07c609943a4817f114a51745994b5ba8422d6a344c5970e9654dca99876f0b6a1ebc2888361291a0dcc599953f16ba1a245aa553f84122e52a46d52d02ce19e4a468209181a301436e814d212552365638b5d291a2d52a9ec899054954ee39894790e9d54e60be87538ea648dc1035537aa6654d671e8ca0813b1db404e5533993e085456f553181625472a97c7910fb60a22715c6590cb62a7406d8e2a97cf168c2f34b5997ce2b1c1078b5897cf082410a8c0893ff27fc1088209143527fe563820b13fd2cce599820917cd54b6590820917a954ae18181f0aa5316149cb55278d221222a92d50f250607c2a91c58302a9548624285490b4d547e1e6951d828607da187c2ed06ca0c3aa8dc8ad0fbe5442a8cc56f2a2f14942d3551581b64a62a89c52509a5544613282d30515543e32e857d0e9154362be8544aa1711bc24b4277872209dc18755098d2a040425a55078a2e1b6c3985505897a145c27455038b3216caa80c84509a5536623b94d8a9ff09549bd54fd8cf2486aa7dc7030e1253e633486630bb953de049812ca9eb164ca5454f387b61d3a95dc3e9257553c608082c2a9df1b74a5f549594b21ac42a49495111553b633f8848a9d7163ca3354e987a603640fb815702ba02449a694a0a9cf12f4459c5170dee134c459874ea9cb1a4436154e38b2a0f9c37b9453a8a65202097c16f025d53862c185aea9b70354a6d54df84d2040434f83f30591537633f8750a9b7032c01354d981f602baa6bc5b50b5e16743b954d5893a534e24c94d18bfa4fc2425d2690e891e2e3c5884aa99f1b8c6eb54cd8b2e519aa65c5790e6251443a254c987fa49543a354c7a88e11faa61c585298553163b485b4a98712cc0fd8047019e055c01354c183ae16c2a5fc2ed1baf0f046eb54bd87be16540be86fd040e0cfc3fd87bca977096c045869b011d52e6315825aa96f16140fd54b18d260fcc1628073059151962cb9464a95f1be43a794790e5d0ade15b8c89295e085c5184dd987a63762a57c2b7296232241e994aea9630adc46994b1191152d612a80fd058552ce3db884aa9633764a57c20d172952a637b874e9bb31614a1f48d3993e086c64442b78796234c6ec82b707da5214201927906ee31e464f820f295252845ca54ad8a4a3012a50c0d9294152a613194a918cd52ae33c915ea9530f7c1768ca30e6e15cc1e08791294f229440254a183ee0a8414d815d1c890ade15b8ca4a93f0a6c722c5ff048d37664c58e231bb138e65ca820b1461388e1e594849bb3234c15b898b1ba20f2c93e8c0f0b0a07ec0a1815f0796505c6ec8d9d05da38d472286e3078215e41b28dd786221f4445587449ba31db46524d77a53e4c1253cd2390e8126363b8840a9317388c5184315879651ca15bc2b711a60f2c711898b282e102420583a106f2328c1b08dd11ba629e46bb898d0ae603641e086dd100a07dc14d88ab028608d43e883149ba30d842cb86f928ce22dc45c88a725161e143988c9f0ae620142928d9293170adc71182b711a60f2c4c5837706f2375c4c68dd11c7e083c6064dd78b2e375c53c8a9d152a527c5344dd781b207dc0e9812c9317165c1f3874b07961dc420183e91c72262c71f8dd71b361be41b2874f117238cc3c285251deb1b84398498b9c720f2c20183e90b2e0f9c4c5898d1ba3165ca3388b7114e3744604926b1b2d37461078573100a2f524c6cdd3041e2f9a4c5c3cb08060fa41cf86791dea229491a87510e9e519c33d86ef0dee26344c58a791ba250fc06c859f0aa2154c9958441095e19a433184450bb93bd69458ef51c5e389c6cb4ef58ae64c14402865314d203649954e398796100c1f494a11c7238fc54e820f1dea3032a50cdd314f2083c5f38ef582be3bd271cc3cb0b2e519c45b88a71c725284a51d4a31c5d529636c832ca947083c60254a182be2a5477ac0d903ed38e636d8579054a1d04329932b1dea28c2711c219193d0ade46982b70796505c20583790b6a1d2c29a81d10e2219e47118e31a51648ac37b86f91ba1388e6eb8d9b1c7238cc37c817d0dc243726eac5990a6a16c2549c51125e50ade549859707ce234c3b782b706ee0de46ea8e230ea21d3c33d867f0df22f9c69f820b26d2040453c4e2395262e5445b88a71526234c15b83791c46328a714c6e11c65388e94582a49bab302c7218dd51b3249fca3342b78ede165c1e582b71816390c20183e91baa519c45b88a7054a1b6c71842b78c12165c1f382b70ea21d3c33f86ef0dee1be42cd8d511a7e062429a85091aab154497942b7916e229c6aa867f056d35563048bc31aaa0a9436d8d4e856f328c45b88a7056e2e541e385810e8e194c9954d919f4a127215bc0b111761f9c45b88a70f660f9c1e58403073e0fa47148d9101ba160c15b94a104160a94935858103e21b647118a68a94322f43e0859707ce286c5f380f5040e05f460394978a6a4bca15bc389078e0adc50d4e298afa195c3a087470db60f1c6024d91914e1ecc60182a524d60f1c2c081f10db2))) (q (ReplayFast.packedGroup 6 0x525c71883f924de055433c836b19c636646ca8d9b1b2619642ca8737251615e425e9483114a1e3c2348ef50cea480254dc2b724ce0f647188a9b1942390a684c70b1a114c960b780f3040d3bd62c280db272221ca633c585292d286e50d9364849317e41244a1b98ce0adc1ec8597264a144471686f7143538b63a794791de9319e15b83d90b2e4c941b5874b26ca144429a8c671c5a22e437b87851c521cc29c8c15d29a94c967188d931c62338c1db858525e638c429a8d950dee1d3c45b88a72906366a77ac36b1de94a0e37b9504a4fb0fcc21850598d261bbc9714e39841a3222719c8a7290138c62c29252994316141ec8ca102aa525c6528c9d0b2e1bdc3a788b7114e4162633ce35295238b254dcca318864e4416e865907fa203c453928b0e8528c606d81f88fc3196492b4689856e1a243f08a3115360f341e48ca10ede38c41bb8c671c7138c615b86890fc232843d78a3095370adc34487e114622a6c1bc87af194132661f6876d16b131e63b785b495370adc34487e114622a6c650876f25761ebc633c5b506c2076429a812b01e6319c63c8c9d05da52f23f8c7b50fe12a6e64c87e11c622a6c6054e3199324a0c93e8689056e1f84518876f282e16d429a87111c6619e471852a38df248aa941c689056e1f84a938a30a4fb49f46074c998d120adc3f0953514612d4e176836501ea52f2518cb5318864a0c95d8c9f041e164410c8c79194628c45ca8c9b194a5454542865d1931096e317825aa50f15cc4024e298dba38a2941d459194120ce13282d110652a6e1058a9a980b1b8c188498b82ae249e26081408fc31f84493898a952f111c37449278fc21a244938d3f1c71249e65282b70d12310c1f385971946249c1e6858503f6057c1e2865925161d0c45292350e9e1bdc9798a1b8a6a3272493c6890fc20adc6218c0519460f141bb859707ce286c1058927114a48d43a786ef0dee4a0c6034a1b8b2e0f9c50d8807114a48d43a786ef0dee2a5c941c5350312526c0f192e103bd38ce54e820b1819301663c8597056e310c7198c0528ee201a602c2b71886196494183c50b2e1a24a3388b7114e520c3a186dd180a0f340fd815f1b254a0e1e285970ada51dc3a350d3817e407a719c7e11c66434c1058a9c9c670adc34487e11886165c1f38a9d041630341e681fb1c66050c0af8d9b077a0bb437c83650dc24a1c3a750d38b0a30326e8c59707ce1bfca9c4d3f8b0a0f340fd83ed0eda1674a6084068fc31a2415b87e118852d661e48379080d248e03982588fc3328c5ac8dd128e6505c3f0892321a634fa6e8d2831ba1434e45b88a721a54a0e45b88a71946434e1e29059a906326a6e8c7e10eda37441bb83ff194a300c69f867b02020b2c717c7a9011d215e3d6885706ad37465ac93491ba2300c33f8c569ba337443f04e2ba1a6080482c4d97aa0222aa69fc5971806519c33f8d3e9aa719fc6014d0983120d62601c3e70b2e1d425acc7e116b2300a682c59d0b61300e1e68395072e102c3b68b951946329440383e70b2e229491a94670e9e31e437786f706b2062464e4b5987920f341b08377172a328c6338c790b021b741768dd702a2326a3f0c7e116a70f345ac47e198861f8432d8b528fc31f845a9cb5316b32e541078c9e96a7545464c47e18fc2528c5ac8b53172a15dca2b87b310c238aa5acc8f916b20b4c1328c0318120f0c05f828b0fbe22b4a408e3e980715dc1078d0910c2229c2a28c0c96a72f541078d968fc31f845a980b119460f142be8545115a22bc3ef88032a22300c6848d9311f2353a601cd5311f2365a5a9c1f703fa057c2b68d9b1b26365c1e294830b2214945f947e18fc207f42b68c9b08f22d4a3f0c47901621f840a181fb0ada326c5a9ce2b253e2d4a3f0c3bd1a0a300ca8887e10fbe200c45692831c5e15c42a28e32a50715dc7154d05a6924aec1b08c9f193615c43708e2b1a0a2182715cc9f1a131644a8b4d05877a1fcc18882ed18f1300e6a98d4f0b2215c429286e10b4e21843e28843090a152ca894bad88ee02ba5accd53041e2f0a563c15f03ed23e61f592788f6f0f0ca2b86e30f6e22c4a874689856e1a2447c8adf042a084464f9423158e2d64a8a8e2b1a0a195c6844b599c562922563cadf042228c447c82b70d122b7c10a8ac70b2e0f9c35195150cea2d4c35188a5246a1d448a486a90c8647d25abc3b1063204dc0b44b558b9a4c925a9cca31932310c1e28b338afa1d1a590c26527fd2c3639c86f905da4d8c3a74ac7958e327a57bc6d106352b1e1e6892293ff161404e4923a90a329247ec2d3293923e634482b713fe2d6459083e70b2e248c57b88f911fa2b1c5ae8807114a48d43a8874f28ce19ec33f86f716662c345ab83e9020248c416581290256023c5aa8866924708245d68c0d041227fc1e2865916a6248c45b88a7124f520c60249239246249c2cb83e716b227fc3a8874f28ce19ec33f86f716664bcc5e18c0707d2040491882cb025204ac0478b5582ce095401f84f925452d4e2cb83e70a9e154c2b68747114a48d43a8867b0cfe12d40808bc296432d6434486a3056e2c841048bad181e0fb43b6859d181a10cc1e286590dde4e5c2b685830e8e19d460288ab0a5a1b6c3c292290e6219e41b083c9080d2c8657b8ac716be1db45ae8659100e22b445787df0f12) (q (ReplayFast.packedGroup 6 0x22d40024e9980aa3d9274ac12314513a3e01580311d71298667e820f1755233e1cd83a3080519ce33987cd148e0b4c54647cd859e0b5c52746739482298416e8a56868f17cca378672849f491412741719d32113c74a40559d3a0e6c1d681eb03d20adc75792cf05363a3c791845f08ae0d1c7b08ebd2772001c7a7822704fe1794255889b0f8e1f340938ecf09f24ed446780a300aa3bb40b894089d1f0adc0f481eb1d1e4b3c757ce9d08ba3cea747c2b71e463a3c74e4ea5825a041a747c1e903d6117c22e8457068e3cec7b08ebd27723db40038f4f082e1aa413f85e50f961f343f693b505c60aac78b822f27c6009c776804f00523b824b8c0bf148121f6373883d8ba619da3cac05b0f2920a62b4855f095d1fd6033883c8fdf07a40f381648f9307a427c81908f2f08ec14d47658c6e0ada32fc1e903d65112215c5cb0ced08de2f98640828b1fd422140c383d20e8c1d48191033207441ab4005800a3c8a042c7c9010900160028f688053015c0cf8084800b0e6c1d682a112e2001474e8ebd0506079c022804100523b7c059c1ef171500a62ab8569008a127c06140059d7a02cc08c828300fe00144b8802907360eb415085690aae12740a2823724fa3d947a78051000e089c2f287c70f9a4ed425581271d9e01543f79408846f15a42ab849d02320a0c03f839b075a0a8411b41458ad2155c24e80b302320a0c03f897107360eb41508145046f04b4525414580b6046493e8f6500a21aac3ca800681670464141800512e200a41cd83ad054215a40f38557075208dc11a82270bd600d43e387cd276a1e5c24e842b0822016c996808508a23cec7b8804f06623b841868ba719ca02cc0a28764885715a42ab849d0f2e17ac01a87cd276a1f1c113861f02320a0c03f802907360eb4150865f010a1fbc09384ab08561aec7af47ef8052079c5258a11119e49f4059804f0eca0514770465f80aa197a215c39b0bd600d43e692c9050600a41d682a11eb615a42ab9411093e3cdc23e842b0db634423cbc5f509963de232fcecf09563d3a11bc007000a0e6c1d682a10ad207a42ab81eb259e17e424f8283188a132c23e8f4c800b3b8c4b88029000a08dc3f782810bd64bfc3e5887d0cbe3a940228f468cbf1fbc2f582810c8e1a9c32f8e9d008a49f211bc39b075a0a8415382370ad2155c20f849f0f2e3a74021811b1d5d1e5e2f4802905024bfc3e5887d0f2e499c76347978bd2107c32386a7270908de01487970d4e08dc744804500863ae47618eaf0bd20b8c97f8783a58e1faa11bc6a705060b8c3f58783258e20a411b87ef8fde01440228e8e8fdf3a540218efe8f2f15a42ab8ec71d4a0a0c99140059dc60a9c4b88029000a3b0c00385eb25fe1f2c3f6834705c61a9c7b64005875a0e8c77182c512e20e6c150856903d2155c0f592cf093e00141a3c1191d79001602681eb03d24b3c1538029000a1e5c3538ebd05060b8c3f587ef0f064ed441480851dbe066c0cf81b71dd23cac1a393a08f2f3b1c7a380c38506499a002c1eb03d24b3c0028ebd1eda1a9c14182e30fd61e5c93e80c29dc725c41cd83ad05424a2c7618ee30d4e4ca478f93ff1d1e04647948f0b1ded3ca6945839b075a0a844b88ee30d4e3b0c7948c4ca7ff4ca474e8f1f07360eb4150897125163b8c76186a7046e1f2c3f6811905c60aac78b85690abe4f242574f1f87360eb4150897125163b8c3538ec31e3d4e4602b819f28913c7e1cd83ad05423c7c6268eb31e533ca412e532987360eb4150897125163b8c76193291d5e17ac02286a70c8e00a49c892fea653155c2b48971008a127c1cd83ad05424a2c77186a70c8e3b0c99485eb046e4e463e5887d270b49f432f5329808a499c77f4ee39d863b8a991c04526513b8e763856903ce155c5c593231dc6013c994c49f24ce3d1a991c1ef1d8d4a2e2ab856903d607a4967849f07360eb41508ebd05063cec933c47d18893ca631286c09e3f0aac61d4f0b8556185c02c82e32652093a77dc4f706b112e620c84b89d873bec9338ec29df709fc1418f0a92e30e6c1d682a10ad207a42ab81eb26463ca475a928b1df60a144b89385093d25c677d828503d207ac4b8847d270a3c7a945c39b075a0a840f481eb25154c8e7b4839b075a0a842b48557093a07a40f5932305064e42991c1e903d64c8c7578281272325c493e9385882e24fc013532383d207ac11692cf004e49f44a752b5a66a0222945c245045a171c013497183d207ac4b88973004d49f675e847d1e7549be9c28816a4cf0a0475746618cc2199c2ee5259846208bc161524f8a7e142a77ac26f059138e620b841b092d1bae2e685c10dd5366e07081fe9b33167c99184b89b2b08646c9c20f1431338e8d88fd308a24742344c0ff088e023a15bc68904260adc56f4ca18b82172c33b86c091a74f7425846898d12322215bc689056e234a563c54f0aa6542250dc3b7059e286a54fc5fb256a19c254ec0750a1d0b2e2cf844709710b1e16583a1058d2a6e1e88ac69493040434a82c88a8b15c45f98544856f1a2471c82b69437099414542b78d120adc64448b38b2a0f9c25e85770dc222ca3f0c76907f31a4c93e42b7856e2e54718858507b2085c50d83f914d2292454f83b502aa2a7492c87e1249d0fe65ca8a1b194a0adc50d83f90b0a055454d43f98b0a) (ReplayFast.packedGroup 6 0x379aa10c2f30881503e195832d009a0912a04c6591a1d4ffe2be858118290cce23a8332a7ef0bc401353f38dfa541a945c70925154f8e16293cb05914b8e39d92e30ad618b436884fd0e253c2e2ab85691e1612729f0c1fb279207f2138d27304e20ec29eac049271d4f2e0399404a793011c07553bb87a24ee60fe81fb008e4dc29dac6910b460fc4a7d8766a7370fcc959534185e60ec299bc5c50b821c4a931d2630661241620d8904a66b0b5462e532d8da21772994c06d04b14c9e0558272a62708ec12f5303862e0ec295accb5189615e432c8746a52b0c8412f528b8e06177292bc65d24ad11c61368470a4eb1f7c50d52398cae48e4599c6571665498e1d382a2a4af02ec145468b8d161a3c2ee519387a207ea7bfc59f096923f61f288fc9ee30f84a574f619d9653a201cc03927e500ce08680329d7b166c75e4eeb8ade544a13bc3bd04ed2a162c78a849d6b0f94a6e4d0988de3baa412c58d1d691f3616a87cc903720947b2402d87e23422014c02d005105c640d8170915314bc4544f5f80be4fda78bc5971e2d3c561f08f149ebb166ca264ec18b363b027adc583279936562d28d949eb300f49ea47c980f21f227aac1c926253d4e035940e9e9f0f14a874f3b87a650fa79bc3bb24ad3c8693492fa9e3f464c38c87210e3e4642405c1e710151a1e02886869e37019421b829a9e2f0f9c3a74f158b2651a2782c59d07e210ca776c62d09fa506a775cf0509313b3e1e994c29d97036454d4ec98ef24ac2763c3cf03ce0364410855503fd3b062c185ac9d7b12d42a985ac9d770b5c9834eb78ede16ca75ac51324c53ace1e7948906553abe1dd94829d2b3a5425a4ead809e5342755c58703f93a769ef849a9d3314946fa4e95a6ea01d4257476187e61a4c3b04491891612442b5438b87161e7a50ac04703e6509c9f748a180b222824bfc5ff052a091248dc04f053d00ae0f481eb005520a62fd942c9037115c22e8f36818701e427c80c28f1b08346ff400180023a74414878d0feb01a47b8478d9ed21e3415b87f500de49d23fac81b03d2157c2ab81eb000a10dc2d78a1508323c7c01383a3075a0b0c0f387f512fe083c48d4a159e9e3cec2268f609053206c7a98098811317c4044478d90521e34037881b0cbe506c27c8a149d1f03743374a15800a206c04c81211dda0804767482980023a723c6c0011d3a1e347b48f5b000a10dc15b88259e9e113c79d478d8f1a3d9240dc00f007e0012044c03d01111fd69948f228f1b1e3432147ef807a17c497f478d9ed21adc4144089a6064a5497f400181120004414460f841e2b12000cf69249a00022f0c5e113f2052c50a45e182a205344f84089800221ec7b4400180fe3da400082b7086e3abc7b2402b845a01240134001800a4cb40398f17000a4cb403980011d2a4cd4307807100a63a2430880891d1e00ac0168eb51d763ab44128ec71d561fd499b85e11d6e206c76440898c2200140298e8901121e3492188a10fde0aac9938f208fdf184474493271eb1183e00280531d123c9c7608f1b1efe00ac74c4001800a4cb40398e951d124cd40008f551d823c6c015942e80033a5499a800500a6003c744860f0fae4ed40448001005600b40cd87ef1d55183e74a93351d123acc307932700563af2759ce95265a4cd47598f69000a01c40398f151dd64eec7ae862726823d7a759c00500e201cc02982a71d663d5478a8ecb11413ace00280531d123acc7608f1b005618749e54eb3800a014c7448eb29d9700140298e890fae4ed4044800100564a2a759cebd1e2e00ac95a88a0904b3b047568eb31d96115c412538588ae0ada9a0c6490eaa1ae435053359e9e115c7b2532da4ea3a56791800500ea01ec74a93299e2e0aa47674e958746001403a83ad00f60b0c744807f1d29269602489a4a64717cca1852cf80f21412964c04f0fdd4a2e0d28eac9e873d542288f42a4cf17f42174f7d8312077a4d2c5ff052e0912499c9a5041a086c49949a59242083c4d24d95843236527b8c12100093db622982b69ddf4d4c777487b8be621ea777ceef13e13b0e0f481eb1d853d6e03492749ea715a42af8ed89e9b113415b48558c064f8230dc61b10a93d1e22e82b69e7f491497f4f2b875a0e6c0f381eb01d203b4024829c9e53114415b4f1f83d207ac117807b004d093e12792fe9e1715a40f3855703d603b4073804b092d3bfe1068b969dc732441068b9c9b2b079c77181e71b293bde2c083c70e8d3ba603d93c89dc7083410d8a209d9b17943c1c78305c53aa6155939b08693a861068a0e9d2305c47504e89800a3a2475a8117021a3a440348ecc9d13047408d81151d1201a47544d959b2a2a2a76fc459056d3ae676f8eb9089e11647a94edf9e6e3d0c2298f3e9d733ae47aa4ec38b8e172401348718c2221c275cc44d1ef9241620c84ae91d723a445ac209122502ce2fe934080ab24141048932800b015400281e903ce0e8c0f580b3045a17fc0218027048e2454104820d11d649e44a540b39d7a015479183ad07360a6c003827f016607a40f5893f1282009a059c1e7008202cc770405580aa22d47b280050ad2157c92684ae916b01547b280050be622d431894311ef13a9614d86749d33022499a8434916b3a643118569075a157c1d181eb116a0b1475284b48bdb01642f68434916b))))) (q (q (q (ReplayFast.packedGroup 6 0x5cca17434f81be05740fb413b869e04ea97ed2fd1f1a046c7d45635803e0064083532d91ae4cb42b5413b8276558636982faa9db05bc1034a5994b23322a2ac3bf0af65152a53c259265201dc0ed52b58df2320219ec33d294d296610b8a5919214956b0a950ca257161c0ae963496cb085c1058bfa962b49549834a59998e102c95a8315198a2964895963f245e2c541bc956129da0f046374b15962a2d9433f82d90afa195ca4a88490d6204341c4923e94b30ddc58a85b72ac219fc1f2922f16ca195c2cb8a5896cb08445b25517a8f21ccaa76cc5d29da32aa95accc52c76102c1bb8cc718960f14a8b9281256958fe1058b9c9793082c5e4563d82fa4d82b1dc21115cd2c561088b14ac73061c03481e2ac130e7c9fa55f18292582213dc3bd04f60c2417f95f0aa8f1964aa356378cb23cdab1ac0e103f158ce7138d1480fb111c03e563187761d1ab17c04b26e10cf61e0833cac5b12fc2b553118c5a4c42b15c563028158a625e8421099d589e1ef83e71bdd589613283bd0ef5588e2be8804aa8f1b743a1436385da0d8caa3562187821d22182c7dd0ef60c1414455c7a51a1924b015409a812396c692865b1d015026ae386572811571eae38d22ac3f1bf428b8730ab430e4417595a1056551761ee945cac3b1b84736561b8db636b2b0cc5a30bba4a2c34d8766ac2f1b5426082faac2b4a04a665581ac2a56046c4561586d60d946e442518a9e0942b09c3ef250958462618440ac1f404408c8fdcac1b007c00980e8ac1719fc6e8433d85da0cf2b04c14d183d581e1e08b32ac0b00fc07456038b821a82b00c2f506b10cf639c86f9067957fe2ca8e7aabfb22dca7a55fb8d9a1c3aa96c3f12a5957e60a886e1062157de31185dcabeb0e5c1ac558186ce35f29f7d2351d6905de023817727dd44aeac08d4107c235ba327c303050d0afe15f864e953f44b454f912aabe70e4417f8286a6c30f8437f93611e2957c640488b10e8557be2ff82b8abdb0a74024838f8bf2091a15cc043048d0ad615c838f056957ae93595e9a50253d2af3c5f904bd30160a88c04abcb1a5436155e38c4a4f2aa67c58102a2533aaf0c5812bbf522ca66533380a24ccaaeec5f50dcd576e1318790880b0fac20240958026006404a53a985420a7402493a8aac3558462e55d98ab61262aebc049008e0ca26f3d5d71bce37baaebc6f90dfa39ea0b2c00f02c9575600b800f01d5574e1e895ceaba356d40218328ab9f057c9fa8a9aab9b197421095cb8906511ca8655c98d2a5132ae3c65d1cb113a62a184e8ab8b17e42fa832eaa73167ca9c4e2f9c5e0b1aae1c5d30b961c4aae0c6590515227e2fd86708ffb1ff444f55bf8c5e1c4aadec231045e0b12ad6c4f52b5956ee1e282df0cb220c4adcd38d0e8556de2d08766ab6b0ca4acd8244ab674e3414646998d321a742ee55b18b9619c2ad7c67b180556b61638ef504aa009a9a0c73d268156ae0238049065d55d6aba82c8ab33168cacc8e950aa611dc9f0464f8156193a085cfa9204e042c7fa4e658a5a39926cdc58707a2366aad4c6cd0c8a1b92ad3cb4b0a423842ad2c85309c9568e260856aab43092c1aa559f865a566c97853f5ab364fd4194559d914a520aacdc3290c060cb2accc5a30d22565e2378e94ab2b1f1442184812b27152c267428b878a0a2c9c68748a953495ca5455918afa195c3a4558f878a520aac6c5790e81562e0208164ab1301c40c7433d87ba48d43da833d0f2155e61f69578ab0f012c9c1558587da1dac5ac5583a6ea003c9c146b58c6e1ad292bc3c51e9e4e3492b558187ba0f946f7557f8dfa12f428b817d09d155f61f694aeaaf70fb43b58404aaf31daca57555f8c3e557aa4ac2d907ca19fca4a5577a6ea003c9a755758d3a501416154ff830a53faa1fd43f19214cd699a8c90aae70a7c032804b053555361e7823b2a9955c60af81da866753e419985dc9bcf1bdc6f3556f8d3e068c31793e2aadb113c7e4556b85de0d52ab4c3cf02c6037c0fb5567812a555c02081f6aacb229491a8f14aac74c643a0556185b2331297cc06b031d18f697c863d2abf18843b3555da5de4dd4150555b8b3e12baaacc3a70535555e01f8096aaab1b9419855018cf65402aa9c31b0ad555461f294f4863b0c741d841aba32a43440d58fe0aa9f189c5aa870eaa9b00fc14d554b87da101aaa4c06d254d18ae16482c30c5601b4a02554782e60cfaaa2c6910d89550e2cf83f10e16549a6ccc0771b315506072953f8b0e4f32a9cc8850a0d54de1788135065154d61d38330aa670eec3a2552d8e161d9aa93c6910ecd545ea668c80867b0cf43a655138cd6097aa87c6370e6954063778766a95f1a44a5754fb8b461a4474a54e980d201c40ee54dd8842120a971c69325c5535611993f6a99733145998caaa98711f48b854c18e7e09b41d854bd8cb2099414447ff8ffe12d2a5dc04901d552be2d18430867b0e44157833ca9534b746ff44f5820a13d292dc1e905e2496a1a0c2b307220d02a51c6db0a5a532a6cdc1631b35526e11a8328a91b248ca5d5489a6ea003c9b854778dca0caa151c3cf0cd208f4151546f80ee0972a34c6e5065951260ad8163004d4b8e0f385a308de161c97184aea88b0d9c640543f86de2b9aa18c0b1143550be0be8b76a85b056401344b9883612e2a13cb3b02ea) (q (ReplayFast.packedGroup 6 0x5a1e10c9685842a27ca0b1c3d102c6012c0fb555385e2554a41ec5c51079554e1d582f32aa55a0e08e8fd0ad03161c24b567f8cba2a12b3ed5c3266e19dab3dd5d701dd59e606b8026acef17242eb8676a81717fca05539585e24e52215c5c1085559d62b985750ae23062a46c073291959ce008800f020d59c61e7832c815702ac3b596678436599ab37c1e503c605640cc566d8ae615d42b78c22a9870e543b35185a9864612a56c52f295950b6023942cacd7473c8f484571fa152362d1948d254e0fc43b356698436083c5fa460f8436183ab33c20f1725183e10a860eacc70104a16809a97730bc419843b987720edc1dd8bb8a51f074c0e6928eacbf2a2436d8a8eacb301bcb25c04301314a2e9458766a607010c96f431f863e4c0a924c73b05de4922accd3372549555656d836715b953b6298852f15bd498e1e7804b009e498aa5ec3a707320cc2a5dd41b0b9a0c6aa3bc2f128ed13f627e84a8a8ef05640a053af80e201ccab54d938432086c6c94475a75e11d2055c76b0d22168c05584b50aa6494c9fbc21b042a2b729f9d27327ee0ec29e1c1e503b613e429b447598aa11d462053afacb2592a928c5cd278548b611691538466454a479c66b2a811c0e1e88a9b24a2170e2a994fa81571dac0558e992ad20f4434885a301b203fc07d890503ee056ca24934d045a0a6a055c0ab07a21dac34885a30e060e7c1ea85c311e63aae06d8eaaa2a7176c2e4947691e7241407d80ff07a223cc0af8a9b24a2034c2a895cf06c2454c013814102de060c91652e38a36323a916c0f30436164410387bd0f0a4fcc63b5153845a176c2e4955491e7241407d80ff07a223cca24822d0bb617243728381065523ce48280fb01fe03cc1e8919303ee1544069821b0b22085447994bd004e22940a087b929d9439632e828a8b871c0c1f985c2a0cb3fdc14290e48e070f440f386910b461cec93987670e060f4407f80fb120a51248c981f70aa2154c06984af004e1eb48324fab8a5e0ada384d41b095d1c0e34885a30ece0f4439d81e724e602ac2e192e3020a040c38485d90e053a6610d8219145d1c262d186910ed602ac1e8873b03ce49cc3b385c325c6041408187089b37454c7d58457227d1c261e893e10aa6241425794490c5a1eb40fb871301d600fc27b81dd047d1c0e17986cd28920cc4a5d81f68b871dac1e886912b322a6c11f44b98a5e3a6223ac2d1145d09c62928a4c82a715cc2b8856f1c9902ae05582710b461a4425c83f10ece597c0a987090e060f4439d81e724e60bbc1d8876b0b86056cad684751b3609ca23ac0ab0b461a4423a84b48b8709c42d1869109720fc43b3965f0e121c0c1e8873b03ce49cc17783b12cb60d2416385c32982366ea7c928b047a097c06c823e84e311dc13845c384e6170c6cd40ab83ce0f4439d83f105de0ec405586910b461d9cb2f815324e61dac9d7815b2cc648b411f966581b204b2b31c6910b4601a44828026a75f079c1e8873b07e20bbc1d880ab0d22168c3b3965f0e0649ccb2d93af0696598c11fc5a526ae085411f56638d22168c06c80ff120a59860ff80270aa20502b2fc2ef07a2057c1ba965aa45b054c34885a307e21d9c38183d10e76079c93982ef07621dac9d7815b245a0404ad685a526ae597610a88c2a45b1a442d183f10ece1c0c0f383d10e760bbc1d8927302a64ebc0ad80ab04e61754013807524594ebe17783d12cb60d2c6cd85c70b864c9cad681410aa2464a6cdc2452aa9054e0b1815304e2154c8c942718d22168c25a4153802a1a442d183f10ece1c2438183d10e76079c939815329f208ec06f825e82a70f440b18d9b02a64ebc0fb423f843627f20a9c3d10d22168c1f8876705de058c38180150e12079c39d965d04e208fc19882e70bea054ab2ec00f0022041c069812cacb70cb43669468ac97592c514565985b60b5461d565786ce27eaa34d59b28d159561b48a76ac970b3c51353f3992a32349f98c8ea97b2bd45a7950d16894fbe00c800f02d546762ca817d040d21ae1ed886b29e91fc69f79510867f31bca5e83ed255a52f41f69651233a3314a5e92b10b46179c33d83ed067e10ca1c9c7f106210cfe3778c4b18ba0b4c5ce8c811896317466382ed07ba09941c9833ea33b52f41f692ad297a0fb4b2894bd2562168c2f386970d360fb42198703198a256c4ab8b9d189631741f185dd077e0b4c132964b06ee4674663565187961022a65c0bf051513a62748804a97b31bc6649651079a2964a5e9655147152f66629651079a52f4a8a9473299559262cb9648a997312c62e8597077a3ad445b88a72996331ab2ac0d903ee4ab41d0829b2ca70a840268e44aca331bc6648b9d2ca23204af08cc6aca35934b27c37708152bfe1048afeac9b592c5ce53efa7de1f6ab25c20915cd52f652c8a388eff28841048a0687270efc39b85810cb21e44a9788a50612588219fc2d304ca0efc1ee82ed0e6e0e4c3bf87fb04020cfa8cec7370dba16044038659233a22b414587df04f652f28cec6dd0cb2468c2fd919cac930f04b23ceb525022ccab22d2811d69590e940874694b32964b20c217192158fe1d8834305855876058849e94b329641f692ad2c7d50be33c8db922d5509ea179426ac37180c3734db9ac3658746dc561b8dba586a262c4c5069958eeb1a9588a85f) (ReplayFast.packedGroup 6 0x1cf439d8f410646586c7a543238e421c6479683231e91112612993df1d2d094e20c873f0e7a08b412985dd0892094cb6c845908ba3a7c1168419075e0eac2b180432cb209147b193b327f2050401394db29b116fe9fc81d90659094eb6c845d083e180c74f86051ee6010c037809b03b21c9c798422984521b2c19d85bf103e094ab6ccf672daf08b42fc95f69f131cf439d862d1f113bee3d48efb110555c639f873d083255c2b6ac73d0e7618bc38656d38e7a1cecb0dc62d09ee1c3243fc45d1e7910d6792887f086a3b467b78f5109563b42191c73d0646586aafbc73f0e7a1064afb531188324c427c4c4f70e2d3ce622b845d1e713cd61ce83a50e76100c3b946058c0a3d8a799cf331e6a1c9c7c44f338e423cca302c4591e791436302850cada31c8479856419e961c847964a219b262d94545820d144121663078859042608245fd52ff9ea2113c79e40679e32019c7a8524589f2073c0c94f338e323cca7abcf571e8a11447514f5f8c3a3d7c92287eea5170a0497f4ff385023fca551d28b156a1974551528b8cb61964552508b879a07da7f0c583272d3e6e1f7928a8f333a64b208a38837701ac0208798836f06dc7f081bb1f3506de0e181b721155b3e96f808ead9b01a404b56cb800e461cb64c30d20d15b1e7db81a91f395b1668b865d1c955b0e9f792e0ad832d9c58080bf15a15afe036825c82cb00640b256bd8cb6313a790c3b505ba196479041ff8b0a07fab5dc37924f25aae20583ed0ee15a6644c9532ac23149436d857d0e6e12f42c6951910be218442188a7099e1d0423d878eabaf0b741fe55b586d621aa9b1c3e729e93ad639c826526c63ad26cbce270dc6365a96cc07325b155fe1f382069eff3dfc04742bf857e5aaaa73c5952afd46761ef919ca7ff15cc9ff54a185f258429eac3ad0002194c1cd82a091a7167c4694b0d8b26539a1f0c3e1161938b61e994a090af01e442b44ad87b638b215fd699095a0afca8a812b27aa1aec25585a502c614fc15b852f1f954f5609696650192034c09580ff2bae1b049ea95b50b925abe2e88640ab6b56d42a79359120a188c9d696aeab6b0f448c996ad2b6a59de2e38640abaf2694b3b93cf2bae5abe1e8944929aa0cc2b4ec20f042a239ab4cc4ad27b159be27c967eabaf171c2ea8676ab6b173c2e89448ab3f1064117969ca85b54549ecc20f042a2aea9e1c32b27b20ca2916c3c50e8912b605585a5095a0de43ba4fb38b4a24ca6cdc39506b112b69e18fb3095a129c15f80fb01fe1ae42d28d9b245a3b2cb33522d879e0c64765927926560e7c1d183a501ba162446b942d2b3d366e9e182bf01f603fc05585a50eea0f2493c812d073e575c9fa8159245a009c2ec85c71b354f0e09582bea72b005c00780eea5e305649ca4fb38b4a02ac3ba82bf07920de409692310256029407f8fb303ca59bc91696af28593ece1e482bf025a0de409580ff014a16947d9846f245a14dc2cf8905095e50b49e14fb387920afc096837908060e7caeb8fb302be3b2cada4fb387920afc096837908060e7caeb812b01fe0294077922d1f660a5c33492f106521b942ec942c9f673ecc36096950c8156ae49686db12713ece91685cd0b9e50b4a3442bfad0e02ac2d287752642057cb4c86951f660afc055837924a648c40ed882d09f208642c88a2d146a28dcad588532afd413e7ed8111209d5ae6a868a468227220c047410f8216044c0878f8cad6f15742b384b4ad6b1aec04756a98b3e141a7d9d6871f6607940af9320acff01e4a0d563b802e003c07355718c621772aa0c04b053d493eaea81fc9eff3dfca0d5173945e0dbc4f9426184c214127d9d24f2d553ec67d8844f1f650cce8b9845122f50146028842684db177413683329f97469c7e08fcb1fbd513e2e0941aa7770b446814cdd85aa0b6c66e52f1873e0e54195481d803e004c07542bf857e5a6434a86bb0d725aac99084ab2a82493c96592312ae258eca76881ca49f0de4b434319845a5aa215fc2bf2d3212b425386950d7202acb5583c92462100c1cf83a306324c84b40858727f60cac30092f08633522497e967e857f5a6415f84ab0d2a1ae405596ab07920de41ff83732c764eec7859341111e087c2d2858703f60c6429f924f076222a47b153bba912087c0f393bb03ee1554a2756b38aba159c25756b187924d22b57c59f12095a1683e81ef20115a0e22e91aeaae30f3c1bc860926565574abb80712ae120762d2853f103a5a0cb4256ada89207eab55c5a501561dd28d3d1a7237a11448ee56a984620a72b53d1a71f823f2e2278fcaa34f115c22e91a6ad4b15c42b78dfaad4715c42b78d56ab5728a451f9551146d4dc6ad59370acc30f44a2494d52cc15a863298000a72b13049ca569f8a5e2f0ab4cc5a52d0e02ac3ba969926430864990569d8c621982b4dc923254e4f4aab5c1892ad55a661bc925302be4f0c9ac5697850209fc805421f8432087a885c065085e1944300832e9b371b94a07481da24e42848858d9b103a44fa9e7c5fb279e19dab4ac5f50bf20caa10fca0f043e27ca0b1c163084d5a4e10c88ccad235a445a3851d1c0d5a46293851316915a3e37e90cea4c7294c53182cf152101460289262ad1b1be45f5568b8f0a1ccab44c215141927162b8856f138959fe5198a27146a28fc51e967f1459))) (q (ReplayFast.packedGroup 6 0x19ec60188b7114e56ac3a24067841e0094335865326ae19ec03396f90b0e238c46695af116e229c2b9874707820f144b592532cb9019e49e8939123215cc1e28055ac86300a026c1d902590096033873b227e144420d8417009a009420e85d900aa256c49988d103ce18ec46b858b0eb6036c24f475bae0a5c1c2a2821b12d918eeb8288f711a2161c4c0970680ab173c2e38419082e167431d82b70b66160c02a91d32366113c8fa45d9883a00940268067227e1d6c2ec85ab0ef1176639d88d71ed238e402a441d809a17542e38670849f113c7f34025804a093c463895a849f093c02693970baa171c338858300aa4812127c0670eda256c012969d00ce1db43ad8755227e173c2e38419083a18ec29b850f039e5c0415b405592e627ac4be865b13a1009603390a1009a44fc29f853700ce0f340f383ed0e761754010805504e600941d8405580ce168489f8419083a51cc9a487552de1009601285d9257649e417d404d80ce093c1f680550e7617542e385a32dfa19bc98b83d301b207dc12f804d2e11233610c88de849f015403390a112b6086c4a5405580ce093c89f85cf0b8e24cc1e583ed0c760adc02a840303b25c02463c20f1229093e033913f0e76173c2e38419082e18ec15b881b2e2505c60b88e9080cf3d5c2e785d50d420a9c2e384190836231c2cd85832c3612c432982c10002235c338827504a6106420b8f1900ce3cf47a880070c3a00f42f8824e918f231c10c895a918f3d5c2e785d50d4244fc46388cd0832106c20b8101105a12c424c859b01b6256c7d98f431319231e20c841b082e231c080882d096212642cd80db00a9231e46196930412256c4e688c69eaf173c2ea86a1227e106420d970f0b3612c4080959b225e007400a82b72e023d5c04b93f503b23cd2b89d3f51ead5c46129829cae1f0adcacd87711eaf106420b91bb23b6113c8fe4f4383b204aa748cf431d211dfe3bf8f56ae1b1dc4a3948e38432238a468c21b11a15c2e1078219118d5c261e6840291ef085410d88f6acbb0864b2e48d1843223424c0c5710b22086c2d38545133a21844b688a71d96389c4c0570784362662b82c21b13554c5e2d18419003a106c0109317095d5c0620c84172e02338c227970388ae3efab80c419082e4694ab691d0ade70fccb7956ff815652bab4dc5372d3524b649c8eaf12595bf60f3858711ad5bee1b98406a6af106420d85a326ad3ee606c81289f6315ec370926486673ec41998fb8adf3106c20b858701b61262b7bc16903ed4a5694a932aadeb09fc0f856f38d260b22a79d47b29e55bc60e8850e9463161c51856ef9666195c45687e909053ec67d8845708ba45bab76c6db109549fe37b927f1e2d5bae1bc840a90970eec4255269878249a471356e985de0dccb73c3e906a95b9619881d706555b8e8b085a691cf239c47b82091241239e109820d11cd5b8610b88f6a25f007400a912f000942860f38585214127362ea85c72c3648bc3384979a5023aba4b9c973139a19744bc49738cae19644b9513fad360ada1a8c351227d5b7e2cc8506a63f0fac98f5677883259dcb6f844d08b24742b4dd69b2dc259dcb6f56e1ad36116422685cf0b8e106432091d0adbf106420b91a508a646c2b6ec6910e1d5b6e14087eeadb30a047af4055ad3a0152b4dc419239e173c2e386412d355b5e1e59458ad37105cb4d56b384fe4052b4dd1af089e47a2b3bc5cf2ced469e8d3845508be116c8d45641889a114c7e14fcd88b23f32b0dc5831c7124162cd8904ac07166c2b5559b8b9e171c31d556d88ba55b2ab5c3752ad54fee2c094c71ded4fd62d585a911ad4f5e1e48408a6af1a4425750a18e76167446b4351a2b2138c8504345868a0d42994c6490c9a0b2298ec14d02922e62945cc6b171e052c56c524180da021a7a5c3cd28e51e0e1e286590ae61d1a2f7c5ef04fe1e0c01a45eb8bd64a2a7a4d0b7040241127a2cf4504024124823845320813d1685d90b308a642e2771d6671dc53d0632496030cdd3ce66628637193d3cb62b3855d26393aa6037803b01364ecc0ec83589d371c643928f772da63d8a74bc56724812a6635d96b2940f55d499449a58432282a40fc73d0e7618bc1a4870e812b02540b4404d809a4f5a129c253056d0c8e1558c5684a70c8c40f806504a63a7c2288f3c84a7094c7a8481fa7be159c2aa8499134a125a3bfcf391d36113c74b45bf8e761dc22dbc5b7043e1dfa286c23f26ae281c1098a8a88933a7c22b8f5086470c8c034855d04a6159c25843238086094c04d8323082e171c2e78247073a0eac28692ff0b7e4eb47b343238086026c1ce83ab0646207c79693328647010c04c8323003e026c129839d075608b428693f903b21124a6d93f504811126021809b04a6159c1d78099064614340ec93f927664bfc084873f0e7a0e741d28555075608b4057849901f21124b4d95d12b3609d415085dd0cde1a8c7b38f251e32019c30f8ea91edd0c8e02183ab0ac608b40138323103f010c04c8253075e0e7428693fb00ca2a643218f631ea2114c7b3450d9e7a3d8c2268f5088930ebc1ce8241048e17fc1504323a7664fe40a0425384a60c8c224881f008601bc04d850d0c0a076401d96408a1b0c8c28684489e5b4efc2df481fadae14347a2432386465b5c12993df1e890c8e129845f27be) (q (ReplayFast.packedGroup 6 0x534415b82e30ace157476c8f7b020e02241718229008a159c2aa934b013602640ec8427093a04847a24229808a08e439e839d0aba155439d85632696026c0ec85af1ece0c8c78c82292d6e226c284888f25764dba191c55d0ac61f3c284888284530ebc1d284ab0d820b1496b82290d563daa114c22919b60aac7b742e3811208e408382e306463d9c2248c428647094c0338437000e09fc75f42e39ef6041c04482e30646019e0338f6a864710e41298f67000e3a7c0178323102d08a6129841d04523c3220ec28104fe3b12191c7c724860c8c78c822f2ae21804309432380b210d2171c23904a61cfc39e85fd086e19c433b86a30d72567c7b380071d3e3afc7b78f1902320aac4a7423984a60ebc1ce829b086e0092044c1071ece0c8c7bd82530e7e001c79e803d0be202247b7860b0d520b8c24b87d3083a21d423c92c70cee08e42fd8e291ee5125e97f873d1d364bd47b942e38d52094c0038f3d007a0ebc1ce82750536205c3e592c70fda21d43e992ff0c0a117474f803f00de076430880971e32042415582e281133cf412980070e7e1cec35c860d1d3e117404482750cea571c44f8479054e3dcc7ac88192486228424b408988ba1ae41298007007a1cfc39d8089102e11e43e38f410cde490c15385fb1142184e7b984978e32125a306c6170e7e0e9430686130b924964946866f095609d423c92ff0111185e12983af0ace0e742aa84991d49184e30983af0aba0e941d58563007e183430b8e97058618c444187cf10da501475485088c2f005401f83ab0ac60484052928f012d183639d860d2b8d184e0378f2c8c23005401f83ab0ac608bc920806d20464d2c0a094da8c1b1cfc2ae873b0d423d0431486e901ba0cee034937486473cf47b5833b0646183430884979eee207c78c433b820e3d9a191c5550ace125c12983af073a0a7419192ff0c0a117474f806f03b20cec23e8ebf0bd300fc04d433b80ce3112191c253000e1aac2f4803d050249ba083c0151ef61cfc39e8107045e18942ee864326464eb42fb86bb1e4a3cf400a873d0e7e08bc2ee85df103e3dac7b98f770d963dbc1298007044e103c32386130efa1f1cb6d422985063ac2083cf7b133a21bc311822926464eb479283af074a0b143118567288610e4083806f1efe03cc7b18ed11e320aac62b852918b1041e1d783a5058a094c1ce829d1e7a3dbc0838f6308b63a7a083cc43020e0a041918f1c820f094c77c81070556353a114d6d307560e9425b835f0c46094c1d7839d28864c8c9d6864127c60a742ef8f2506763c3c77c8f0d1e263b9c7808f110556185c3238063081e08a219dc3ab074a0d7c78c899513060cec7bb49839de6260c778499598a630fc1558994933b3dec4ccca990c8526561298f0f05023e124c1c2ab050230ea4c0c6791f1525f6020806b038e025a4b9c5c10e1925b6237849d1d5a4af24b5c02b053925961f695b692c30f1c05f952492b70e9c1cc8328929f09fc7664911922229841068bb492970054066967890ef005406988769283418c7ca819d1f3924f649c8add06d62b6249cc36d06de3192499d31d251524b656e8527841a2aea28ec92d0a33146465a851d196514662938519197924b65718ae70a262b92490d6912b4d00ae00a802b00092466009939e922b47ac803847d235d1e36b34878d18292446107821b175524361078215157924161ba93a6920310848db44ad8dee12b247bc845107523be36d85791619239e36d8b0c91c70f1c0f848df85b20f94a4e48c387d2230a46bc37325a123461f59284919b036414d48c7adc653aa461c37327a51dfea7585d5a2c254622e7c3e51d69131e402851b17e5106e08082c688330fa4afa92ba80430f3495d40158042106c00a8419095e167cb4d82b6882f0a1413f9148820f094c7838f01098e3c42033c253000e0a047924025875e5c42010c0151209007606e8498802b0094033895b002a1614a49806712b600548508021135e16140f3841711ae094c1d7839d020e009433d801d0d720a74b0d896d1332300c2e3d2812a190086109802100ce256c00a90a10cf6244460188b7114e171cb7088c28b8f041c010801500ce256c6ec96f911de5434480441780ce166c4ad4107804226ac109890c8043008400a806712b638c489f8535214214444ca89c1136a260c4dc86f70b2612b2010c01d002a019c4ad858503ce44fc0128419082e1aec9fa839d0efe07540fd401d80ce256ca94801580ce256c00a8583004a586c35c9396802b23442ea8015003a0084012806712b623443b783150b9e237c08381210b8e0adc3209700802b0074010802500ce256c3b7831511be041c205913f002a4a4409645d580ce256c01288d10ede231c2e385d50cee2332468c0250d222344490806712b644fc4d788e70a6a26844ce94e31355237e20c841b26612346468867b11be229491a820d180624f246fc20d125923463488024919b005401080ef129e24548698940918f253c4b0865d12811d6e8c583fb22a118e628985a680cf019c4e286390b1e19ec60188bd1006169cb3b82b68c770ddc3044639804a4d5c4b245e38a9e143a2ecc3cb290e59422c5c4212395127e123829c849f3f1c1278fce883b178c01e863880cf106c20b8067092e5a04b859399041e24e448c83c5127200949ab893d0ada) (ReplayFast.packedGroup 6 0x232a172c231045a0b9400d4ebf87a23aaa75ac0b110e53ac68dd91fd08ba3f72756c9490436255a752c0db2a7d3a7e2b98bf31c4d3a6e210903e9d2f51f49b1438d86d60eec79b92fb071a4a22749c36b109509863d4826081471b1432486c680bb08ec3d5400d80ba028c0064e9185ea249a747c0410376009c09c85089c731974ae54e2d8ae61b7444c88049c530ddc3884dbd808643ba6cbc1e906464f526c8d333093524b629a81d525861c3220bc92d0412084c5c941f3882e3fd20bbc1f302ed19861f786609a9f3b2c716429584a60a524b0c57f12c134160a88fb0993b1154b20440587961012087c3f3021d235e1f488d69937165cabf42b98bf20ae2012c39d004911c6332847084f70a1413d4c5987de58fa62bc38d2b410d061ee83408cc356f43304c5387e655ba028d26700a11f1e1e887c684db185c1364c438752554a61fc3bd2a8d30ee16e96368d170fc43454387870e57ca18fc253063d2d9610c8b6486c70f7c1b14c058b42253c2194bad85ee11024c3c365130d2eae06e951295330fb41d8498f87e60ec2466c3d31199261e176936091d70fcc47545d787da4d5218cc5d70b9208c4116829b1d1e0c624b3c2ed2c79250e44d86e891d71a7c16247e18d0a15aa3a9c913041a25223a4c3cf06510f8631b9220856316743f0422f8af21b6c28b969883830ac41569108831f0ed41db8966804713dc047401b83820fb44b185db03820fb41f485d10e1e1d241f083eb07aa08bc00d802311d60de40c789870b2e250c47486f902e6426415482ab0ea5261e47486f902e6428a475c22d03820e548a983e08e9307041f4894687c307041f4894703820fb44b1874903820fac4a1893f128a165c1e283e08e9307041f6896303820fac4a18749130e07041f483d5128e1ce41769625127d1d260e083e907aa263c45b946487c309941f041c180ce0702119c749122507060e0823311d60f2452785c90bb608b4373893f22d60a0488348eb881208ce0e08231046623ac1d881e71226257c49f820f0cb2255c3b7895c91d710041e6891312be24fc32c895d0f5e1d2610789568383000493983c9079a0ecc0e0840115320d84475964f1226257c4a3858105da1b743a488ab0fa230144a84a99879225120e0c1c10816175c2e4822f0462176c4a2895f0dce1b74887912d233619c435c82c5233e0aac4a141c18816175c2e885c9045e176c1198913128a257c49f8ef7115e1e240e0836d06ca19c447489470ed62a64a3183568383257c2c089450b92176c11686dd0dce458c88183072de906f60de81b5037e07047ca41bd837a3edc0d98f98837b06f40d8906a95ff06f40d290a6901b20349834adf8b063642551c5d70b9248bc1e9866f06312a6611782332dcd29867cb907708a241c2527c9450dba257a447c39506a91c1e383888e821f1a4c3b3410b8216043c7c881191fd9281e05d80b9177527ae4f5918f0e36466a4f5c71d0e4648524e8caa31496293c32b8a50939b1ea446849c5ac823ef2074c017001e03a24e0c17d06ca1bf41ef924a93730bbc1ba832c936b1cdc2bc8780935f12042a584d0935714a4210857709b126861da95b4933b0b3c98349998aee108424349959c4e4a7ca8c49838d3e4da24a7c7070e0208a2182c3052c41228613480cf02062eb244fc59d0eda0fb4219488f8b4210fa43fc6dd06d65a62413c5851a09016601780591e7e209a14ac291052a0ec243ac0a5008e005240fc269250a0e5414e48198c9218a411448178b0616ca3f6c181030a252a389c71324921c3200ac01524791f4e00a8f9a8f8f0054b56426d802a09b23d5c01529a91e5600a96608efb00549f946cb802a598a34cc01528911a2e00a96188cc30054ad64647802a1a6230bc0150d1513d600a84f48c2700549da4605802a3b3a2eec01529f1125e00a866086470054a6d430b802a3d8211cc015269908a600a85dc804f005401341078ee22962044c1cb23e1019e0448067092e0c8c15b8253073a0e9439d83ab020e18143d6966f09f20d5c2e09245047250cc19482290616318c63a8c6d0dfe3dda302c107074a0eac1aa8f892da23dda224cc81043228b2083c3ab089218d408393bf0e7a0e9439d93c106aa3ccc878870e86470adc191808900ce125c30986350c0a041c022806d074a0eac04d806d039e1572309c08900ce125c30284488647022403384970c0a0c8c2248089092e0c8c30280670112094c39d8ca519463dec24b8f350d460e741d2840326de32243098adf06de3bf47978e9304461e52309c3db0a6a326c64e8611abd23aba191cf7b0112125c03382b70c6a181408380451e6a0c8c16094d10d810c8e30283a5073a100c9b78635020e011403683a507560c8c9e0809b06b214d4b6a460d897a182e2bc8d968c0b18c41d583a52cde3bea2aed2a706b2096224bcf6301123cc43958066886b0a941d7d2811e2d0c3618683af19ca195c67643af8cba19646d2430d9b4e33bc32d8dbc80cf3d9c0448f7b04a61cf418695dd1e6a1af403380071e620c247b9406784a60ebc1ce829d00ce30f2186c39d07565a54b5795f713310c2e129830d1dfa3c441858eda861b3b94184830d1db910764868aff17690c8e03683af074a281a171c45f056d02260448f24847321fc74f42298e7a1eaa083d2ff1ecd022604482e3008a)))) (q (q (ReplayFast.packedGroup 6 0x104c4d888fb136615dc4de821d0a9a249442389bb284523b623288ed0a6a084448148ed88ca14444768ee511da119429a8ee6923f15ec23285350a22103c20a84d10296242a476c8ed08ca14d428888e5124a3d444178843120f24dc2a6c40f082a153247ac5970a8523b647684650a6a084448548ed91c2160c8718143245e119429a8511081e1054208857909a2211c42287d9115623b42308f510a8618dc2cb8907121e3c04abe48edab1e25ba470c465106a266c28888e1135220d44c9840f082a10442bc85430db6165c26789ad108e1da43ec8f1d134d238641a84650a6a23d41049529123d11962cc8aa311d90e2e209840f0afa12043f488ad1c720adc20a86572dde1d041c584650db625d46ec859711c126ee3f4899781621202232c637081e1044209847f10761f143ea888b08ca047435a48eda6d620d44768ec51e1e247c4dd89969e1f4dac4768ec5180a274c49d8f1313dd3b1676285b51e031dbc3b689ec9d8b20d44d394c5135926162948ee491db4dac476898493773c4c4d449858e72165c4ae88b70f760f9c2cb859925e615443a78c030dde19ec284932510cd23b676289370afe273a41ac83511d9139e20a841109cd23b615b89bb130920d641a8f0126d61444476820d12763c3c4974f0184264dac29a88ed041a2392766cfe1139d26164c289ce91db3c0415b8ecd11da20d44ee82b71d9a23b479793649e030adc76688ed1e793b362c28835056e27bc1ed8f0713be525c7a24835937620d44e7883513760adc4c2c9c311db14a46cb4835906a2276288936a906b22747a28985106a205478088ed113a48bc4bd82dd076e38c44c4836b07b20ff24c2c2b71e0225a631b840f08221182476cf19113b365c44e8d971d99227644e836f06d6261496e8902913b0adc7808637081e104444e86dd11da3c9440948ed87b248bc4a3821312d24b74476489d8c6e103c2088735113a3c963ec84609e03548c2c1859d1eae16ba2add12b0ab53b3e02593bc93773c0476789d913763cca767cecf1e4a53120ffc65127ce07fa783c51f1e0d3cde371931a9d9f3cfc79b8f431366147c4ea85331206165ca4b89db0ada3b3a7a1c529056d26ee29489ba9e6f3c9479b820d26ca24aa79bcf371b2e3cfc78789df292e161478c4f3f93ba3cfc29489be9e4b3c947a185111e7e27727a1cf430a2208344958d97126d3d664ae93e89eaf14447994f51881e104404184629e8b084c4854f438a223c0449f8f329e7f365c4f74f258a223c9429a8f371e7b084c4814f378426365c4854f258a223c3c7928d9713bd3c962888f249e6b109c217800f289d3cce4ec8d9713d13cc69db84d09e5f144429a8f259e1e2752788c7732a513c0615b8f111e02276c31b840f082215dc2948f2508c21f5441d4f2d881e105420985770a2a11fc47b84ce9e23103c2098f109e0311e47804f25881e104c23f84810cb602c4259897a9e3b18dc2304f138cae3c4a780cf011e33083449b4f019d8a0eec2078413041a3c044944f13881e104c9fd4f11877615f47804f0f87b63c1e20a84111e0d3c3637b95a529e93c1e37b94f50b265692780c657298e2cca77ec2ef06ea00b277dc5512d513be63c095fc9de716042bd89da89cf257442784e69de3160420784150db6133a773c21d12153b962c0840f082a520436d931a9dbb1dbcb284edb8a8624aa76cc737081e105420985790db6500a768c78f2b393b3e39b841508261e3c3c088a5116e54cc38d8f169d9b08344954ec58b0215f44944ead8cae3bda747c99f13aa1db42a1859713c1365e20784150db615e498d8eae980b1db42da4aa38b0a16ba4abcaa312ad150e2bc854295474a6c45c9362949f16541098843081e10544ae873713b626a42688209028651ac49b454d8db615e42674543881e105420987370db651d42a644d589aa150c26c49638b46549a4afc269072e0bd414e92710092009a22bc457239211448f1445788ba115c8d6495d882610543c049578a86150437b84e491131acc4448c0292a70d9c1b48365163d254653b82191b91253e03a941c83e75a5c0f9494b82ae1f4a4a4c06f010d251e1db95d6928b15cca4594ea927f16140aa491387a607f2166c39f059923a62cd92a891970484aab401b80363a3a45ac01b1b2d21de00d8c0490eb006c43a47ed80361fb240cc01b103121ae00d894e8fa7006c43b47c78036252a00ac01b00291e5600d87d28ea7006c3e3426d803609b2365c01b0f291a6600d932c8d17006c365464780361a6230bc01b2621184e00d868a8c0b006c32345dd8036185a27ac01b09e9176e00d86128ba3006c2ee44978036125a191c01b0645172600d86048453006c11440278036009a2adc5830b5e156c06d94d315bd0c665988af3059e2c22172ca87041a2872119c7850a9908c69d686c6845b0f9480d418f8ef2459200dc5d10b9208c42ed822d0466006c4a487530426085c1ec858511d2232c71888cd128a063c49f836b12be1b9c5278c3b12ba0554a4b896312a61c349b1886b0dee22dc88288a705024bea00dc2330036388c4b185d10b92176c17288cb0422082c4748913004238c4551870f0dce293c4a3876f25450b96119801b1c46258c4af83cb046208b44668319122622d43b788e90b6a14d44a894e312a508ce4ab8ead0466086400d82e501b2) (q (ReplayFast.packedGroup 6 0x24de1f996fe926b5a34616493182be077a497c6570cb23432495c15d01be422a073c0e7121d101634a86c3080a1b12494c2e1197d249639e92d2923f0504013487792863d720ffc87727e100360ff800c8f4707fc3d1476383fe1d8a47bc8f715c9247631b8732922f038c27a490f9eb6534495f44058ca600042f983cb080a09a49b488d10cc618949e582290e7a0d12424c76d1fc11ac633f83898cae0b6442486b107120e1491f490b88de19ec74a490787e2240e3b494ae91ff47ac93391ae91f74f9c328887291ef084451b4713a6821c4a47ac219146d23b6b2d88c291cb316c1688c488a5b14b436d94412901238636e8e9291bb0ebca8648db8cb21fc246cc6ef294523562e8895e918b520c94094ea90ef004c18d4835929e1afa3c0c76d25611a5e3b78f4a8b171b6c2c5454d87e21c2c268438b8c0210ba0ffc38b041e07fa2a1c69710ed13ae25f942089cf02a4013438b871607fa26bc77914b113462d1854c81c303440708026882b111cb54440f8dc6135a1c5c38b0a4a103a209c15f25e22a6c3e9818701220772207c38b0a5e26ca1c5c38b03fe103c2b98413082a163c39c84d0881f103c1c581ff0a8613ac0a1858f0e72139c4ed44eb8b1e1ce420a84131352438c2b684d18f0220d2207c21b03fd0d8e1b187fb11890e2e1c581ff83fe25621c5c5430716103c2b789da881f150c1c584eb081e1054209859104322374a8a89cf13b6546443087c51086120426880b12a3d0e2e1c585730e6e16444ae883590c2169a413c3ed0ed64ab22a6c4330ece1a443bc438b83fe279c1c581ff0a9a55e44f2454d83fe15342bc89d68a9b07fc4eb81ff0a9a1b6c42288ab245a1d044bb8657245e27222bdd50d059e2c522a1c93703fe24c42c88eda87170e2c4eb4185830206143e944eb843626a2273c40f082a104c2b78f3088cb1bdc46a446380de226a208c14314610e2e0ff8d97134507fe2a181ff08ca139c1c589e1125e118c2bd438b91b6139c23288350a862364208893b0b0a508c87180b1028623b4207841508260e2a208c54303fe209c20884639a7e14ea208c54311b6227c37784e7106a236420784150822104c49289370af23f84abc8929126a195c23f8f2d106e20ec371884d0faa211448e84eb08c6134464c819f11c9209e41a85b48af7139c232883503fe2784413892e89cf139c0ff895489cf11942ca88f511c2139c2bd8175121d15ee2a1846511ea23842ca84e702fa26441f4816f11b215ec41a8377282e0e5c4f788fb06b1139e46c857b09ce1cdc4f748e18b2a23642bd8543081e1054208889f0dde1394470884f0e6e210c527890b09a232640a8898891eb145c46c479f8a7616d2232c2b711ea1e7c46c857b0a2a119247ac8351fc223d43cf88d911fe23dc4d889290a2a161448348f791ea1e7c41a8543081e104c47b883708fe1204329865d0162508c48b83cb261e594247fc543081e104c4e78937284602c424088f7106d23d641a88d90aee15e476648db906a14442da479f8e7220d446c81ff11b624bc2cb879f0aee23d23cfc1ff0a86508c0588835081e1054209879f0fd2120447acfe1138d236e46c81ff11fe26da41ac8d903fe20d446d8903136d236e41a88db11b223d449289370a2a15e423248f5906a236c46c857b123d236e2a1876d11b207fc4f089bf13de24ec7808515290223d44b448358a8623642c290e30286236c41a85951db120d646d88d903fe20d449589b691b7150c3b681ff13be236c4f7492b8a523a3a48fc51708c9241e2a188d9081e1054871814309a223dc4204903925e23fe4c289de91f71cdc37788e08a8720d44d488d903fe20d44cf89930a2a16542a148f7882a104c39c85930f1d23d6453882e91b320d446c899a91db3f844e948e1882a10447ac48d991b2277444f86ef11c224ac77989db0e6e26cc0ff89d5082a104428f85951eb1238646c81ff13ba1db469f853b104d23660ff89d511b226ca46dc9bd11b30f9c78348d586da1cc2462c8b91e2d220631b872c88cb1ce420a84110826164c37b888083ff07fc2328535118a07fc23285350a222354772890a91ab08240ff48c58412240a0ffc8ed08ca14442078411082623540ff892b124a23142bb8907108e1f643f48463090201fc058812c83ff23b447084650a22103c20a84130b0a508c87180b1028607fc46c838b8aee120447b84d083ff2384a1180b108f20f3423281ff0a22103c4ff8dd92a521dbc33a91b3071627644f688f513d10e2e1c5865b12f5235647084650a221664207841111f6211c3ec88ff0b0a23544d884610c6e3adc4e548d591c2161447684650a22166420784112a2a235423086371d6e236a47fc8fb108e1f6447084650a22166420784111252249423088170c6e1dbc49a48fb88ca144447d8907125523ee47688e111f6270ca8a88d891f723842c290e3028623b42328511081e10542688579139e545446e48ed88ca14d428888ed11f6247c4e188ff1ea220bc421854d139d247e47d88e108ca14d4288840f0826247c4818f51105e1f144b7892b284602c4240857d13b525be2078413017215fc240491f91c21194288840f082a15dc4b7884709a2050ca3589071de2247a4b7c8fb11c2119429a8511081e104c3ec87e91ea2120405880b92846239247dc8ed11c2119429a8511081e) (ReplayFast.packedGroup 6 0x3b6637c8b309a5734ac32b8d2c9a933b646a482df19a13b6616c82d119fd303e9dd8d4c8f9b0b843e682db19b520669be881887730ee460793929d9b0fac13484152d522734aba48d584d22352723c2691c8e4f8a6f4c0011bd24f5202bc04300ad067e78f920e80af01044ad954c8073015c0cf80389d8b2ad46a98ab89d6f019478d829c888319e42204e93a18a067c8424e918d564812747c73d0ba200926c3c6c50d86023c2f984450c811a866c3850a8c93192430f86b70d4139962fd833088871874221454387da150a729c3e912490c2618496c891ab095446a802b0761391e12386b9053938ee2d087550a1d38de3908727241138960008e891bd3194c79548d585ee095c46a431f863e0a6a6e3c5f32bcd1b262a786c89b570e9c0a082389b3b1684a964d99897e12426cbd2cb291919162e286449b0f12fc387426d8b3e5aa428484450e0a09b25d6c4bf175935de0c58e90975b1c145d64d759b521be46bc4d59abda0a8212dc04526b506de0db8fbb04b646526a8c2690796527c9494d3f8b8249822b1c5650ac5273625589cc89974df42654ce399c64db2609c3eb04d20f2c9498c13265219ba671cce323ea1aa48ff4ce38d4e1aac8fb4cc383d24b02491d43d04bd096e0dc906e84b315cc2b88b688117022c49194b904b2096c6cc4cb3a9a24af263fd6352ce605a2609c2a10bfe0a6a2b1c5632c2e0ec2607c3c1077e2ffa22cc45f08b23efa383c69b0e0d301e4cf92b696b314947074b1593c213d2532c5dd088a4aa2527d3a101e10146217860100a10a8ea9a82a293df4f7c12f49ed889e46ba4f4c4bb099d279e25193dc93cb1c7490649e183d2568a4efcd9d181e054471a49dd8aa24f322f0c5e1143e280c0a48a6c931f1cec134898e93b7595c4fe49d986de59524ebc3d303f5274e442850e92a7254c4e949d58a4a35124a9c95306de0dac58e49d392a62cc41b68d74939f4e2c6c686db1b09272e1b48c76939315449d249c78a4a14c450149c385de0d7a332c66d0cca08a24dfc4bf0a1d134e36d84d2863b094c18e49bd99c655b4b8191a488af12a4b5441ada32a42ac0d68fba849f115c1274441897e11024ddc4a90a1d26de0678548936706244824549830e1522472c0cf11c9244e1e985510982244c0fd80df02d126c6134829a8a8f151c99049658c76250a3bfc67b0dde2592242c525090915260c180268a8f1dfcb4344858ae21b6c32b9305115622b445788450fd2200c2d385490a8e1214a988eea935b0854504477f9d320f4c495877f24a6057c1bc92f1153615442a780cf004e061c0ed806d00de5ba4287965b073e0bcc5ac935d26b11dfe10c8a35043228f43bf82190b2248bc4d68a6b14e2195c9978d772a3126b671388af10061644a8c477f9d320864b6b80210efe2abc5568a6d128a29f23bfce9904320084b6b85910efd26a637089a3a9d61be41b2947a8eff1dfc55c899514e91dfe4d489a30efe2a024d4c77f14c9269e21082b69347163c4ca499f8032003c0b44095808202524c9c8a91cca2dda4bbca37042e323a47bd5872a1523d600c941a870f1f741c347638ec61f5a327c7dd076a0f5c132864f2c49239606f802685ab14e48ad415d9982057451b88f505aa23dc47289770d2e264a4bbca3702ba0b544cf49299c2e1be46e348f798920b6c64742d591ea057447b8a3705aa24a44bb899384162e6a4bbc60911f251ac2e489690cf2074c08a811d020a3e4a494c15d05aa28dc4c9820b173623dc0ae88f50f5e0de451b946b12d219e40e989a28cc339f437c8de885ab28dc10b82d512ee28da16ac2d511ea24a433088f69253057451b8929191d0b560ae82d5146d268e08e8fd885ab323c16a8c5a933f312416f8cbe933731fc37c8cc29327316c16c8cbe928709a44a1499184d21cec1f989858d260ec49428963069b0d3436995be82bb057466046618b920d3c00c8695020a1984717475f8b8a1d7a4bac06b033105760ae820b146d0e26a1a93a883eb0bb4a67415d91ea23dc4ba81f502ba0e244c28c2905621dbc3d783771c5224d48b649858f0230b46038c1d0c6e15e436d888914f219ec32c88e91766220c468438983ce38c4a3581430b06166c237936b0a22019c2b584bb1966182c636415d973623d44ba81f511ee38c44b4946b02ae05741e68697284638c42c281e707d6166c27a93e700ce190c1c480eb04de02a41d8856b0daa0c6a1c4c6790c124c7c8af913903ae074c44182b708b25a9a0fac8f512ea0e2442481f5178e30b47f0876f180e266c61441f591ee51ac0ab94231c62166c71e846f1d2a019c5aa81f4871323d44ba8a37071226145e38c2d182603d43588c290ede45424c2c8f511ee25d47188679146e51ac0ae8e3112d2261471e84271322264c7298e67120238da4c9c59713263564712899b8cfe18dc44449938cae237c53c86371aa1264672b8db71cfa38ec1e0863724710e261f6848913fe19ec5e38c1301ea0e244198c291dba2eca4c4c42111f646da4c2c5790afa391a4bdc22d0b3611bc33d8e95121d25d64ba8217146d25d651b897512ef082c5fc497591ee23d451b82171c62361c36e896f8cf245324b4c6dd0db636aa1a7c3d3069d23d647a8cbc92bf201c4aed38d10612566070929892ab4a0471343f98ed60fe24a1c69f18a6234249dc7630f45))) (q (ReplayFast.packedGroup 6 0xedc16786f906ce203478b40b5816a105a05ed275115902d60fe8aed0b36079c2c292f30a22193c2be86df01e603fc77c8063059e2bc440286dd10fe229445586ef21a61ee44228c9b15f60adc033816f084227a44dd40638afa0eec39c83d70cfa2bc4478865d04ca15eca868055114a22b434087b90fc61e443ef8c9b0566286c9e2813300c602f405a87628dbf193c2be83bb0b0a4bcc0fe8aed07ae0ab477c853b0d120634223867b12761bbc3a688b7114e1afea868f950e890ab62be81fd15da0f5c35f8af10b2e238440286dd114a04a491a87510cf24f9c57d82b7055a3a6a35fcf010af519f62be83d711c1193e2c292f30a2207f45768b0304ca0b3c3278b2d1df22dcc2cb82b70a76058c2108689031a19ec11682012135193e167873906d62674407884316e60adc370842109aa050c75a864e83fb1da40aa94c512061a4432a825107e24d6407f84f70c2a570c99b86770d7d008e573802303fa2d148128eef096602c48848b4f0cae0adc5a384838afa1b6ca6e94470e8107f68128425204a085c77391090cae3bbc15b81fd140511869b186f70a3e22e43c28880828b18dc2108529090620dc41d92350faa211478b8c0308c2119c26a86f50de219f402d86df028a1e8a812cdd9082d3bc631b86ac92f3083456a4761841a2afa207c20d15a5008e57580232212103c5a28425842e2802207c76115ea27f416f83c50eca48e20fec57d084a22b43f488ab108a0eec2c2842108fe5bbc2a580b103fa21cc1e88143081e27e23b0c57d084a22b43c39025221d008e0118ae08a4f19fc02a402395d22b9c57587610a4e2c2c4bc8af5158a0f146a4857d100e229442681010046094433d869f00aa2d42011c10125e6008c9cb49798ec22c2c57a950d114a21342c2952902024bcc011c7730a22008c0d1869f16921bbc0478595087240fa293c52715d62b9c4bc874b1e2125e62be8425114a21346a4876112f22c14577858525e6068c34f810100461444377808f15fa10e42ca84e5097a2bea4bcc57d084a0b74778476192f215f488e8b4d16021d841ec865d11c258c459588ad07a21f7ca189418a23b352488e8af51de2543288ec57d084a22b43c3910f9a921ad2778cef1115944269c08a08a20b085c5064ef18f0e1ad2773cb4f042e282a4bcc9791de22d324bcc2d705a62bd23e6cd53076a0dac7734761969a0834568469387d21dac34987cd0ec11ac64bc94cc890f02c4243410d8afa195c358810d29293b9e77388bea20738f456450f1929e12d2869c6f715f942ae37b8b12a1431bdc56650998dee2dea43dc6c30d8a21ec9ac506f960a2e245978ad50f6e2dd2835c39904de4f82831d2670a021b1a826c69502020b1c094808f025601ec069809a9df30f448c9815b0fa607f246fc739097a3be22a0c8df0a82525281fd46d168d409616e82e113e927168d891e908b63f4a4adcfcb234e2712148c29112b527c64f880bb01722af24f8c9f1017e27d2811c23d06fd406e45387410db62b2a732c923074e39927f6c8a729062d82011c69f03464bcc08080229fcf23942594e2d8dfa38b27e7c3c92df50a8e1e782a28f9b51cc205839906920b12339c7cd0ce53f1e16b8bb69f7b0dcc9574fb7887213927d9d6c51ce11e5e39d83f324b609a41e796f3296203e445a83230f2e1df262cc3cb04d20b0c62c825511693ec631387129f3b0e9c1cc832c9f3719ec1284f998cb638727cac6db15f53e2eb5c8a8e9f130fbc99f4ec7998605a246ac0f901fa009a466c25311a90c76763831d11993d86a848129025611dc7b04f8582021a5409581290d1217a27bdc2691e263dde06c831e9ee7040434a8e2e9edf040434a8d869ec704a40958f61807e03ba7acc3eb04d229222c7c2150b1e2b827abd44110093d1613282d30515163e9fb858f042a3d149ec4f518cf2458a7a2c82715d62ba41e6848515c53cfe1e288c48b1f08542c78ae09e7b4a5432994909e67196c35ac6b5056d1fe62b888030ff25482798c3c72c8d3c6e10a89f7843227da56bc20f15811b2e2918e9e8b1f08543658aed15d6163c56b94ed0a893bae1078ad48d974fdc10a93d91e36151c06c908b0d96151c13a85711e622e245978b4106ca3baa798c59129da15c44638b3f118e2cdc74f8b1c9e37151c06c83cb07d248c478d84029e5f14bc2d346cbaad2056c096812925f201a407d86ca9e5b196ca3f4f258cba3a1a78ec21914493c6e845812d1e33267c0434f13879a0364466965321153c3e0588be784ca0b4cae048199572543452945318a6220620e0cbe70382409c15590249e0f2c04a868b849a93195c32d8b0295b32aec571815115b12d7e5af842116e925c64b880b901762e924b8c9711425281e5038a25017e294a5f3d14b223a0aa482648198a4a2c42265c6bb09951f366a481090f99150e5aa8818864f150c5f3431d864e0c72202c76f080924c61bc89309e030fdc49e48cb80d2232a712c1091c490c7e304826907d64f541e5831e84f71cdc13d4933833624ca525c5471495274e36d8bf69277167c4e944258cae58c2211c425084624ea679cdcd2a1a33ca779d05122420aa48a84ef1859e2c02775cb41165e2dd458286e305da0f4c06c951d1bad26761db899c8af70eec2bd4ee7902a3aea772c129025a03fc04d4edb864604a2463c58f118d) (q (ReplayFast.packedGroup 6 0x2d9c2bb8b011e0e197445588ad108a1fa415b84250162508cb604033801200cc0118ae702662da42cb8b61044a2be46ec806d15922c3cb229480844b2da45b085790cb20f1402a867b0cfe1a245878101025217a409541338012008c57381331bb201b4112865715d5089611283e10afa101c55f83c700aa19ec3218ce2880f15f433f8d5300aa22dc1e3901a87c32c646a9867f11761e1c7788b5c844b1d2c7a08829056e499c11283e10cfe2c4436d890087c315f48da8421064f1b7c565422596322dcc33f8421236904ce004802315ce00cc08486751a9204cc0808129025600fc1129395013508961f58f6909b60fdc0f6858528d65c2411292f324821f0c03382c72602279c825911b23a6017c22141339a9204cc193857d06862ccc45288ab115a48d442287e91aa62bbc55f8b11017e1b6c21282b686870f1c1e28abc864f35245818ad316320f0c05f85970fe104cea1193e7056e46cc2108afb1622165c47e40098066008c57380091bb2388c5b58b8717122dd456a857d0cae1b6c1e39591115622b442287e9056e2d7c294842503de1352004c00916ce2e1c5c2876d13fe4ac42da96c10a22193a004c67500122dac57c8b6916c21db419386590db648a415b85f507c1002633a8d49026600241f58781020241bc0948f6324624e54053957480130d0c3b6817f290a002420543439a922e245828b1b05a615f45ba8b0516362b5436d8265299504cea1189ff27ce2d7c8d9403380462b9c01981331bb20d0c5b18ac916d2538c5b0434380da101c574406d9bb20fac304810126d2304c98f812b0d3a0354065806d09fe5014013923118b20d0c0b3962a880f166c6ec84d30cfa101c32b857d0e9619ec41c920321421b7e1e380548cfb2dec5699363116e22e4421929b16e6539c6828b3f24622cb2269c74b1e82166c6ec8407880e1d2c2cb867d0dbe48c40c9871109a605f437f90c28dbf165c2be86df2c8e2c1c36e8e968dbf0f041e38ac08cfb2b347988b128c2348dc8ce44d39586538c59b4407a1322dec5698b731e2e164c1f3857f0a2e12f446f88b908d24a6c7db84ae826700cc0998b6315f22da41e293631fda22da099c03315ce02d457581330066008c2038b7915fa2b3440388a5246a53349188b38880f0f9c9b181fd116e2bec7198abc82670f9c09995e90c2104ce57e8acd16da1edc59340b58b0a14ec979403380462b9c0198dd91c462b545c38b6b16fa2e2475688a5115621344228b7529ce34145a09231165d00ce5738023016a0fdc0998b6716c62dac57c8ac916d212241f6889f0eda4ac440385810cf61bbc2da8b0f114a22ac5b0851107c60b4c3f18845080e018c0199386826702d40998aed0eda16d428892b109a6193e3278b7115962bec5888d491d5a0f1ca8d464f913e1bbc3b683ed0db6193c203c6db0cea54f4a408361115e101c3c483c928aa19e418692288c9f2afc2be8ad1157a35247a244d38cea5b046a4920482672e145698b7b17122c0c6a480bf0786122444f876d2562165433d86ef16322dcc1f182d32a221f6c3f1884d270e0804a8240b593fe2dac5be8b0528d6050c4ff858525e62e24288857d2a1a22ac4228b7500c712f4269402395ce008c03180b50cfa193c0998b511dde16145a78067168a2d0c1e981fb028612cc05883e70b2e079c2be859925e614445a388fb0db610848db84d50cf2210442392350fd2519c3a88481166219ec23488211d2919f657a89fd168a2d0c05d8b4f2b9a2d1a327cb4502662d44327867d12ed1afe80893e723751a0625e8ed08cfb2d3c2be8eef0b0a0f4c1f381fb0286239c5a3464f92ee04cc5a88b4515ea2d3c30ac3e703f904ce3b495291ddd02d60318b4500462b9c05a8ac502660ab45a88b4f078e2d1ca4188ad0fd222ac42288a5246a185457a86db0afe300c78b867b1db22d0c34484210a52133c26a854b028607bc0a88d7713322c7c76d83230ca603ec12f823b004d185632e80bf168e15fc36d950d115622b442287e91686109621085292b262662099c06315ce04cc01141fd8b8e53d2099cb49016a2b145a782ad16a2538c5a340b5968a376457a8b4f078a197405a857d0b0a16642d78b471686144436d9483084222ac45688450fd207f205ac93f16a20f9c5a28b4f1692376457a83c529ea22dc45380b480c72b9c0318133084918462be950d100a2bc2099ceef0b0a4bcc7738511026615f477786db1d5e22ac45688450fd20adc21084cf09aa152c0a1899710e5103e1ed86108267085c501406380462b9c031820d15922d8449f8b6b0b2e376457c83b70b0a0f645b485790db63abc74b88a516c648d40998751161e19ec167868911c23be459143d784a2226c416431986464ce4096406395ce409403142ad8ed20554a6286910caa09449ac86c501fe1852031c02300c62b9a05ec65d017a543205ac57d0d7d018e2cd8063016a1d840808f60816b018c05a858525e61444099857d15de1974a8688ab115a21143f48b11056e1b6c21081fd89aa133c0a1854b090e21ca099c69502023e1408982c6816b103c8268b1880c7105c0fe8aed016a04cc2be82a707ea161415680f301fe3be44a980630af60c6419e8af0855b161497981e703fa2bb409982a7055a0f4477c94190a761a24223868f24be04ac9a0806b0e1e24ea099cb03167e) (ReplayFast.packedGroup 6 0x86c2c88c59162614c42d2820f04321c1c5fb85250fb230045ff87f90e0224423fcc5452cd11f661078bf70a4a59a4b5283e30b22163c15b85a7118e108442f886517ca48d43ec83750e9e442c8b891bb057e1c8403f84668e0f163c1e8815f03ee3254645870707a2163c0af81f70ff2104c288854518811fe60588a4715123e2c32e85250ff222ba383c0d90a8d1c0605586910caa1c1c36187010ba132ce2c38ea501b632ca668c52f1bf131662d28ba51dc5304e0498026974b3afc5d24bbd899238e25d2c23f25ba364a589cb13043616945de8e13041e2ff43bc8ba4977b2ef410a820f16922fe496e83d11c0e37f42428e14977b16943bc8ee3174b0f44755858f049f4bc454d80d30fa6109c04882b70c86111c1274b1781ba097a54bc59f152d2c4e2d289770a8e19cc11f8d9325ba19d43bc916504322742587c8b92536539a298c9d5043634c410c8a55041e2ef4a8a85312d4634d458788271a7a008429288c71a5d2c3e4ea821b1a62086452a820f177a54546998d391a6a0f342428d3a94b71dacb2745238a462c2a509c2ef07a2057c54d81850f8527562988c6113aa284c1078a5b1d962e32585c57317e61e0a52dc20f06f20f2452d957b27ca2c1c5e28ba5179e3cfc5df4b07a4f20e7c1bc83c92b9d296e1078a5b19aa2e945838cda94b7083c2c88573078a29045e2852517e6520a520c3790b4a5bac3b883ed2e11284e50992dd0432296c52e8a410a8e58440ae4a418a4a086452d85910a8a2902583c3c925ba121466949d598c214c410d8591041e08645e08a5707a23aac76589d51a8615146684a13841e086450945318a620854583453196162c3c10a8531041e2afa298cf1b0b4a545441392310a62163c58d8b09162642ac29c81930e2205f48674b0f96163c6c10a8b17041e2c3c55f4b11adc64d8a587c3c92a2a2c4458c8485161d2c2e10d8b0a97573afc42c4b67974a0b745e54b0b842a2c2a36ac6d505f52d7e596948116492d7636d8bd896af0b641688cec92531bdc4944b438dfa2a0a598ccf31b852c8636d8b989607050c4774aef9406282c36d869d06c25c22504c14b155d0d9e1b38a0895b703743358e9d17552b0e16b8b9e957b0b3c7e34a098dfa08ba500c03f2705209637f8f1510a620924f8caaf1e2a29f24f4c0dd0cd636445d5427b877a0f8c13d48958b021cdc1de80bf123e543445288af0f221e24a9544e98dba1cc444a8897109a229c27449b393821ff4b0f491f8cba02fcad9950c8fb7024c0e9891e8ebf1dc419f43058ebe0c6a180c1812c010bfe1e08737114e0c1213dc2650cb21cdc18082ff04f61f6a37ac5870de90c0639b952f06020a26adc828893330ef42cb9646932f11647e8496d872e43e24a3c013001e066222cc4591389114e7e9966b08a63f220c8c079032124ee7748d97011d21f62fd887c923b36e48d14909826a4cea47ec077004d23c606a93128abb15741aa48e7992204360868cc491bf12f442894e68a6f14dc0ef408b8b3e1524287407da5e201f4048832280fb032c9788549011601f419148c18d2a106a447c0f91de922261cb888e910308345ee48478a5237da41dc20d184d20e64f087c6906f0b3c62e480d857a0d123f8cc6f05da32023f1c0f308191f6e1698b208fab148434e47c3aba2076a3c5c0ff0f8d0efe682878b077d1e8e28f891c8f3f1bbc4d947618b2e57fa3a8c3f71dc51bc62d181010de11d361b58c6e8deb036c4b646f18d3e513235fd45b06bd1036a73840d23391a7637b947b2aa119f61348d4e88870dd4221464f81fe009a1dfc3bf2bf1162ea2a94b31a0913fe4228d051c1113ae0fb8143297d120e048802688870bbcae94425841a30c2193c0b1153501f607f807c84d70dac4a3422586d63aea0a2c15902c2009a099c86b09d5043616b8c5c80ef09aca6c402399fa02fc5fd400995ce008c0048077021a28041059102821b01dc3b7810d044a0c9c15b84210db6482c35f91bb0cf201444f8410d9c7a01de03b8132816b0b64116407795c2109405a84db056e110c15b946b2846011c05883cd0b0a079c03381450286011c05883cd03ce162c067807716e213fc08640778afa108424185290db6195c26a8841108a48d44558f17299a20143778b3d1656235c46180770ea5162e2c58b7115f618dc16f83c52471162e21084831c72195c580414582862e145b98909028a18dc6a484d3163213fe1f5860904d22d5a269c67f05b22222221d46b0286508c05884db1412230450181450cae282a212c9ff16ea2e1ca1180b1056e2e2432b8482880f164c37b9505253a520a1f0c3e711dd0d0e36e83c11d2d02d605a8132821b280c0868b10864f282c1058ad28463161429d85ae844b280c1058aca82db05b4504413393e6082c55d406d941a00ce1058ad48013008c573800900da00cc15b8ae10ede418c099876f0b3216cc2c28edd07420fa457583cb0ada102c43d867b0d1e08c43298225064d08c614e86c720461902112c4210e96162cad491cd0df22b6a099c76f0b3216cc2c2856d20c62bac1a1887b0cf61a3c099858b15f6197402a4133a79e08c2036cae7004600243b7879e806755e4576400980462b9c004803316e22d9c5c286db00da37645689481114a22ac91a8845299a0adc59e8529084248c426a8151165501b65c28b710db6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e637c873281571644107821504361f640558af5158a2d3c5d2858f168a5a442a240ab84361f6444c821901f22a6c9298553138e2b1c10f8a13174a093c26d869101561954b3e86c2849f086c3ec870101f1087e10c8591043603e43ec88991536494c2a989c7158e2e942d28779049e4b8c10f8cfb0a8a37ea10fc21b11321f642d28ba50432164407c8a9b24a6154c4e38ac70ef2093c33a8a130162057c1e882fd15c20f1410f893713aa2194641948315d34a74a734ae199f2121467f4ac7974a0f445448a87090a2a3449b94fa938f22643ec80f9043608645478a131b9a086c7069253138e1c0420680f30d220942380c2fd126e1c024e3c21b174a08645478e0d0b2216943bc824f1826385244cc7d92ccd206644c922c8fb303e410a859104320f243ec93d928b22064a8a858f11522bac4e3854515c1271e57c8b01090a2bea40cc3c928b2282c4fa89c7161626b23eccc5901f1087e6fe865d0a8a2ef484840f9843e03e45d2821b042a206457a8b4f16a22d1c2c783c50fb21b6c74b4819843e03e45d2821b0b220bf440c8a1315d20f9c563807d0dee1d3c45b88a716622df46464ac781f2087c40c8ae9158e284c2d28775174a086c33a824f12521c4457992031c1633ec32c8e0c95e719d41f3859112521c443a79203116e229c5988b7d1c2a24bc7094ae9843e03e45d2821b0b2238846818e0516b2151240cc21b043216945478a89148e2a441e288c5088625423cfc0af169203f431cc7c729ee009a10fc0f90436083c60085a512222ffc1e282fd0eea087c03e89d31d2d087e2d289110436083c5ff83c510b2087c45b88a70e8e1e0c32995e517f9087ea6693631e2e2f943cf8bf881f303e410f42bf8b1e18e40ae40f9842a086417e85a5160e1a9415f80f915d254542c788a90a7220640c9871126be433c0be8b3f15e62d040fe8b3495d3282cb4489f514063cfc4fd42bf87d60dcc5748fce843f0f2417e85a5057e1a9410f947324623dcc3b842bf879216941bc8c9d1672102c93c92bb073e2ea410782fd13aa01f41f182bf2ba2336c0a18bf111de2fba59cc2fd0b4a327403e89d50792083c3b8941716722ea61078b9896732ea41f18cdb167257a45f84cdb96fa2e8a5d4cbbb16fa2ea264ec37915d2102a609d4e7254254625bec17d10492db61078ba296c705f45f24b3997de1e0c6414ac7958e494a59bcd2b1a25284e1ba8a12962b11bca844aef8db62fa2574d6b10ee929ee3d48a7b280924de2d289371d912a168bb84e3231126fe4df86e488e7149467d431d8e4247f2137c3ef04d2079c18e40f987ce0f7c5a040af84de03e423980cd015d29ee317850a8c5718ac0954a4b8dee321a522c59f08de2c52508c5750ae22b224adcfcb12b6469c64e8fcc85b70b6c6264a05ad2a503a350c6a10a0d1a9603e86a50a611d5e32381f68d4b4f6410a86a50eae136c45485a50a722814a8a923103261c4447e8b3f166e584459a4a058eae086426d88a92d1228141f48aee91fb05f4b4747578b4a08fc5d5821b168a2d1cb088b4e8d4b28441e49459142248c410a820f1422086426d8193140a2aec1f683c92a2a136c45485a50a7223f426d817d0dfa434486793372b861d543ab866f219618f486490c70d4a2ba2502c4db032616945028e8d13f6282c37e85391406433c520c6db266e4a948664a11843608542d2823f0c1e2eac5a28a1109b6169429c8b470a362d3c36d80ab2dfe195490d83f12b3128465a383d1169a12145a747178b8a170438b49938ae615d456948fd967a2cdc59f848516690dc639d85a306e11fe62e9925c80fb1fe403e88fd132629040ae8ecb1421290691896d7079208644c68a3701b208545bd81f716fa2ce45b692950ca62a124c9c993160e28461078b9a93270f24a2c92311031263610a820f1599206610a881915fa2dec59c8f3f16d923f603e87f9042a083c10c8a3711fa26347658b9a931b0f245bc8acd2a2a2db45b1848516f523f610a820f043228dc47e8a41173523f62c885a515fa2b34a8a8b6316f6264c2a248ed890a2db240cc21516f909c635795010e5901f63fc853111fa11e42c78379131a09c4b7593e500fa11e42c78b13041e0a345c5820f0b2252b42a2428d841e2e82138c3c908f2163c1bc9585041e08642a38819142211e42c783790792057c54d80b111da0f2423c858f06f2561410782190a8e206439c83e30ae2292c1468271118e2912525c219147920661f18f1d14a6057c54d8265016220624c6c4790b1e0de42d2898d08f231642c7428d84ca0a34a8648199572206439b828d878a1974146407da5e20afc049809100f923f63fc88fd0432336c6098a4b041e2e5a525d58506f20f240af8b1315422a9c5528a4b078a231453d88ed85de06244764c138432083c9788cf32dd62d2415f80ff01f6304a679d2dd2b0a151c5128a119422288c1e28a1f19e6231450b4cf387920fa40c494172ad6230caa482be99b731641bc8cd38b4a263262cc3ed24f12d26095812901221f1a589d2f102be2a6c06480d30fa6152404881da91fb1fe447e968692bb11bc2cf92a91d2a111424b93cc8907024c241487590ea078a47ed42d0b1d219613282d312ba1e0a146c8a5115a1e443ef82eb29360a323fcc21b0e031c0464747d9842a2d22383c21516c501f603e88fc8e03) (ReplayFast.packedGroup 6 0xb4365877f172208d44dd86cb17421b7494388990cae251445588ad0f0a1e1c5d18b9b051a2e5211ac02d0d961dfc5c88943137600b436583cb05da0f745d0873707821b7494388a511561f441878235172e0374aed829a928726ec4a1802d0d961dfc5e68bbf0dba4a1c1b288ab0f0a5a7ca878bc293771b2c2d289bb0ee2102c1bc8b8e93770fb493c8b8e928700b4365877f079616944a1970c8d97599c10d8591005a3b2c63282b7192a1b2c64649a98c8646f226cc57909b112b628b84ac92531d2c494491f878a247a4d1d3d92c99018e2bc8062932b337460740c5adaa03121c6c6dd07191c1e2c78706930f164c94144598a221162099c5c5026508961da822492b753b497b47fd87b21ff2462cecb142521d610a8a108fb30f349a447c581fe2a5a3bfc3cb25751d862c8876084b3096400446d58a6234da352c2fd0d4901f617e807c869b04fc36a4077819601da063c59f1375006e9fc801a818b0e9c1a64003818e000c062456f8b1a131a0f9c1f3000d1516a6686f92a2d14964f59202851b14bc146404d92b60ada016c04d188e14940168591009a1dfc010856f0dc215144d18e9f19ed15162b7802d0a8a01343bf88270b223a7c696456f805a1514026821f0efe0084413856f19e2231c66f477f841e2e2a2a2c545009a086451345458b2201343bf8545132a34a22a2c545009a00b4a8a83cd189e1214622477f8a8a00b4a8a83cd009a087c6768ce5090a33ba2a2c20f009a2e2a0a9c1532691013610c804d0a8a28d23a3c5910a362c422a2c219056e0134292821f0a8a164474f8a3c8d0f111c04545458b2215bc539932f245a22bc40192ec8a472ae45be8a808507148c83282831fe5148e87f96b322a912e68df9087099a4852239c87503c901367d5804c82a70e64239404d82a600b4abc804d0ae600b429195150a8a12e49434545878a15cc10f830d0e8e12e645788030b22169a146c6370e5a1dfc356404d805a054cabc821f005a01341468591197200b425c8021190912e6370951906ca218c3c2873519960a2631b8ca2809b164402695150971054e01682892a2a054c2c885450d0e2fcc9434687805a0a24a8a854502a6008466786870dc2231c6f24687934632122a2c591005a0a24a8a8153043e00842a28bf3078a5434a418d9e8a8b054c6df88c71afd0a2601682890a8a0ddc0c483e925760e5c1ac86ef0d0e0a3494388a5246a3c5c5b64687805a15141f4828903120ddc95d83b3072e0d64377821f009a083c2eacbd917c60ebca4145458baa15141078b91128a2e8a2a2c20f0a89175610f804d078a083c5ec8be3118a2f4225cc4b91b4d148e2c8820f0a45151661c8c2313522fba291cb9f16162e82239c10128e10a26016821f051211cc2c88523104e00842ea85450c5639a473f89a91bd518ae3158e751bca05f44c3462b8b2215c44d98b111be517562c885451b5e36d46df8b7d1afd148e01684732af20a2410785910a8a16442b88c2b162230e2239c4730b22148c14485450c56175465c462b8a8a33022eac5910a8a00b41e692bb13663212291c289043e164425cc54518e511ce14484790cea087c2398591041e3cb425c86790dc2480225cc545184511ce2c8820f0a8a2f82144c02d043e0a24a8a8473104e008425c85231caa395c4a28ddc8a47148c4e38e4c8a4726cc2ea8de088e700b41449515195200b4a8a821f08e6329c01695151366008463d44738b2254546d28b0b1b4d0a26107821f005a0a24239966d0a46308c60e889906862fa452d8c248a472e6c10f802d051211cc291964f0ed62e8c2eac58d0baa4d8a291c9b32cda2fbc1a195790fb111ceb36820f17c22f645ed83c529061b6c74b88a517c621343b594e72c9e2f42144c20f17322e6c016821f08e626cc5c8837719a6148c5cf86e1077a2e845c68737250e183432c83e304ca22c4404830305a60a22291c6f1172d11ce107859108e62f8225ccd791b3e36845be8da889030fac080862a88e72f645ef852317a901361078be0805b086c10f802d19c233ec23985911d3e3402016c21b005a01342928b30809b086c0168afb158a013423fc219150d00b610d802d168a12e4026c5910a8900b610d8591168a15c459f9667043e169415b8cd10b4e21843f987c5108638346c683bd08421b8433c84cf1356152c0a1848108fe02c414281f903ee0e5c1878dcd03121a1c3ba870b005a01344e44687a3961a1c8834b4584362b1464549b38dc20d944d94b3f843e2b1410d8c8b0ae2164415b92e30b4e21844218d8d1c2a383459cc6e12c512cd634a955a966308645444afb84322a3a57cc65d1f312bd62a6877495e73cdca8649af8f8a210c4d74ae1842e2aaa565c6ef07e21342563c6591cc52b1674c8abd2ccd13663718e272632136255ed12b19651ff61f383e31a991e8e4e087fd0f452236b45888c94070fc41af494d82d607a44a649d5940e2a9a3d1c3650dfa1e8a2e3c5c728cd22561328894938f22646ed4987930e379244cc51b113124de37b86fd17e122661b28e2c877f0bb41df47d9985a30e45f886e306ca1bf440c460d8a261832399c5131d3d0efe1b283be8aeb0b3c5c5424f957a2d9a10fc0ab0ade15c410f824f0aea3afc380c2150432280a2bac0ab043e15bc2ba82151595093e10a8b60843f02ac2b692532cd9)) (q (ReplayFast.packedGroup 6 0x388210cc2fd043208d423f8aad047e39d223fc02d05fa19d403e823f1d0a34b46b98e631d0e508c32d80f529124f9c15b8421207908fe016867513fe502472d8d6d1a4a19e46dc80f501764074a44905e846b086433982fd0cea380c6808af9139e3d4210cc02d0432383473a89ff1cd9086610c821b13fe333a10dc02d198d086601683d305fa386470194191bf24f9c10ac9cf0cf22402107c02d192101f60168ab913fe2ac2016c21b041e00b49ec802d00fa2094b43407d805a08fc2628570805b11fc10a8219046a287c11a807d144a00b41e5854702ba2df495d8a16842b11fc10a8513043208d4016854702ba146c1e5934906c2008447c922f0b1a15cc03e85a710be21844319235114e1e144f88e272c2235d4a834513843200b4917847f046a08542a3815d0b1a15cc03e851b0042169c42f923513e2163c29896112aa22a9a23fc235042a11fc10c802d046a151c0ae807d15222a245be8a77046a00b42a3815d151212f4289922f150e0f4c2c685730e6e163c2d38a6710be21840af8a9b0f1e229c4dc80b10db2565423dc47b0e8111fe10c8a18842b08642b7847f104a01f410a8a0b005a151c556815d0042148a2b7ca23046a183a263c1010b3e1f14237883902511216080941f0f8a43f223fca8f046a15ba1f9c65301ba4a4a15fc46f26e5095e17082dd14a5087e51f82e1199903160f3815f06ea4abc1298f8881570f4c0f388a10d2a09a41f78925250a095c46685d1053901f639d80c508fe0afc10f83cf00fa0fcc3cb82691b2a151c4c2407d857e1a9406285a508fe01f40558703144111fe15f80c50b4a11fc11a8bab0ae111fe15f80c504361694510821f245e0f3c2638afb1662121423f42bf8436193c11a82bf018a085458f464f857e031410d821914cd0b3627a81a30d3e0b322c7c58d0e6515be10a8b4e898f0864546447185c20b7452642bf842a03149fb80c508e20afc17e83c1043608d42a389770b1a15cc97189cf17e61d1215fc2bf0436031411a8afa88e3031401684710ae2169442c84c58dea28c2238c02d018a08fa15fc0c50c9d09663bc817e818b0afc06286f10ae1031612c82bf0a8e0f2c0d1869f08e223446f480c5131d096612c8215005a087c10c89f884b309640cd968684b30afc262825912ca00b212cc58f134a09642b7815c898b0afc2388219005a27ca238c26907961cec2d1898303461a7c08288d108e2314c3ca84c50cda25aa15fc215057e1d1c412854702ba1c0435289a5043215cc2c684c713f11d1e9ec8701857e1c04abc874704321e0c11a922f079628cc2428a348f0708d451d4747843208d451e4701846a4c822c8c74724d50afe016957910ea20944fb802d104a26942b98591043227d44d6878310ca22bc058880325320afc3804875805a4f62412d5150ae11d1ea2e88a4859b03141664707926e24d2365d63b2aad07e6376942503f118ae2a4898b004d183e10a860e8c1b0e5c6cd431f8dee1bf46e741139182040434a8112815708542b882350c1a18aca8a89930d962b5c05580dd063d1b2e3528ad68c5715c411a85a51756086c58f460d846a15c426d860d0d961daca8a862b0c1d1b2e11a85710c1a54544c986cb06863baa365c60d0ae2545411a860f841e2b4a306c5710c1e28c40a182350c9e183410d8b468c9f086c5a7462b85fa169433c88a90a721b7490d4571846a163c10a857116f61c1c3a38b790d9620944c645718d96085411a88c70e8e15c41e6864f10ea18ac5914875846a085412c88750d9518ae5968899165515c6463820f0c5608d410a82590b2215c456094df0155231e10786cb046a085435287470c9e2c8c5968b2b15820f3444cc48516491d1e31595790d9518ae36582350b1e085431587470e0e26345bd8b79104b0f3447647478b4a18ac3b88235042a096436588251e961a943278747165d193e11a821504b216442638aea8c5718ac32748759eee02aa327c2350b1e0854572462b8d96085411a88750c563dec10f893b121a08d410a82590b22146c4638e9f15d518ae10a82350d4a24ec44c862b163a05f4327462b846a0854352893b0b1e4d7c38885a50cf222a429c862b0dba486249dc25916462dac1a18b68913321d436583e92e120d8449d82350d4a085444c890d965e2cb430a8af0913321d436583e92e120d8411a821504b2164428d8899118e1b8474f890c927708d4352821504b21b2c2c780d91152422c0a1893b165e2cb41f08b2492772264463860d0dc2243634e8b88918f2dd41a18b7291332c6c1a18b1890eb083c11a821504b21b2c5698ad515920f9c1a181fd158224347ac86a4904b083c10a88750e8e2b52365c23527ed183e11a860e8c9f163c10a8b25164e2cbc4128b1c8ae3131c5694235841e00b411a852f8616599211ac2b7005a08d456d85712cea537cb6b8691127614bc10d8bc117fe16441f181c10b4e03cc42f88610f72229c103928717a65bfc03e83f116c515c615b802d046a2b6c5cb8ba3043600b42b88b910efe2e4a2b8c5710a5e231a1eec2690d2a0404524830f87de38ba11ac02d0d960f2c187802d0d961dfc11a8c83186a15cc1ee83ed24f22f7c94388af100616447978c0a87bb30d42d28771186e102c4a2837917bd08d6365802d079608d4187c30b01b207dc495812302ae0a3603b864e846b) (q (ReplayFast.packedGroup 6 0x85601682150431041e016810719690a1e0168e08810300b40408d88844b00b46d6410780a6089417f82b3050e316408342b3805a08941598107067e2ac217fc02d14de08fc6be42b3805a0852112c22500a60acc19d802105fd0cee0f3808107a2057c177924906ea51a42e98303a4ba2a6a17fc02d19fa2a2c6c482d104ca1b6ca5442b380a6008410c8443010108960168053044a28e411f8448855f00b46374287842e08b6016836714fd089601683f118de0f4c0af82ef06ea26e4b2d835724a251bc9e94107805a2a2c11f8dc8810300b410b8a6e80fb5b1432c86571a15014e0298217020e161403e805301020f641b586dd0b2a0f0411284ad1d2e4d8c2be88bf154220549178a5d133a2932112c36b07ee2abc1c392690286275c9314107810201f402983c10dba02d610b81068103020410b80528103020449f80530102161403e83d90dba0dac05a8aab152a147c31b87350f0a29744088224816b0dac1fb838724d2050c4eb8672810301f40298217005a0fdc554836b136608bc5658a7e80a702d40408e3d00a5081e37b8b42816b01f40298081016a081c2ca82fd139e08b46a28cfb01ea0b4413292571bf6548c895897b1c1d08b617e807d139e014c04080b5040e0f042bc893f045a3a5c4ca422d85fa144a103ca890af20d0c49f8a90816b0204029807d245e02d46fd857d068624fc70740b580fa14c4040c053010200b417e807d0cf236e41e083cd09b608b40108287016a5164388817d040d0a1e0168d5f16a6378a05ac579050e00b405a840d1a8102d6abc847f016a146a143c02d01ea55e41a18d6e845b55e40834207822a046c08e906120420cec7f4417d805a379a083c02d15522acc2bc8e96816b0f8c1e0873702fa0bb437f919d1ba21eec3df87bd0ef61f9c3fd82af06810206016807d07821b740408e1b1d2e15e47044081805a01f40408e09005a2a2c36e8d4719fa0b4413292571bfe161c1f180f50b2a15e428b840d1b920fc405a87bb0fca081c159816f0496148c2c381fb072e25b41aa86ef06c2206205ac5170af212f413286dd07821cdc3ee884305fe58944da9265099e194c1818469083e58741434081805a01f40298e0907a6148c0fd85c303ed014e029810700fa02d4a3589ff0286151c29b807d28d6050c4ff822d06e20f9c0408cd529ea4a0461f4081897a020229bc53700f9151e6b883e11ac114de9178371a8d6050c4ff83c1045a15c42b98d56845b0e1c6b240b598aa014e1b881070a6e27fca1183e301ea165403e856f00a615c47398d1705a209940fe822d1c9619ec2cd959681032274305405380fa15bca3581570286508c05889ff016a038402983870102346c13286dd2b7502d6a35814301ea16541e083870a8e19fcb2380b51a160e442e7456f93fe0f04917856f0ae239cc72585738dba15f474b45718a4651aa2b7c5c900a6508c917946b028602c41e083870102151e16c89ff1c9e48e431b8e348a83196432b8cf88a6f0dc4083807d05fa273c33c85370ce6453229bc3c1245e14c47058dfb05b248e431b8df48a6316141e981fb0a47050c1c34371820e01f41b88a5728d627fc52e814307c2298a1b8c10700fa0dc4a11946b13fe02c40a185950a4648bc1e0838715562abc46d8a4c8a470f041c38aab155e591c5504371820e01f45448579151a16144028387115a050c3ef887303f602c41e98673148e09944184107805a3174060802d14b2041c07a8370870f12f428b860a86e301f43bc85bf07da0e1c1e682fd09b6079c01085230b0e4a641b890e3069a055c1d887f90635148e01682fd00fa1de433c83cd0dba502415a8675114a22ac82f87b9108a4ee4a44919d0ada422c6f1814324c90e1e1f18595245e0ad445288ab0f7221148ce820702de0e1c28dc02d19010e1e01684db06ee14dc0a18cb50a2e018a15ac02d100a389c2be8e4880fb28f410b807c842b085c558411f842e030203ec11f00fa38f410d40d1805a3172060c02d147101f6630811f00fa030494c80b1245e085407a807d07ca047c060912b0b0e438c0ab929901a2009c02980b1245e1ce49b188b7117222ec45e87fb0fce1f044e08c9b02de02046418d2907d20ddc1688c572c4908562c9874b05fa2ab455a8a511d8a0ef416988b7265e145c10a42678d9e0c6a115c44f056d08562e783870d39030608f807d043651ac0a180c11ac622cc6ae40c1842a01f408f821b28d6050c1e680f50182505c1158e712c163792060c21501ea01f408f821b28d6055ca1180b10b0a0f340f3826727c24ee405480c11ce23464726865b0a81030617e867909b61bdc28b86e120c23b5c82a8af70181099ea358143284602c42e4805304560204738422b87ca1b845868577195d085603e811f043651ac0a18aad11662a920bcc02d1969047e03e8593023e44ac91782191a02352c1328a8f05a203d44bd411f85fa00b470c8e031c1a37e447d8214810303d433f8dd101ea0f9c2c98d530cfe0b6445d88bd016a0adc3d287e70f0e1f041158267023e0ad4359820701024eac0bc8762843300b470c407d8432333c03e8021067d0866016821905fa38647109523245e19cc289c9cf12dd0cfe01689ff1ada39b46f6823f81ea103211ac02d067d08660168219046a55e411f447f805a332211fce3d1d0908d60168e19127e) (ReplayFast.packedGroup 6 0x9a4495805302ba079c29a81d7059a019c0fd87710762154c11c82fb003255d44e68b34847317142e68e46809b014c0ae804d0a6a17240c3822d0b0a48bc2cc85b10ede24ac20a84bb088e109ca3581430472095e12b8cb90dba31aa12bc6db0dc231ca11cc6430cf20adc12b8637199632dc11c8c7084af47848e3844d241d08e6294860a809b08b4495827d067e0bfc0108645048e0134029815d013208e40ab818303b90136016822d00a6057417f922f004209f4322833f1b7224ac213825721da061c22384150aa2438c0e9804c84af00b43778257056e14a465a423987a608e4472829a86e300b43af433f805a09f4377822d0a220b340108db904ae0d8466496270b2e54ea12bc02d00425c241ea8cc9190231bc2cb8256859b00b4166433d823a04547c9427d845a24ac029815d07a60cf413e8157067e239411c929713920724a4f932a867f0cf4029949902b90cf619f822d05fe008449583d301320dc41b081d703f607dc2b69375067a413c01692b519910cf60168a6f14be2ac4559833d14fd0dc6016833f045a24ac029815d01325c241cf862b019e4bf451c433f845a014c0ae892b245e0cfa1a7c18703aa01bc0fd85510bc50d0635e8d58867f00b400b85110d0e15448718143198e32ac6378cb5193e108426c43138402437217fc02d045a0b36b6b86791b7200b479c864323f10ace4aa8f1684fb0d3c1e981fb03ee26dc4e4423fa1520804818422d8f32087e2c2821580a6525c0ae40c58dce19a49d440b5805a50ba029c21f016a014c1e88379269102d601680c5043e38c410a80b525ba110c10b82871bfe33f44a886db15d23d3a05ac21f1c62085406284430169031610f8e3107a2014c26d81e704d2031410a80b5045a26440be87110eea4832116c02d09ad087e029822d043e08fc1f5946b26d6075cb84423f845a087c4ff807d047e30f46398c750c2a31a211fc053045a087ca35860903ae4d9210fc21f042e01f4515421f80fa31920fcc6f71b7d02ae0558695020a38ba03ec1f900a608b4a35814313fe01f410f83c10dba0e1c63e82ed06ca0e4c4e0421f843e4d8c45c87fb1382321210fcdf3136639d203ed46b02ae050c4ff86970c760ddc10f873707821b741c38cbb26c60f9c45b87f3114e4bec03e895929fe0bac189877b04fa311a10fcccf19724d8c45c8785116e210c1f386f70dc2145c58684d50e5a255c2278ca283f3087c0fc8595047e12b4166423f80a608b41588217147d087e64a821f068615e4646421f83f208b402982b1192d07e611f821f03f20dac15989b312ce0bfa159c595042e2a0c2568a7c847f07e410f823e84af0d94a9d423f847e0d944d989671c1d08fe6e78dc519061b842308dc0843f07e412b823f042e087c570840f156d087e0fc82570dba08fc10b83d906d6087c7908a35081e294a11fc1f904ae273c11f8e0b1c3e15e41a1423f847e325a12bc2b303f2165412b8ae1095a085c55b43118dc2145c90d81d72345095e159821f03f2095c23889a105ff085c55742578566087c1ec859506d60ed40fc86e10a2e12b412b83fd10221e1439a86371949087e0fc805307de08b42c281e707a609a40fd8143059a1b8410f82eb07621dcc4c042cd842e28d210fc3d90b2a0dac1da86e1095a0c443f9880f043e0ff2159ce1d191a07e43708e21047f118415b41f9859a324c17f86dd056608b42c280530cf208fc62082df187e22ac3c28c8d03f20e1c28b90e7060e1cd431b8c888677165439b85790d010bfe64a82cd842e0ace1598a2f147a289c1ec8c3b14750ace1168053047f136c0f383d30b920d3c4c78019059908b60168c6f045a00b465a89b3089108b6010879881eb00b46254081842e083a029c053010238c407a822d28d627fc69a81431a7a0f9c4778d3a845b014c0408e3101ea34c410b8a5481eb02047188053045a51ac4ff8143047e0acca35814313fe38c401082ff07ca53d447788bd1af61f0407a919c856729d453683e311dd08fe0298081045a0acc0108e311afe08fc6d742ff9b6208fc6c0422d8102014c11682ff0676085c2c28e311b1e0f8ca7a88b7114e0cfc670958f1b090cfe1e981fb1606361219dc0811c62014c5338a75081e29b217fc08100a60acc10b8e311b190ace0408e3100a629ca116c22d042e0acc11680811c62014c17f8d832a4648bc5ab851285ff38c417f883319c10bfe2be8e310b0a0f4c0fd89cf1b0a050c0aa92651b16211432b88ab0e810ace11680811c62014c10b8d8c845b02042ce8e3100a629cc53383bb045a290c1598a6b2a4644ac5388a690cb218dc48782cf0162286c3ee888b12161aba159c0811c62014c53983bb045a290c2be80bd2a1a02c44558873108a050c997926514d908b60408e3100a629cc2c283d3245e07ec535932f14da050c2be874500c7145c98c8062820f55943a24081805a014c04086d514be00b46b68d5f0db6145c39b92530ada4b746ad8a9b0162165410b8d470042350446f94e7109e5654453847a816b00b4545822d15510206016810707c6020405a8e6f1552378ca7a80f50c2102d60408107016a00b407a840d190102d60168a7f15662c3ca6640818042014c159808107a2057c177837513721b64029808102be0f44083965b05fe0eec05a42ff805a1dd470d8a8b0dee4cd48b642b38042)))) (q (q (ReplayFast.packedGroup 6 0x6c0ea858909fa5aa2045c07701ba041c56d82710122024c241808b0b8a17342e982f90c7e043414a8549124e006c43592a5107220943b89224852b11bc03b82710906022c261873d01ba4f5456d8107021a15ac04882f9024e174c2e68abd28364d6415683cb0bae100a086c5c50126153c14a408b821a09c404980dd0b82022c14ad3f1257905861cb9558811709c404981070b82091c04880dd157a11bc03b855101160ab41e5829b074e0e842018127839a1f6a045c4450116189caad410d8cca210a083c0dd025a01dc06e812901fe040409383cf27aa2af4237809309062b6c42187ab25e2194c29394d109324b342a8856d0cf64934a3b81cf03024d2ca9b832d052a1b6408683ed0a2a041c0b091e908f627b48e7447b8a4616c436f847a821b0fd4107875d0219149e03b80dd025203fc24192f12836173409380930f560f3c237889109321544a3b934b28d1041e3c185950f1e041c3bd45158ebe1ccc39d85710e7e0f1c29341618a2a148c2d8847b0f7a041e1e38106821b0434894412780ee05840ac8483051a049a42fc85f043121861ec83bb2991217e10687de909f1b6c0bc48478122120c978889a9087037424d93df162d0976048825c805b00b4af847f1805a1fc2086c02d021920ee01688e6906f00b441b4009805a0022011c02d004520e60168f38906300b4a134825805a36e2411c02d2c4d20560169408902300b4ac0480f805a50fa401c02d28891fee0168e008ff300b466c47f3805a278a3f3c02d1d011f960168e5a8fbf00b461847dd805a2fb23e6c02d1af91efe0168dde8f7b00b46e947a5805a37223cec02d1bdd1e5e0168e488f2b00b45b7478f805a378a3c1c02d1cd91dee0168e6e8ec700b468e475f805a309a3a6c02d1ca11d1e0168e108e7f00b473b473b805a39e2399c02d1cf51c8e0168b4a8e4300b46ff4703805a33aa380c02d1b451bfe0168b288deb00b46d946e7805a3622367c02d1b751ace0168b768d5f00b459d46a5805a2e0a34ec02d16fd1a1e0168ace8d0300b45c04673805a33d2336c02d1a49193e0168d0e8c2b00b467e460f805a348a305c02d1a29178e0168ae68b9f00b465e45c9805a2ed22e1c02d17f516fe0168c328b6300b460445a7805a30522d2c02d17b916560168c1e8b1f00b4655458d805a33122b9c02d193d15c60168d668adf00b46b54547805a351a29bc02d1cb114c60168c2e8a5300b47354523805a38fa289c02d1c3513fe0168e8289af00b472e44bb805a3a12256c02d1a4d11ee0168e40886b1c9c390843488e340b410090a688c3003c00c96f688b3084c5fe444f8ee651ac3b8444d814a0484b02444b84263252224c5f30f390ff639e873f04510f961ca930e876f01bca0d4393805a37bc1b28dba867b0cf41c943b5805a2f221b3c4a527b90d0e2c29192855b00b400e8bfb1c2200b46c48e1924d613fc455427181ba04b200ec44d0ea2083400e82ad068609c41ec8c3b174109c6106859d05ba2f6428b8bd517c218dc32c86db2b1e0d9c45588ad17a21e143c383f104e10d0e00e82ad0686083416e89a117450d0e1068b8e855b00741a1820d055a0ed461a94c502aa14442b6844b1846303459c88410f6a27044838bee876b0ab45cf836b05621da4a6281550a2215b4402887f11621bbc37e88151e0a26745df4343803a0d0c156820d076a30e42ca89a1095a0b3c0898bc48687083400e82ad06860ed61fe8c3686870edc1ec8343076a044c5e743b586d60b3c9348c24868716541ec86dd06d61bdc74b953b0ada2a4a156c2ad076a08345ef87690cf22f6436d920a855b0ed410683b717c61bdc2ea401d87ca0ab400e8343089e08346168bb307b2112416b94df178d11261b5926918390f9610683e5174110960168b9c87cb083400e82ad056e1b741b5851f0c6e1cd444b88a71c4e2e62156c34307ca00b441d820d185a0ab461443e5805a0f9421283e50686083461a82ad18710f9600e834307c91056049844287cb083401683e5185e2ed4619802d13d24ffc40288a50f6a27045f683f109a21bbc604851f10fd0f9633c86dd07ca2eec5db876924150f961b583d907ca537c1568c2117962b0c93443e5986e309456d85790a2e0e1c7578c1b1156211459c89de803b00741dac20d17c10076224802d110208345d383bb17b21b6c2bc9483067622ac2348845097a145c267841f003a2f5c2108bd4803b160c00e434386860f941da8415089f08346154415876a08343a586a30ee610544529235005a309c3e68bc718064e5c0808f9a882b389c60e43b586d60ed41ed86f70b262684a7a84ad116e22e44538785082a083461144158dba1d0c355872e86870d0c1f2c4490e961bdc1068be1077617521a1c3e5082a0d0c226c20d17350d0e4f48593095a08346118c110afa0d0a20ac41507fb164c25683fc889308345ed4443864604b220ac20d18510ff61068c2087cb165c1fe820d07c90ff61068bb087cb12b45d943d5859a0ada19fc02d19d658cc692419f867e067a1c9cfad022240a20cfc19f1e3e465c3919222867f1b644118f1f24221ca48cc42ff847209f217dc02d108e3822166c99708b25a0c4e2427d805a19e448e4239805a1d34648404d845a24ac029815d07a6013413483eb0042158c6a880cf0a923b34116804d062a182401083d307d6) (q (ReplayFast.packedGroup 6 0x2e2a168c2d101e91cf639c8737097509f63ba827c83c31944213804503c11bee14d95ef07c91bce1e786f304bd08ee1e788f104761bce732829a88bf0b4c36e916288a7114cb35845f08aa4742371c213139d1b7e1c186de86df0dbc4e546df927a250234ec9bd056d1a2e223853a851b1f24745412590b255a41e780d903ee056c14681248cfb266c307c6fd1495116610484588adf4f74a5d4537842615ba092c537024915be1048bf48a6f0f3c03b8f3b03ee191c037882c859b0adc32182cc8a6302f4733452987b20f8c2a344ff8aa643ca236c01d139d11ae2a98fa488472724a4b43878b065764a70433b8a6a08ba188c20b173d08be5fe80bd185105ee1098008817b05ec05e820d04262b4205ec19b041a02f20fec517097a3c320bdc1ed042602f605e817b170a30d47188c711ce219e472181fd157a397a0fec6e108f226220bdcb9f017a051c6ec8c7106d60f6465b9269081e08bc3778c4d059e33340d18c5e828f38c475f8008817b0f641fb85310d3a1de43f3814725ba2a6c76585370162183c0fe80bd09fe4ac42b741478fce0eec1fb87790fe631c41b586dd0a5209f433c84bd0a2e0e1c11785791d5e051c19d831124361bcc37d88ab14620744422853721be133c236846b02f6108a331c4c102d10b5e331861505ae1fe2332c77127ad198e16982dd0a8d189e3bb86268cbf012c87a463f85a603d2313c83b22cd1846ae881e48baf24a418f8e168b931dcc2da45b9a4ce27ba274c5930dee148427445b78db615e4b4c45b1824211ca2d3c17526c6214c4c345898dba1b6c673457384161f7a2b8c2110bc50cae2fd832a8abf082c2e445278416169a291c46f0b36216c2a184b48a2b160c47b8f5a89fb58ec44d885a89474ee44ac807511d11196290846488431704ad843f98b06542a1d6ca07016e306a162cb37055b0ab432d8ac6855b3c9473040fd975e196460c4073976e3cb460b402b80e607a41cd81e707d600ac46a80fd0fea001420180470f8e00247458ee12b120dcc499402b83d200ac6f4891727a905c64998ad8805700ac039839b03ce58ec0b884991d12000451d8a270cb228f20b8c1e70b6d01ce2108377075a0fac15682c527c601cc3d4865f0c4a00140258171056d0ab61cd80010ca6128c2108379075a12ac15b82ad0c8620e40b88f2726660a74784828101e90ab621084a306ee0de42af83f903ce0ab2251c3ad07d60adc25184fd09560b1227ec10508420e6c24c8643056e05c40f481eb004e012c00241719d7207640b844a388420e6c24c864306ee07a40f580730f52009c002804b103512663b7947288430e6c9a4402b800a00ac210447b8182115e105842488430eb41cd80010ca63cac14e8f0a86530eac1298328882b1be43bd43dda8821d021c9c041007e422a199cfd7034a42fa17fc803041d0be6177805302be0f44ae98a9b24a605746bb965b0aa2153c0c488e50a1e01bc0ed426d8336203a0c3c1750bc5060e10780f505ba1632083c5f70bfa1b1a014c0290b724e4200dc52f00363b8a045c88511361562012c779102209f200dc07704da006c0c385490306105200dc26d07960094201839f00ee006c493848303b5006e045852f00ee09b401285890796100c1d08eb707da102c3b8859f074a1dfc00d812b025a03fc06a8145129a12941a082b70666146c1b282ae8037009413683cb0806167c1d283a30a5e022c03b80910906041c0ea868b2a72111400d426d8efe146c04580250796100c1f6877f02fa1c448c4839f0a5e01dc1b282f9025603cc07f83650ec209b41c986f50c22519a136c1450b9e086c212826d08fd0be624185cf0436109423f82af02b209b69ff83c7294a3a5a012c0250a5e09b43bf83792af20ab2136c52f1dc5031e92893ac804b0094063826d29be19f43b88235003a170c3a38c950dce49fc28942c384d2040498f82c307de0dea136c02505f21dfc13642f98ef220ec05a426d856e173c2c682af0f46146a063cecb06f23b8a012c025030e07340c18442818b3ac415b4025818a0d84045812d0256036407f8443116a4bc426080250a22075c49388250b120eac06386ef01b21094a9e821a804b031409580ff004a110c26088b5025a036404581dd2d520be42228e8e821b019c4f04025818a022c03b812d0256035406c80ff004e22d497884c104da009417c827127be162408642f98982075c2c4845684e313044938dab072e0a72136c0c5025604b406a807701fe009c21b84c125e222d406c808b0c860adc16681d7124e16241d5810d821a031a062c59f011601dc04880930906021c0ec92f10982249c6bb8dab2d5214241cb82f9088a3adc08685d11ab25b74360401b80ee120c049854909820244138801b124e35dc6d58397073e0be420180c5104a0bfa00dc0770906024c2a4808b0616162413883dd04ba130404888b50036075409b96a904da00942b584a30d861b04a09882508f60e541e5842088f70d041d0840308430d5417fc811230d09b603b848301261524260830b0cd2198c435826d055b109410d82af0a36578423f427180ee120c32180930a9209c40ea89271aee20e433c8825072e0e7c8cb840310210a5657a82fe84e3022c03b80930a92109c24184c10a1204362c6821b055e163c2b981790cae108437191b3236e1b348d041078982) (ReplayFast.packedGroup 6 0xd3e109820e8603229c39f42cb8596006c23d42cb803624ac18083cb009a014c0af8a9b24a600841bc815d019e154c9788549004e24c40ed834f00d2596c179935d05950c06180834b80360302186d49f07c90c0608484572dd6013217cc3c91f7905a60b48c708047008c39042f78e0a0bdc22042c587760f1430a42c38fba1be42df42bd882a1e3a159c21101810a261ba82f8838b09a40a941278122049a0d4c3eb08120e640a9c037090105363708c22806f054c3c08036829317144b9403782a605240d4814d006e1ebc3778ccd196e0acc66541698dba0c020a4c03724620d24161837706c2054c0d48169029a00dc37781491716071436e953d0a2216d43b7820916010526186814d05121b741bb81a902d2002415e8cad02922e7a15ec14d05121b741b0815302d200dc377876f0b6a1444a9e88190afa2e5a144c15303520ddc14441c586ee0a240a941a9861a06a40a981c508160af40e28609035205a40a680370dde2e846578c4f1e2e22dc3d99457197107160d4816906ee071400441a982d206a418682c506ee00241048ba2858b0c340d4814d0dba18240a686a3058a4bec457878902d22e8c6288cb128ae32ea0d4c1a9061b054c01b81010b36507c9b5803b0dd106a601b9231035218241a482c28353053436e80370dde206c1d792fa829305244b04169829a0fac01b86ef2a2a0084b848f7b00120d840d481690782528c65d8f17078222dc4538b33187e31120b4c1690353054c1f5970906c20084a8a80090d2e053401b86ef195a06a466543018dc239c20d4c3c10dba15f43a288a5115648d43c287310a22148478b8aa30b3239f20a6d23118e648c40d48c71029a054c01b830113fe1db43858e230b3a2e2cb27840b102e2f6c32c8ac1069619d40ba90da860348c401b86ef060254547bd8c7518d2237461e4301829a48c45c741a9829a054c01b86ef2462126434b8693076617545f0414d806e06a41bb86ef24620534180830d1e2e22dc453820916bd0c361e183610dde36fc59794a31b610c060d4837702a61db42ce8817044b0824004414d83520ddc918814d04d20824578414d806e06a41a4814c8353054c01b86ef2462182420587af0eda06a46778cf11e2e22dc4538589054906a663a8c710dde3c5c3cd8c7282a70c0410d81a92462169401b86ef02a61b3c78b88b7114e5204112430182a611fc10d81a9006e1bbc78b88b7114e389c2ca80370dde3c5c45b88a724d6086a0d4c1a9006e0facb84834911810aee381950d0e0106a60a9923106e1054e0a983eb255a593c4d14153806e1d540a983490835054e01b875502a505361f594f0806f00dc0a6821a806f00dc1bb814d03520a220fcc1f91b690a265758ccb0d2e07161048ba0835305340b4d2310d46190c33c8c73051232e437091f8829b00dc0a6816906ee07b44d14169806e05341bb82090351053601b837724620fbc0a6889f06021dbc0b48b9f057607145d142bb916e229c15d8b8b171e1b74b038e2725f60fcc60842bb987e563c5ec41c5980619ec447810106ae4acc7b141a986ae00220b4c14d06021dbc01b8401113e0ddc1b092311ef6508ca8a844f0cea034c0048143061a31c465686dd0afa20146eb88ab05d61ec4422848507de19e49bb81691f0e43641af8cc30352069415d81c524291216656865d1a2e26ac683430daa2a3dec40d830d0dba0534180876f2a2a3dec33a92310cf248020e2c1430a2219e40e2820120bd0c360a683010ede00dc44f844f24620c34452923518ea300c33d81010c9e04aa186c1012462053418080371ef654543b7830d0cea480c44f84e90dee1494227814306ee00240f38401025601fc242864fa4820b1a292c5110e362a8c3a18599078a33a2274cda92a1a33c2242c67b06c2300c45c87b1038a05bc10086bf1daa20321abc101090a216ca0f84631eb90c060a6889f006e0ddc1b092311e962e8c5c786dd060216640b38679102e424c499800886032aec5cd817509d1090612086ed008604b2160c919013505360a68f4b084905360a686a303461dc20a6c58d006e0ddc0a681871f0a173a0a6c03706ee48c416080f3060254540048357029a209433c85190a7243320a6c3772a2a0024918812b1ea6209433c85190a724224157814d02f10d5e01b83771f090c0601b840128b20ddc1b092310d0e16942df84e91f0a1d7a160c0370802516491882c10b4a16fc64d87bb114e389c2ca42c19ef6545423f882519361eec45382c10e06588c32742c18b1e3d3c45287b9193500de01b8152857b1db46674037881600dc15e83ef2e124d241cb839b073a0d5c1ac82c10a4a02bc41689a30fda0c042418122905b04a43e3813d0fe7160c23796028a4b0fbc9a4839706ae0b041e587e70fe61dbc29287f98ff2206cb5e8cae9037196432b8c448ff332b4626865d199514961f797092462166c09581291ec600fc05484b11d5219e429247f3a6920f2c91883ef2e12086c07a8425055e163c3db8178857b0fbca5a4037857a00da3f3c6b90ce91afe1f786be8fbf084c10c47db821208b45b243ad84ea0eb44ea47c98c463282111c67904464cbc8c342238cf2461c11189ce8f7b4d649cb4451a2e245dc2288fb48f4714fc4ad91908ec31dd441294fc8e83199c53284968e7f209415240bb8296089205cc0b90176))) (q (ReplayFast.packedGroup 6 0xa1a011c6150e42197401183270515008e30a87210046439222ec6db19290ade4d382b708ba20ba1c2cbf7134e2ffc4e985790a22136c25e853b099e2104422923511560e14600872f17ee15e44e984bd099e210491a884511560e1460085c30ed21cd432b8bfc870b53d41c287448e5f170c39785110a6a2fdc5fc89a70aee12f45ff87350ca6195c5fe93970d224d6441a82508e6b2fdc4e99563099d1cbe2da85c2867f14d43ef41278f6a076419f8127180a0de40e9946b06ee0d8412b872f199e2e8c63a8c870b0252fc0a88cba8e5f1d942cb8f711722318c642926b0dba22ac3c2872f0e6a1be47a18c7c8f6b076419f8127180a1ed41bc81d328d60ddc6388c83173e332caf08ccc8f9f1d9451d46fb87421bea3dac127067e076463c44319f6210c23d8c59707ce0834a298c948b7f082c2df460785ca088426f45dda0ea07bc80043b397ee085c50f4127824e0ecc265c4cb141e085c5c944cb84164c321ebc76507ae2e7a233c46704160834b2f446788ce085c4e98c9488cf16fc36d8a22877b273c10b932e8767119c093833f039a07640e980910766132c6aa83bd0906137423693090cf215568eb91b71e9a47ba299c22b236d137644d84dc89970ecc19f81cd09960dec38583da8997119c19f81d30126109c1d981cd03b2525c2da8d5507b60ef43e7867906f61dcc2418bad118203ec03b825125d6132c2ee87e70c0d0ece19f81cd03b20ecc29992f1090616d41ed875509bb03ec43344b98eca08bc1ebc20d09710ece19f81cd03b20ecc1eb44b98eca324a150c3cf05410f5e04883d687670dd40498467024e0cfc0e681d903a6109c978848303d64bcc2da80fb00ee0f6c2e485550ada09443228f732b5219ec9ae87e7048a0fd417994bd07620ecc25c820d1dfe2e2c26e865d174112e664a8c8b1882323432e8f430971093e106824e8a67024419f81cd03b20f5e9798d5528ee120c07d83d688cf0cfc0ec936a877b51dc7f8837a8727082c5c94127867e08b40e9858503f60e5c43981d901923554093430d87420e54186433f80fa0ddc08f879886170524876411f80fa0ddc1ba81d903a60abc107821b023e173c3ef845502f20c2c51884bd01ea163c4d387b0823f2bd40bf81791e861d82075c2cb067d01f60e6807d041e0dec08f809101d6494c54d87d30aa251da075cee300fb0ef4060845706f20abc165851b039a07640e981e7079a422c1c9807d21c6086c0ae85550ada161c4e495df103a03acab0847f014e2a621dec379055e0764049821b0dba0ef42129515084e163c33c8179134e3d0c8e043bd843616041bc82af0dba1cdc04882cb01ea0ef43f8851b039a076491688a50f6a0f7c4e095df0f22173c23f826304ca29ec1f694f101a10ade23382b688b7116c15b451f8a660ada22ac51f056d10ee22a82b6884710ec15b43ad940e0eb21edc535084507f61ed81fc88c30f4c230480b84d241aa3a0c59f0e810a2646282888b734f9c2dc475787a21d5a3efc3f700391c6e0cd871a8fbb048450044498396242217ec6b7089101f617e807c8f77042411641338ba604ca194c39d06511ec62bb8af284f70b4c13d4699839e24b21fec3fd0d311e6e0ce81b321491df62c28873008220fa3afc5f7123507d637387a5050e07d42e14743a45e0022340c83701e918de3ef86808a5714ac15b4111a09204447e945bf943e083454445a594ee083450b4573944a0834548455f84162ff226fc20b17e913765d1805517410d8e0388a9c858708243ee85a505860d8c2df435186a2137c26e90a289c342741a884e12281149e13483cb07d60ec2251c1e90fe5020e04182b688bb15dc4d743b5876a1a8c004846f26d648bca1180db28d6011c2c283cd13fe079c03387f3027214ec4ac88d309460414ae3937d27e2542a1dac45d076a00249178e3d16022e14a6688b7114e563c5b8445d93fe2bb21dac55f0a4e0024a1180db28d6011c2c281e726d611bc033845d13f614ec1da88d3148a2c222afc00913fe11745a045279c7a002422e8b3c876b0adc31b84d281030ed404083792e120ed41e88a9b02be02041bc9608876b2d941bc855f0a4e0ed441985728233449408c8fb4875b0eb4689473f8d3a12ac36247318c461c7e1b3941a88a30adc49e8383013e114238dc1e70e0b4d4c109870184122862376cc8d1726054463242c180d60b020f2c1e5037a002235fc0130032026a349c6310c4a1a72343c451056d099e254836704cd199e254866386ce52ea298c5311c15193e7ce877c8bab0d9c29d408b811605022cac1390a4b12a4290c6430d391456048934687e70adc1f9941d14c113f636d86dd1b6113a61038a368933166c58a44978cce125c1fe962c890b366424b448192b614fc33c8167104a00b4844411982323fea207ca3f146a28f42078a2e86df0dbcaaa447b93b2276a229c453056d041e08393f0876b5ac41da445d80ce4dac29d84418b320fa41e6880b28d6161c0f3846f0fe62784469866312b20dcc9d7441b88de166c34f81a311d212d40828eec882b14549e684fd1eb9102620a9225081248aa20ac4150e321c9490e4415a44e1c6c90944098e3e486a1f9cf9720e2117483e43c18172304405b8d0a875f084c51740bb8d9e1dec0a885be805b00b434386ff02a21e52016c02d017616921ccd3df2785) (q (ReplayFast.packedGroup 6 0x80429f41858396061443947d79e8e3f523d0c6f729ea51e43964701841a2e820a6c14d17c109862cc87a904c25b7a330c3d51e6a114a32dd5c5065e4944320414580ea03ec2528145004e055c4a6454183ca19441ea42e185c2198207ed1851ff501ce0398b8b0cb603f2219cc950a8233fc32c8af9195910c621884328a7f47ac8e9966f217906e602f858502ce00240dc81b120f506e60dc845b05c641c4280907c88e347cc8dd845b1fb90aa61ca92d0849b4d4c38041e18412084c5fb40f7ab8a1902050d3e7261204b202fd23100be14fc20b405f9116160c29f854f0aa20cd429a837525e2062477e850703c222640f184831efa16d4050807701f6050c02f93e50ee5017e433886f0212160c2a9854f0f5e5424774889d00be03dc1fd8c9517263104645856312c103de238902b1dbe40ba02fc201212e0aa402f80f70f421f5c126489da13e08048134899911614d40c485510a9e0dd428381e31efa01bc97047b1841608342df87b11521225eb7487ad11ad222e29f92311dc514fe2c29231051214fa440cf291f7521fe14389a70e4114fe2a6877512b614fc8f9487b8d02083a12ac3ef0202230434a8ef504aa09443a9487584121092432c675102a4592421c5151086007c07d8b489087051442181810fda120c096484386ea0bbc3e183950ab920868c19171045645da3eac6dd0fa90ace15985e2805b19e40168167104a41b240fc679005a059c844481ba276450c7948fae8ed73f7479491da8e631dac9eb40e7803e004c07344c580ea1cc224cc5e30012160c04e83b5103505b6b508f0a817b00242c680bd006621245a680092702083451d84c515a102f605e8a3b270202f42c683b502d902f65b880bd0b1a12646389231167a2e141da8ad10d4b5854a4044998b1a02f41da8ad116e20544004858d017a2e141da8ad124d622bc3c48581078e160c0f880b106ad02f63a580090b1a2d342c18773017a540c5bc406d84d20fbc4108ec6806700cc5a886a500da2c1424c8dd912f112660368b050066207a036cb8900662d441ec86a500da2e1c1068ad5042e28340a38c3b165d01b60198b51220a2e245ba857900662d441ec86a500da2c6c16788e1165e08340a38ad480db1a9424c8008806700cc58d806d0d4a166c1da8ad50012205c5c4876f0b02210c5c3486384ca0b4c4af484380121a942c18b750db60d5c05880dd10850d5e95e8d09262a04b2019c0090d4a00cc1ab8a0c80671a941da803280db1a941da806c90872f9c582481f801248bc77743938422085c56e87bb0725128e0b9851a85b70c1c840404985b6128c40f8049070121065fb89a717e9207e08e8fb48ac7117464644c38c8a1902251c04906dd07fe29581fe85b70424024809e859b04547c8404983ba1eec39a80490236401c7a18840843f401c7c682e3201107fe4d38fc08093087c084807d03ba1eec0ff957701da4d3c025804926861cd41ea95e30b6a1cd41ea82db0d7a0b3216dc735103e1a5416641ff8212087c9a181dd00fa1cd42c181ff01c6012c16d950b1d821af41ea41ff8212087c9a1807d0e6a07fc03a8ec111d221bc22941ff8b064d0c0529375004e019c52284a30986158c4a7941b07aa17040ff456391d2415c229421f80fa07743dd8109043e00fc04c80e900de216a239c4732072410c115905288e711cc81a8edf208911ce7a68f6d2075087e08a87351f22411c22d843b05c640dc8209443209107760ee821f022a01f439a8c790c86218a0eec843043e046c08e807d0e6a04242cd8c7926d638943218311201253a4226934f2aee11cc076960d1d4607744a383eb06f20f2c9778527139a158cab085049087087c08d811d00fa1cd4084884310ca21d49708c790c860c447c74875808e4dac9a748659086045408e810925c23e42421c21f022a01f439a8019001e210c0b5837919321ebc32190332b52416a421c21f0e6a01a403881e306f24fba10fc07d0212087a3edcfff20123b7c80342d1a4a2067a03ec7db05a21f6c42183eb24f2047410584252e12209433c807d1fb1210e41f87da8e6b210c39a8457023a2194168c2cb05a20342432c3cd07d64d2493c81d9104a19e47ec483f8042115a39ac1090a6a1cd4029c05302b91cd608d811510861cd40ec87af0c8614d408481d9081605743b687af039e20fc9a188638622412241fd3511ff640247f78069107e400c11584e31ffe403c0a49314907f506c928872720191cd608a811d108620fc3b7873525fa3e443638853886e1cfa39acf910e6a214a41fc11d0c863f4c188c7650621157e41f855e90a70424b3993fd25fa55dcac185830cd6542a425d1b923b23ca47ed48438f76042426548338212137e303883309bd2106084820b076520d62cd88351136438241ac59b0dd2425499846fd807620d2170c6fd0dee37c216dc2db05be0b8462042db85b6324a110c5d704421c1a41fc221173d20de9b58008906b220c1ad483387ee20cc116817a9067085c50e44eb87a6013479d80d90ada13aa417d4f507c222dc0a188a728d60c9ca41414b8296018a416d5c72799206e5718ae515da2baca718aba9033020c2f1480d842200223a2c58500a637540ae47358ede4e5c34a887a8e5f01bc04745c38c5259fa031c0632905008e42586150a8e09940114327878e0f145c5428b8426) (ReplayFast.packedGroup 6 0x28da267c20900123c5c37780c10a6a133c0b78c9b01e6219a267c0c104120f6c0044487809604b2208ca87134e2a221ecc25f144d0f460c4937686d72a9451180bf14a10c0e29a871109d24cbc33c9060859f28b45158a3f141e578451e42c58e0a0022145c679104a156a136d17f110245d212ac179134e163a00bc017013107d68998edf228d0136718804c83930e5c2ae410f855e086c23f87d50b9d00b60168023021e07240298a208393043c011850c821f008c0609459079a115a064c3fb1035008eabc8ee3005a55e40fa80c904aa13441f881c90b46043c340880304da0e7c54d92530a2a574c3e98551004651da136c5390a3a0e04893425583921d4434882cf0d82504c13685a32abe07d40649579005a079c1e88713074e281412a95c31ee60c0c1c04255843607d406481c92af20b1401688c504aa14e428e80630d02455c36d828a859f07d406481c90d22168c016865300021d441e882cf24920954139c64d04e64c9c45142cfab864cdc33b846f2552161c30b426d83ea07242d1802d07460fc43ac95c3266e5514a7286770c4211bc1fe85870ea10726abc802d0e8e0a1c0fa821b058a1a4406481c9059e1c8c407826d0f4a0fc446c896284db0cd413642cf918a494c3d287e304a103260fa802d0392209c0648113041e19e441282cf0e060dac8c342cf8cf2209416786d522990b3e1b580d1059e44b2031c6b30f2a00242088062839b209429c851d103d0726abc8ee28193086c0fa802d104e0d84089820f07b21a04157926902f1008e929856d0aa6153c54d80c907a2072451881cd005a251c09580710f56008c2e086910e11008e0fa821b005a091419886d924a24b14087852910f6008a13bc0750d3909b610d802d1062064c42c85390a3a429c1be8ebf0012084c3d282870e8e290447e41f5adae00b400d851d0a7207d40c98831101e0e0485341f5803600b429c81f507e21a8cabc8ee311e6176ca57892101b216e448a87fa83eb0fdc77180d9005a14bc29c88f30bb616e44ad89150b1d00b610d826d084a00b40fa808104ee083a209c4d5099e050c2a5848703ed09de1ec826d084a00b4275802d04da10941e88eab02f600b4136842503ea09dc2d0841324a614442b681792dda16dc82c868089d70f447558ecb02f509de1b08b13101d09b60fa81ed1dc507d601683ed0e6100b6abc954306f609b4016881104ee109410681f484ef204410783bb055e0f6428d817905da19e4412912d09d61cdc71388a511561e443e8827701e900b640880090f2a1bfc357837d0af253bc01684110a1909b6412867904da066caa1837d0f451b5636a82cf0e051b363e3812c8c7b203438883ed018216749ed86cd266e240c51d863d265e1d948fc480d8e220fb49eb44e18eda552a0b1c9d10cea480a0adc0c11c62002451a84e11c7a28eca35815b28460f242d38a3702c61d94918880d11ca111c04f8520901b03042c293b90cea57544e892b70c8638aa270c0c113fe28fa159c0811c6200241d780811c622032040c0c109c20acc04082cb0f31138606092dd0ae10d461a884e091bb0e0c466457b8b1e03d410d857b01a11a0e2c1868291b712ac3608ce32366048424d8cad134e32da46bc6c119c6163246ad1b323ea08ac8e94833841601ca3cdd0a5001206943cd8fb520d201bc9f642e5906628ec1728657055b0ab45114833842e20cc2af8657192923467a183b2902746dc806876b88fa0a1462242cd859a46da1c6c38d226517ae3b591ba8b7f0e54a43455b9fd6472c79491e6810b082c5e0402f805e02142f5453d8a7a46bc7df843b234914f629e845b1e52473a29ecfc91e9a3f42135c26b236513ce279853c88bf279c29d43b38b7e0eca166cfd908b647ba041c083059a3ea21c6cfa91e5244f2156c20d192909ae8e98f291fa908c685e81a51fa9055e28f86dd1ead022e2c2826b0116055c35182311e7619d41c688130cf2156c6b48d211b6e0ab422f8e7e8ab709ac409838d02ae022c2c28f3b0ab634346748d1f2c92335a409d3651c6214ea2adc26b071a055c0458ca918da33044cc8c5a871b4d942c290e311a2507a045c08b2a2a323a135c1570d4608c47884157811632fc71e8c8e828f43140d28fdc8117084c572808b04621614a9485150ee6113c4a59296811733040a385851e76022c0ab89690cf209ac06d80c909060b72045c58503f60e5c43980c9028e25a433c838d0242120c0489365039e022a1c6ca310b0a3cec16ec12b0142227403a84ab0f92506a135c157025a04a4034848303aa13742ad80a10aa908c646a89ff0b0a3cec1188c951a3e0f6416e838d1caa084c0a38db504d6204c3c38f32871b08c44ff8c950b3a036c51894e1025a07541098b7a846327fc2ce85851e7608c406d8a311d7e5384096814303aa323c1c6821315f90e3632c82dd04260e34593423191ae08c42c28f3b127e19d42c28f3b125e25a433c916305ba312246bc9ff191d08c6718859d0461235649f8cbe91a3075429d48cda2e23ed47a39182918f01fc34e84f9034a42ea45fc9a7236122ce2c28ef8915332346478b930b163192416c583105a3d6c4878421001e506c47448a1991e1bb40318c8c8ffb1ff45c98c65192e57ac647489da3ae3f6479491b691333d1c7ec485787de220c42b937a9117083460e453fa096))))) (q (q (q (ReplayFast.packedGroup 6 0x304a8a87bf023e15f4b1180d90f9a422c79e878e805b002c28d88a5246a533423f4021884a002c064807d01825454004800b019200b4165807d0182545410d820f114a22b445792350fd22004010402d85962c1a010c00b01920b2c23f807d018254541e6821b1e2e533415e86730f7e15e436d865d134e3d0c209400b80c648c401081cd00c601f4060800b2a2a109401682f70e8100b6104849880430aec005c1cd0ca601f403180c1006e03440168125043600842128ef7114a48d400582b50d9d002e212807d018200dc06883e305ba53d410486f500160022010c125005a018c0e6821b00fa030401b83e9255a008435c8009050e229407a970906c20f3406883e30e7a0f14132879105d6194c000810f00ce167c13983b0839b00b403e8063018200dc06883e3024a0a5421282af039a0ad416e866d0fca02fc112800b0e76162c3c142dd8412002400582dd112a49fc3a642dda4fe1d8a15ac3e3097612b444a84d6839b0a5415a81cd0577018c1f4807d018200dc1bb851508060e5c15d80fb0c7206042ae42bb82521fb42ae42b5852a002c2404295805a01f403180c1024a54540108009055e0a1c45292350436163c23f857d180619ec46b863502ad0a1e10d820f856a0aea031c063041d049603e80c100460a54143807d018248c40924295850e0a541f4927b00fa03044f480090412109406c908b025a118404342958eea018c64a86e70dba19e49054063805a018c23f42398d8e04ac429812c80c70fdc3a5829500c6083421282dd00fa030406488c504710b7603e80c10a5e0324462812d01b6209433c82dc80c70a5410983f710b2086c1dd807d00c6030214ac3f70e961dd48a883f70e9601f406087751ede0a5400d887a852b084c2f140c981920d3c2f1428988de167c24b411f8ce654343df40c9823e01f4060801b01922af4771411f851201f43ba80c100363dcc17f829522620dec08f92f105f61f1436642fb85fe15ec10d87a50a261c8492a8614851301f43ba80c1003605f4388916d05120a5603e80c11ee621ea145d41d001e43d2144c17d00fa03043ba871122da006c0c1428780fa0d2a141d3fd04fb011424342799dd24b6404740819c8a0e3c363407d88ae02042b8807d104a25ba10cc6791f5902060848080842b0854084821900a615c210cc215021202041e6881900fa002c157821b02f2095c33c851b0af2577c23f9459043109b62b88215821216141088215076906fe0df8afe84331634321876522bd04362c1846f0b361f1408687c683eb10bc34e41e386ee1dca0e4c2e31f5105fe0f4802682ef47e48db8edf23dd05ae3b2855f147504de4d3811789be28ca07ec00b01fa017ca4b40fd801614d49b5801f031203f40f18f7d2d864b842c2822d009a0f3492740fd803e0ddc05ac22d0995007e0058535292e4dac02f80a1003e049c33c82570599007e2cf800b0a6a0624a4b83db0e1603f402f8515154616d40f18f7d012605ac00f8137016903f623580372a12172205ad36b154615741ca83a107d2172405a80ef0682033633c9378816b0e5433c936b01421bec12080290d7a095c06680b51716083462040cd83ea451205ac0b51ffa09fc87540b5a0260fec13f8279192a2e4c48f8c8a805300a40f98c4501fa0fec62040af850624546224029800e452401491350ed63fda014c0290ed63fd2014c67922721ca4891400b805202d43cc801b0a9a002c3ba8f6f02ee02bc064400b805202d408b81270f3202442a681890aba0e840bb94d9019a002a0bbc48325e208e2005c029016a1e642a6801b01921dd408b8093012204846c3885d001602a431580ee80170624014812706b602d408b8799012215741d180670a9a167c258800b00be08e208bc79901220e9c17a848329b21f4c77140c98eee060c43240b58052049c0c483e9039220fc0604029816a13444128679016a030403e802906ee0fa40c48fad03b6209433c80c100fa0b2c2018177022e3fe205ac02905960ddc0bf859f03124f9446792bb03b619e4412839d0c1a13dc277812d113a50ec50a40298f32006c0bf854d0eea062426d8335016a0dd40eb86790f322094084909321be00a47f540b582fe15343ba806703121e6405a860d052a0bbc02f93d307320e8c09583670bd502d60bf854d0eea06240ed81430a2213dc064827d016a0a2c1fd841f0dce0a1c26c8218819305fc27b854d0eea1e640c481db00ce017c144891110be0324263884281931094328878d04da02fc71c80c910fd05fe2a5818903c605fc1ba83770f32006c3b080b505f6060c7b786808a9706242a581e28473049c11c827c8393024401b81c92575152e1bb87990a531de401187748a1b13dc34e44eba2f623248b744d1a4621e621dfca3b1466195c26781ed01820efc51380ed0cea02fc80f876d147d0efe2678a3f1c4603020f8c009077e07c426783c7147e0f2c060889f09c21bbc1b094a3146907c651d8a331d5a22bc3c48657099e0f1c2bf81ed0182289c0768675017e407c0f8876d14110efe267822501821ebc1bc876f0b6a14d451b863d113e2a0c53a83bf155d133e1e38a330afe030402a8a3b0ede08943d783790b6a14d451b932f1d2d0db61bb87ae80ab28cc2bf83c70cae133c02a415786da055a267c67b14660f1c59988a5246a1ee478b84cf0dee) (q (ReplayFast.packedGroup 6 0x322010c00b1bb2013400d801506fa254c05f809501a200840de800b0036376402680ab256d03460058dd9009a006c00a837d12a602fc04a83d303ce1dcc2ce898f00420d340c9813b259e4ae2064c1ab035a070c0d78fa2818352dc00540bf8016161405f800b1bb2013400d801506fa254c04a83d304d219e4033922f1d6e233443782c7001616140f3853b077a0d9c44e40bfa72e002a04ac00b1bb201341e98585012a07ea05dd0af216608ac85d407da6ca002a016c00b07a652da00dc00b07a6161400d81fa804b12cc005401b8016006c06f84b28037002c6ec804d26ee002c00a8dd9009a0e0c0f383ef07a6006a010c1bf2d8d006e1aa83ab00d9005600583d304d2079ca35942307d60c5406780df0042394c0129613263e0054253801b0c320d7c17a84f4804b002c34b83d3245e09a401083892846037c3048dd9009a0ed4a3581e725d20d147aa8ea704224cba010c00b0c123764026837e8037002c6ec804d0b0a079c2cc891300ce15aa005c021003600b4005837080370d3c00d4021817e00941f8802d0042006c0cd807d0182036405d80372e12422c789846111260e9c064870b1b3a217450183d1008204b2064c02d104a006c0cd937f0a72146486681870b9d02ee012802d0036066c005877904b219e441285390a32486a012c02d0036066c00580bb06fa009205dc02107da49ec016801b03360dfa016c01b0336002c064802d1076054405d802d0192006c0cd800b04b2043a05dc07d0182008405d80eb01a2036407a8065005a002c064883b0eee095489d40d181a20d8401680eb0192006c0cd800b0b1a18dc41d81230b1e043c32b857d04b245944308f410a26151c33f8626824700b400580c91076006c0cd815081a301f4060802d0a5102ee771802d805a00841e7801b0336002c33283a101a20a6c05d83212116268a05dc0bb0041034603e80c10042036405f402d8042006c03e80c1005a049400d819b00fa030491893a101d60344010800b02661bcc00a92b700d6048a099c02127aa002c1f68125246202ec00d819b032616849d093d7079e08f442a831702665304114886b0d361282092c07d0182008400d802d00420f3c00d9231017602fc0fb88930946086c092800b109e20e486a40f581d600841e7800b04be0584195892281d703ac03e80c10036066c5d540eb80fa0304a8a80be81a3008403e807701810326010807d0182537c00d819b01a2216413780c881a3008403e80c129be03aa010c01b001601f406080210ca6205475288748043002c0688771004219d4902402181a201f401080c1020204a403e80c100161dc406d80f501922d6c11a40f58036066c03e80c1006e2162075c3eb00161992068c02100fa0304092800b0d3e1bc433a88d68043008405fc4250412006a010c02101ea0494005858d00fa0304a8a88150cea02fc8b2915d0ee20fb4b8480d111ae1d54901871922c619e419281790b1e086c84585771e1d02fe005858d05a60342010c00b0b1a0b5c3bc91508037178c010807d01822af403e80c10036002c33a8815017e063c0058183017f008403e80c12a2a002400580bf24f2057c1f6844f2dd502fe03e800b00420304a8a8009059619d440a81250cf2209441c921e8043178c0058ee32d761094771807d01820b2c010803702b219b433987030e6e0f1c07583df2bc20bb445284ad017e1e420acc2af1dc6008403e80c1006e146c0108ee304360bb4212800b0b1a201c4528737078601f406083df2bc21e4423f80bf84c60562010c4251dc602fc16580f501a2099428d82af0042086a05fcee301a20b2c005858d06ee18fc07a82af043602fc36e8659153d0566080869f28e105460058779101e0e0489841258016190a08fc3e924664aea087c00b0ef220ec28e82d4817f01f4060840b0436002c2c680bb0ee203d41f6840307920abc1b2827b0a3600dc06840bb80165aac93d402d81b221d2011cd3f2871002e03e80c10046002a010c3c70e6e1642005c00b0436008401680bb0f7e135ca6688b7114e52043cb40bb80420824005821b017600cc3ca86a50d5d02ee08780bb00fa02fc060410f8016008410480c901760f2410d807d018205f424c837924f20e7c08788a5054a1b64196815900c5043e91a884d1e2e1e743bd94e70e6502fe97880628177002c10d802103da032416180bb017e0b2c25686732bc21c0a05fc07d018200244f4841c81770084005821b03da02fc087926b114a48d40a880bb0f1d043e005821b00421b3c3e694cd060222da05fc2751046086c2c0807d018202fc36787cd299a22dc3d988a711c63bdc1428241000d02fe2c083c70e6e1b7493588ab115e22c43e8878911c602fc3f88808817f0e44a2f40638a2a2d2407d8638805b11e40058021019200b4005821b004207b42c08063115e1e244529235017e238c0a1810f01761f3433987b70f1d02eea6680ba817f02fc25694cd0ce5043e00580c9079211e401081ed00fa0304104800906f249e41cf86110f86073c095812d014a59ea031c4790042086ca40950d0c16002c01080c9005b0b2c112402180160324212807d018254540878797021e0084005821b0192109423f802d00c605cc03e80c12a1a533445e87c1193603cc7dc860a821f0084005821b0192109423f802d00c6165c93b406380fa) (ReplayFast.packedGroup 6 0x2e445cc833909924842123d1a923ba41e480284c903de2e62112c1bf036e029c112841f024e091c8bc84eb0586096c392917c848f23240df81b7014e0894022824700224b7c2a48f48849f080485b42478e5606fc0db80a7044a23248ee82c304b61c9c8ef4225808a4b920f5c1eb0c8502be12f80ae83d7142c31081bf03561a8200bc1eb044a46c2008c011002d05fe1239170819b06fc066817f057d091e8c18edf230108967a691d083d70fa47b68edf234906260c486230c8206240db81bf03d6049c03795c5014e4b820f5c1b70bea17dc166837102a506260c481b7037e0d0c0be850503a7188432181ab098506260db818906865aa2066c13b03d649b2059c679139e0b32024c1b702fa098c09d802304c6012411281b707aa074c0e3835705ce06dc9bc404984c604ec0db817d004602cc0db817d048e049c7be8263027606fc053837105ce20a40c381ab22520ecc02480cd144a286451186b1142d03362b987b10df21692059c247024e06dc0ef8263027602cc0be8023049e1554066872907d10b461d98841134e181a127c503033d091e131813b24ce06dc0be826302760f54011c6bd0045089602785ba82a7158c380820d164104960d680a6819b46048b88f4d22ed032e22a8f431116381a053c125014e032c09481270122054c07d848325e20332102c62d05a1054e1ae82d12835032e0538129068604940498f030c4603ec07e85490c86142412084c2814f05f4112886f024a08940538847024e0332053c17d044a029c35d82410122049444d80fd0f52230406581270b620d3c0a982c3048e44a48198205049e32546458c4118ee171c64b424f841a15d45c64247814e049c0488125044a226c07e824102fa1aec31495fb26f1029e16182250196029c0928091113603f43d480b1069e054c12388eb0675091e0be87e70ff245241278c951926310462a88631725089609385b10435054e09282c3024e024c04883ab0816060c1a181531a7e19d4a0d927b038a01dc2a48543090651dc10d81210619054e1a081270816060c1d581250126054c995927b038a16c406585bf096a4df4423824682a70b0c1a78127044a0eac092809301220fb42d880ef0746029c07e821b0816060c0a98b5526fa553c372819e87db028409488db0956338c6568fb31e862452099c3ed1c15049609982c3014204941f443ed934e32b21f4d1af239e08ac8f44133858604cc7b68f4d014204948d8436d83de2102005c36d00150c0e181800a87c71a0c00543db87f2002a0dcc1b900150f4e270800a830b0614005408b8116002a1e8c8b300150986130800a867f0cfc00543c38e8a002a073c0e700150eee41a800a876b20bc00543ab8f5e002a1d3c41b00150e96220800a8747137400543a1876a002a1cec77d00150e4620a800a871f463400543899092002a1c3d36700150dc6633800a86cb1fcc00543598f7a002a1abc3db00150d3e551800a86970e1c005434589fe002a1a1cd5500150d06235800a86771724005432b8a46002a192c33b00150c866ea800a862f0d0c0054315920e002a180cc0500150bfe47d800a85f727fc00542f7880a002a17ac90300150bb63c0800a85d7243c00542dd98f2002a16bc93f00150b56474800a8597216c00542c3a9c2002a15ece3d00150aee34c800a856b2b7c00542b18562002a157c89f00150a967f0800a8537205c00542959c46002a143d46b001509ee7ae800a84e73af4005426f9d82002a132ce310015098ea4b800a813b0274005415582aa002a12cd41900150956a11800a84a7548c005424da91e002a120d4c5001508f6a6b800a846b3764005422590f2002a10dc8670015083e439800a83ef4bcc00541cd8912002a0e1d2bf001506fe2cc800a837b16a400541b78a6a002a0d6c59b001506ae3b4800a831f167400541878ede002a0c1c76d001505f62da800a82f316cc00541638b5e002a0afc5ad001505662d5800a82a31614005413b8b06002a099c00b29c204cc76f812523a104ce05091a4824b002c2da886f26cd04368a88e9123f90396005846f021a039207ac00b01d64afc07a81210249040600580670b36160c08084c710ed049644d8f5c824708ac8ea40e58016160c3fb849d04fa5342068c00b00120394068812c821f4dac00540f58016160c95e812110b5039600580090b060394086835681cb002407280eb8016160c448885b02420d5a072c00b0012160c06c859b257a11bc09084b508c61ba206cc0090016160c08692bc81a3160c979800b0012043429d40c9906e002a05fd1b91fb63d1c8fd40aba70a3f6a04ac24d1ddd01b6005846f0b06166c41684152c76571c2108708809b09f434e402d9eb6002a010c4e902c5006e1c989f2802b002c2c283d303f6002c00a802d07a609a400d83ef19863f9a00dc00b1bb2013401683d32ace006c13494050b820f4c91795730d2500560058dd9009a00541c18021005a4dfc1e995670036079c1d583a52daa01b41ac80e5280a002437583bd1d4d00b60058dd9009a267c016402180160f4c2c281fb00163764026899f001600847f3406d84d20ec412989b08043002c00d8dd9009a0f4c0f380130032130409a80210016166431786310a1d0086a02806700d9006e0058dd9009a1d0c0058dd9009a006c00a837d017e025401081b7180e))) (q (ReplayFast.packedGroup 6 0x15c1db96ce80ef01fc02f80970012012402e815d00a6499c0d586bd030e02b40ed807705ce19e405f8375044102b6029840f25fa03a4023934f077501de02486bd02ba014c32980010356061c0ac851100ce076c03b80ad06ea1c4411080be815b0d84024815d00a606ac0c383bd049e077c2c994f280ef076c0568375139e01da056c711063e02fa03bc69d00a602b403b8176815b0cf450c8a91192a49fc53340778d3a014c316824f017d017602f8097001201fc0248653000206ac0c381bd02b2019c02e888302261454a0d842b24a218b411a8077015a04b409584430162035414c8297028a2ee419f88a8815b08d40ec81d501260d6c1fa80ad067e1ff464a40ad879e193a02ec05f012e002403f804924ce1ae40d586bd030e019c34e81d903aa024c065823d015a273c197897f13720cb438882f300b902b604881d503b201243298001035606f40ac81230e2205240a1870d0576174c41e84831db602b41fe4143885618bc11a888913721f7a091c1d503b21ae435e81bd02b2048c12b805d81260244197940b12fe1744a3489b90c660e7c02e888f294d048e0488049107a528411a84831db61f7c0568c432ce1032e04881d503b2194c00081ab030e17ec1738679279e4944372829127d60f3c9a0835b1ee60fd204bd26700fe1af40c3805f037a056404b81230196084c64a81431bf61b6c11e85fb05ce26fa0a1c09700fe061c02f81590d7a1ae493381230426325406585110ca6050c11a93cf047a273c34483d08287078436d958d134e22ac42284d502860802065c6530002019c1b384450195080605d819d03c70ce483e41c5855617ba091c71500bd025e02f819b0a7601fc0c3819b04b61af4933805f00ce056435c86530002025c091869d27ba111c23b87530cf20ef40cb81a52181065e7f188991f89048e02084292d9a1cba04bc19b04b6066c18b820f13ae21f40cb83bd210206c40ce8fa080ff499c03f805f037a4d14100810905b61a7433a8275046a19bc2ff81e3068604841a783f7038a001c15f809705d21fac96385e50fde3ffa04bc2bf012e1aa4091434f869e00243b28458869f06dc25c434383c601fc1008675046a023c44281c50ee638ec25c41c5830607147a041e380fe080433a82db0d3a42ec16380ff03c600240d3819d2306021c83e41e3846a017c0db81d503c50afe89e822b2265080603f82bf011e21bc19d8201206e1d9451d81152265080611590b30402410219dd0bb058f080482442bf80fe017c321869d00d2027c970930303b220a4197826d84ae08f68fc853323ad07ae8ec91fb045646e20f1d42b05b634fc02f81d91052078c0c183cb0efe49ec386839f28d219f412b920883c712e40a991f8838308d433a407f9a7e01fa067c22d02d501fe03f8674812f46d4354913281071b844d391b680ff190c04b807f010608b4933811702d622fc1d9408380fe025c02f815900ce00240f181e7004a033c0bb845f0ee607ac44183b7010607020f5c4471b3a1d4c1be89530f35070616381c11451078e03f809704b505de03a871e80ff025c21c805f037a05643298067046a01dc000877302ee04a409580b1007e01fc03783b7002200ec01389e700121d9c1cf89270286078429b81eb08b1025e02f81590ca6019c04b800102ee032e065812a82ef03fc38f40cb887201bc1db801101360d9c87d40978872025c1db8011013d025e321805f012e06dc933800901961f3c13683108197231c7e94097a856060c321815d1106506c386800f00ea221c98f80bf0a86183c1ad81e3001207040418a2880bf025c0c3805f0c86499c1ea80cb013d017e11e8097030e34fc321942b0cea060c93381c50a8606b40fb821b07aa032c07f8121105205dc02f83d5013606ec02186f304ad017e1ea83b706861424387805f04ad08f604b818724ce190c00b4097812e190c04b82bf02a208f215fc33b057e096a19dc09724ce032e1ea8017009201bc69f941a812f0afc93386bd03560d3c00b8439012e0044116815d06ba032a04bc01700de025caab8013073a096a15fd26706760494004807d057d0cee16d833a869f1af419d40cb849e045c06583b3134e470a19dd26707a90afe29b82bf03c10ce683b822b20e10c3613e888686131f6c8f49145208e21c488b42db8d7a190a15fc9a70a5646ba15bc6bd02f909369ac824c802f005c1f442639e06253c0954261842610ca12dc7051ddd093e37b81de8443088427442258c3e0b520f5c7651e860ada0efc573042e082c60041d3906627420e3c1b7021d029e08b83b3134e029a09bc1370765029e33c88d1077a4702008c011036e0dc409381bf014e026626583ab00530c443e74011844a00448d881b703d606fc053964b036e07ac1128049024e06fc053809925ca188c970803f005102660db81bf0686089409385050a0e504c0e391ab065e095a008c1b703d60d041128049071e0d0c0df8371024e029c07e801101324b8413096050086077c0e98503049e460c88c907d2d0a096a127c371036e0d04024838f037e029c0089605024e188c014424786120b6a014c341071e190c32d86410756371c01441d382fa0d0c0df850503a6091a0f5c225024e06dc0df806b2c7201bcb5480fd0aa2057c13181eb049e11ca131c63508e6098c76f82012159098e10090b484b7) (q (ReplayFast.packedGroup 6 0x503207bc5bd0c4a03da059c0b3113606c407f40f38e2203ca0fbc1790252001425392cb0ad648ec1ad41e5847206f40ac812b025a019c0da869d01ae1fb40a281da839b06ac0a441b9860e31920dac12b0d3a08e425581b1809a1b020d7c0a1025606dc321869d00ea12aca0d81cd1a7e18b405882e1017d04c60c38106821b061c15240f38cfa02fa06ec25303b204b406e81d7146204ec0958067036e1a7403a84a91dda02fc33e83750fbe0ee44508c948073076409680d727e23b3c9fe81d7146204ac07981d100ce06dc1ba9337021a159406a80390cfa094c192820d026100e608480ab21ae423c9118fe500724402098c5311b961034709410d83b204ac09681d128ee1e2a07fcf0311361b12072c15102f102c6086886919c604ac255869d10d2338c08686a301ca06dc096812b014209f4058849301b64fc419f88a9013a4df407f810081cb14ec07280a0821b03ac0988f6910d22354671806f113604340ac806713cd04c609880eba6120394075417f81ca14ea098c67910d2019c09886ab029f095c8fc413199c602b4791806f113604340ac89e68247053c091813104d5053e0918fd523ea4e148e941418ebe0792091c14102461f5c8fa41419faa048c7b5814108b647ac0ac920482833da40fb84c50a22188c21c853e8247048c0a0802d07b6012c9fe91f482870f6c237813b27ba03520a0d1b3024614048fa41318bee10bc2fb843d0059048e7ea91b3028204c479a8f69024504c609884f90461050617191ea82630b8c8f58f6901923dac098813f89da0d92098cf690192048e7b580d481df06dc06ac02d06ca012c9f885c50b8223d418d40c9801206dc79a40b380de03d2055c0ab23b102b615f914681534e147cb409ba3ca02ac911407b959a05cc5f5403d8706270c1c0400d835a003416180a0803f47cc7ee843b23b5003600f8643001a0f54092851f01a1003600b83d5001a007c8a2904723d20484255817d069647b402686a901350036006824b015201ec00b806f007a049407985e90611026e48a8cac80f703cc095403d81e604ac054803d024a03440da807a807b049402080a921d2005a006c0f3001a00f404d812501a244447a6911500fa02b48338041129203c488681af212d02b60da80d08137444422d8fa6807b00f4095407ba0e23b7c83e403d824a43ec877400d81e602b488b812b003e190c8d781251b7a001c01e82270c6201ec441810901664904436907b01365afc85c803f054e04c400687da816705fc05990b90a064172059c125034e0342056c0170153190c00fc01f07aa02b409280c8803f01f41a0817d0d7a0e3c00f8009030e147c054853d04c607dc0f0853703fe269c0d881a5037241cc52790b0803f05f40c38241024a14f413180c706e2062400f82cd016608340a686dd09fa2bbc3588bd8815b07dc0be83d5002e01bc0cd813b009a1b0425590fc81530d040be86bb070e0e3c0378623273a3dfc03e844d015d01ce49e88dc80af015c047812b00de06f425a8129015200fc0138559009a01cc07780ad001206dc0ea81cf28360504a3b8dab0b820e5c24f40ad811e04ac0378129007e066c04d407380ae023c095806f00764fe4056405780ae01cc02680a10c861fe446a407380ae0564033807309521fe4000407f851a0022039c07300ae03ec07f8159009a019c2b28eed098a05dc2e0807f00260a7c05680ef025a1fe446d40ad837a056422794c303f501fe0ac80670aca03fc331407381fe06f40ac806700e615842b281390ade12ba039c65100ae0564026806700fe1fd409081d50952002432188d504c2082412a807280ff194407d80ff025a011c01381e90a49015e07d80ff02b2013403388b500be009c03f80570ca2165202bc04d01fe01fc02f805701f6009c45a815900ce02b406a80650baa148206ac2710a7502b6026807f00be22d40de815900ce066c0db81db084e0fcc05685bf0c86338c34e888309523bb409f80bf0ece0d7c17040ad8c8604b4149828f046a0564026806719c61a746568883095204fc1d883ff045e14c40a789a7097204247e191c5222617b489b407f846a048412f83e500ca190c6718cad289606dc0ec81d524f608bc25c8531134e177202fc0130631015e07f88b501f605640338027027a12a49d986430b721a72026c05700ee0b6c026888700be34fcb3793b30d39013603b805700be06f469f86432cde0134973869d0bfa4d14337404d80ae017c03b807f1a7e59bc321867507960c3402680d50082010c491823b0bf609b203fc07700ae017c03f81cf24ce148469f966e809b01dc02b804d00bd01fe03b805700be01fc056804d9a7e0b6cb37804c815b01fc03b805700be02b4a1b92470a4102b603b805f02b2096c4eb867480ff00fc091407780ae061c35e86b900ee01fc933869d00d602b44be9557041e096a056d2670d3a023c09080ad0247004c089c39d082d02b693393b10d39025e02f80770a7501fe02f8057248e01de329800103561af40c3805700be056403380490396073c933869d2cde1b5c3d6842b0d0a02fc4eb84a90256093c0ae405780be01fc0c386bd03561ae493380970012012402e815d00ee076402b80ac8197014c12740ad83aa076402980ad110600ecb2c835b065e103c33e82570e6a45a2056c4670479015e33c93cf24a2) (ReplayFast.packedGroup 6 0x6dc00e815d00ce06b401c80530a22061c0d58159012e032c0918081017e18b4386941b0da203a408b83b303be49f425e85770e72164c2b584e508d22142040c1ab030e05740d685110c6a253c4378467096a045c1d981df0e5a11a425e85770e72164c1194077836e007402982a5030e132a037c1b7003a057401c806f0276094c15280d305aa061c34e86b9279a032c025809b02924fc2037c1b7003a057401c805300de140403b81870356032c425901708ce227203bc03900de14042f5406f80721a742179267071619449f3812300721a749ef81b7003a014c003806f1fa647e4b429009267a0a1499782a3171501be01c81b700ee4e147ec871900de080203bc039036e475c38c91db00df073404d403b90de062a01cc077007206ac0ec83ab03aa06dc00e805300de00ec0a49315254a034c040406f80ee00e40d581b7003a07641d589770196462403793bf1192024a037c1b703b20eac4bb81ab0196014c03381591eea01bc06981ea80df01bc44d889102864af413d866b0fb901de01c81ab003a07641d580770105024e71b91fa81074c240ec81b712ee032c8c491b9229e1cd41fd841080ef4c2401c81ab036e00740ec83ab03aa014c01d8149254a01dc040c1e3104208f41d98727099a46c203bc1b703560c2a01cc039003a07641d58077036e0a94984897700a6032c1d98117134e473203bc039003a06dc0298149254a07641d58467241500e601c803b0ca900e63488358803b06dc01c801d01fe020c05081d907560204049807701460c2c8c589e52415028e410823d0e4e47f2049c081036e00e400e80ff01060284049809103aa073c0ec81550aa2155ca3b80b30146031c06188208147063c7ce80a303620e5c1cf843081471b1c36280a3015225fc2ff868d045207ac369832c8187031c30192a5063a07aa059c32f0cb61b1c9e7832302c21d22040c01d0106028401c81d90756024c04881d5036e19e404080b3000e030c16b846d0fbe42040dc918681870c2c90686790186462a00ec083014200e40ec83ab012207540e781b70356007433c80b304c60ae418580dd000e05c40fc80c3230e4294542896881871c748a680d5210102ce1d580b30185037615c830b000e46248a7908301ab0fec0dc40c38cf202b4410823d07f6273a00ec039003a020c0d580a103b20eac04881d5036e099403b80c30166054c11e40c3865e06c4a0682f1064502a6054882080ef073c0ec81b724a2031c1db92db015a20840f583fb0bae241412e835a803b020c03b81bd02b206ac050803903b20eac049809103aa073c03381b7003a030c92880c7076e4b6c05688210d8207ac1fd81f70bad030e1978f9d054209149c78149016620840f580a98e3a08f200ec20f014206dc33c801d08da46dc840836d2019020e01c8091036e03d2031d477090500e6096808301ae04ec0958067036e00e4255894f035a0a94031846f0d8205140c381e9092a15ac09e80dd03b500e6096808301b6035c09d8067036e1a8c06a93df0506041c9f88495091a030c09881bd0a2a018c761856b027202a40ed8039003a1bb206ac0830d3a034e152886f05a9020e0db80a1036a098c04180c71139020e06a86d9014206dc0da8263071a04b42f581870d7a11b4091823501a6092400382810b123464622808319dd03560db80a1036a098c2f580a1036a06ac0db82630616212c38e868706ea19f2009c13b01aa1244a6881810026003c2b7418b88de06b487882d4830b069c4664171848e5b2a0a7c2d5059600b4965835481c3019c9ee4089842e01e61088adc809f145c55683bf143d00b603c802d029e06fc0c6818b009e02240a8806705fe0644107408980f24f040a784f9005a06340c5804f015206dc08993df09960be40b8404f8ca21124044804f0c8e03840c240a9815241f20a7c0ab0a7501c69f38493035a0b2c0388190815701e401680ab0226074402993df044e0be433c814e8323012c24693f11d8617143f04185a9a20f8a08fc1ad095d02ae0e5853a815302a483b409b815647ea016c09b00f200b408f81b7274106062459266823f026c03c8947005b109ca68802c8137044c03c93c127be124c02593e71d9e12349f885c50b821a14b3780670302047ca1d818f0e2e064c0e881cb065e095c33e809a823f4f7c1d481e70736064cb7281d1023d06069ef81b709e20ea40f3839b25920cc41bf811f84ae02647c0411380f24f0409680c380964fc42e2868527ce04ac03380711d860d9203cc1130d3a13e40c086d70d0a220c3d680c300f214ec0e88185023e04ac03381e509520f5c0ac91fc8303044c34e86d70d0a13e444187ad018602fc03c81ad0b8604ac03384a90cfa056421f4113839e06049d8804303761afc16092f909f2064435f93b1007e044a0c8c1e300120a1c17c89328303073c9d8803f038501e6973869d09f21e4c34e84f9110601e4b3f8221030206440cc8053112e49440a7c099029d060634e84f90dae1a1444187ad0186019c1b28221055e233405f8079026a0fcc0d98009030219f2110c69d09f225dc36b87ad2cfe172c2e080bf045e184c11080cb032108be34e84f90326089e02984ca844313e40c0853a841b3e7c85d8f47215d08068fe91db270a3f720ffc12b025201bc2f441fb8c9619da07fc06f01fd06c6196832f079e)))) (q (q (ReplayFast.packedGroup 6 0x451c21b8029805e048a010c023036e005c116802112ed008e0e7801880430b2c7b28f6706ca474434e809b049e138c1d390bb2ce601c417540198032005c05a40198022002c0928091036e03d400c889b00ad00660088125036e024407a805d0016005c0ec864301d606f40ea80ad104223541fd93a3236204cc058826510825a1409084b1110a11dc03140118022006409281d9054a002c00b875b004205441328f3b038219e44e78433240100860058643002e12e48fe4019802e0f0c2654011836e004419084391df5005e02780370046002c00b818f030631641e9867901060f2c0bc813b0cea074c9004017806e005c0ae804f00460064010800b00a600e403b8643005202ac461835b0cf2020c77490d509c6478201cc0370046006400b800b011601b40458021002e0524005864300a6013c01b80230072074c2178123039e1bf446a408b8efe014a03bc0370046002c321802923f5014e011803700a6013c04c40538016190c00b8711004600dc8fd84e904161c1a027c04f024e0ddc1bc80370046005c0058e292b864cdc04e82950ce2090c09d80ed0125013e1bb8017055e19f401080670016190c09380370046005c0cd80bf013600a40648f83035a004a01bc021002e002c033803706f20ddc09381af0c8604b41c480d71c5219f40798f75013653440774037806e102c0c180210046005c00586430226013ca3087110cfa190c8c490c3223e47ec19b8c87172210d4642404f83b60064a539549083100de20580190042005c00581d5039604ac32180371dd24b2c16a8056806f102c0de8183119e019ca30867d01e61c4432880130135008e01080170016014c1328287079a54540ea92bb035d00660108019050e075c3ec4019806e019c00c802302760fac00b800b054a49e4027840100ee0e441ed826927be0a7203bc65300020d941a6852701ce0c12027c13b0c12233c0738391060a0d9201bd2bb0042005c045837700460fac1cb8857029d0066011879f00320402011c021002e002c0118037035223e40c1804d0cf21c4405882e102d24822011c00b0042005c0ae82ed009e19d40e98123039e07540e98675004642f483f83ad00ee080c0f783b50782287a027c00b002e0f2c304863b04d23adc093864301e5008e33a80ed03a6402a010c017012e0494029800b02ba028c054802125760f2c5138a3b021e28cc33a80ed13a2013c053915505a625c2010c0a90016025c09280a31476005c093840b02ba060c029871109d2043c5198021009e456401192171e824cac901960d0cae25d447e8a8080471aa435392110046480a027c10f009d02a604b81250146049cb588017081605740c18053015100860c18711004102a651e8a0f147e49fc51540a3821e028c00b8097024a049c205815d0306014cb0680ed07964aec38881dd12ea0d4478191288147005c04b8125024e102c0ae80530016013499580a308aa029e0e990148147005c04b8125024e102c0ae818300a601dc1d6832707820f840978406812f025c00b810f01163cd41ea40978116114a049d2fd03e6289a045c00b0c85005e0058643002d020e045932e802f020c0498083002210e40db80168127071c98440838126020c1bc8377036e0dc418082cf036e0032049c08306f20ddc0ee80932956020c1bc837703ba024c10c800b042a0c42049c08306f2095a045c20b029a1b745ae4083836e043c0db85408103022c0ae4021830e0abc010407786d601dc05c80b7183101de1b580b91a2100563a9801480df0acc16240658a760032022c3d1082d00ee24d806f000d00e6215883d0e1900762be85771559002e00e800b00761a8c0be80390f6a14f422986bd056a4bf403280448073002c00e80390d4602043da8076810305f44a7886f043501de01c800b07aa043c79a401d87560072022c00d03e60f6200ec00b001a007401d8039008a25dc22a807707aa08141db407783863c0c31184710c8201342fc80ae808b01dc00ec0810106002c01c801d21ee050200ec453008a0a7c300801d033d020e040800b0106003402292df0595020e005808108a60894a1440818016043c01c8f3480ef002c0be801710de0e1a037c813240101260c386c48077002c024803b002e043c9f3403b807600fc9fe806f02760adc364816280df00ec01f8039001a014c074844d077500ee01c804900de114c01d817c80df14f432f8452809300e40068053021e0034074941b283a1704aa083d5089a00fc1dd4039837e06dc161803905fe00e41c581b70a0201240d5800d084e0ac4b39840905ea1d741394049807210bc1c5850101fa06dc3228409033e061c024805106f5012601c838b0a0206dc07e842f0c8a10240c3930924ce048c9f3800d0092045c05c821e809328cc513865d055900e60db804907aa00e400b4049836e0b7402483db06e200340c480a6807310e4008401d82920c5499b400b836e0074029851102ba01bc04083450126020c31a800b08ce077c1f387a08017020c040834500de06dc01c894f003a014c03b941d01d2042c25b809302ba002c1d583791c52081c18180c7265e0c4a041c1b700de02041a28093033601dc06480390106002c0794093835a1954348862d0ffd020e21c81b7003a057402980cb022e0ecc0ef859303fa1ec41c2408180de066c03b80c90872) (q (ReplayFast.packedGroup 6 0x4eb401886410bf219a401784b70d1613dc01c85bf007a3acc49c8222807300040068187079655746c3402f8002009c01494290072061c01740398002002c2288035800201ba014c00100920034003800b005200d40378072806b00b4024800b0012194402886de8053001c1ea8427000259cc10d4027800e1704347802703ea11140188660804f00040d686210c4612bc04793890ac259cc1b190f500b500360008007001a1a3c0108475004e10ac3e486c1011e59cc87a838c804f0004006802108ea1a3c2e68007035a04ec954895d0c4600c401440218d1e17340c380490d8610ac3a0818a801b00340868001001a0af407681872af2001c01080270e7e042c5078a3d099e28fa013c00d006a0af40038237000203b40c3960f000228cc0138a26806f061c02482370d8500d6003800d05ba061c010838d2cde0042013c0010246197451e4021830e418a006c00b003e00040068a2e803f0004109821713e500360058078800f0004005809e800b000403e82c4800700042b385690ac250ec40e804b09cd00060008643000a0034001800702425ad2003c0010c86003400181870d7a008435f80c7000e04a4772839d093601a4021805f001201dc01d400d800a00043218007001a1aec2f5400d825604b4052800d0002190c0638007000a2274018802105aa0d649ac86890012061c03b87530dc50016033800d0002190c0188007003e008431181ff09da190403a84ab0be6018c07d84a50d8605644f084c5004e00143fa804700fd00060068031000e008406c800d0002000c0ac8067005a00c40038021006a00dc05d4035801a000c0ac80670062008401a803783fe13b43fa84a8806b06740d3800d0006008435f800703c62084020958b10563c6475f8235047a013446a87f9030e084c2b14001801a00b40038021041a000406881a51fa600340168035000e083401080d1033a06140d2869d025612ac0b98fa906663e5c3548c8311260dcc0b48196806b001c010812b00da01140394001800e1a7409584ab025a0034018873f0d820564329804d0002123c0704007800e028200fc021037e0192003c00d004205fa001c17d000600dc8dd40038022007c8ed91510212000c115847923fa4f1c0038035202211f490282fd240e00e48c58643032a031c3519121038a482a01cc011003e000c01084790a7606fc07284fb0012015c0d980f1210900d60108011003e000c23c853b037e0394004806b007e4a44078918b0366421200fc02109f20192001d151002201ac08493c7000e000c8c59291010e00fc842801f2021000e00891db045647f49e380070be24544010810900064044090803f20a243bc29d83fb00c23bcc89081bf0c3a3d7cb6c829b280209d490286a3068d000e8a880110042042413f80350f964aac001853b03da07bc27d805d2109007e13f94150f964aac98540118022008403281bf0042007c862829b001206740d3803880ef078436d844a8073421402081bf01ca00340109085231605949484037806e06fc14d9308806f00c40064011803e004404f801f803e00dc31a82011fba004c0338f4723763de401c801300ed00e609f853a806f3f7400f8067218a3de48fe808b0f4e4214280808323b6024490680370c4a023489040378106504401b81bf090a00e428740918bee43b2041c13b0026188c04184f302ee5132045c01f0bd6190c00984f31ef2022c0a380088117188c09d83db08de1adc14490f08107190c09d86b727a24f3203bc0090ca23a4a00fc01f08e201dc8f991fd05c63f7203bc077037e057c09d850080ef09bc1454071802e1262036c06904ed018e0e183650f8a07a43e3405d80ae03c202cca1703e22a0202bc36100860104009840b02260dbc49e80f705524aba01bc00b006e10e402b80d30872016402dc0310a7901662808057887200c422940538dba2014a288464809f1bdc20383e10342528a01cd3d113b900de018800d013d00c6009853a805300a48a3402f835a005c362824d0d86023c08f85f30ac207ec29d90ed06c60bdc9c4402983924512011c013021d008600680138026002c321802c8027002c3218023036e005c005801300421a74014802f025a036c25c402f8026005c00580ce8053005c00582ff084e09f40b540218026005c00580cf004206b40db8013002e002c28a889b00ae039425c40218026002c00b80cf0016005c0db8013157a12e2009c067004606dc7b28fd3004242ec4419119005247ec0178037035a004c30d8031236100de017813b036e008c00b8067004200a48fd8f65021204444bb80cb00ea199c0d19634805f066c0118017004203248d8802f02121eec09b402f804600840db819b019246c419d84ab23ee3f4c0188883223217b48a34029a17618b4a0d8075058d008601091d1002e06dc014897708463f4c34e93df27ce499c21780072012048c2ef8285005e47ec99b833500b244641a480210d3a10bc0db802f23f64cdc014926702464f7c00393e720120a147e991d1002e25dc21185df066a016488c83530ca2076a017c69d00420e2c8fc802923a2005c0db897709c642ec0e8871d230500a68e8819b0212451c0118fd30d3a04b402d93df086e00a40034021836e3d9c7b2836505aa008491d82a4804347440cd80231fa61a7402d93df000e00847e98109025a) (ReplayFast.packedGroup 5 0x5c997867902ce4232006c001147d0016002800d00020e2400b803315060da45578ab90006000400b80330a3e28ec3b286db0af214b41ee8a250cb248bc513400d80060004011847b13fa28ec3b2851f1512117464a85790a5a0f7450c8659245e291a002c003000200540028a571476354c45c878514ee043c288801308f61d9407c40058e96005c00680670002000c0d6846f021e00acb3996cd05d63a549ba954f095600141b1402b835a000c000846f027612c419588d309da1a2c9e68f0b01c600c200ac1ad000600043a5813b147611bc0878035001a019c3b280150962234c32184f91da500560d68001006e11bc09d89e1002613d4015836527ba12fc16a86051a1210b407186cb002900de0d6846f027627840f38959020a234a01ac0030002043c0098511147627f453b876506d21512006c00109d20032018c13b019900be1e3814a8053005c1d040278002005c1164025802e0e92010c0c1280e0962007c00114661eec08b400588de06b42588105001e12fc16a8013002a4fc41528005030e060c9be401588de0e3c34e87410c8500360068071002e05d40008081146e087403d400d8e22005c0c980710a3e14ec867400b8cae28f2003c0030c8500160008089075e27ca001c001000600940b68007035a572434a92a902760014018806706cd000e00386950006002c18792b280170004003800305ee002c081810504b6001c0a880148007000400580070d2a0034024825b0002001c001810502061a540068049001600840138757041e4fb4000800b001224e408c83ae804f0004010815103ce001c00181030d2a0034024800b000a232cb1793c90d3a01cc000881d0652099c9b8402182a2001c001810502061a54006804900161d4c1c140038016009c0008007000a002c34a808f0d1606b425a8477001a012401093c901da000c18b807280430004003869504a20034024802104b2202c1ca82c880430004005825a801b000400580070d2a0034128808f0c4600dc71783ef0592202c12d400d80420e4c010800b001a00d41c1400d8002002c0108009000a0034013871b231605640338501098a1a1a013c001013d00860c380070d2a1b0c0108236804b001c34a81ad25aa19ac1ed944325510016087800b02fa061c002400d800245ca003c0070016003447982a5030e105a003c007001a009c01280290d2219240c386410bf21762003c00d004a061c00385b901890096000800b0012003412d82b302a200944eb83830cf224e41de80df18fe4ddc11f4029800200bc0148027001a06b40be8641009a17e412f83411d2900be000802904f2009c0058009001a))) (q (ReplayFast.packedGroup 4 0x2ab402a8053005500560008011146e001400680170012169c0054011800600040028a3b0eca00440268643000600040028a33147647d432b89d1155a009445f40118002007c0068017000a004427d8015050e0f340ad813500410056001800114761d9432180010016003400b8005244e005437c923100b1007e0008003001a001400b80091476007c28f86430eca484a00fc0030002002c0068005002e00245198a3b003e2ab400e876500aa055c015ca1f02b629b200fc00100060014026800d002e00245198a3b0a56269c00f89d10eca26a4012c00d000a0bfc28080510029007e00080051466269c0068017001214ac0919309237d002e0008a3f00020014006801700120bec00582091445002e000800d00160abc3858a3705f6001400b8009000200b4507400b835a000c000800d0306179c33d82af0dde0bec0028017001228cc51d805906d21d9428f800b000600040128a3a801b0004517801f0019009644686ac803f00041fb822d1d4100360bd8005821e004c00f8001000a28bc1c48001004a01c451b800d005648bc5078a3d005b00bc51a402b8002289c0008a3d146a0f1402740258006000451d810f00ce1d9401580250002005c003809f002a0f24177837311860e6428640158002005c2f080148057001c01640158002) (q (ReplayFast.packedGroup 3 0x4c08780010eca003c01b801f002a4ac434f8b8b17fe01349cd80070cae048c2269018800b0074002800d005a003c00b8009071200ca007c765003a00d40118bff001e195c2be815314f100b63b2802c800b2afc00b8004805f002c0188017004e00ba000c001022d00ee00082d08073000446840378002077a01ac0010129000e000800305c9001604280048063000c05e401b8002006a017c0050006157a016c4d3000900ae0008976804b082c0024021823a001200fc11b0009007610b8004802b0b7c0024011822a0012006c2d90009002e1088005800600040088a37000a003400b8009001628cc51d801d002a) (ReplayFast.packedGroup 2 0x2c00080270052006a000c00b005e009400e800300e200ac01a8013021e11540008bff0cae00d4009803b11fd000e0028003002e2aea001c765003a00d400980fd021e2f941ef80090b2e1be43a788bb117a1e1c3e0800700061ad2003c01d006a004c0088021193605bc00c800700723f7a004c01d006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38542 : (runProg 6 (evenMask 217) (s38542,get4 s38542 0) p38542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h40 h60 h64 h79 h80 h84 h88 h100 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s38542 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,Z6995,(R u1 Z3 1)⟩,⟨(R u16 (R u15 Z729 15) 16),Z4742,(R (R Z7809 u40 40) u104 104),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1645,Z5147,Z1645,Z1645⟩,⟨(R u113 Z2556 113),Z5721,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z154,Z3820,(R (R Z7269 u40 40) u104 104),Z154⟩,⟨Z1108,(R Z4847 u126 126),Z1108,Z1108⟩,⟨(R Z1946 u40 40),(R (R Z5358 u20 20) u84 84),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2805,(R Z5864 u126 126),Z2805,Z2805⟩⟩,⟨⟨(R u103 Z336 103),Z4088,Z7555,(R u103 Z336 103)⟩,⟨Z1311,Z4962,Z1311,Z1311⟩,⟨Z2232,(R Z5462 u126 126),Z2232,Z2232⟩,⟨Z3037,Z6364,Z3037,Z3037⟩⟩,⟨⟨Z541,Z4428,(R (R Z7705 u40 40) u104 104),Z541⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5049 u126 126),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2339 45),Z5597,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3325,Z6662,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,Z7034,(R u65 Z30 65)⟩,⟨(R u16 Z791 16),Z4763,(R Z7836 u64 64),(R u16 Z791 16)⟩,⟨Z1723,(R Z5174 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2603 113),(R Z5752 u126 126),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z3866,(R Z7336 u88 88),Z194⟩,⟨(R Z1145 u88 88),(R Z4869 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1976 u104 104),(R (R (R Z5378 u20 20) u84 84) u100 100),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2835,Z6006,Z2835,Z2835⟩⟩,⟨⟨Z380,Z4148,(R (R (R Z7611 u40 40) u64 64) u104 104),Z380⟩,⟨Z1347,(R Z4981 u100 100),Z1347,Z1347⟩,⟨(R u60 Z2252 60),Z5498,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3061 60),(R Z6458 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z568,Z4532,Z7730,Z568⟩,⟨(R u93 Z1490 93),(R (R (R Z5086 u20 20) u84 84) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),Z5619,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3388,Z6776,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R (R Z7137 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R Z930 u84 84),Z4799,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1789,(R (R Z5316 u20 20) u84 84),Z1789,Z1789⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z5782 u100 100),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z269,Z3973,(R (R Z7374 u40 40) u104 104),Z269⟩,⟨Z1193,Z4908,Z1193,Z1193⟩,⟨(R u109 Z2122 109),(R (R (R Z5406 u20 20) u84 84) u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6078,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z455,(R (R Z4256 u20 20) u84 84),(R Z7658 u88 88),Z455⟩,⟨Z1386,Z5001,Z1386,Z1386⟩,⟨(R u45 Z2297 45),Z5527,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3179 u64 64),Z6544,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4588 u100 100),Z7751,(R u16 Z584 16)⟩,⟨(R u29 Z1507 29),Z5104,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),(R Z5653 u100 100),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,Z6841,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3759,Z7170,(R u1 Z101 1)⟩,⟨Z988,Z4822,Z988,Z988⟩,⟨(R Z1839 u40 40),(R (R (R Z5338 u20 20) u84 84) u126 126),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2763,Z5813,Z2763,Z2763⟩⟩,⟨⟨Z291,Z4047,(R (R Z7493 u40 40) u104 104),Z291⟩,⟨Z1221,(R (R Z4943 u20 20) u84 84),Z1221,Z1221⟩,⟨Z2199,Z5432,Z2199,Z2199⟩,⟨(R u60 Z2962 60),(R (R Z6202 u40 40) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z499,(R (R (R Z4308 u20 20) u84 84) u126 126),(R Z7676 u88 88),Z499⟩,⟨Z1413,(R Z5022 u106 106),Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R Z5568 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3259,(R (R Z6602 u40 40) u104 104),Z3259,Z3259⟩⟩,⟨⟨Z615,Z4691,Z7784,Z615⟩,⟨(R u29 Z1566 29),(R Z5125 u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),Z5679,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3533,(R Z6868 u64 64),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R (R Z7010 u40 40) u104 104),(R u1 Z13 1)⟩,⟨(R u16 (R u15 Z778 15) 16),Z4747,(R (R Z7815 u40 40) u104 104),(R u16 (R u15 Z778 15) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5152 u100 100),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2575,(R Z5733 u106 106),Z2575,Z2575⟩⟩,⟨⟨(R Z164 u20 20),Z3826,Z7275,(R Z164 u20 20)⟩,⟨Z1117,(R Z4852 u106 106),Z1117,Z1117⟩,⟨(R Z1950 u40 40),(R (R (R Z5363 u20 20) u84 84) u100 100),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2813 u39 39),Z5954,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z353,(R Z4113 u126 126),(R (R (R Z7570 u40 40) u88 88) u104 104),Z353⟩,⟨Z1322,Z4967,Z1322,Z1322⟩,⟨Z2238,(R (R Z5471 u100 100) u126 126),Z2238,Z2238⟩,⟨Z3043,Z6378,Z3043,Z3043⟩⟩,⟨⟨Z548,(R Z4463 u126 126),(R (R Z7710 u40 40) u104 104),Z548⟩,⟨(R u29 Z1470 29),(R Z5056 u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2381 u106 106) u126 126),Z5603,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3337,Z6704,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3647,(R Z7115 u88 88),Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4785 u20 20) u84 84),(R Z7847 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z5179,Z1736,Z1736⟩,⟨(R u113 Z2613 113),(R Z5757 u100 100),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,Z7350,(R u65 Z227 65)⟩,⟨Z1154,(R Z4884 u106 106),Z1154,Z1154⟩,⟨(R u103 Z2021 103),(R (R Z5384 u20 20) u84 84),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2847,Z6030,Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4155,(R Z7637 u88 88),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1354,Z4986,Z1354,Z1354⟩,⟨(R u60 Z2256 60),(R Z5504 u126 126),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3068 60),(R Z6474 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4547 u126 126),Z7735,(R u16 Z572 16)⟩,⟨(R u93 Z1494 93),Z5090,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2467,Z5624,Z2467,Z2467⟩,⟨Z3417,(R (R (R Z6821 u40 40) u88 88) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R (R Z7146 u40 40) u104 104),(R u65 Z67 65)⟩,⟨Z934,(R Z4803 u100 100),Z934,Z934⟩,⟨(R u103 Z1810 103),(R (R Z5321 u20 20) u84 84),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2708 113),(R Z5797 u106 106),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z275,(R (R Z3985 u20 20) u84 84),Z7378,Z275⟩,⟨(R Z1198 u88 88),Z4912,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2151,(R (R Z5411 u20 20) u84 84),Z2151,Z2151⟩,⟨Z2893,Z6090,Z2893,Z2893⟩⟩,⟨⟨Z471,(R (R Z4270 u20 20) u84 84),(R (R (R Z7662 u40 40) u88 88) u104 104),Z471⟩,⟨Z1395,Z5006,Z1395,Z1395⟩,⟨(R u45 Z2303 45),Z5538,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3183,Z6560,Z3183,Z3183⟩⟩,⟨⟨Z594,Z4603,(R Z7758 u64 64),Z594⟩,⟨(R u93 Z1527 93),Z5110,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),Z5658,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3489,(R (R Z6848 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R (R Z7240 u40 40) u104 104),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R Z4828 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,(R (R Z5343 u20 20) u84 84),Z1871,Z1871⟩,⟨Z2773,(R (R Z5841 u106 106) u126 126),Z2773,Z2773⟩⟩,⟨⟨Z295,(R (R Z4058 u20 20) u84 84),(R (R Z7514 u40 40) u104 104),Z295⟩,⟨(R Z1227 u20 20),(R (R Z4948 u20 20) u84 84),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2212,Z5437,Z2212,Z2212⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6254,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z509 u106 106),Z4319,(R Z7685 u88 88),(R Z509 u106 106)⟩,⟨(R u60 Z1423 60),(R Z5027 u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2326 109),Z5576,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3298,(R (R Z6610 u40 40) u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4715 u126 126),(R (R Z7797 u40 40) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),(R Z5131 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),Z5694,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3545,Z6881,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R (R (R Z7015 u40 40) u64 64) u104 104),(R u65 Z20 65)⟩,⟨(R u16 (R u15 Z782 15) 16),Z4753,Z7821,(R u16 (R u15 Z782 15) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5158 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z5738,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z172,Z3830,(R Z7286 u64 64),Z172⟩,⟨Z1128,Z4858,Z1128,Z1128⟩,⟨Z1967,(R (R Z5368 u20 20) u84 84),Z1967,Z1967⟩,⟨(R u103 Z2821 103),(R Z5982 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z358 16),Z4120,(R (R Z7589 u40 40) u104 104),(R u16 Z358 16)⟩,⟨Z1330,(R Z4972 u106 106),Z1330,Z1330⟩,⟨Z2242,(R Z5479 u126 126),Z2242,Z2242⟩,⟨(R Z3048 u124 124),Z6392,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4511,Z7715,(R Z560 u79 79)⟩,⟨(R u29 Z1477 29),(R (R Z5076 u20 20) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z5608 u100 100),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3355,(R (R Z6740 u40 40) u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,Z7125,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4789 u20 20) u84 84) u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5185 u126 126),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2617 113),(R (R Z5770 u100 100) u106 106),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z3879,Z7355,Z247⟩,⟨Z1167,(R Z4896 u126 126),Z1167,Z1167⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5389 u20 20) u84 84),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6048,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4171,(R (R Z7642 u64 64) u88 88),(R u1 Z408 1)⟩,⟨Z1358,Z4991,Z1358,Z1358⟩,⟨(R u60 Z2261 60),Z5510,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6504 u40 40) u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4555 u100 100),(R (R Z7742 u40 40) u104 104),(R u16 Z576 16)⟩,⟨(R u93 Z1499 93),(R Z5095 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2484 u80 80),(R Z5637 u106 106),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3434,Z6829,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R (R (R Z7151 u40 40) u64 64) u104 104),(R u65 Z71 65)⟩,⟨(R Z960 u20 20),(R Z4811 u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1822,(R (R Z5326 u20 20) u84 84),Z1822,Z1822⟩,⟨Z2731,Z5802,Z2731,Z2731⟩⟩,⟨⟨Z282,Z4008,(R Z7382 u64 64),Z282⟩,⟨Z1204,Z4917,Z1204,Z1204⟩,⟨Z2158,Z5420,Z2158,Z2158⟩,⟨(R u113 Z2933 113),(R (R Z6140 u40 40) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z478,(R (R (R Z4286 u20 20) u84 84) u106 106),(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),Z478⟩,⟨Z1404,Z5011,Z1404,Z1404⟩,⟨(R u109 Z2314 109),(R Z5545 u100 100),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3235 u64 64),(R (R Z6572 u40 40) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z601,(R Z4616 u126 126),(R (R Z7770 u40 40) u104 104),Z601⟩,⟨(R u93 Z1532 93),Z5115,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2514 113),(R Z5666 u100 100),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3500,(R (R Z6856 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R (R Z7249 u40 40) u104 104),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z4834,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),(R (R Z5348 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2782 u126 126),(R (R Z5848 u106 106) u126 126),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z299,Z4069,(R (R Z7539 u40 40) u104 104),Z299⟩,⟨(R u93 Z1286 93),Z4953,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2219,Z5442,Z2219,Z2219⟩,⟨(R u60 Z3000 60),Z6276,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u15 Z513 15),Z4334,(R (R Z7689 u40 40) u104 104),(R u15 Z513 15)⟩,⟨(R Z1434 u20 20),(R Z5038 u106 106),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2331 45),Z5583,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R Z6618 u40 40) u104 104),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R Z696 u13 13),Z4733,(R (R Z7801 u40 40) u104 104),(R Z696 u13 13)⟩,⟨(R u93 Z1592 93),Z5137,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2532 49),Z5704,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3563,(R (R Z6951 u40 40) u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,Z7022,(R u65 Z25 65)⟩,⟨(R u16 (R u15 Z786 15) 16),Z4757,Z7830,(R u16 (R u15 Z786 15) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5163 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),(R Z5745 u126 126),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3860,Z7330,(R (R Z190 u84 84) u100 100)⟩,⟨Z1141,(R Z4863 u100 100),Z1141,Z1141⟩,⟨(R Z1972 u104 104),(R (R (R Z5373 u20 20) u84 84) u100 100),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2829 103),Z5994,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z365,Z4132,(R (R Z7606 u40 40) u104 104),Z365⟩,⟨Z1336,(R Z4977 u126 126),Z1336,Z1336⟩,⟨Z2246,(R (R Z5492 u106 106) u126 126),Z2246,Z2246⟩,⟨(R u60 Z3054 60),(R (R Z6420 u40 40) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z564 u79 79),Z4520,Z7721,(R Z564 u79 79)⟩,⟨(R u93 Z1486 93),(R (R (R Z5081 u20 20) u84 84) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),(R Z5613 u100 100),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3375,Z6757,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,Z7130,(R u1 Z43 1)⟩,⟨(R Z907 u20 20),(R (R Z4794 u20 20) u84 84),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1765,(R Z5192 u126 126),Z1765,Z1765⟩,⟨(R Z2651 u20 20),(R (R Z5777 u100 100) u126 126),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z262,Z3883,(R (R Z7370 u40 40) u104 104),Z262⟩,⟨Z1173,(R Z4903 u126 126),Z1173,Z1173⟩,⟨(R u103 Z2029 103),(R (R (R (R Z5401 u20 20) u84 84) u106 106) u126 126),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2868,Z6062,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z441 65),(R Z4184 u126 126),(R Z7649 u88 88),(R u65 Z441 65)⟩,⟨Z1369,Z4996,Z1369,Z1369⟩,⟨(R (R Z2291 u106 106) u124 124),Z5517,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6536,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z580,(R Z4568 u100 100),(R (R Z7746 u40 40) u104 104),Z580⟩,⟨(R u29 Z1503 29),(R Z5100 u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2490 49),(R Z5645 u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,Z6833,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,Z7158,(R u1 Z91 1)⟩,⟨(R Z983 u84 84),(R Z4816 u100 100),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1832,(R (R (R Z5333 u20 20) u84 84) u106 106),Z1832,Z1832⟩,⟨Z2749,Z5807,Z2749,Z2749⟩⟩,⟨⟨Z287,(R Z4023 u106 106),Z7389,Z287⟩,⟨Z1211,(R (R Z4939 u20 20) u84 84),Z1211,Z1211⟩,⟨Z2162,Z5426,Z2162,Z2162⟩,⟨Z2946,Z6170,Z2946,Z2946⟩⟩,⟨⟨Z488,(R (R Z4295 u20 20) u84 84),(R Z7671 u88 88),Z488⟩,⟨Z1409,(R Z5016 u100 100),Z1409,Z1409⟩,⟨(R u109 Z2318 109),Z5553,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3244,Z6586,Z3244,Z3244⟩⟩,⟨⟨Z611,(R Z4659 u106 106),(R (R Z7774 u40 40) u104 104),Z611⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5120 u106 106),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2518 113),(R Z5671 u100 100),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3506,(R (R Z6860 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,Z7259,(R u65 Z129 65)⟩,⟨Z1098,(R Z4839 u100 100),Z1098,Z1098⟩,⟨Z1924,(R (R (R Z5353 u20 20) u84 84) u100 100),Z1924,Z1924⟩,⟨(R Z2786 u126 126),(R Z5855 u126 126),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z329,(R Z4082 u100 100),(R (R Z7543 u40 40) u104 104),Z329⟩,⟨(R u93 Z1299 93),Z4957,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2224,Z5455,Z2224,Z2224⟩,⟨(R u60 Z3006 60),Z6352,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u15 Z525 15),Z4356,Z7698,(R u15 Z525 15)⟩,⟨Z1451,Z5043,Z1451,Z1451⟩,⟨(R u45 Z2335 45),Z5589,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R (R Z6626 u40 40) u64 64) u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z719 u80 80),Z4738,(R (R Z7805 u40 40) u104 104),(R Z719 u80 80)⟩,⟨(R u16 Z1618 16),Z5142,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2552 113),(R (R Z5715 u100 100) u126 126),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3572,(R Z6979 u88 88),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R (R Z7001 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R u16 (R u15 Z730 15) 16),(R Z4744 u106 106),(R (R Z7810 u40 40) u104 104),(R u16 (R u15 Z730 15) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5148 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R Z5723 u126 126),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z159,Z3821,(R (R Z7270 u40 40) u104 104),Z159⟩,⟨Z1111,Z4848,Z1111,Z1111⟩,⟨(R Z1947 u40 40),(R (R Z5359 u20 20) u84 84),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2809,Z5865,Z2809,Z2809⟩⟩,⟨⟨(R u103 Z342 103),(R Z4095 u106 106),Z7558,(R u103 Z342 103)⟩,⟨Z1315,(R Z4964 u126 126),Z1315,Z1315⟩,⟨Z2235,Z5463,Z2235,Z2235⟩,⟨Z3038,(R (R Z6370 u40 40) u104 104),Z3038,Z3038⟩⟩,⟨⟨Z542,(R Z4432 u100 100),(R (R Z7706 u40 40) u104 104),Z542⟩,⟨(R (R Z1465 u84 84) u124 124),Z5050,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2357 109),Z5599,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3326,Z6666,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R (R Z7087 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u16 Z794 16),(R Z4766 u126 126),Z7840,(R u16 Z794 16)⟩,⟨Z1729,(R (R Z5176 u106 106) u126 126),Z1729,Z1729⟩,⟨(R u113 Z2604 113),(R (R Z5754 u100 100) u106 106),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R Z7341 u88 88),(R u1 Z195 1)⟩,⟨Z1146,Z4872,Z1146,Z1146⟩,⟨(R u103 Z2015 103),(R (R (R (R Z5380 u20 20) u84 84) u100 100) u126 126),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2840,Z6008,Z2840,Z2840⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4150 u100 100),(R Z7633 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1348,Z4982,Z1348,Z1348⟩,⟨Z2253,Z5499,Z2253,Z2253⟩,⟨(R u60 Z3062 60),(R (R (R Z6462 u40 40) u88 88) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z569,Z4535,(R Z7731 u64 64),Z569⟩,⟨(R u93 Z1491 93),(R (R Z5087 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5620,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3390,(R Z6778 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,Z7138,(R u65 Z64 65)⟩,⟨(R Z931 u84 84),Z4800,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1791 u39 39),(R (R (R Z5317 u20 20) u84 84) u100 100),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R Z5784 u100 100) u126 126),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z270,Z3976,(R (R Z7375 u40 40) u104 104),Z270⟩,⟨(R Z1195 u88 88),Z4909,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z5407 u20 20) u84 84),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6082,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z459,(R (R Z4258 u20 20) u84 84),(R (R Z7659 u64 64) u88 88),Z459⟩,⟨Z1388,(R Z5002 u100 100),Z1388,Z1388⟩,⟨(R u45 Z2298 45),Z5533,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3180 u64 64),Z6546,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z585,(R Z4595 u106 106),Z7752,Z585⟩,⟨(R u29 Z1508 29),(R Z5105 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),Z5654,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3469,Z6842,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,Z7177,(R u1 Z102 1)⟩,⟨Z1042,Z4825,Z1042,Z1042⟩,⟨(R Z1840 u40 40),(R (R Z5340 u20 20) u84 84),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2764,(R Z5816 u126 126),Z2764,Z2764⟩⟩,⟨⟨Z292,Z4048,(R (R (R Z7504 u40 40) u88 88) u104 104),Z292⟩,⟨(R Z1224 u20 20),(R (R (R Z4945 u20 20) u84 84) u106 106),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2209,(R Z5433 u100 100),Z2209,Z2209⟩,⟨Z2965,Z6218,Z2965,Z2965⟩⟩,⟨⟨Z502,(R (R Z4310 u20 20) u84 84),(R Z7679 u88 88),Z502⟩,⟨Z1416,Z5023,Z1416,Z1416⟩,⟨(R u109 Z2323 109),(R (R Z5570 u106 106) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3260,(R (R Z6604 u40 40) u104 104),Z3260,Z3260⟩⟩,⟨⟨(R Z616 u80 80),Z4693,(R Z7786 u64 64),(R Z616 u80 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5126,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2525 49),(R Z5688 u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3536,Z6871,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R (R Z7011 u40 40) u104 104),(R u1 Z15 1)⟩,⟨(R u16 (R u15 Z779 15) 16),(R Z4749 u126 126),(R (R (R Z7816 u40 40) u64 64) u104 104),(R u16 (R u15 Z779 15) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5153 u100 100),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R Z5734 u106 106),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3827,(R Z7277 u64 64),(R Z165 u20 20)⟩,⟨Z1119,Z4854,Z1119,Z1119⟩,⟨Z1956,(R (R Z5364 u20 20) u84 84),Z1956,Z1956⟩,⟨(R u103 Z2816 103),Z5962,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z354,(R Z4115 u126 126),(R Z7571 u88 88),Z354⟩,⟨Z1323,Z4968,Z1323,Z1323⟩,⟨Z2239,(R Z5474 u106 106),Z2239,Z2239⟩,⟨Z3044,Z6382,Z3044,Z3044⟩⟩,⟨⟨Z554,(R Z4474 u100 100),(R (R (R Z7711 u40 40) u64 64) u104 104),Z554⟩,⟨(R u29 Z1472 29),(R (R Z5073 u20 20) u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2382,Z5604,Z2382,Z2382⟩,⟨Z3339,(R Z6708 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z7118,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4786 u20 20) u84 84),(R Z7852 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,(R Z5181 u126 126),Z1737,Z1737⟩,⟨(R u113 Z2614 113),(R (R Z5759 u100 100) u126 126),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3876,(R Z7352 u64 64),(R u65 Z232 65)⟩,⟨Z1155,(R Z4885 u106 106),Z1155,Z1155⟩,⟨(R u103 Z2022 103),(R (R Z5385 u20 20) u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2853,Z6034,Z2853,Z2853⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4163 u106 106),(R Z7638 u88 88),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1355,Z4987,Z1355,Z1355⟩,⟨Z2257,Z5505,Z2257,Z2257⟩,⟨(R u60 Z3072 60),Z6494,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z573,(R Z4548 u126 126),Z7738,Z573⟩,⟨(R u93 Z1495 93),Z5091,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2473,(R Z5632 u106 106),Z2473,Z2473⟩,⟨Z3422,(R Z6822 u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R (R Z7147 u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z936,Z4804,Z936,Z936⟩,⟨(R Z1815 u100 100),(R (R Z5322 u20 20) u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2713 113),(R Z5798 u106 106),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z276,(R (R Z3986 u20 20) u84 84),Z7379,Z276⟩,⟨(R Z1199 u88 88),(R Z4914 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2152,(R (R (R Z5413 u20 20) u84 84) u126 126),Z2152,Z2152⟩,⟨(R u49 Z2895 49),Z6094,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z472,(R (R Z4272 u20 20) u84 84),(R (R (R Z7663 u40 40) u88 88) u104 104),Z472⟩,⟨Z1396,Z5007,Z1396,Z1396⟩,⟨(R u45 Z2306 45),(R Z5540 u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,Z6564,Z3211,Z3211⟩⟩,⟨⟨Z595,Z4607,(R Z7767 u64 64),Z595⟩,⟨(R u93 Z1528 93),Z5111,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),Z5659,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3491,Z6849,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,Z7241,(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),Z4829,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1879 45),(R (R (R Z5345 u20 20) u84 84) u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2776,(R Z5843 u106 106),Z2776,Z2776⟩⟩,⟨⟨Z296,(R (R Z4060 u20 20) u84 84),Z7519,Z296⟩,⟨Z1254,(R (R (R Z4950 u20 20) u84 84) u126 126),Z1254,Z1254⟩,⟨Z2213,Z5438,Z2213,Z2213⟩,⟨(R (R Z2996 u106 106) u124 124),Z6258,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z510 u106 106),Z4320,(R (R Z7686 u64 64) u88 88),(R Z510 u106 106)⟩,⟨(R u60 Z1426 60),Z5028,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2328 109),Z5577,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3299,(R (R Z6612 u40 40) u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4716 u126 126),(R (R Z7798 u40 40) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z5132,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),(R Z5696 u126 126),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3546,(R Z6882 u64 64),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,Z7016,(R u65 Z21 65)⟩,⟨(R u16 (R u15 Z783 15) 16),Z4754,(R Z7822 u64 64),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5159,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z5739,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z178,Z3854,(R Z7291 u64 64),Z178⟩,⟨Z1138,(R Z4859 u100 100),Z1138,Z1138⟩,⟨Z1968,(R (R Z5369 u20 20) u84 84),Z1968,Z1968⟩,⟨Z2822,Z5988,Z2822,Z2822⟩⟩,⟨⟨Z359,(R (R Z4126 u20 20) u84 84),Z7591,Z359⟩,⟨Z1332,Z4973,Z1332,Z1332⟩,⟨Z2243,Z5480,Z2243,Z2243⟩,⟨(R Z3049 u124 124),Z6396,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4515 u100 100),Z7716,(R Z561 u79 79)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5077 u20 20) u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2394 45),(R (R Z5610 u100 100) u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3357,Z6745,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,Z7126,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4790 u20 20) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1761 u100 100),Z5186,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2626,(R (R (R Z5772 u100 100) u106 106) u126 126),Z2626,Z2626⟩⟩,⟨⟨Z256,Z3880,(R (R Z7362 u40 40) u104 104),Z256⟩,⟨Z1169,Z4897,Z1169,Z1169⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R (R Z5397 u20 20) u84 84) u106 106),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6050,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),Z4172,(R (R (R Z7644 u40 40) u88 88) u104 104),(R u1 Z420 1)⟩,⟨Z1359,(R Z4992 u100 100),Z1359,Z1359⟩,⟨(R u60 Z2262 60),Z5512,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6524,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4563 u100 100) u106 106),(R (R Z7743 u40 40) u104 104),(R u16 Z577 16)⟩,⟨Z1500,Z5096,Z1500,Z1500⟩,⟨(R (R Z2485 u80 80) u104 104),Z5638,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3452,Z6830,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3722,Z7152,Z88⟩,⟨Z962,Z4812,Z962,Z962⟩,⟨Z1826,(R (R Z5328 u20 20) u84 84),Z1826,Z1826⟩,⟨Z2734,Z5803,Z2734,Z2734⟩⟩,⟨⟨Z284,(R Z4010 u100 100),Z7383,Z284⟩,⟨Z1205,(R Z4919 u126 126),Z1205,Z1205⟩,⟨Z2159,Z5422,Z2159,Z2159⟩,⟨(R u113 Z2934 113),Z6146,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z481,(R (R Z4290 u20 20) u84 84),(R Z7667 u88 88),Z481⟩,⟨Z1406,(R Z5012 u100 100),Z1406,Z1406⟩,⟨(R u109 Z2315 109),(R Z5546 u100 100),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3237,Z6574,Z3237,Z3237⟩⟩,⟨⟨Z605,Z4619,(R (R Z7771 u40 40) u104 104),Z605⟩,⟨(R u93 Z1534 93),Z5116,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),(R Z5667 u100 100),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3501,(R (R Z6857 u40 40) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,Z7250,(R u65 Z126 65)⟩,⟨Z1091,(R Z4836 u126 126),Z1091,Z1091⟩,⟨(R u109 Z1906 109),(R (R (R Z5350 u20 20) u84 84) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2783,(R Z5849 u106 106),Z2783,Z2783⟩⟩,⟨⟨Z300,Z4078,(R (R Z7540 u40 40) u104 104),Z300⟩,⟨(R u93 Z1287 93),Z4954,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2220,Z5443,Z2220,Z2220⟩,⟨(R u60 Z3002 60),Z6280,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u15 Z518 15),Z4336,Z7691,(R u15 Z518 15)⟩,⟨Z1440,(R (R Z5040 u106 106) u126 126),Z1440,Z1440⟩,⟨(R u45 Z2332 45),(R Z5586 u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z6620 u40 40) u104 104),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z714,(R (R Z4735 u20 20) u84 84),(R (R (R Z7802 u40 40) u64 64) u104 104),Z714⟩,⟨(R u93 Z1594 93),(R Z5138 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),(R Z5707 u126 126),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3564,Z6952,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,Z7024,(R u65 Z26 65)⟩,⟨(R u16 (R u15 Z787 15) 16),(R Z4758 u100 100),(R Z7831 u64 64),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5164,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),Z5746,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3861,(R Z7333 u88 88),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1142 u88 88),(R Z4864 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1973 u104 104),(R (R (R (R Z5375 u20 20) u84 84) u100 100) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2830 103),Z5996,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z367 16),Z4134,(R (R Z7607 u40 40) u104 104),(R u16 Z367 16)⟩,⟨Z1337,Z4978,Z1337,Z1337⟩,⟨(R u60 Z2248 60),(R Z5493 u106 106),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3055 60),Z6426,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z565,(R Z4527 u106 106),Z7724,Z565⟩,⟨(R u93 Z1487 93),(R (R Z5082 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5615 u100 100) u126 126),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3376,(R Z6763 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3674,Z7131,(R u1 Z44 1)⟩,⟨Z926,(R (R Z4795 u20 20) u84 84),Z926,Z926⟩,⟨Z1773,(R (R Z5313 u20 20) u84 84),Z1773,Z1773⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z5778 u100 100),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z263,Z3884,(R (R Z7371 u40 40) u104 104),Z263⟩,⟨Z1186,(R (R Z4905 u20 20) u84 84),Z1186,Z1186⟩,⟨Z2083,(R (R (R Z5402 u20 20) u84 84) u106 106),Z2083,Z2083⟩,⟨Z2871,Z6066,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z446 65),Z4187,(R (R Z7651 u64 64) u88 88),(R u65 Z446 65)⟩,⟨Z1380,Z4997,Z1380,Z1380⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),(R Z5519 u126 126),(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6538 u40 40) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z581,(R Z4575 u100 100),(R (R (R Z7747 u40 40) u64 64) u104 104),Z581⟩,⟨(R u29 Z1504 29),Z5101,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2491 49),Z5646,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3462,(R Z6838 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,Z7160,(R u1 Z92 1)⟩,⟨(R Z984 u84 84),Z4817,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1833,(R (R Z5334 u20 20) u84 84),Z1833,Z1833⟩,⟨Z2750,(R Z5809 u126 126),Z2750,Z2750⟩⟩,⟨⟨Z288,Z4035,(R Z7391 u64 64),Z288⟩,⟨Z1215,(R (R Z4940 u20 20) u84 84),Z1215,Z1215⟩,⟨Z2189,Z5427,Z2189,Z2189⟩,⟨(R u60 Z2958 60),Z6180,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z491,(R (R Z4296 u20 20) u84 84),(R (R Z7672 u64 64) u88 88),Z491⟩,⟨Z1410,(R Z5017 u100 100),Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z5554,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3245,Z6590,Z3245,Z3245⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4667 u106 106) u126 126),(R (R (R Z7775 u40 40) u64 64) u104 104),(R Z612 u80 80)⟩,⟨(R u29 Z1557 29),Z5121,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2519 113),(R Z5673 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3527,(R (R Z6861 u40 40) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R (R Z7265 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1101,Z4840,Z1101,Z1101⟩,⟨Z1930,(R (R Z5354 u20 20) u84 84),Z1930,Z1930⟩,⟨Z2787,Z5856,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z330 103),(R Z4083 u100 100),(R (R Z7544 u40 40) u104 104),(R u103 Z330 103)⟩,⟨Z1304,(R Z4959 u106 106),Z1304,Z1304⟩,⟨Z2225,(R Z5457 u106 106),Z2225,Z2225⟩,⟨(R u60 Z3007 60),(R Z6354 u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4363 u126 126),Z7699,(R u15 Z530 15)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5045 u126 126),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2336 45),(R Z5591 u106 106),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3317,(R (R (R Z6628 u40 40) u64 64) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z720 u80 80),Z4739,(R (R Z7806 u40 40) u104 104),(R Z720 u80 80)⟩,⟨(R u16 Z1623 16),Z5143,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2553 113),(R Z5718 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3575,(R (R Z6984 u40 40) u104 104),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,Z7003,(R u1 Z8 1)⟩,⟨(R u16 (R u15 Z733 15) 16),Z4745,(R (R (R Z7811 u40 40) u64 64) u104 104),(R u16 (R u15 Z733 15) 16)⟩,⟨(R Z1654 u88 88),(R (R Z5150 u100 100) u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2558 113),Z5724,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3823,(R (R (R Z7271 u40 40) u64 64) u104 104),(R Z162 u20 20)⟩,⟨Z1114,(R Z4849 u100 100),Z1114,Z1114⟩,⟨(R Z1948 u40 40),(R (R (R Z5361 u20 20) u84 84) u126 126),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2810 u39 39),(R Z5868 u126 126),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z345 103),Z4104,Z7564,(R u103 Z345 103)⟩,⟨Z1316,Z4965,Z1316,Z1316⟩,⟨Z2236,(R Z5464 u100 100),Z2236,Z2236⟩,⟨Z3041,(R (R Z6372 u40 40) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z546,(R Z4443 u106 106),(R (R Z7707 u40 40) u104 104),Z546⟩,⟨(R u29 Z1468 29),(R Z5052 u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),(R Z5601 u106 106),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3333,Z6676,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R (R Z7099 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u16 Z803 16),Z4767,(R Z7841 u64 64),(R u16 Z803 16)⟩,⟨Z1730,(R Z5177 u106 106),Z1730,Z1730⟩,⟨(R u113 Z2605 113),(R Z5755 u100 100),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R (R Z7345 u40 40) u104 104),(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),(R Z4874 u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2016 103),(R (R (R Z5381 u20 20) u84 84) u100 100),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2841,Z6014,Z2841,Z2841⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4151 u100 100),(R (R (R Z7635 u40 40) u88 88) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1349,(R Z4984 u106 106),Z1349,Z1349⟩,⟨(R u60 Z2254 60),(R Z5501 u126 126),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3066 60),(R (R (R Z6464 u40 40) u88 88) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4536,(R (R Z7733 u40 40) u104 104),(R u16 Z570 16)⟩,⟨(R u93 Z1492 93),Z5088,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,Z5621,Z2435,Z2435⟩,⟨Z3395,(R (R Z6798 u40 40) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,Z7139,(R u65 Z65 65)⟩,⟨(R Z932 u84 84),Z4801,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u103 Z1808 103),(R (R Z5318 u20 20) u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R Z5788 u100 100) u126 126),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z271,Z3979,(R (R (R Z7376 u40 40) u64 64) u104 104),Z271⟩,⟨(R Z1196 u88 88),Z4910,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2133 u106 106),(R (R Z5408 u20 20) u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6084,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z460,(R (R Z4262 u20 20) u84 84),(R (R (R Z7660 u40 40) u88 88) u104 104),Z460⟩,⟨Z1391,Z5003,Z1391,Z1391⟩,⟨(R u45 Z2299 45),(R Z5535 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3181 u64 64),Z6548,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z589,(R Z4596 u106 106),Z7755,Z589⟩,⟨(R u29 Z1509 29),(R Z5108 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),(R Z5656 u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3472,Z6845,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,(R (R Z7207 u40 40) u104 104),(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),Z4826,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1841 u40 40),(R (R Z5341 u20 20) u84 84),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2770,(R Z5838 u106 106),Z2770,Z2770⟩⟩,⟨⟨Z293,Z4051,(R Z7505 u88 88),Z293⟩,⟨Z1225,(R (R Z4946 u20 20) u84 84),Z1225,Z1225⟩,⟨Z2210,Z5434,Z2210,Z2210⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6224,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4312 u20 20) u84 84),(R (R Z7681 u64 64) u88 88),(R Z507 u106 106)⟩,⟨(R u60 Z1417 60),Z5024,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2324 109),(R Z5571 u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3261,(R (R Z6606 u40 40) u104 104),Z3261,Z3261⟩⟩,⟨⟨(R Z617 u80 80),Z4695,Z7794,(R Z617 u80 80)⟩,⟨(R u29 Z1568 29),Z5127,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),(R (R Z5691 u106 106) u126 126),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3538,Z6872,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R (R Z7013 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u16 (R u15 Z780 15) 16),Z4750,(R (R (R Z7817 u40 40) u64 64) u104 104),(R u16 (R u15 Z780 15) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5155 u100 100) u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R (R Z5736 u106 106) u126 126),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3828,Z7280,(R Z166 u20 20)⟩,⟨Z1120,Z4855,Z1120,Z1120⟩,⟨Z1957,(R (R (R Z5366 u20 20) u84 84) u106 106),Z1957,Z1957⟩,⟨Z2818,Z5966,Z2818,Z2818⟩⟩,⟨⟨(R u16 Z355 16),(R Z4116 u126 126),(R (R Z7580 u40 40) u104 104),(R u16 Z355 16)⟩,⟨Z1327,(R Z4969 u100 100),Z1327,Z1327⟩,⟨Z2240,Z5475,Z2240,Z2240⟩,⟨(R Z3046 u124 124),Z6384,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z558,(R Z4476 u100 100),Z7712,Z558⟩,⟨(R u29 Z1473 29),(R (R Z5074 u20 20) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),(R Z5606 u126 126),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3351,(R (R Z6723 u40 40) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,Z7121,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4787 u20 20) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1757,Z5182,Z1757,Z1757⟩,⟨(R u113 Z2615 113),(R (R Z5768 u100 100) u106 106),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3877,Z7353,(R u65 Z233 65)⟩,⟨Z1158,(R (R Z4887 u106 106) u126 126),Z1158,Z1158⟩,⟨(R u103 Z2023 103),(R (R Z5386 u20 20) u84 84),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6038,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4164 u106 106),(R Z7640 u88 88),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1356,(R Z4989 u126 126),Z1356,Z1356⟩,⟨(R u60 Z2258 60),(R Z5508 u126 126),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6496,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z574,Z4551,(R Z7740 u64 64),Z574⟩,⟨(R u93 Z1496 93),(R Z5092 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2482 u104 104),(R Z5633 u106 106),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3425,(R Z6826 u88 88),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R (R Z7148 u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R Z957 u20 20),(R Z4806 u106 106),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1820,(R (R Z5323 u20 20) u84 84),Z1820,Z1820⟩,⟨(R u113 Z2714 113),(R (R Z5800 u106 106) u126 126),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z277,(R (R Z3988 u20 20) u84 84),Z7380,Z277⟩,⟨Z1200,Z4915,Z1200,Z1200⟩,⟨Z2156,(R (R Z5414 u20 20) u84 84),Z2156,Z2156⟩,⟨(R u113 Z2921 113),(R Z6122 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z475,(R (R (R Z4274 u20 20) u84 84) u100 100),(R (R (R Z7664 u40 40) u88 88) u104 104),Z475⟩,⟨Z1401,Z5008,Z1401,Z1401⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5541,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3233 u64 64),(R Z6566 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z599,Z4608,(R Z7768 u64 64),Z599⟩,⟨(R u93 Z1529 93),(R Z5113 u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2512 113),(R Z5661 u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3495,Z6850,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,Z7245,(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),(R Z4831 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1880 45),(R (R Z5346 u20 20) u84 84),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2779,(R (R Z5845 u106 106) u126 126),Z2779,Z2779⟩⟩,⟨⟨Z297,Z4063,(R (R Z7523 u40 40) u104 104),Z297⟩,⟨(R u29 Z1255 29),(R (R Z4951 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2217,Z5439,Z2217,Z2217⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z6262 u40 40) u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z511 u106 106),Z4328,(R (R Z7687 u64 64) u88 88),(R Z511 u106 106)⟩,⟨(R u60 Z1429 60),(R Z5036 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2329,(R Z5579 u126 126),Z2329,Z2329⟩,⟨Z3300,(R (R Z6614 u40 40) u104 104),Z3300,Z3300⟩⟩,⟨⟨Z671,Z4719,(R (R Z7799 u40 40) u104 104),Z671⟩,⟨(R u93 Z1583 93),Z5133,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2530 49),(R Z5700 u126 126),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3547,(R (R Z6893 u40 40) u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,Z7017,(R u65 Z23 65)⟩,⟨(R u16 (R u15 Z784 15) 16),Z4755,Z7824,(R u16 (R u15 Z784 15) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5160,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),(R Z5741 u126 126),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3858,(R (R Z7312 u40 40) u104 104),(R Z188 u84 84)⟩,⟨Z1139,(R (R Z4861 u100 100) u106 106),Z1139,Z1139⟩,⟨Z1969,(R (R (R Z5371 u20 20) u84 84) u126 126),Z1969,Z1969⟩,⟨(R u103 Z2823 103),Z5990,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4128 u20 20) u84 84),(R (R Z7597 u40 40) u104 104),(R u16 Z361 16)⟩,⟨Z1333,Z4974,Z1333,Z1333⟩,⟨Z2244,(R Z5489 u106 106),Z2244,Z2244⟩,⟨(R Z3050 u124 124),Z6414,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z562,(R Z4516 u100 100),(R Z7717 u64 64),Z562⟩,⟨(R u93 Z1484 93),(R (R (R Z5078 u20 20) u84 84) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z5611 u100 100),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3359,Z6753,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3660,Z7128,(R u1 Z41 1)⟩,⟨Z883,(R (R (R Z4792 u20 20) u84 84) u106 106),Z883,Z883⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5188 u126 126),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2628,(R (R Z5773 u100 100) u106 106),Z2628,Z2628⟩⟩,⟨⟨Z257,Z3881,Z7363,Z257⟩,⟨Z1171,(R Z4899 u126 126),Z1171,Z1171⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z5398 u20 20) u84 84) u106 106),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z6054 u88 88),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4175,(R Z7645 u88 88),(R u65 Z434 65)⟩,⟨Z1360,Z4993,Z1360,Z1360⟩,⟨Z2275,(R Z5514 u106 106),Z2275,Z2275⟩,⟨(R (R u60 Z3078 60) u64 64),Z6528,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4564 u100 100) u106 106),(R (R Z7744 u40 40) u104 104),(R u16 Z578 16)⟩,⟨(R u29 Z1501 29),Z5097,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z5641 u126 126),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3456,(R (R Z6831 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,Z7155,(R u1 Z89 1)⟩,⟨Z979,Z4813,Z979,Z979⟩,⟨Z1827,(R (R Z5329 u20 20) u84 84),Z1827,Z1827⟩,⟨Z2737,(R Z5805 u126 126),Z2737,Z2737⟩⟩,⟨⟨Z285,(R Z4011 u100 100),Z7385,Z285⟩,⟨Z1209,Z4920,Z1209,Z1209⟩,⟨Z2160,(R Z5424 u106 106),Z2160,Z2160⟩,⟨(R u113 Z2939 113),Z6152,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z483,(R (R Z4291 u20 20) u84 84),(R Z7668 u88 88),Z483⟩,⟨Z1407,(R (R Z5014 u100 100) u106 106),Z1407,Z1407⟩,⟨(R u109 Z2316 109),(R (R Z5549 u100 100) u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3242,Z6578,Z3242,Z3242⟩⟩,⟨⟨Z606,(R Z4651 u106 106),(R (R Z7772 u40 40) u104 104),Z606⟩,⟨Z1553,(R Z5117 u100 100),Z1553,Z1553⟩,⟨(R u113 Z2516 113),(R Z5668 u100 100),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3503,(R (R Z6858 u40 40) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,Z7251,(R u65 Z127 65)⟩,⟨Z1095,Z4837,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5351 u20 20) u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2784 u126 126),(R (R Z5852 u106 106) u126 126),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u15 Z308 15),Z4079,(R (R Z7541 u40 40) u104 104),(R u15 Z308 15)⟩,⟨(R u93 Z1292 93),Z4955,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2222,Z5449,Z2222,Z2222⟩,⟨(R u60 Z3004 60),Z6284,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4343 u106 106),(R Z7696 u64 64),(R u15 Z519 15)⟩,⟨Z1442,(R Z5041 u106 106),Z1442,Z1442⟩,⟨(R u45 Z2333 45),Z5587,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z6622 u40 40) u104 104),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z715,Z4736,(R (R Z7803 u40 40) u104 104),Z715⟩,⟨(R Z1604 u79 79),Z5139,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2550 113),(R (R Z5710 u100 100) u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3566,(R (R (R Z6974 u40 40) u88 88) u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,Z7028,(R u65 Z27 65)⟩,⟨(R u16 Z788 16),Z4759,(R Z7832 u64 64),(R u16 Z788 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5172 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),(R Z5748 u126 126),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3862,(R Z7334 u88 88),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1143 u88 88),(R (R Z4866 u100 100) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1974 u104 104),(R (R (R Z5376 u20 20) u84 84) u100 100),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2832 103),(R (R Z5998 u40 40) u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z370 16),Z4139,(R (R Z7608 u40 40) u104 104),(R u16 Z370 16)⟩,⟨Z1341,Z4979,Z1341,Z1341⟩,⟨Z2249,Z5494,Z2249,Z2249⟩,⟨(R u60 Z3056 60),Z6432,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4528 u106 106),(R Z7726 u64 64),(R u16 Z566 16)⟩,⟨(R u93 Z1488 93),(R (R Z5083 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),(R Z5616 u100 100),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3385,Z6768,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,Z7132,(R u1 Z45 1)⟩,⟨Z927,(R (R (R Z4797 u20 20) u84 84) u126 126),Z927,Z927⟩,⟨(R Z1787 u39 39),(R (R Z5314 u20 20) u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z5779 u100 100),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z266,Z3885,(R (R Z7372 u40 40) u104 104),Z266⟩,⟨Z1187,Z4906,Z1187,Z1187⟩,⟨(R u45 Z2084 45),(R (R Z5403 u20 20) u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2877,(R (R Z6070 u40 40) u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z447 65),Z4188,(R (R (R Z7652 u40 40) u88 88) u104 104),(R u65 Z447 65)⟩,⟨Z1382,Z4998,Z1382,Z1382⟩,⟨(R (R Z2293 u100 100) u124 124),Z5520,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6540 u40 40) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4583 u100 100) u126 126),Z7748,(R u16 Z582 16)⟩,⟨(R u29 Z1505 29),Z5102,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2493 49),(R Z5648 u126 126),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3463,Z6839,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,Z7161,(R u1 Z99 1)⟩,⟨(R Z985 u84 84),(R Z4819 u106 106),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1834,(R (R Z5335 u20 20) u84 84),Z1834,Z1834⟩,⟨Z2754,Z5810,Z2754,Z2754⟩⟩,⟨⟨Z289,(R Z4043 u126 126),Z7395,Z289⟩,⟨Z1216,(R (R Z4941 u20 20) u84 84),Z1216,Z1216⟩,⟨Z2197,Z5430,Z2197,Z2197⟩,⟨(R u60 Z2959 60),Z6192,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z496,(R (R Z4298 u20 20) u84 84),(R Z7673 u88 88),Z496⟩,⟨Z1411,(R (R Z5019 u100 100) u126 126),Z1411,Z1411⟩,⟨(R u109 Z2320 109),(R Z5557 u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3255,Z6594,Z3255,Z3255⟩⟩,⟨⟨(R Z613 u80 80),(R Z4671 u106 106),Z7776,(R Z613 u80 80)⟩,⟨(R u29 Z1564 29),Z5122,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),Z5674,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3528,(R (R (R Z6862 u40 40) u64 64) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z139,Z3813,(R (R Z7266 u40 40) u104 104),Z139⟩,⟨Z1102,(R Z4842 u106 106),Z1102,Z1102⟩,⟨Z1943,(R (R (R Z5356 u20 20) u84 84) u106 106),Z1943,Z1943⟩,⟨Z2789,Z5859,Z2789,Z2789⟩⟩,⟨⟨Z332,(R Z4084 u100 100),(R (R (R Z7545 u40 40) u64 64) u104 104),Z332⟩,⟨Z1307,Z4960,Z1307,Z1307⟩,⟨Z2229,Z5459,Z2229,Z2229⟩,⟨(R u60 Z3009 60),Z6360,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4364 u126 126),Z7702,(R u15 Z531 15)⟩,⟨(R Z1462 u124 124),Z5046,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2337 45),Z5593,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3318,Z6630,Z3318,Z3318⟩⟩,⟨⟨(R Z721 u80 80),Z4740,(R (R (R Z7807 u40 40) u64 64) u104 104),(R Z721 u80 80)⟩,⟨(R Z1628 u64 64),Z5144,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2554 113),Z5719,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3579,Z6989,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3594,(R (R Z7009 u40 40) u104 104),(R u1 Z10 1)⟩,⟨(R u15 (R Z750 u13 13) 15),Z4746,(R (R (R Z7814 u40 40) u64 64) u104 104),(R u15 (R Z750 u13 13) 15)⟩,⟨(R Z1655 u80 80),(R Z5151 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2574,(R Z5732 u106 106),Z2574,Z2574⟩⟩,⟨⟨Z163,Z3825,Z7273,Z163⟩,⟨Z1116,Z4850,Z1116,Z1116⟩,⟨Z1949,(R (R Z5362 u20 20) u84 84),Z1949,Z1949⟩,⟨(R Z2812 u39 39),(R Z5871 u126 126),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z347 u79 79),Z4107,(R Z7565 u64 64),(R Z347 u79 79)⟩,⟨Z1321,Z4966,Z1321,Z1321⟩,⟨Z2237,(R Z5469 u100 100),Z2237,Z2237⟩,⟨Z3042,Z6376,Z3042,Z3042⟩⟩,⟨⟨Z547,(R Z4462 u126 126),(R (R Z7709 u40 40) u104 104),Z547⟩,⟨(R u29 Z1469 29),Z5053,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2364 109),Z5602,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3335,Z6680,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R (R (R Z7110 u40 40) u88 88) u104 104),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4784 u20 20) u84 84),(R Z7842 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5178,Z1735,Z1735⟩,⟨(R u113 Z2612 113),(R Z5756 u100 100),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,Z7346,(R u65 Z226 65)⟩,⟨Z1148,Z4875,Z1148,Z1148⟩,⟨(R u103 Z2019 103),(R (R (R Z5383 u20 20) u84 84) u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2844,Z6020,Z2844,Z2844⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4152 u100 100),(R Z7636 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1350,Z4985,Z1350,Z1350⟩,⟨Z2255,Z5502,Z2255,Z2255⟩,⟨(R u60 Z3067 60),(R Z6470 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z571 16),Z4539,Z7734,(R u16 Z571 16)⟩,⟨(R u93 Z1493 93),Z5089,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5623 u126 126),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3413,(R (R Z6810 u40 40) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R (R Z7145 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R Z933 u84 84),Z4802,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 Z1809 103),(R (R (R Z5320 u20 20) u84 84) u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2682 49),(R Z5796 u106 106),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z273,Z3980,Z7377,Z273⟩,⟨(R Z1197 u88 88),(R Z4911 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2150,(R (R (R Z5410 u20 20) u84 84) u126 126),Z2150,Z2150⟩,⟨(R (R Z2892 u88 88) u104 104),Z6086,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z469,(R (R Z4266 u20 20) u84 84),(R (R (R Z7661 u40 40) u88 88) u104 104),Z469⟩,⟨Z1394,(R Z5005 u106 106),Z1394,Z1394⟩,⟨(R u45 Z2302 45),Z5537,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3182 u64 64),Z6554,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z593,Z4599,Z7756,Z593⟩,⟨(R u29 Z1510 29),Z5109,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2509 113),Z5657,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3488,(R Z6847 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R (R Z7219 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u29 Z1056 29),Z4827,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1844 u40 40),(R (R (R Z5342 u20 20) u84 84) u100 100),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2772,(R Z5839 u106 106),Z2772,Z2772⟩⟩,⟨⟨Z294,Z4052,(R Z7509 u88 88),Z294⟩,⟨(R Z1226 u20 20),(R (R Z4947 u20 20) u84 84),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2211,(R Z5436 u106 106),Z2211,Z2211⟩,⟨(R (R Z2994 u124 124) u126 126),Z6240,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z508 u106 106),Z4318,(R (R Z7684 u64 64) u88 88),(R Z508 u106 106)⟩,⟨(R u60 Z1420 60),Z5025,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2325 109),Z5572,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3263,(R (R Z6608 u40 40) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4707,(R Z7795 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5128 u100 100),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2527 49),Z5693,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3540,(R Z6873 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R (R Z7014 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u16 (R u15 Z781 15) 16),(R (R Z4752 u20 20) u84 84),Z7820,(R u16 (R u15 Z781 15) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5156 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),(R Z5737 u106 106),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3829,Z7281,(R Z167 u20 20)⟩,⟨Z1127,(R Z4857 u126 126),Z1127,Z1127⟩,⟨Z1960,(R (R Z5367 u20 20) u84 84),Z1960,Z1960⟩,⟨(R u103 Z2819 103),Z5974,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z356,Z4119,Z7585,Z356⟩,⟨Z1329,Z4970,Z1329,Z1329⟩,⟨Z2241,Z5476,Z2241,Z2241⟩,⟨(R Z3047 u124 124),Z6388,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4506 u126 126),Z7713,(R Z559 u79 79)⟩,⟨(R u29 Z1474 29),(R (R Z5075 u20 20) u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),Z5607,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,Z6725,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,Z7122,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4788 u20 20) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5183,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2616 113),(R (R Z5769 u100 100) u106 106),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,Z3878,(R (R Z7354 u40 40) u104 104),Z244⟩,⟨Z1161,(R Z4888 u106 106),Z1161,Z1161⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R (R Z5388 u20 20) u84 84) u126 126),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2862 u64 64),Z6046,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z406,Z4167,(R Z7641 u88 88),Z406⟩,⟨Z1357,Z4990,Z1357,Z1357⟩,⟨(R u60 Z2259 60),Z5509,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6500,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z575,Z4552,(R (R Z7741 u40 40) u104 104),Z575⟩,⟨(R u93 Z1497 93),Z5093,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z5636 u106 106) u126 126),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3427,(R (R Z6828 u64 64) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R (R Z7150 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R Z959 u20 20),Z4809,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1821,(R (R (R Z5325 u20 20) u84 84) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2720 113),(R Z5801 u106 106),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z281,Z3991,Z7381,Z281⟩,⟨Z1203,Z4916,Z1203,Z1203⟩,⟨Z2157,(R (R (R Z5417 u20 20) u84 84) u126 126),Z2157,Z2157⟩,⟨(R u113 Z2927 113),(R (R Z6138 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z477,(R (R Z4280 u20 20) u84 84),(R (R (R Z7665 u40 40) u88 88) u104 104),Z477⟩,⟨Z1402,(R Z5010 u126 126),Z1402,Z1402⟩,⟨(R u109 Z2313 109),(R (R Z5544 u100 100) u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3234 u64 64),(R (R Z6570 u40 40) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z600,(R Z4615 u126 126),(R (R Z7769 u40 40) u104 104),Z600⟩,⟨(R u93 Z1531 93),Z5114,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),Z5662,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,(R Z6855 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R Z7247 u64 64),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z4833,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5347 u20 20) u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2781 u126 126),(R Z5846 u106 106),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z298,Z4064,(R (R Z7531 u40 40) u104 104),Z298⟩,⟨(R u93 Z1281 93),Z4952,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2218,(R Z5441 u126 126),Z2218,Z2218⟩,⟨Z2999,Z6270,Z2999,Z2999⟩⟩,⟨⟨Z512,(R Z4331 u100 100),Z7688,Z512⟩,⟨(R u60 Z1432 60),(R Z5037 u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2330 45),Z5580,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3310,(R (R Z6616 u40 40) u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u16 Z682 16),(R Z4731 u126 126),(R (R Z7800 u40 40) u104 104),(R u16 Z682 16)⟩,⟨(R u93 Z1590 93),(R Z5136 u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),Z5701,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3550,(R (R Z6924 u40 40) u104 104),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7019,(R u65 Z24 65)⟩,⟨(R u16 (R u15 Z785 15) 16),Z4756,Z7828,(R u16 (R u15 Z785 15) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5161,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),Z5742,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3859,(R (R Z7324 u40 40) u104 104),(R Z189 u100 100)⟩,⟨Z1140,(R Z4862 u100 100),Z1140,Z1140⟩,⟨(R Z1971 u104 104),(R (R Z5372 u20 20) u84 84),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2827 103),Z5992,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z364 16),Z4131,(R (R Z7605 u40 40) u104 104),(R u16 Z364 16)⟩,⟨Z1335,Z4975,Z1335,Z1335⟩,⟨(R u60 Z2245 60),(R Z5490 u106 106),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3051,(R (R Z6418 u40 40) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R Z563 u79 79),Z4519,Z7720,(R Z563 u79 79)⟩,⟨(R u93 Z1485 93),(R (R Z5079 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z5612 u100 100),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3373,(R (R Z6756 u40 40) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R (R Z7129 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R Z906 u20 20),(R (R Z4793 u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1763 u106 106),Z5189,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u60 Z2645 60),(R Z5775 u100 100),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z261,Z3882,Z7364,Z261⟩,⟨Z1172,Z4900,Z1172,Z1172⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R (R Z5399 u20 20) u84 84) u106 106),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2867,Z6058,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z440 65),(R Z4183 u126 126),(R Z7646 u88 88),(R u65 Z440 65)⟩,⟨Z1368,(R Z4995 u106 106),Z1368,Z1368⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z5516,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6534,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z579,(R Z4567 u100 100),(R (R Z7745 u40 40) u104 104),Z579⟩,⟨(R u29 Z1502 29),Z5098,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z5642,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3458,Z6832,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,Z7156,(R u1 Z90 1)⟩,⟨Z980,Z4815,Z980,Z980⟩,⟨Z1828,(R (R (R Z5330 u20 20) u84 84) u100 100),Z1828,Z1828⟩,⟨Z2748,Z5806,Z2748,Z2748⟩⟩,⟨⟨Z286,(R Z4012 u100 100),Z7386,Z286⟩,⟨Z1210,(R (R Z4937 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2161,Z5425,Z2161,Z2161⟩,⟨Z2942,Z6160,Z2942,Z2942⟩⟩,⟨⟨Z486,(R (R Z4294 u20 20) u84 84),(R Z7670 u88 88),Z486⟩,⟨Z1408,(R Z5015 u100 100),Z1408,Z1408⟩,⟨(R u109 Z2317 109),(R Z5552 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3243,Z6580,Z3243,Z3243⟩⟩,⟨⟨Z607,(R Z4655 u106 106),(R (R Z7773 u40 40) u104 104),Z607⟩,⟨(R u29 Z1555 29),Z5118,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),(R (R Z5670 u100 100) u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3505,(R (R Z6859 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R (R Z7257 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z1096,Z4838,Z1096,Z1096⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5352 u20 20) u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2785 u126 126),Z5853,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z323 u39 39),Z4080,(R (R Z7542 u40 40) u104 104),(R Z323 u39 39)⟩,⟨(R u93 Z1293 93),(R Z4956 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2223,(R Z5452 u126 126),Z2223,Z2223⟩,⟨(R u60 Z3005 60),Z6350,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z522,Z4351,(R (R Z7697 u40 40) u104 104),Z522⟩,⟨Z1445,Z5042,Z1445,Z1445⟩,⟨(R u45 Z2334 45),(R Z5588 u100 100),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3314 u126 126),(R (R Z6624 u40 40) u104 104),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R Z718 u80 80),Z4737,(R (R Z7804 u40 40) u104 104),(R Z718 u80 80)⟩,⟨Z1606,(R Z5141 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2551 113),(R Z5712 u100 100),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3570,(R Z6975 u88 88),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R Z7030 u64 64),(R u65 Z28 65)⟩,⟨(R u16 Z790 16),(R Z4761 u106 106),Z7834,(R u16 Z790 16)⟩,⟨Z1712,(R Z5173 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2602 113),Z5749,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3864,(R (R (R Z7335 u40 40) u88 88) u104 104),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1144 u88 88),(R Z4867 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1975,(R (R (R Z5377 u20 20) u84 84) u100 100),Z1975,Z1975⟩,⟨(R u103 Z2833 103),(R (R Z6000 u40 40) u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z376 u40 40),Z4147,(R (R Z7610 u40 40) u104 104),(R Z376 u40 40)⟩,⟨Z1344,Z4980,Z1344,Z1344⟩,⟨(R u60 Z2250 60),(R Z5497 u126 126),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3060 60),(R Z6454 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z567,Z4531,Z7727,Z567⟩,⟨(R u93 Z1489 93),(R (R Z5084 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5618 u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3386,(R (R Z6771 u40 40) u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,Z7134,(R u65 Z62 65)⟩,⟨Z929,(R (R Z4798 u20 20) u84 84),Z929,Z929⟩,⟨(R Z1788 u39 39),(R (R Z5315 u20 20) u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z5781 u100 100) u126 126),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z267,Z3886,(R (R Z7373 u40 40) u104 104),Z267⟩,⟨Z1190,Z4907,Z1190,Z1190⟩,⟨(R u109 Z2121 109),(R (R Z5404 u20 20) u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2887 u104 104),(R (R Z6072 u40 40) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4254 u20 20) u84 84),(R Z7653 u88 88),(R u65 Z452 65)⟩,⟨Z1383,(R Z5000 u126 126),Z1383,Z1383⟩,⟨(R (R (R Z2294 u100 100) u106 106) u124 124),(R Z5522 u100 100),(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R (R Z2294 u100 100) u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6542,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4587 u100 100),Z7749,(R u16 Z583 16)⟩,⟨(R u29 Z1506 29),Z5103,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),(R Z5652 u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,(R (R Z6840 u40 40) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,Z7164,(R u1 Z100 1)⟩,⟨(R Z986 u84 84),Z4821,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1838,(R (R Z5336 u20 20) u84 84),Z1838,Z1838⟩,⟨Z2757,(R Z5812 u126 126),Z2757,Z2757⟩⟩,⟨⟨Z290,(R Z4044 u126 126),(R Z7396 u64 64),Z290⟩,⟨Z1217,(R (R (R Z4942 u20 20) u84 84) u100 100),Z1217,Z1217⟩,⟨Z2198,Z5431,Z2198,Z2198⟩,⟨(R u60 Z2960 60),Z6194,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z497,(R (R (R Z4306 u20 20) u84 84) u126 126),(R Z7675 u88 88),Z497⟩,⟨Z1412,(R Z5020 u100 100),Z1412,Z1412⟩,⟨(R u109 Z2321 109),(R Z5567 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3258,(R Z6598 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z614 u80 80),(R Z4687 u126 126),Z7779,(R Z614 u80 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5123,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2522,Z5675,Z2522,Z2522⟩,⟨Z3531,Z6863,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3816,(R (R Z7267 u40 40) u104 104),Z141⟩,⟨Z1107,Z4844,Z1107,Z1107⟩,⟨(R Z1945 u40 40),(R (R Z5357 u20 20) u84 84),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2796,(R Z5862 u126 126),Z2796,Z2796⟩⟩,⟨⟨(R u103 Z333 103),Z4087,Z7547,(R u103 Z333 103)⟩,⟨Z1309,Z4961,Z1309,Z1309⟩,⟨Z2230,Z5460,Z2230,Z2230⟩,⟨Z3018,Z6362,Z3018,Z3018⟩⟩,⟨⟨Z536,Z4402,(R Z7704 u64 64),Z536⟩,⟨(R (R Z1463 u84 84) u124 124),Z5047,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2338 45),(R Z5596 u126 126),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3321,Z6658,Z3321,Z3321⟩⟩,⟨⟨Z722,(R Z4741 u100 100),(R (R Z7808 u40 40) u104 104),Z722⟩,⟨Z1639,(R Z5146 u126 126),Z1639,Z1639⟩,⟨(R u113 Z2555 113),Z5720,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3581,(R (R Z6993 u40 40) u104 104),Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38542 ok38542)
