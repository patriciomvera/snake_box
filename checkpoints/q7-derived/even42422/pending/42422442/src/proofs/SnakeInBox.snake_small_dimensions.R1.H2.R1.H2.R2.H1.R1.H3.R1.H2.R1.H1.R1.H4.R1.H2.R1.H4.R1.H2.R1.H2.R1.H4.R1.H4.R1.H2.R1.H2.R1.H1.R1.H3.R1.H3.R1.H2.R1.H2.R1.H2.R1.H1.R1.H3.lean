import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s29856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539315) (lf 140748494929956) (lf 57349)) (node (lf 122606218043535) (lf 954873077803057168) (lf 122606218043535) (lf 122606218043535)) (node (lf 963880284776317062) (lf 123158724870216) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 1130538762373087342) (lf 15638257831) (lf 15638257831))) (node (node (lf 11208351879) (lf 734173610880778264) (lf 11208351879) (lf 11208351879)) (node (lf 7315234829) (lf 6641602571436743295004) (lf 7315234829) (lf 7315234829)) (node (lf 1062970472298741900) (lf 10403037198) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7852679253) (lf 738667310608580620) (lf 7852679253) (lf 7852679253))) (node (node (lf 9346855575561) (lf 900815593925050414) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098981675319574692) (lf 9371765731446508404766) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332287348761) (lf 16846028880) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304291655872) (lf 108861718052886) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 87421443301511) (lf 783709901133381648) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559197) (lf 7896026214343152943150) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668572) (lf 138004279394360) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211577) (lf 134153707094086) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1138823) (lf 3416479) (lf 140750642249784) (lf 1138823)) (node (lf 10773348927599370608674) (lf 9371648634557661675544) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57729796874309) (lf 16845438984) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 107761266884616) (lf 7449976939) (lf 7449976939))) (node (node (lf 110511187370119) (lf 878288799225069596) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449468943) (lf 6715425576528734748700) (lf 7449468943) (lf 7449468943)) (node (lf 16309182611) (lf 10403086356) (lf 16309182611) (lf 16309182611)) (node (lf 69826975162423) (lf 1153003977508569102) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12013723795) (lf 1008913530995081268) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 9371909846634584522782) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 747687708499165220) (lf 2056413) (lf 2056413)) (node (lf 3211529) (lf 7231871356900223533078) (lf 3211529) (lf 3211529))) (node (node (lf 7896026202252887867526) (lf 10469212176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953575599) (lf 8265105211006091182126) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 1098986071620747332) (lf 1876163) (lf 1876163)) (node (lf 3342661) (lf 129757942218856) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 86865915133968) (lf 936857580050448454) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 98966247473176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147913) (lf 1062934733338279944) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523735147) (lf 891787498916200456) (lf 8523735147) (lf 8523735147))) (node (node (lf 15944059559947) (lf 864777994370547742) (lf 15944059559947) (lf 15944059559947)) (node (lf 532527) (lf 7896107269240841109532) (lf 532527) (lf 532527)) (node (lf 1098999269653364932) (lf 1130493676490096662) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310421719) (lf 1153029266276384782) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99516339626131) (lf 12885450816) (lf 99516339626131) (lf 99516339626131)) (node (lf 516147) (lf 7084369473998944649260) (lf 516147) (lf 516147)) (node (lf 761941) (lf 1130537657895387172) (lf 761941) (lf 761941)) (node (lf 3326231) (lf 135250937036836) (lf 3326231) (lf 3326231))) (node (node (lf 10330573028832560988168) (lf 864785690750451728) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17181450430) (lf 117659824472116) (lf 17181450430) (lf 17181450430)) (node (lf 7047258149) (lf 1130537660177088582) (lf 7047258149) (lf 7047258149)) (node (lf 3359063) (lf 7305658340891777351716) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1105927) (lf 109964249595920) (lf 140753058463832) (lf 1105927)) (node (lf 127554490237064) (lf 123155503644696) (lf 127554490237064) (lf 127554490237064)) (node (lf 14027415693) (lf 882790748511567884) (lf 14027415693) (lf 14027415693)) (node (lf 909417) (lf 78074720927756) (lf 909417) (lf 909417))) (node (node (lf 1171471) (lf 864785690951942188) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 8264916051025648255006) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1130538756467507222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 208914457788476) (lf 130851816718356) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 7822230218758660702340) (lf 14362894422) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056363) (lf 116559775957036) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 1071947981182058534) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 15570108472) (lf 3309861) (lf 3309861))) (node (node (lf 1269899) (lf 864790088797028368) (lf 1269899) (lf 1269899)) (node (lf 14295834821) (lf 8265096208204882935862) (lf 14295834821) (lf 14295834821)) (node (lf 15369543845) (lf 138004682096728) (lf 15369543845) (lf 15369543845)) (node (lf 3490145) (lf 882795692824231972) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 90119) (lf 3277173) (lf 91265371144230) (lf 90119)) (node (lf 999903581552459918) (lf 14227767312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1646665) (lf 117661971955796) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 7674476113383164837896) (lf 16577781959) (lf 16577781959))) (node (node (lf 13356032135) (lf 819738699561877528) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 94568469331996) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416017) (lf 1130494775464869902) (lf 5436416017) (lf 5436416017)) (node (lf 13724904574675183108148) (lf 9002749775282748817420) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 44531361898505) (lf 13087653934) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098981675319459988) (lf 8265006123018195828766) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 48933972287513) (lf 15570108443) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 130851950936086) (lf 3219847) (lf 3219847))) (node (node (lf 118207768879239) (lf 900803493189845008) (lf 118207768879239) (lf 118207768879239)) (node (lf 864795044384964764) (lf 105564793733166) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 843877) (lf 138005084799032) (lf 843877) (lf 843877)) (node (lf 3506491) (lf 127557308317776) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3359103) (lf 1107999865461932088) (lf 1204363)) (node (lf 11611185285) (lf 9371657641756916432920) (lf 11611185285) (lf 11611185285)) (node (lf 57729259970569) (lf 1130494775062216712) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 127552476479496) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004101) (lf 900827138327379996) (lf 13490004101) (lf 13490004101)) (node (lf 131404458746023) (lf 9371756723147742019612) (lf 131404458746023) (lf 131404458746023)) (node (lf 48933972254741) (lf 137998641856532) (lf 48933972254741) (lf 48933972254741)) (node (lf 13798732086116386258998) (lf 114358739402766) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161174) (lf 95669054717996) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056415) (lf 882795697320525860) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 1153035863883120662) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 783713199668314128) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 7379517383576880857140) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 140754334285892) (lf 1892515) (lf 1892515)) (node (lf 3260743) (lf 17181769832) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 107213926793232) (lf 140750776631366) (lf 4630814725)) (node (lf 12282290311) (lf 9371765728147973521432) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035209) (lf 1130537656016338952) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773485231) (lf 8560226073697495678984) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9887580933094851559428) (lf 954849988058832926) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 368657) (lf 139648446742556) (lf 368657) (lf 368657)) (node (lf 9003002017000365523092) (lf 1130511268676403222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896681) (lf 140747018534926) (lf 16577896681) (lf 16577896681))) (node (node (lf 99516339658901) (lf 1144019866924638272) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548467) (lf 8264961094718503436332) (lf 1548467) (lf 1548467)) (node (lf 1843421) (lf 137999849816102) (lf 1843421) (lf 1843421)) (node (lf 3440925) (lf 108862791794726) (lf 3440925) (lf 3440925))) (node (node (lf 84122707067016) (lf 1008900880973791248) (lf 84122707067016) (lf 84122707067016)) (node (lf 581699) (lf 9371909858729212428340) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 140754334302278) (lf 7852564549) (lf 7852564549)) (node (lf 3211609) (lf 9002758795676143108132) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4764803079) (lf 1597456) (lf 140753461166168) (lf 4764803079)) (node (lf 3154485291) (lf 6346391615862070296604) (lf 3154485291) (lf 3154485291)) (node (lf 15906513093) (lf 85221547114508) (lf 15906513093) (lf 15906513093)) (node (lf 893009) (lf 9395699724) (lf 893009) (lf 893009))) (node (node (lf 25840603750411) (lf 11544059948) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325255864357) (lf 7084333437505344225310) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164759) (lf 16845668388) (lf 135804116164759) (lf 135804116164759)) (node (lf 1720444884563509310) (lf 6125057704176870785044) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 17044108140563) (lf 17047249022) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362575925) (lf 7896161321232462676012) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 1107976778201088038) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 2097208) (lf 3227943) (lf 3227943))) (node (node (lf 85837127663780156267462668) (lf 1144013269854748688) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369674949) (lf 7822320312737077985344) (lf 15369674949) (lf 15369674949)) (node (lf 7047274567) (lf 17181925464) (lf 7047274567) (lf 7047274567)) (node (lf 3195235) (lf 1153029267752779812) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 1153035864956862502) (lf 286739)) (node (lf 352291) (lf 1008922871206674448) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 139652339056726) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 7674485120582419595272) (lf 1908841) (lf 1908841))) (node (node (lf 40133852274697) (lf 10201096216) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062944631225090188) (lf 6715398554930970476572) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 936833944174329870) (lf 1728595) (lf 1728595)) (node (lf 16443547861) (lf 1153030365653811212) (lf 16443547861) (lf 16443547861))) (node (node (lf 5435957261) (lf 819754099167117364) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930775) (lf 8265042151815214858270) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691792317210304249880) (lf 15973179502) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3318163) (lf 738672806019235862) (lf 3318163) (lf 3318163))) (node (node (lf 118209782145171) (lf 1143997876691730448) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592287) (lf 109962840309806) (lf 4362592287) (lf 4362592287)) (node (lf 843843) (lf 936856485035114564) (lf 843843) (lf 843843)) (node (lf 3408193) (lf 135253889826896) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3506559) (lf 936856480538820676) (lf 1597587)) (node (lf 99517413499013) (lf 94568200896536) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 1130511267736879112) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 1153011673687425032) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 954848888547205148) (lf 1006739467) (lf 1006739467)) (node (lf 1071952929991475342) (lf 9371765730346996776988) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762089264516544363790356) (lf 85222083985428) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880279) (lf 135249460641806) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801155093) (lf 1008906383028650038) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558581) (lf 9371729710346070769708) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 90170356072484) (lf 1728667) (lf 1728667)) (node (lf 3162383) (lf 107763145932836) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346057) (lf 900806791724777488) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325151) (lf 7822284277342989189172) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 138001997561926) (lf 1990851) (lf 1990851)) (node (lf 3457353) (lf 17181802604) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074084997) (lf 100066497314832) (lf 1153055658313941062) (lf 11074084997)) (node (lf 127005875364007) (lf 7896071238244798824472) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249747592) (lf 698136016963354636) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407344877742) (lf 1153035862943596552) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95118293049483) (lf 1144003926154002462) (lf 95118293049483) (lf 95118293049483)) (node (lf 7717969971) (lf 6420241643651337650206) (lf 7717969971) (lf 7717969971)) (node (lf 48934106587159) (lf 85222218203158) (lf 48934106587159) (lf 48934106587159)) (node (lf 16510779624) (lf 91269397528596) (lf 16510779624) (lf 16510779624))) (node (node (lf 117110136316053) (lf 954873085252239432) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564851) (lf 7822284272944942678060) (lf 1564851) (lf 1564851)) (node (lf 1810589) (lf 1130512369261789222) (lf 1810589) (lf 1810589)) (node (lf 3408159) (lf 129753513033766) (lf 3408159) (lf 3408159))) (node (node (lf 10268868744) (lf 864786790262095888) (lf 10268868744) (lf 10268868744)) (node (lf 1630403) (lf 7896071254737473241142) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1071971070926241872) (lf 16443580645) (lf 16443580645)) (node (lf 3391835) (lf 891802890870915108) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617434119) (lf 117658683621392) (lf 2617434119) (lf 2617434119)) (node (lf 15772000427) (lf 7084261378811794538524) (lf 15772000427) (lf 15772000427)) (node (lf 15906611397) (lf 1130533258238197772) (lf 15906611397) (lf 15906611397)) (node (lf 16577896691) (lf 127552744914956) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938911371) (lf 963864884029186092) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 8264925058224903012382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 999917328870719638) (lf 2056248) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140203773386943) (lf 9076536755975767752724) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 30238650327059) (lf 1144030866671910996) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094074925) (lf 9371954890327439704108) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517712) (lf 107762541953080) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162411) (lf 127556503011396) (lf 3162411) (lf 3162411))) (node (node (lf 990895282651873420) (lf 963870381587218448) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027736550504451858498) (lf 123158187999296) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449927719) (lf 1130534363923857512) (lf 7449927719) (lf 7449927719)) (node (lf 3342691) (lf 9002902910864219226148) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 140748629147686) (lf 1138821)) (node (lf 1400995) (lf 7084252369413516525592) (lf 1400995) (lf 1400995)) (node (lf 57730333745223) (lf 698134917183275016) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241481) (lf 82472499068936) (lf 15638241481) (lf 15638241481))) (node (node (lf 9740205143286557491204) (lf 1144003925751349272) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1433647) (lf 7822203199355556839452) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 1071941932995690510) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 1062926485121859596) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 82814444134824463330082835) (lf 12080144436) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424633159703) (lf 139648580960286) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765570287955020955674) (lf 16846340214) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3416479) (lf 8560027923010472411158) (lf 3416479) (lf 3416479))) (node (node (lf 118209782145159) (lf 810733698323546128) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228243487) (lf 123156980039726) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 1062957274601717828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178821) (lf 15972810840) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 83567380201488) (lf 1062957271447437380) (lf 1409359877)) (node (lf 1368103) (lf 95667712540696) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 85221278679048) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726061) (lf 882780299661443080) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476787339) (lf 878296495940796446) (lf 11476787339) (lf 11476787339)) (node (lf 4362461229) (lf 7896071240443822080028) (lf 4362461229) (lf 4362461229)) (node (lf 117112149942421) (lf 1098963531162615828) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783927) (lf 7231862345302922264590) (lf 17114783927) (lf 17114783927))) (node (node (lf 83418980840614172431630340) (lf 900825483422752832) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1405154423445291032) (lf 7822230229749414133804) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810525) (lf 1130533259848810532) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 127554355527716) (lf 3277077) (lf 3277077))) (node (node (lf 48932092846101) (lf 1144001175226662928) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953567420) (lf 7822320306140008218676) (lf 12953567420) (lf 12953567420)) (node (lf 1876069) (lf 1130533262130511942) (lf 1876069) (lf 1876069)) (node (lf 3277139) (lf 17181868148) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221601413) (lf 107215269134352) (lf 1098992666073038928) (lf 13221601413)) (node (lf 15637733513) (lf 7822320290746845429784) (lf 15637733513) (lf 15637733513)) (node (lf 1663115) (lf 738675560435449868) (lf 1663115) (lf 1663115)) (node (lf 7449976937) (lf 9076842994153359736840) (lf 7449976937) (lf 7449976937))) (node (node (lf 10537246853) (lf 878297596391964716) (lf 10537246853) (lf 10537246853)) (node (lf 12282388627) (lf 7379472335485979164702) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003799) (lf 1130533258909286422) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056435) (lf 114359142055956) (lf 2056435) (lf 2056435))) (node (node (lf 117110136283269) (lf 1144024269602144328) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466539) (lf 109962706092076) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 1044926383417786406) (lf 6510338079) (lf 6510338079)) (node (lf 3178789) (lf 13153894456) (lf 3178789) (lf 3178789))) (node (node (lf 221195) (lf 963865983540641808) (lf 221195) (lf 221195)) (node (lf 11953940565910847266882) (lf 116560447045686) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906676933) (lf 140754334384208) (lf 15906676933) (lf 15906676933)) (node (lf 3375457) (lf 1098968476816965668) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10134560903) (lf 139646432731152) (lf 10134560903) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 7895918118056491204636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990906280788394124) (lf 140754333827084) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16577880243) (lf 6125057699778824273932) (lf 16577880243) (lf 16577880243))) (node (node (lf 95667109314694) (lf 810743601377476654) (lf 95667109314694) (lf 95667109314694)) (node (lf 103915996881045) (lf 7896017198347805163550) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 13288128539) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067233) (lf 1153035863748902932) (lf 17249067233) (lf 17249067233))) (node (node (lf 84023517546404981246148614) (lf 1144037461594194016) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499757) (lf 7084369475098456277038) (lf 499757) (lf 499757)) (node (lf 1585320401323098192) (lf 114359611818040) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3424567) (lf 114362497499206) (lf 3424567) (lf 3424567))) (node (node (lf 10551960965571011592206) (lf 954868679756480528) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 127008023060679) (lf 9371900858127027437632) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118569510) (lf 1130534364192292972) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3260777) (lf 1062939679261392932) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 90117) (lf 3178869) (lf 9003074047650059616292) (lf 90117)) (node (lf 855771350710796430) (lf 963880277192015888) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1035937878814244998) (lf 139651399532616) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 140754334629998) (lf 16577847527) (lf 16577847527))) (node (node (lf 13355835527) (lf 711652308504789016) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 6715389547731715719196) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 738675560569667598) (lf 1712209) (lf 1712209)) (node (lf 7852679221) (lf 8560027917512914272268) (lf 7852679221) (lf 7852679221))) (node (node (lf 1140973581) (lf 900815587818102830) (lf 1140973581) (lf 1140973581)) (node (lf 1098981675319574676) (lf 7379562407478526738462) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48934106505241) (lf 720923) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162371) (lf 114359276273686) (lf 3162371) (lf 3162371))) (node (node (lf 100615985504407) (lf 810731499300257808) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685058221) (lf 8264961095818015064110) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 138004547862584) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277113) (lf 135253218738246) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1204359) (lf 3441021) (lf 936857579513495608) (lf 1204359)) (node (lf 10773348923200854310916) (lf 6420178589958019465240) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 738675560167014408) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742795) (lf 108860778528776) (lf 7315742795) (lf 7315742795))) (node (node (lf 13490004103) (lf 774708756574732316) (lf 13490004103) (lf 13490004103)) (node (lf 25841409253391) (lf 7084360458003596869660) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929188018558074372242) (lf 16845537300) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975031351) (lf 90169483231246) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161207443) (lf 1144013269854871604) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 9371954882630858309662) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 1130494776941264932) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 1153029266813255702) (lf 3293449) (lf 3293449))) (node (node (lf 7896026205551489900678) (lf 954848888546885648) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953575583) (lf 9371909855430677545006) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 1130537660042870852) (lf 1925351) (lf 1925351)) (node (lf 3162439) (lf 130857453863016) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 107212987154448) (lf 8560226107782356140102) (lf 4630618117)) (node (lf 12282355879) (lf 7084369463003828371480) (lf 12282355879) (lf 12282355879)) (node (lf 128107132035269) (lf 1071941932593037320) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735087) (lf 8560181037701221892104) (lf 8523735087) (lf 8523735087))) (node (node (lf 15944059559941) (lf 900806791725080606) (lf 15944059559941) (lf 15944059559941)) (node (lf 385041) (lf 9371846795140289593372) (lf 385041) (lf 385041)) (node (lf 990909030104334484) (lf 747682760361295894) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310323415) (lf 936826793724870670) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117108525670547) (lf 13087801408) (lf 117108525670547) (lf 117108525670547)) (node (lf 516123) (lf 100067101294636) (lf 516123) (lf 516123)) (node (lf 6241820701) (lf 1130538757407031332) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 17181212708) (lf 3424537) (lf 3424537))) (node (node (lf 10330573028832560971784) (lf 900814488306286608) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17181450428) (lf 123157382692916) (lf 17181450428) (lf 17181450428)) (node (lf 7852630117) (lf 1107994370387132486) (lf 7852630117) (lf 7852630117)) (node (lf 3408215) (lf 747687704002871332) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1006706695) (lf 286736) (lf 1099008059235991640) (lf 1006706695)) (node (lf 127554490237064) (lf 139648178307096) (lf 127554490237064) (lf 127554490237064)) (node (lf 15906463941) (lf 891797947766325260) (lf 15906463941) (lf 15906463941)) (node (lf 909393) (lf 6051198665889813790732) (lf 909393) (lf 909393))) (node (node (lf 17043571204107) (lf 878307491996762156) (lf 17043571204107) (lf 17043571204107)) (node (lf 64324987412517) (lf 9371720695450234617886) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038389123694614) (lf 140747891458070) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711431637323710524) (lf 134150351650836) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 7822230220957683957892) (lf 15033172035) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056347) (lf 117659287601196) (lf 2056347) (lf 2056347)) (node (lf 17114603743) (lf 1130534359494672422) (lf 17114603743) (lf 17114603743)) (node (lf 3326245) (lf 15838576696) (lf 3326245) (lf 3326245))) (node (node (lf 1286173) (lf 900818886352863248) (lf 1286173) (lf 1286173)) (node (lf 15369576645) (lf 9371900852629469298742) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 138005084799064) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 8560172045895129923620) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548871) (lf 3309941) (lf 882796792335859750) (lf 548871)) (node (lf 8191210140077751713934) (lf 14362001424) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120453701) (lf 123159530176596) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 9076428662987640897544) (lf 16577781927) (lf 16577781927))) (node (node (lf 7305658333200028598407) (lf 864774695835664408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884109) (lf 7822194192156302082076) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510223377) (lf 85221681070094) (lf 6510223377) (lf 6510223377)) (node (lf 16443662549) (lf 9076536751577721241612) (lf 16443662549) (lf 16443662549))) (node (node (lf 5435957263) (lf 954870335063883822) (lf 5435957263) (lf 5435957263)) (node (lf 1499191) (lf 9371810767442782191646) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 15570526312) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 135249997512726) (lf 3227907) (lf 3227907))) (node (node (lf 118209782161559) (lf 10200743952) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 7822284274044454305838) (lf 1564735) (lf 1564735)) (node (lf 827459) (lf 138005219033144) (lf 827459) (lf 827459)) (node (lf 3522875) (lf 129756331606096) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3383707) (lf 129749620555832) (lf 1335435)) (node (lf 15369347237) (lf 6641602569237720039448) (lf 15369347237) (lf 15369347237)) (node (lf 57730333810761) (lf 85221278416904) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943819) (lf 130851011411976) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490135177) (lf 10940022812) (lf 13490135177) (lf 13490135177)) (node (lf 131403384938639) (lf 7084369465202851627036) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 891797948303196180) (lf 64327403610133) (lf 64327403610133)) (node (lf 13798700558169410289718) (lf 9530179598) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 46731190509587) (lf 13087719478) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107986125593821334) (lf 7822203208151649861676) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826971) (lf 1130511269615927332) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 140747555405846) (lf 3244301) (lf 3244301))) (node (node (lf 31337759301653) (lf 810734797835190288) (lf 31337759301653) (lf 31337759301653)) (node (lf 17114325175) (lf 9371765743541136310324) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 936857584546742342) (lf 1990891) (lf 1990891)) (node (lf 3293511) (lf 130857722298476) (lf 3293511) (lf 3293511)))) (node (node (node (lf 78582687194285503361908741) (lf 95668450738192) (lf 8707908146763358076998) (lf 78582687194285503361908741)) (node (lf 15503646887) (lf 7379562404179991855128) (lf 15503646887) (lf 15503646887)) (node (lf 1044949476249747652) (lf 1107970729612066824) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140203773452463) (lf 8707800026287440527368) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9887652990688889487364) (lf 954870333990141982) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 532497) (lf 9371900838335818137628) (lf 532497) (lf 532497)) (node (lf 1098999269653250196) (lf 891797948437413910) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249001705) (lf 1153052356020912142) (lf 17249001705) (lf 17249001705))) (node (node (lf 117108525703317) (lf 13422362691) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548459) (lf 9371765739143089799212) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 882796796832153638) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 114360350015526) (lf 3490077) (lf 3490077))) (node (node (lf 10268885140) (lf 1144008871808172048) (lf 10268885140) (lf 10268885140)) (node (lf 614467) (lf 7379562420672666271798) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 114359611883600) (lf 7852564517) (lf 7852564517)) (node (lf 3277145) (lf 9076545771971115532324) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1543626759) (lf 116553869975568) (lf 140753863868504) (lf 1543626759)) (node (lf 90068884478223274941366282) (lf 6420178592157042720796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027366541) (lf 137998105247756) (lf 14027366541) (lf 14027366541)) (node (lf 860241) (lf 107761535320076) (lf 860241) (lf 860241))) (node (node (lf 81604190059559036492267526) (lf 13087637548) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864341) (lf 95668115193886) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804653068487) (lf 11141341222) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884026638398) (lf 738671706507608084) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 30238650343447) (lf 963886874261880899) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362575917) (lf 8265096202707324796972) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 1130538757541249062) (lf 17114587295) (lf 17114587295)) (node (lf 3260711) (lf 108864805060676) (lf 3260711) (lf 3260711))) (node (node (lf 846763051944411276) (lf 864791188308672528) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14295801989) (lf 7896107289032050409536) (lf 14295801989) (lf 14295801989)) (node (lf 7047274535) (lf 1062977065811017832) (lf 7047274535) (lf 7047274535)) (node (lf 3228003) (lf 891802892078989348) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 548883) (lf 3277175) (lf 1062940778773020710) (lf 548883)) (node (lf 417827) (lf 1144030862041055248) (lf 417827) (lf 417827)) (node (lf 48933703852103) (lf 139653010145376) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059760200) (lf 1152999579059339272) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9739988966106397196292) (lf 13087473688) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062952877763674252) (lf 7084333436405832597532) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839167571) (lf 85221681332238) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 936825694213242892) (lf 16443547829) (lf 16443547829))) (node (node (lf 5435957257) (lf 864790088998453300) (lf 5435957257) (lf 5435957257)) (node (lf 31339772698647) (lf 9371846796239801221150) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 16846323828) (lf 778333) (lf 778333)) (node (lf 3326211) (lf 7231862349700968775702) (lf 3326211) (lf 3326211))) (node (node (lf 100615985488007) (lf 711654505045000208) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523358271) (lf 8265042160611307880494) (lf 8523358271) (lf 8523358271)) (node (lf 876611) (lf 107762542116932) (lf 876611) (lf 876611)) (node (lf 3506497) (lf 17181573200) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 8560226106682844512324) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 7822194189957278826520) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135164195684672269221896) (lf 891797947497889800) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 893035) (lf 1153012773199069192) (lf 893035) (lf 893035))) (node (node (lf 5033287691) (lf 963856087936163868) (lf 5033287691) (lf 5033287691)) (node (lf 1071961176664260750) (lf 7379562406379015110684) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632852) (lf 137998642118676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 17181032462) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190509573) (lf 1144014371850010678) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772813337) (lf 7084360466799689891884) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 137999715860516) (lf 2056395) (lf 2056395)) (node (lf 3244303) (lf 108862657576996) (lf 3244303) (lf 3244303))) (node (node (lf 48932092846103) (lf 10603446288) (lf 48932092846103) (lf 48932092846103)) (node (lf 9371810785588483047582) (lf 7896071253637961613364) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990819) (lf 1044943975603830854) (lf 1990819) (lf 1990819)) (node (lf 3244363) (lf 135255903092846) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 100060054863888) (lf 1044949469739286608) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 8265006119719660945432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249731208) (lf 698139315498287116) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139654017663150) (lf 1044909887320686600) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10537246859) (lf 1144001175226966046) (lf 10537246859) (lf 10537246859)) (node (lf 12282405043) (lf 6641602572536254922782) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 137998776336406) (lf 65426915254343) (lf 65426915254343)) (node (lf 17181884648) (lf 9932570644) (lf 17181884648) (lf 17181884648))) (node (node (lf 99516339626117) (lf 963880277192015939) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564843) (lf 7896071249239915102252) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 936839992360697894) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 130853024677926) (lf 3440927) (lf 3440927))) (node (node (lf 237595) (lf 900815587817930768) (lf 237595) (lf 237595)) (node (lf 1663171) (lf 9371810780636921724982) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1130534362313244752) (lf 15638241477) (lf 15638241477)) (node (lf 3490139) (lf 90165859516452) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764917767) (lf 117653516083216) (lf 4764917767) (lf 4764917767)) (node (lf 11745452171) (lf 7379409283991684235292) (lf 11745452171) (lf 11745452171)) (node (lf 14832672909) (lf 1071941932861472780) (lf 14832672909) (lf 14832672909)) (node (lf 16443662547) (lf 129751768203276) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938911367) (lf 1008900885470511148) (lf 96217938911367) (lf 96217938911367)) (node (lf 99517816152213) (lf 9371729702649489375262) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951382) (lf 13153894427) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445881521099733975230) (lf 936830091722686484) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 47830836371475) (lf 1144031964036055126) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074909) (lf 98967723868206) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348696) (lf 138001863180344) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309867) (lf 134153572876356) (lf 3309867) (lf 3309867))) (node (node (lf 8117414155484147122316) (lf 1144014369366392848) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027664485213765386246) (lf 139650862661696) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798663) (lf 1099005862830047336) (lf 7986798663) (lf 7986798663)) (node (lf 3424615) (lf 9076689887159191650340) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1153051258119880742) (lf 1204357)) (node (lf 1466531) (lf 7379400274593406222360) (lf 1466531) (lf 1466531)) (node (lf 48933166964745) (lf 698136016694919176) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908965) (lf 7674521149379438624776) (lf 1908965) (lf 1908965))) (node (node (lf 9740205143287027277830) (lf 1143997876692082712) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3154468903) (lf 7895990175650529263644) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 1130534357884059662) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 140746884317196) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 954862082686738484) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 7896161313535881281566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 2097179) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 9002749780780306956310) (lf 3514795) (lf 3514795))) (node (node (lf 6715326495144419672198) (lf 819740897712504848) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8523341871) (lf 139649654702126) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 1130533261996294212) (lf 1892581) (lf 1892581)) (node (lf 3195205) (lf 16375513176) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 107212584452112) (lf 1098986069003272260) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 7895990173451506008088) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514274869385) (lf 137997836812296) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676909) (lf 8560172030501967134728) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624270987) (lf 783715955963707422) (lf 13624270987) (lf 13624270987)) (node (lf 3154485265) (lf 9371810766343270563868) (lf 3154485265) (lf 3154485265)) (node (lf 134705007206597) (lf 1130537656821645332) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 7305649321597894688782) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657363) (lf 900827140743299136) (lf 86321931657363) (lf 86321931657363)) (node (lf 1405158271937314840) (lf 7896017206044386557996) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6510321749) (lf 1071946881670430756) (lf 6510321749) (lf 6510321749)) (node (lf 3293461) (lf 129753378816036) (lf 3293461) (lf 3293461))) (node (node (lf 48932092846089) (lf 783720896249823248) (lf 48932092846089) (lf 48932092846089)) (node (lf 140750441922748) (lf 7896107282434980642868) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315726437) (lf 1071965573368102982) (lf 7315726437) (lf 7315726437)) (node (lf 3375445) (lf 17181884534) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074183301) (lf 109955994902544) (lf 140751447720016) (lf 11074183301)) (node (lf 15637717129) (lf 9371846792941266337816) (lf 15637717129) (lf 15637717129)) (node (lf 15772246155) (lf 1130493675819008012) (lf 15772246155) (lf 15772246155)) (node (lf 7449976913) (lf 1153051256106614792) (lf 7449976913) (lf 7449976913))) (node (node (lf 11610988677) (lf 810742501865848876) (lf 11610988677) (lf 11610988677)) (node (lf 16308953267) (lf 94568603549726) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 1071941933532561430) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 9932832788) (lf 2056427) (lf 2056427))) (node (node (lf 6641530511650192507012) (lf 14227767363) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466523) (lf 7896107278036934131756) (lf 1466523) (lf 1466523)) (node (lf 8523604055) (lf 1130531060959739942) (lf 8523604055) (lf 8523604055)) (node (lf 3195173) (lf 13288128568) (lf 3195173) (lf 3195173))) (node (node (lf 1286299) (lf 1008901980485435408) (lf 1286299) (lf 1286299)) (node (lf 11953940559313576148996) (lf 117659958689846) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676901) (lf 127553751547992) (lf 15906676901) (lf 15906676901)) (node (lf 3408225) (lf 1107975676205924388) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208302727) (lf 139648916504592) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 8264852999531353325596) (lf 1417261) (lf 1417261)) (node (lf 1062963874826322060) (lf 698139315632504846) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16309182643) (lf 738667308461096972) (lf 16309182643) (lf 16309182643))) (node (node (lf 95668115988618) (lf 819750800632234030) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702859460757) (lf 9371756724247253647390) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106603593) (lf 13288824902) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249067201) (lf 140747421188116) (lf 17249067201) (lf 17249067201))) (node (node (lf 87421443301523) (lf 702645106632753168) (lf 87421443301523) (lf 87421443301523)) (node (lf 499741) (lf 7379517380278345973806) (lf 499741) (lf 499741)) (node (lf 141302345490641) (lf 138002668585016) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506487) (lf 13288276038) (lf 3506487) (lf 3506487))) (node (node (lf 10551960982613777399830) (lf 1008911876090232848) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 118210990497927) (lf 8265105220901695832128) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 1130537662727225452) (lf 16040927463) (lf 16040927463)) (node (lf 3309929) (lf 1071946878650351652) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155653) (lf 3195253) (lf 9076861023945032040484) (lf 155653)) (node (lf 999886538786652302) (lf 1008916274136809488) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8486466154191170060422) (lf 7896161336625625464904) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 140754334679156) (lf 16040911047) (lf 16040911047))) (node (node (lf 11208417415) (lf 774702703288090648) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 7084324429206577840156) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223433) (lf 1130493675953225742) (lf 6510223433) (lf 6510223433)) (node (lf 7852564533) (lf 8707601870102859120652) (lf 7852564533) (lf 7852564533))) (node (node (lf 44531361898509) (lf 900827139535339566) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098977826827436180) (lf 105563719991326) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287332425) (lf 1269848) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 10067050518) (lf 3187075) (lf 3187075))) (node (node (lf 118208171548823) (lf 819738698689216528) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058205) (lf 9371765740242601426990) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668560) (lf 130852286480440) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359035) (lf 17181491270) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335431) (lf 3506557) (lf 114355115524152) (lf 1335431)) (node (lf 10773348927598900822020) (lf 7084261376612771282968) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745221) (lf 1130493675550572552) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742763) (lf 114358336749576) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268778629) (lf 783715955829489692) (lf 10268778629) (lf 10268778629)) (node (lf 61026049777679) (lf 7379508363183486566428) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 1130493676355878932) (lf 1744981) (lf 1744981)) (node (lf 13798732086116386390102) (lf 91268994875406) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14161436819) (lf 900819985864613942) (lf 14161436819) (lf 14161436819)) (node (lf 855784546461073558) (lf 6641611587432091074604) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827027) (lf 90170355810340) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 1153030366324899862) (lf 3326217) (lf 3326217))) (node (node (lf 7896026205551422750854) (lf 1144000075715018768) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114341567) (lf 9371954891426951331886) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 1130538759554515012) (lf 1990887) (lf 1990887)) (node (lf 3211591) (lf 134155988795496) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 94568939094032) (lf 1153035867104346182) (lf 2483200005)) (node (lf 11745419399) (lf 7822239225953552613400) (lf 11745419399) (lf 11745419399)) (node (lf 114912455598217) (lf 1130534357481406472) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324271) (lf 1153030365385375752) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 24740957921293) (lf 10603749406) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362444817) (lf 116558702215196) (lf 4362444817) (lf 4362444817)) (node (lf 1098999269653364884) (lf 137998776074262) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372058511608756486326) (lf 8560226076996030562318) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117110136283283) (lf 954868679756505152) (lf 117110136283283) (lf 117110136283283)) (node (lf 11584834534455200006170) (lf 7822239236948668891180) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761885) (lf 140748495478820) (lf 761885) (lf 761885)) (node (lf 3375389) (lf 11140530214) (lf 3375389) (lf 3375389))) (node (node (lf 84122774184073) (lf 11543085072) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 139650057355316) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 1130538759688732742) (lf 7315693637) (lf 7315693637)) (node (lf 3490135) (lf 8560036937906308562980) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1543577607) (lf 1335312) (lf 140753326932056) (lf 1543577607)) (node (lf 15570616456) (lf 9371900836136794882072) (lf 15570616456) (lf 15570616456)) (node (lf 13624713357) (lf 1130512367516958732) (lf 13624713357) (lf 13624713357)) (node (lf 7315726417) (lf 1153003977374351372) (lf 7315726417) (lf 7315726417))) (node (node (lf 17043571204103) (lf 900814488306475052) (lf 17043571204103) (lf 17043571204103)) (node (lf 64324987412501) (lf 6641611579735509680158) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 140754333909014) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089087) (lf 135249863294996) (lf 2089087) (lf 2089087))) (node (node (lf 7822230220957885309060) (lf 15033983072) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9224227824150015983770) (lf 123156845821996) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321375) (lf 1098969578946330662) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 15972810808) (lf 3162407) (lf 3162407))) (node (node (lf 10478164998020038606868) (lf 12080021520) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13490495621) (lf 9371954895824997842998) (lf 13490495621) (lf 13490495621)) (node (lf 7449944167) (lf 138005219033176) (lf 7449944167) (lf 7449944167)) (node (lf 3539297) (lf 9002893903664964468772) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 155659) (lf 3162487) (lf 1153029267886997542) (lf 155659)) (node (lf 303139) (lf 15033171984) (lf 303139) (lf 303139)) (node (lf 48933166964805) (lf 139652204838996) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 1152998479547695112) (lf 15503777959) (lf 15503777959))) (node (node (lf 1122313) (lf 900803493190197272) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 7895981168451274506268) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206729) (lf 882790748645785614) (lf 15101206729) (lf 15101206729)) (node (lf 16443662517) (lf 1153011673955860492) (lf 16443662517) (lf 16443662517))) (node (node (lf 1140957193) (lf 1008901984982138926) (lf 1140957193) (lf 1140957193)) (node (lf 31339772796967) (lf 109961766567966) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691792317210438565912) (lf 16846225512) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3260675) (lf 17181098006) (lf 3260675) (lf 3260675))) (node (node (lf 100615985488019) (lf 954846689523597328) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592311) (lf 8265006131814288850990) (lf 4362592311) (lf 4362592311)) (node (lf 827427) (lf 891820488761327684) (lf 827427) (lf 827427)) (node (lf 3350935) (lf 130855843250256) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3408255) (lf 130849266401336) (lf 1597579)) (node (lf 12148056197) (lf 6715389545532692463640) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852041) (lf 137997836550152) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943787) (lf 135249057988616) (lf 16040943787) (lf 16040943787))) (node (node (lf 900803497552822404) (lf 10469531676) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 855780147877691534) (lf 100066027552796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 1130512368053829652) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086115580952630) (lf 127552879132686) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 29139004497941) (lf 954863182198366262) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220062870) (lf 7895990184446622285868) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728715) (lf 891802896575283236) (lf 1728715) (lf 1728715)) (node (lf 3293453) (lf 91270471270436) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346069) (lf 819741997224149008) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819226783) (lf 7379562419573154644020) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 1130517868967493702) (lf 1925315) (lf 1925315)) (node (lf 3342663) (lf 134156257230956) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 107214061027344) (lf 8781695123058330501190) (lf 9463472261)) (node (lf 15503515783) (lf 105563317338136) (lf 15503515783) (lf 15503515783)) (node (lf 936859236700815496) (lf 140747891343368) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139654017663206) (lf 8781587002582412951560) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 9887652997286160605194) (lf 963857187447791646) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1466419) (lf 9371909845535072895004) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1130512368188047382) (lf 1761367) (lf 1761367)) (node (lf 17248985321) (lf 82473304375316) (lf 17248985321) (lf 17248985321))) (node (node (lf 99516071190661) (lf 13423370312) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548443) (lf 7379562415175108132908) (lf 1548443) (lf 1548443)) (node (lf 1810645) (lf 1130511269750145062) (lf 1810645) (lf 1810645)) (node (lf 3522845) (lf 11140792358) (lf 3522845) (lf 3522845))) (node (node (lf 84122707067016) (lf 810743593928343568) (lf 84122707067016) (lf 84122707067016)) (node (lf 680003) (lf 105565330604086) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 138002668650576) (lf 6778560549) (lf 6778560549)) (node (lf 3342681) (lf 1153012775078117412) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2617368583) (lf 116553870237712) (lf 2617368583) (lf 2617368583)) (node (lf 11745468587) (lf 6641539521041959993372) (lf 11745468587) (lf 11745468587)) (node (lf 15906611409) (lf 1044920335097200652) (lf 15906611409) (lf 15906611409)) (node (lf 7986913395) (lf 114358605185036) (lf 7986913395) (lf 7986913395))) (node (node (lf 9961376916589078724614) (lf 954857684640038947) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64324987297813) (lf 7822203200455068467230) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 16845684774) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884494345342271550) (lf 7305649324896429572116) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 47830836387863) (lf 1008922877850550356) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575901) (lf 9371900847131911159852) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 140748629696550) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 114362363281476) (lf 3309863) (lf 3309863))) (node (node (lf 990878240020267148) (lf 12214255632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670170696942895236) (lf 116561118134336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986864231) (lf 1130533264412213352) (lf 7986864231) (lf 7986864231)) (node (lf 3260771) (lf 8560181053094384680996) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342711) (lf 1098969576328855590) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 1144037459110920208) (lf 1351843) (lf 1351843)) (node (lf 57729796874311) (lf 9371909876321398472788) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257865) (lf 81372987424776) (lf 15638257865) (lf 15638257865))) (node (node (lf 79791760533807327459983364) (lf 954846689523949592) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 7379481341585722294300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102158438002440724053245970) (lf 1044920335231418382) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443416757) (lf 8560226075896518934540) (lf 16443416757) (lf 16443416757))) (node (node (lf 1204243) (lf 900818886352986164) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 116558836432926) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 16509747227) (lf 761939) (lf 761939)) (node (lf 3350935) (lf 7305649325995941199894) (lf 3350935) (lf 3350935))) (node (node (lf 118208171532423) (lf 774704900767711248) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228309023) (lf 116559910174766) (lf 4228309023) (lf 4228309023)) (node (lf 942147) (lf 138001863344196) (lf 942147) (lf 942147)) (node (lf 3522881) (lf 15570108504) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 83565232717840) (lf 1153035866970128452) (lf 1089541)) (node (lf 125906229436549) (lf 9371720692151699734552) (lf 125906229436549) (lf 125906229436549)) (node (lf 99135754527527676485861384) (lf 1130512367248523272) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 893029) (lf 140746615619592) (lf 893029) (lf 893029))) (node (node (lf 9597722763) (lf 1144021518205829148) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664227982) (lf 105563585773596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726246480931749908) (lf 1130533258775068692) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783975) (lf 6125057700878335901710) (lf 17114783975) (lf 17114783975))) (node (node (lf 46732801187861) (lf 1144014369366499382) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558553) (lf 7379508371979579588652) (lf 35737953558553) (lf 35737953558553)) (node (lf 1663131) (lf 1044925283906158628) (lf 1663131) (lf 1663131)) (node (lf 3490067) (lf 114360215797796) (lf 3490067) (lf 3490067))) (node (node (lf 31337759285257) (lf 954849988058529808) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 9371810779537410097204) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 1130531063107223622) (lf 1597603) (lf 1597603)) (node (lf 3293515) (lf 17181818990) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000375941) (lf 105564055535632) (lf 1062963868517204048) (lf 10000375941)) (node (lf 11208532105) (lf 9371810764144247308312) (lf 11208532105) (lf 11208532105)) (node (lf 1486246156182241290) (lf 698140415009931276) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 139654017630382) (lf 1071931485487562760) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11610988683) (lf 783720896249823267) (lf 11610988683) (lf 11610988683)) (node (lf 12148170899) (lf 6715389548831227346974) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 1044920335768289302) (lf 48934106488855) (lf 48934106488855)) (node (lf 17181868264) (lf 107762072190996) (lf 17181868264) (lf 17181868264))) (node (node (lf 117108525670533) (lf 963880284506996808) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564827) (lf 8265006130714777223212) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 1130517866820010022) (lf 6510338135) (lf 6510338135)) (node (lf 3490079) (lf 135251071254566) (lf 3490079) (lf 3490079))) (node (node (lf 253979) (lf 11677319184) (lf 253979) (lf 253979)) (node (lf 1728707) (lf 109963377180726) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1130538760359821392) (lf 15638241445) (lf 15638241445)) (node (lf 3539291) (lf 1044925280483213348) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4765048839) (lf 123156241842192) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 86871887822876) (lf 15772016811) (lf 15772016811)) (node (lf 15906414733) (lf 1107970729880502284) (lf 15906414733) (lf 15906414733)) (node (lf 16443662515) (lf 134149814779916) (lf 16443662515) (lf 16443662515))) (node (node (lf 783713206178758790) (lf 1144008874291871788) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573477) (lf 7379508364282998194206) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108003719927611542) (lf 13154607172) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445881521099197104318) (lf 936830092259754004) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 47830836371463) (lf 1144031961552699459) (lf 47830836371463) (lf 47830836371463)) (node (lf 499765) (lf 7822230230848925761582) (lf 499765) (lf 499765)) (node (lf 1585320401457348688) (lf 108862053597240) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391797) (lf 135253084520516) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 900825483422728208) (lf 1302559) (lf 1302559)) (node (lf 12027736542807803314182) (lf 7896161332227578953792) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 1108013062084804712) (lf 7986798631) (lf 7986798631)) (node (lf 3178857) (lf 1153030367264423972) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1153055656166457382) (lf 1335429)) (node (lf 1351717) (lf 85772107743256) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 698139315229851656) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908937) (lf 1153003977105915912) (lf 1908937) (lf 1908937))) (node (node (lf 9740205143287027277828) (lf 1144021517937393688) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3154436111) (lf 8264925057125391384604) (lf 3154436111) (lf 3154436111)) (node (lf 16309215443) (lf 140747891392526) (lf 16309215443) (lf 16309215443)) (node (lf 69826975260759) (lf 1153051256375050252) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12013707411) (lf 963869282075697204) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 8265096195010743402526) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 2097307) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 9076536757075279380502) (lf 3547567) (lf 3547567))) (node (node (lf 7895918115861830975622) (lf 864776894657298448) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341855) (lf 8265096203806836424750) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 1071964473856475204) (lf 1925349) (lf 1925349)) (node (lf 3227973) (lf 16509747288) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 89620666875920) (lf 140750642413636) (lf 4630585349)) (node (lf 10847144912193109418018) (lf 7084360455804573614104) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128107132035271) (lf 1044920334828765192) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307833233580) (lf 1153029265873731592) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7453250302387237781643) (lf 810734798842003486) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 385069) (lf 109961632350236) (lf 385069) (lf 385069)) (node (lf 121510330671253) (lf 1130538756333289492) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 738668410120208398) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516071190675) (lf 12885426211) (lf 99516071190675) (lf 99516071190675)) (node (lf 516157) (lf 8264952087519248678956) (lf 516157) (lf 516157)) (node (lf 794717) (lf 1130534359360454692) (lf 794717) (lf 794717)) (node (lf 3162391) (lf 130852890460196) (lf 3162391) (lf 3162391))) (node (node (lf 10330573011789929414664) (lf 810742494416699408) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140750441922748) (lf 9371846808334429126708) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852597349) (lf 1130534361642156102) (lf 7852597349) (lf 7852597349)) (node (lf 3391829) (lf 747687701855387684) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 109962102112272) (lf 9076843033735778336848) (lf 13221666949)) (node (lf 11141415048) (lf 116558433779736) (lf 11141415048) (lf 11141415048)) (node (lf 14027415749) (lf 747682759690207244) (lf 14027415749) (lf 14027415749)) (node (lf 909421) (lf 1153052355618258952) (lf 909421) (lf 909421))) (node (node (lf 11611119757) (lf 819749701120606252) (lf 11611119757) (lf 11611119757)) (node (lf 16308920467) (lf 7822194193255813709854) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151174) (lf 1130534358420930582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 208914994790492) (lf 127553281785876) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 7822122132367603810436) (lf 14228676692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056371) (lf 8265042159511796252716) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 1062940781927301158) (lf 6376054815) (lf 6376054815)) (node (lf 3227941) (lf 13959299128) (lf 3227941) (lf 3227941))) (node (node (lf 1302683) (lf 1144009971319816208) (lf 1302683) (lf 1302683)) (node (lf 97926681115941660810297348) (lf 139650191573046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 138004279394392) (lf 16443547845) (lf 16443547845)) (node (lf 3440993) (lf 140748494667812) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355786375) (lf 139651063988240) (lf 13355786375) (lf 13355786375)) (node (lf 3020201997) (lf 9371657643955939688476) (lf 3020201997) (lf 3020201997)) (node (lf 1062970472298791052) (lf 698140415144149006) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 9224480056519836713138) (lf 7231862344203410636812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95668115988614) (lf 864786796906020910) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702322458773) (lf 7084369466302363254814) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 16845946950) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304358772929) (lf 90170020102166) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 100615582834835) (lf 711652306021711888) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953559221) (lf 100067235512366) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474257) (lf 10402594872) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522871) (lf 127556637229126) (lf 3522871) (lf 3522871))) (node (node (lf 10551960982613777399822) (lf 1144019866924613648) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 127008023044231) (lf 116561655005256) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 140754334613612) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 1098968476817227812) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3228021) (lf 1153051257985663012) (lf 548869)) (node (lf 999903581552459926) (lf 1144024264971190288) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035945575395639430) (lf 9371954905720602493000) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 76974940848136) (lf 16040911015) (lf 16040911015))) (node (node (lf 13355901063) (lf 810731500307120152) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884133) (lf 7379472334386467536924) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750363153) (lf 747682759824424974) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852433461) (lf 8781388846397831544844) (lf 7852433461) (lf 7852433461))) (node (node (lf 1140973577) (lf 11678277678) (lf 1140973577) (lf 1140973577)) (node (lf 9002857884217955877012) (lf 7822284265248361283614) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332377) (lf 2056280) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 127553416003606) (lf 3195139) (lf 3195139))) (node (node (lf 100615582834823) (lf 864774695634010128) (lf 100615582834823) (lf 100615582834823)) (node (lf 12684992669) (lf 7379562416274619760686) (lf 12684992669) (lf 12684992669)) (node (lf 140752589652176) (lf 138004682096696) (lf 140752589652176) (lf 140752589652176)) (node (lf 3391803) (lf 13959364688) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3539325) (lf 1062963868517138488) (lf 1597575)) (node (lf 12148121765) (lf 86871619387416) (lf 12148121765) (lf 12148121765)) (node (lf 48933166948361) (lf 747682759421771784) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 9127526408) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187370117) (lf 878307490923020316) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403384971407) (lf 98966515908636) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 1130494775867523092) (lf 64327403610181) (lf 64327403610181)) (node (lf 13798732086116386390070) (lf 107761669537806) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7748434236364146507923) (lf 900827140072210486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 6715398563727063498796) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827019) (lf 137999715598372) (lf 1827019) (lf 1827019)) (node (lf 3178765) (lf 8560226081394077073430) (lf 3178765) (lf 3178765))) (node (node (lf 1253401) (lf 774706000279355408) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 7084369478396991160372) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 140750642962500) (lf 1892547) (lf 1892547)) (node (lf 3227975) (lf 135255500439656) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 94562496643088) (lf 1044943972181147718) (lf 4630683653)) (node (lf 15503581351) (lf 7896026202248525037592) (lf 15503581351) (lf 15503581351)) (node (lf 128106595131529) (lf 1098963530357309448) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438291503) (lf 936823495189987336) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 24740957888517) (lf 13087522846) (lf 24740957888517) (lf 24740957888517)) (node (lf 532525) (lf 117658213859356) (lf 532525) (lf 532525)) (node (lf 1098995421161226388) (lf 882790749182656534) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249001717) (lf 9076734911060837531662) (lf 17249001717) (lf 17249001717))) (node (node (lf 86321931657349) (lf 963875879145463872) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564861) (lf 7896026213243641315372) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 140754334023716) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 107763280150566) (lf 3391773) (lf 3391773))) (node (node (lf 84122707067016) (lf 954857684640038928) (lf 84122707067016) (lf 84122707067016)) (node (lf 565315) (lf 7896161325630509187124) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 140750777180230) (lf 7315693605) (lf 7315693605)) (node (lf 3539287) (lf 8707610890496253411364) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2617319431) (lf 548880) (lf 1108016358136594520) (lf 2617319431)) (node (lf 15570600072) (lf 9371909843336049639448) (lf 15570600072) (lf 15570600072)) (node (lf 14832771269) (lf 936833944040112140) (lf 14832771269) (lf 14832771269)) (node (lf 893033) (lf 90169349013516) (lf 893033) (lf 893033))) (node (node (lf 25840603766799) (lf 900827139401121836) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638464533) (lf 6715398556030482104350) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 11007123492) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640414) (lf 17181081620) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1237015) (lf 17046683715) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 139649520484396) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 1130537658029604902) (lf 17114587351) (lf 17114587351)) (node (lf 3211559) (lf 16509747256) (lf 3211559) (lf 3211559))) (node (node (lf 10478164998020038606860) (lf 954862082686615568) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117111478853765) (lf 109964048269376) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 17181139032) (lf 7986815079) (lf 7986815079)) (node (lf 3162467) (lf 9076680879959936892964) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 548875) (lf 3211639) (lf 1153030367398641702) (lf 548875)) (node (lf 319523) (lf 17046683664) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 123159664394326) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 78074452492296) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 40133315338247) (lf 900827138058944536) (lf 40133315338247) (lf 40133315338247)) (node (lf 1062952877763674276) (lf 9371720694350722990108) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15034097864) (lf 891797947900542990) (lf 15034097864) (lf 15034097864)) (node (lf 134706483601589) (lf 1153012773467504652) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 44531361882121) (lf 1144009973803499566) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638441930791) (lf 7896107270340352737310) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691760790363645214744) (lf 15838961772) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293443) (lf 6125057705276382412822) (lf 3293443) (lf 3293443))) (node (node (lf 118208171532435) (lf 963853888912556048) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592303) (lf 9371810776238875213870) (lf 4362592303) (lf 4362592303)) (node (lf 942183) (lf 1130512371275055172) (lf 942183) (lf 942183)) (node (lf 3375425) (lf 134154378182736) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 3441023) (lf 1153030369411907652) (lf 1335443)) (node (lf 15369412773) (lf 7084324427007554584600) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874249) (lf 882790748243132424) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 17180983304) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 13087506460) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 7822239228152575868956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726248130400632900) (lf 936833944576983060) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783987) (lf 130851414065166) (lf 17114783987) (lf 17114783987))) (node (node (lf 46731190542357) (lf 963870381587324982) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 8264925065921484406828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 1130512369127571492) (lf 2056403) (lf 2056403)) (node (lf 3326221) (lf 11006312484) (lf 3326221) (lf 3326221))) (node (node (lf 31337759301641) (lf 864777994168942608) (lf 31337759301641) (lf 31337759301641)) (node (lf 17114325167) (lf 105565196386356) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 108862053744710) (lf 1925283) (lf 1925283)) (node (lf 3375433) (lf 135255768875116) (lf 3375433) (lf 3375433)))) (node (node (node (lf 10000343173) (lf 98966985670672) (lf 8781713137456840015942) (lf 10000343173)) (node (lf 100617059360903) (lf 7822284261949826400280) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044945627757707400) (lf 140754333794312) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1144045712696983726) (lf 9076734907762302648328) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9887652997286160605188) (lf 1008895937332641822) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3691421747) (lf 9371954881531346681884) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587207) (lf 936833944711200790) (lf 48934106587207) (lf 48934106587207)) (node (lf 17181884660) (lf 90169885884436) (lf 17181884660) (lf 17181884660))) (node (node (lf 117108257235077) (lf 954873077803057219) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056381) (lf 105564659515436) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 891803996086911014) (lf 14832803997) (lf 14832803997)) (node (lf 3359007) (lf 127554489745446) (lf 3359007) (lf 3359007))) (node (node (lf 10268885128) (lf 819750793317302288) (lf 10268885128) (lf 10268885128)) (node (lf 1614019) (lf 7822284278442500816950) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1044949473161969744) (lf 15906709733) (lf 15906709733)) (node (lf 3359067) (lf 882795691481956388) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764852231) (lf 116561319460880) (lf 4764852231) (lf 4764852231)) (node (lf 11611234443) (lf 6715326497336932417564) (lf 11611234443) (lf 11611234443)) (node (lf 15906513037) (lf 1062934733606715404) (lf 15906513037) (lf 15906513037)) (node (lf 13651122103080490516530) (lf 9395961868) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 9961448974183116652550) (lf 954857684640227372) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93089501971846011145191444) (lf 7895990176750040891422) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553951430) (lf 1269816) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304358953199) (lf 8560027921910960783380) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 47832447000599) (lf 1144030862041055299) (lf 47832447000599) (lf 47832447000599)) (node (lf 532541) (lf 9371909854331165917228) (lf 532541) (lf 532541)) (node (lf 12986944728738600517712) (lf 140754334040102) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326247) (lf 13154058308) (lf 3326247) (lf 3326247))) (node (node (lf 990895282651873428) (lf 954863182198259728) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 117660629778496) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1071984265065775208) (lf 7449927751) (lf 7449927751)) (node (lf 3309923) (lf 8707755005684329529380) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1107976775717814310) (lf 1106053)) (node (lf 1368227) (lf 6346382606463792283672) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 9371954913417183887446) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908967) (lf 1153002877594271752) (lf 1908967) (lf 1908967))) (node (node (lf 9740205138888510980100) (lf 963853888912908312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062952877763625100) (lf 95667980976156) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150867) (lf 1062934733740933134) (lf 14430150867) (lf 14430150867)) (node (lf 134705544077493) (lf 9076734909961325903884) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1543675923) (lf 900827139937992756) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 117658348077086) (lf 65424767508503) (lf 65424767508503)) (node (lf 778323) (lf 16510050422) (lf 778323) (lf 778323)) (node (lf 3375365) (lf 738672808166719510) (lf 3375365) (lf 3375365))) (node (node (lf 118209782210711) (lf 783712100156669968) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341879) (lf 117659421818926) (lf 8523341879) (lf 8523341879)) (node (lf 548899) (lf 1044942876092203076) (lf 548899) (lf 548899)) (node (lf 3547567) (lf 15838576728) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 89620398407696) (lf 1044942872669519940) (lf 872488965)) (node (lf 8412526040113556504708) (lf 7084333434206809341976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614661) (lf 936833943771676680) (lf 114912455614661) (lf 114912455614661)) (node (lf 892973) (lf 7674728314962298044424) (lf 892973) (lf 892973))) (node (node (lf 13624254603) (lf 774708756708950046) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 7822284264148849655836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319301) (lf 1071941933398343700) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783959) (lf 738668407972724750) (lf 17114783959) (lf 17114783959))) (node (node (lf 83418980732527781374738436) (lf 1144021519950659638) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953542169) (lf 98967589650476) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956932425629850) (lf 1062939682415673380) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195157) (lf 11006574628) (lf 3195157) (lf 3195157))) (node (node (lf 48929945329673) (lf 1008893184392282128) (lf 48929945329673) (lf 48929945329673)) (node (lf 1441187619047702584) (lf 109963242962996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 1062958374113345606) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342667) (lf 135256305746036) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 105557613084688) (lf 1071971067906162768) (lf 11074117765)) (node (lf 15637733541) (lf 109961363914776) (lf 15637733541) (lf 15637733541)) (node (lf 1925323) (lf 10403020812) (lf 1925323) (lf 1925323)) (node (lf 1144045712696983726) (lf 140746615881736) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95118293049477) (lf 783720904101576748) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308936883) (lf 7084324430306089467934) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 1130531059885998102) (lf 65426915254295) (lf 65426915254295)) (node (lf 2089211) (lf 108861583835156) (lf 2089211) (lf 2089211))) (node (node (lf 117110136348821) (lf 1144024264971190339) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056383) (lf 9371810775139363586092) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 137999850078246) (lf 8523620447) (lf 8523620447)) (node (lf 3522847) (lf 17181229094) (lf 3522847) (lf 3522847))) (node (node (lf 221203) (lf 954858784151683088) (lf 221203) (lf 221203)) (node (lf 1613893) (lf 9371846809433940754486) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 140751448268880) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 1062939679261130788) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 123158389325840) (lf 9597689991) (lf 9597689991)) (node (lf 15771984011) (lf 7822131141761518780444) (lf 15771984011) (lf 15771984011)) (node (lf 1062970472298791108) (lf 140747891376140) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16577880275) (lf 135249326424076) (lf 16577880275) (lf 16577880275))) (node (node (lf 86871016292486) (lf 1144021519279570988) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702322573461) (lf 98966650126366) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553853078) (lf 16845930564) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9408965512754617893054) (lf 8707800032884510294036) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 47832447049751) (lf 1144031966183538774) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009373) (lf 7896017207143898185774) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457315920) (lf 138001997414456) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424565) (lf 17181474884) (lf 3424565) (lf 3424565))) (node (node (lf 10551816850382935736334) (lf 12885426192) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 98531217821732469624815622) (lf 8265096213702441074752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 1130538761970434152) (lf 6912794663) (lf 6912794663)) (node (lf 3211625) (lf 1044925280483475492) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 107758045659192) (lf 1597573)) (node (lf 10773132750418740527108) (lf 7822122132363240767512) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852101) (lf 10402988040) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925227) (lf 9127264264) (lf 1925227) (lf 1925227))) (node (node (lf 10268778631) (lf 711654507528044572) (lf 10268778631) (lf 10268778631)) (node (lf 7449468967) (lf 9371729701549977747484) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 140754333843470) (lf 14430134419) (lf 14430134419)) (node (lf 69826975260727) (lf 1153055654421626892) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14161191059) (lf 1008905283517022260) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418967) (lf 9371900839435329765406) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 2097403) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 1153011674626949142) (lf 3178761) (lf 3178761))) (node (node (lf 7896026205551489900690) (lf 900805692213133328) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953575607) (lf 9371900848231422787630) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 1130534361507938372) (lf 1990885) (lf 1990885)) (node (lf 3293509) (lf 2097240) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 107212852920336) (lf 1153055658179723332) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 7379508360984463310872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614601) (lf 1130531058946473992) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 7674737322161552801800) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 819741998096760862) (lf 1155085) (lf 1155085)) (node (lf 4362461201) (lf 7822320292945868685340) (lf 4362461201) (lf 4362461201)) (node (lf 134704470204565) (lf 16845553686) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 1153012773601722382) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108257235091) (lf 12886237248) (lf 117108257235091) (lf 117108257235091)) (node (lf 499739) (lf 9371756731943835041836) (lf 499739) (lf 499739)) (node (lf 6510321693) (lf 1098968479434702884) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 134151425392676) (lf 3277079) (lf 3277079))) (node (node (lf 10330573028832560988180) (lf 819749693805658128) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140750441922748) (lf 116560312827956) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 1098987171132375110) (lf 7047258181) (lf 7047258181)) (node (lf 3424597) (lf 7231871364596804927524) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 109955995164688) (lf 1153055658985029712) (lf 13221798021)) (node (lf 15570616484) (lf 117657945423896) (lf 15570616484) (lf 15570616484)) (node (lf 15906513099) (lf 85221546852364) (lf 15906513099) (lf 15906513099)) (node (lf 7449944145) (lf 1153055654153191432) (lf 7449944145) (lf 7449944145))) (node (node (lf 774704907278172292) (lf 864785697394393132) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8929043885775664726162) (lf 7895981169550786134046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103366625961301253300994070) (lf 1130537656955863062) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 208914994659388) (lf 129752305074196) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 7822230220957885309074) (lf 14362001475) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1400987) (lf 9371846803936382615596) (lf 1400987) (lf 1400987)) (node (lf 8523603999) (lf 1130533259983028262) (lf 8523603999) (lf 8523603999)) (node (lf 3260709) (lf 720952) (lf 3260709) (lf 3260709))) (node (node (lf 1269907) (lf 819754091852234768) (lf 1269907) (lf 1269907)) (node (lf 11953940565910645915652) (lf 7896161326730020814902) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547813) (lf 138004547862616) (lf 16443547813) (lf 16443547813)) (node (lf 3473761) (lf 7305793448880598712356) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10134610055) (lf 702645109250031640) (lf 10134610055) (lf 10134610055)) (node (lf 7315234853) (lf 6420241642551826022428) (lf 7315234853) (lf 7315234853)) (node (lf 1062970471896088716) (lf 1130485979371716622) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2007157) (lf 7305649320498383061004) (lf 2007157) (lf 2007157))) (node (node (lf 783713206178758790) (lf 900815587817930787) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 846776247694688404) (lf 100066161770526) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332287348809) (lf 13959913552) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248821441) (lf 10066788374) (lf 17248821441) (lf 17248821441))) (node (node (lf 118207768879251) (lf 774702701744422928) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559213) (lf 7822239238048180518958) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 16845045816) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178809) (lf 130855172161606) (lf 3178809) (lf 3178809))) (node (node (lf 105014031999119) (lf 13422362640) (lf 105014031999119) (lf 105014031999119)) (node (lf 1035945575462789314) (lf 117661166649416) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 1130537662861443182) (lf 15638257863) (lf 15638257863)) (node (lf 3482023) (lf 1107975676206186532) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p29856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fa8eec7ab23a608fa8edc3c90be6134c1fb51d9876215ac10351b38eca46ca8ebc5eb062646cc8b391d0a3ab439c3d251d38fae1db28e8c5bb0c25473e392878d0f5a0fd28e6c6030d8a16ac32b51cb8c26454c3fa51c9853e08fa8e3c3c70b92129c1ee515b8c3a114227bc3d10876456a27ac4f50a4a13da8e2c0892209470e24b84f28ce319c42ee85b6a38312a41ee508d879e42328dfc319236546f62f984db07ed46ee8d080690ff61c8e04c832d8fae1c8a195c32b06a20cb28a0c20d228146ce10791b2a373204439951b7802e06728dac20f047e45b404c51b38bd601c412043ff87a20ffa39fc20f022e06ac189824102f21dac3fe873e8613020c2014159845a0564182c30906920c128d8c547235f15842bf51ad830a15a427951ab8296153c26251a5891a46920d1c1a31da606dc7af41a3836a06ec76d419f8346008c0cf51a9a3523b6c7af81ab1e0946a68d48ed303663b328d4c1b9035a3bfa8d3c11b02b546962a3857ea12b00a40699094a34707b408d9094a34317a4309519f8bc208da8cec2831671466e25c8536a33302d406f4209869a0d1c2b2820884a70ea41d68252a32f0e9c19245b38b6600ca8cac11b0339415682b90530cb241528c9c6130f471fd440c87a307e9088e10680410506088a8c8c1570605463e05a80f8a31b14a41b2481f868a207c40e50ad83ba42b429b518b842e46263058252a1eb1bfc2c24587874243d22c2c5870a3616128c3c8330f170d143cb878a8ef30c6c41788170ef107c60ed81f0a30b15942bf4499893219f2402c81b1009460e05a80f6a3031bbc326517f843209bc019516580d245928bec315048145ee14c8650a2f317dc1fac3c907e945de1e4807507ed45d63af88098ffa20228b9c2d306c945c610b86070b6d45be120916d8ca61c7a705c1110226382a8b5c0970eb71d6c8b4c81b0e41459e32987f4a2cb0f241fa809722c71e8c40c871ea2c3008c01480f6a2bf09b41564d899b120b9c65d515d90461efe40b87bea2b7014c1f651598b6e1b6433b8536903f20ac3c24719903e1c648abc7db0ae50f6e1e383daa2ab0f241f8515390321e8a8a8c5230a6a11e28a7c009019545361068222a29701e40565149855a19428a1c6d92285451e1e385bf08420f6a8a2c72b0eb9450e3398536a2830b9c2e08045044944fe2df84250c251d9619c876510321dfa89ed13d0222040c754513d9cc2042c736513b8236057237ac56b07621bd2847c3a9211d44e62a683e108f144de0ea839502d607ea89ac3a50dae1abc37d86f287871f843f18792840f0774103416583a615cc25581e482bf057c00d816487830f0c1a383c08e131c84383c0150e121c1a203c087080d44ce36b86af0de6149433e51318aea44be375912d90521f62895c7dd0e87205c3a1440787a213b430484068e770ebc37b47118b82088a25dc7110e7512de25b84bb0a6d44a62a6847ca24f1a54368512585a60c9a891c05d02c1448688a87808def1b5c37b47838ffa1e0a88fc3cf042a017c019511d892e14da88dc4392221445e88b86128e6f206c39b51199936326429b5117a22a1fda3cfc7d70f3d445640d875aa22710f4888c5ff22151d8e02d82fd02c11c5638a8762a21f00cc05ec1e101791f2e3fe87caa21b02ec07b440187a21002885c3d108054426302860d055d44161e89104a1f708a4019471d8eae15d438e87e48e9f43ec3a751078c7e0aca882c60d0805440e10b8252a203046c0cd50ff891a15fa87ec38703dd43ee41587d8a1f305540a18032a1ef04fc0a78032a1eb09b415941ef8a9e07ba879c54d098543c630490ef87a2101a876d0e30ae943ae1e8860d080d43860ed90e0a1d3085c30682528e57204439550df83b6437a39cc7fd0e71439e40d879a8f8320ac3e050e58e8e1f6a871d0830fb51f163f187c48ef71f143f1877aa1c3154486fc38103e143763cf87d70ec142ee1bf90ba8e9715443a550db84da42c286cc79b10361fda86bc1dd03c203da86ac6270c79434e3bb88171045434613682aea19f09b431d822b051d43362d285ab0c99432e2cd859d0c99432638d8824a18f02fc31890baa14b0ddc85250c590522072861c37f0771430606c81f0a17f086410d8364a17b0b2c4ff50bb84da0a4a85cc76510321e6285bc4590a6d42d684d83b6a1671e443a3c8210e8d1dc61c1826d044e42c4237828e8e0b1c143b8826aa163089c1c1828ca15f03cc10450ad8246081a3bac8210ee921861e983d50a6d2176430885d006542ae24984e0a153036c1188294a14f04a433f84c4a14b151431b86e0a1470b4c850c26d07060d9284fc1d30a8a079284ec2c70596270a84dd0830f2142661c2814920e1425e1c18227052942560f881ed070a0582849c5450dbd42460a881d0a11f07740c18206a11b17741f646558eb2194e40c876481fb194c2d1865481f703ec01080fc8f2b1c743ca47e78e0a1f9c2cc508b813e061c0e75089823600ca843c1dd0411421624b84c4a107208440f50818f1e41fe415874ea0fb20c43aac7e30ea920a64158828a0f702fc149507987720d24193507786fa0ee283ac383051d41ce414882b0f1d1d2e0ed80dd070e07c238dc71b0e9507be0ed814b03dd41c60ed81eea0df074c29f836d03c941b60ea8559072207ea2bcc0ab03a115de2bc85130aed) (ReplayFast.packedGroup 6 0x487e16a8126a36b46f48da8f34a43315440f651bba376451a385d1b90e15482e2a691d5898614b423c4f1d8a4e15fa77ec5e900de010c8ea9146880b101477e8f33244e3cda789cf191e223c4c78e8f0f0b7e01b43f652058aca08128eecf151fda3f447e08ff100d60c4c2de8240a3a712fc84651bd80fa1002400c07d100143062b5820a9e7b116405e4d2f9a5a34bc29b481786260c5478e4405902e101402690c11e69205e03c8f3d1002101402988171e6946ee38187989e7b3cd42028053009a3cf4860c9ff1fc73a8c0828e669e7b01e42008f3d1fda10847ef4f3f80da03b48dc8769244a478c2f58fec880b10147974c0180da487a40cc5eb047d20468bc847388e6478a202cf35080a01e420091b504b22062202c81100f23cdc2028bff14ae06e42808ecf21823002408c0790802204279ec41508163f8a40ccea31e663cb43ffc06f10311eb63d69178880b10140d381c51e6e3a8c79c8f331d9e01bc2f490d907ea3cc48a987ff0fea1f847a18f3f0916280c26986c71e81101603c84050c0a3ce432f8f3ca36b3cdc2098f32a347420c85250c1823646540d090af875220ae2b2908690431bfc1e0481b8a9607b2408c8111fd610547fb4819a2f217dc14e87ad8f5a1dbc11f4817902e3fac2058fe0902f107c2098fde802b1ce400a48138d9a0f02408c42b08263fb2400c5ff08091ffe2f483f50f52454c3e587f50a22468425285b907d9059629f81648ffb019c8da47f3883a46ea3f7c1db23451fb62f5922a8fd717bc8ee47e380ea48123f0c41924311f5e031921e8fab019c8f0458d80e21632338c3cf0ce11f4e03a91d28fa30f248de47cf80ea482a388c20d0e2107960e981e483ef07540fb41fd83aa07f23dcc551218108861068220843f083410f4225841a08920f3c1d303cd07a60e981e887b30f1c1ec43df878e0f7a0fdc1d503f507e60ea81f88477083c11d43f787920fda11fc20f047d08f6107823c8f2f0eb4857477d8f2e1df23abc7970ead1d363cb874c8f0f1f8c3c341198fc604623c6c7e30fc11c4e3c687128e5f1e3439747258f1a1c9238bc7d70e2d1c3e3eb870e8f571f5c3d5472d8fae1cb23d8c7ff0f6117e640b85f88eef205c3bb477390421dca386c8210e191e264158788892b1ff424a47b78ffa204a39ac8110e691ca640d87288e072064381466f900219ba2fcc7f30bf116663f785988f6b1fb42cc47b38fd6166228cc7d50a311e263e785188f0f1f4c28c47738fa2146224ac7b9092911563db84548e6b1ecc22a47178f6a11521a2c78906891c363c3834484d71dcc13541198e6a0462025c7170095005638680148e171c2c00a47038e060052387c70f00291c4e3898014a48b16ac31e520183b64802921c60507fd47d603791f4a483152c8c251e380ea478a8f6c41b23d90c261e8830884a7085c129519f842a467a24cc6d90931088e2e38222a2f301d48bc523f8742430a093c1df024d19f636c867c84f3086413c46f38dae1bca0f5c1db03d507b60ed81ec83e7076c0f94237842a08da317c6db0c5d10161e8840485bf086c16f44a387aa128a102c1dd0409082e0ee820a84070774101509386f6424a407c609101d1bd636b86f4a1d3022487451cb86b20d4c19343f18bd20f248e583f0a47b125c277522982f600ca86cc42521b10bde2df82418bd6083c9148240852f0bdc1b2429185220d2c14b523b80fa43ba91cc609221548de05880eea46b01f4919c605221548c62f39229237d47568ea83f4a1470e9c851522f85c205823b7c78d0edd48b628e84ee8e67204439980eca383159c39d50d9808e44fc86c91c0a263155c898522b813a48a68b38612a32716fc2f49192a12b154484a47bd90421ef28e0c3c70b7e4702910c3c9244143ae04490eaa337047c29b44bd897a466a913c4d517fd0f761e383dca44b083c12051fd841e17ac8fe51dd841e47d415291dca447040404b5189810a085c1919188a44313541fb51c9841e472290fc5eb23c1487605b8536a437020c87752198b7a46828c0c62723011ab6356809889cb13ac27247f18ede16643c687f0a42f17fc204910a901f0f4404384ed08091cfe038873e8fd3153426247418bfe100e1e8807d080500462f686210d56203c40a881b0f1a1fa43a08599002205e290ac39f0651484e18a876501391cc640c87308f0b20ac3c28344a423186c2db51e1841e4782902c4d52409483e3c6874087e71c943c687ad07920fca906c5ab0ca148161e485f7240a482e18991e2a4130f442ff84410805132e35f832a898f131c28e84caa3f701d48fd52078d7e13d21f6c3cf07d9481623983f6a40703bc8dc87a6a403153c0f6459d8b3a19428ffc52d0a4e13ba39ec8190e7916362c6858923fb0c4c12051fba3b611cc04e51eb80d247ac04c428b851618f204ec20f013947e62d385a9006547de14c80f8a3a70f2418c91bd23c611ce8e987aa88cb11cc232853689cb139429b51f58bde0fd28f9c18b039d47c632691ef8d5e16da8f6c06923b5203640c880c800b00140bc517d841e019c04ec5f522f9026e04d8001013947ae392878d0f5a45e28f4c6270ca1479e2fd8650a2d31d1c3a8479b84ea0d92356d1690f351aa6356858f0d51479610785f5063209028f1c20f0bee09028b7c20f035e0c4c8b7809aa3c30a7411f51df8532)) (q (ReplayFast.packedGroup 6 0x49f61ac828ea4f7055c8385279a18a1b7a93bc787106149d635186e8a4e71bfc9365271859e1e12937c5610b0149b62a385808f8b1f14418526b8c12100a917c05b245d49a60b3869b0651499e12182aca4cb152c86f52638a9607c2930c0870801458e033841b0bee02648b183f6a4bf17347e0525d838a4652400c44110013f467ef82e91fa1496e0318107012549660da8fbf0eb6026a92bc0491fbe43748e3508980fe422292ac1130135493e2fb823ea4973f04086916aa48f0cb404d5231823a0b7a75dc0811d7548be08f815aa44700ec086916b222d48860dd920d821a026a901c08324651ab601e81bb0d5a471a8fec4ad249d47de2f58612a27f17ac89f51dd816208ec383c0eb02e21c1a8e9c5a52419087e173821ea007178480151c98eb60892240c5cd090146ee2b49086a3730d948b3c67505bd455602a83cf097e00cc0698162a28f1f0c26e5121820e459288bc5c11f81443e01b9164a00f18b413c5005806e018c911500380be0fb27fbc5cd1e253fce02e91d29fe3172c7e04fef8be247227f6c27d01953fae044911a9fcf17c43ea4fdf85d23f7a7f2c08722213f2e2ff8fca9fbf172c1124fdb8b9a0f6a7ecc5ef006e043c8b24fd788ae18ba7eac2d306513f4689083389f9f025c8b6823e9f9710f41844fc980c647d48b180948e4f1c0c39380ca9f8f102c3ff4fc580ee02d47674fc1808209f48a64fbf808e3ef617382249e7f01c418992249e3301242078f1904493cc616983a706513cb628d84f29e3f05fc0934f1ba3c2459c89f4f19a22a1fdc8d04f178a4a15fa78ac0490b9a3c4c17387a10e2a0892789c4a907b93c46173914122420cea787c1b313153bf6501898902da26c2778d1410b82445a777c07d24113bb60a48eeb870a3ba62a89070890301241ee8225094a48ba23dc47b0a3e12023d6c5f700ea0a7c3d64ecf8bee01d432991f7047d3aee155860722053ae61d483288f531ea48aa4eb780e648821ddc39f07753ad62b987730fb53a8e03791f50542480a745c2d305fd126616d84989d1309d42db40ed81da3a1c12c8f389d0f19ac79a4e858d961612741c3a3077d39fe34a84c09cfb13040b04e7b87560d9273cc16b17b51ea63e587a89cc743343624a478e8e41ba40bc07123f91f863c487448e670e841de44058c0a43ba076c4050c3a3ce4076840508121ccc75a8eb700e217ac8fe83130eda1eac12084090b7e3ae421d8ebd24423aea399c0ed080a3cd479687330fc23f3c2df85eb0146102430992310fea3f6c8a9917921e23f423f0c5eb00d602ac20491fd0626194c3fa881702ce06cc89f87e106563f9c26b8a46902f0bdc7f047e18c2616f42df8fe50d8e3fa2399c0ab081210ec3998fd11fa61f4c8bc8fdb22a61fd43f08fd90d8e3f72399c5eb00d6059c8fe83130eda1eac8bc8feb23ba06cc3998e7f020a3fd44c286c7065503b60768ea2822b454c8bc40ed880a03b47878f11022a102478a917922a61fd440888171e323c5c3f08f1b0d8e3c7a08ac0a3081210ec8788f1281db101408a80ed089520de1d8856b210d1fb62df861281db045407684051e723cd43f684750cca3f5a3f6c4090fda3f0403785e907ea454c3fa91d108ea3f1a3f6cf35248e1fb423a86651ff11cce23a87328fdb102423a8733062a3ccc8bc91530fea47443f0900520061b1c803473380da090491285bb0eda3fbc3d59178822b101405180ab081210ec08a8fbd1faa3f3c03685bf0e66046c0d0830b04811cce7ea85eb1dd5045679c8f2d00da04547f085bf0fda101c7ff41158bd601b479885bf05ee43643f6830b0342046c2038ef081db101405180ab08123cd441b8e831cf6045473180ed1f823bf47df40ed841e03b439983c71fbd398e73f8e791cfa45e42df91530f4f1fd48d04733816201b492380ed1fbe010c7774115881202ac74180a301523a1408a81b90e6639fc73c8e6302363b3c4084733820a02c47438fc11dd201bc2f483f5232a1e9c0fa87329d0f03b47994e7b9fa23ef40768e7a9d0b3fac7e180ed1d013a0e7f68fc501da3a0a08ac1151cfe39e403791fb0bd245e43f588111d16454c743830b0c061fd40d087e123a200bc7448e85106b189c3384115820a20e44c788351dda01b492380ed022a046c0d0830b048248942de876b1fe21e0c25f922f06713bb67e0806f09a617a41fa8fcb22a63f343fa86c70fc23f2208ac0b100da491c0768eed007e3cfc185831503423fcc08a870f0ff6184c2de8ff50d8e3fc279fc03f248e01b40588105244a1d9c3838115033a07d479f40ed80da02c4082917910221e9c18591b9033e07d40764837880a028c05580a91e6a10ec41b4fe3a1ce1fdc89f4eefa28e1e643298703244a0454767c30b034120de1e888371d9e046c8ca81a1075243bc20390870b52472c293910e9d9f3b3c79781b91e6d20de7f183d1106e3bbc0ce81a100660ea420390872396149c05e4eef906a20e408a811b02463cc47fb8ee91cc63bbc03680b1008646ea7fbcf31106a20e402392551f863a047fb806d2495495679884a921e62632929c145024d49462de8612a28f010c8a3524f8b920f72926c16f07ed492e05891ba8e171c2c07752498a4e160a923c5eb0bee3fb2915c38120e146d61d18202880b46f48da8404a44f0c4c4084eeb9f9e3bac7ea90d91fa5) (ReplayFast.packedGroup 6 0x130433e85b7003e1b341af90b1122d32e62fd88e90c4e0d341af828d0bb64ca40f081df223e0854291835b0a62077436484c123e200cc48b8303244219340e786b70d72069248bc1df03b6058c30e8951122e32e445451f18bf6085400f91f0a65307840ef911f081248cc8828c33185e30e62068c38a20b441420884271b5d44166c6841b1b2500264748009220a4ca4234840924664cbc998c4310852364a997cc33081e30ba994d105001210240ef81e12652447c9978c19184630dc13e8041222e10543ae8c330e56480c69b8c1aa65f0024996c431085e372a994d329085210bc6c85329986e1084617510580121024996932f083a4ca43089104a65b0024996932f8cc2310a996c1e103be447c21486611b394cae9929328801300246824c9380c6324a994c6611b7544168828260a64f00dc992c5e922c94c56089810d18cd488e0868c569d47041c0868c5098ab02c40818ea298a7180c8c04c4b8de61932004c1df03c2312c0048c19185e447c61191170cc2445462187f703c2077c88f8c230b8246843358c33244630da004ccf511d2077c0ed81e1223e002462c85c100764c943fb87fb222a0cb4112931505c2069c0d881b718aa314c8d3c05d234d4c960f081df223e31642e08661234219ac6398c6318ce488e21b9232801300240f081df223e19ac2348f348013043401b827d222e488c3ae80090e56032a625cc4b11d14c8e03483f69897312c677522183be076c02d815c989716fc0ef81db1896184c86c87f70ff6439c88a832d264a306460e804324be0f748e38c23094a311c02d82fd02c5312e2f185e50bce4c8c3909221264a312a991d0e726454c9601e81bb241a4c52910cc43244231ca991c5e70bca178c2df93231886312e625918118994c8e01e83daa643189c8b8531f842a085c12f531d8bce184a2d9c1df03c216c42d9531b80d247e60dd8098a3bf077c0f091f8992f1abc64b867c99631d6c04948e99a1e23a429a85231962014c23f4d378162040c0654cb19962307a688ccfb081e342a658cc571962199c6854cb18a6a148c23e8d370b8e3f043b0832d1a2223a401a81e103ba444c658924b200a01a40338dbf991e477c6a74cb1a636171c7e08761065a043401a8dbf00d2104420d80931b26017465881b51af936fe1a6828106be0a4c6df821d069a148c1ad85311b5e109c6c6805d060e32ac26282ed09562ce298dc5c71f821d84196875d0e560434140803501960024058924b012610243668de7083606ec6ba9203191536de6db8dab085a36ba6dbc4170836372a6d3c6cd1b4d34de29a81df0a4607846db8d37263532e6343813519714c6e046825c9b6f344412b8db7263307840ee91df855603fa6dbd1df021a0a044748035190602c46db87210e52032a6dbc0351b6e496a8efc2571a4937ae2ac92e89b6f06ec6984d9980ce3fba688c65d1a2135766ae82a1053a35826aec5350a56148c2988c87053e4462620c1e103ba03fa474cc410a6a077c29181e111d209fc1408c591a6f447c23f4c6fa2da025a474c34d06be0a4c47448eb87220eda474c1df03c223a4475803298830d341af829303be07846378c410066085469b827d11d1325e36686f298834c646ae8c6f03c207741e783d11b3236dc02185f700ea310469b827d0b9a453464b8758988335741e88db700ea17dc1e78d99008607840ee91df1bd6096c620810d0822025c38f8c978ca6478464b51df9aba0f446db80750bee0f3c6cc840f23be1eac1fa51df80ea17dc0f081dd0eda300464bc23f23be325a98cc53503be148c0f0821700660f3c23f53178cc231ca98ac1e103ba496c07b8c50a62714f485a86e0a62315a435f819709e518ae36d862b0a6d4c3e2a780bb016a14dc1a781f0a61b14fc93f530b831e065401953098aae074c29f8772a60f125c261530585fa4b82981c3cf07a611da980c3a90ad2065c10352ff8a7e4b9297ec3a90306080a97dc569030a081297cc569030a081a97bc3a90326080a97ac53f25ca43942b952f38a7e4b94978d0e50ae94bbe2ee8ff307da4bb606c81f2a5d714b429384f2a5d307f4973c74f0ae54b961bb80c503cd12ce24984fd09654b8e2eb863d0b561a62970c5df046d4b7e122825ca5bb0ebc15ac6b70ace1bca158c2b506a60ac2900c14b24014b161c292c4a5b7090c19552a1a5421b8296cc14b09854b5e12191cba3960aba96ac189039d4b4e2a59098a5a30e841dc52cf8a924af21dec3a107021bfc1de46fd8a961bf496352cd86fa0ef295bd2b710454b2e32192c9873a157c37552c78ac61602962c14903d54a36094928c823f047c33b84a2a20f038488352c386fa0eea960c54724dd4afe1c083bca57b158c37c8580a5771a1c86952b98bbe1b4295bc7bf09654ad61279196a56719fc84952b187261ba2957c3750d0e1b7a956c7c509c14aae11382fea553190c37552a785a60c0a952c52708f94a8e2ec83eca5431e1c412529f898a14b423e529d82a21312869c37521a61b7a94dc5630afd4a6624d8126a52f027c0e7529586f6151431886e0a527089c180529186fe1cca947c49709e14a3633f83029e3b3c7423e528b82a20c0a944c8250f1a15ba1dfc3a50df60efa731c6031cc54a1e1cf83b8a50b15948475283873a1ba483e81fca50318241ff527f825a0792869d0d305e1))) (q (q (ReplayFast.packedGroup 6 0x9346d98c330e2234b2126c0ff2442343c64c8fe7264a00240468261049a021407f80612442343c64c8fe7012e1c7c8a98721222a009469a8c6d192a335492f924b18aa1f446cb85cb1bde37d441a8df29fcf373c6d98ddb885e10a46d584691b19373e20e841b1bb5333e64191f51a7532661aa800901060d7c04482ad1a1e333c8b58dcf1fce32643308c949fcf451438f865323ce1f5c7f38deea3cf35643308d60a2d7189c30286509b9f343c234933119d7365c2138dda999f002407f8ccf265a373c2168dda999f020c043808900c2333c6368cd5192a35646138cea999f01840448087010619ac075cc91199e319c6a99145006e02c414e80eaa28b401462b4fd9a1da1b827e0cd53053a3242690c1df03c216b42d780329a2312145c84cff8c061942677c2990ca608fa675c037200a02c4075c0eb0e3d339e14e81af0626496c8b6823a99a3077c0f08217011200ca381c5cd009245ac8a640eb841e1cc4329823f047603ac2c881710e0532c62af81fc990337447f78d5298c315141bd86e0927742041db49179aba2752474c50302da334200ac0150271239e234829290bb1adc277485988361f8a2d9c1b109aa458a07fc00918ae040c0868c8100ee307a004c00918ae040c6304009801216cc054835f03be0d340f080ff006608541468917108903fe07f80090b6610fc474846901561124204883b18ae33d46858cfb0b7e32c41a6835504aa33ac1dc8cef00ea216419a82408b6723a400480ff08d20d7c1a688e7051a08ac1148639042a096c8ef85b30b6e0f4442e88e9001203fc234834d06be239c146822923be08ac10a85b30c7216dc1e8825b06aa0ee462182cb1275239e474800901fe11a40ef835503c2339c10a85db00a2096c11b803307a233fc83b8c4312760b144734cff87a211a442ec1df03c2310c42e4ce791d203fc2348cf518ae010c673827d24be1d743958d3718c132c66738cf50c3f012430f4c61a1ae3202621cd1119e903fe29a8523001203fc10b8c1908f130de0c586bf0651245e48b8c56986714d429585230a62318c13e8d2e984f325414e8d589847348414e8c829837189c8f34c1983be07841e78053006503fe67f835f06aa435c15680ff18ba3144085829d13a903fe29a80ff19fe002429184790222077c0f0805310ca00ca48bc27d19cd03fe29a8523079e11e2004c35f06aa03fc6118c37262a245c6e88009055e354c14f89d4801303fc6118c37186636ac0348c43262a319c0ef81e1042e002479a827d1af2306460d8033079e36442088c26983701a460d805d0822364260ccd79195e306461eccb1043d306e13e809724961c842e691151b22087c60d400981fe00246198257187931661af834d18b2095c1464c4b8bee4592621c1df03c2488488f8b74984703fc29a81df0a4607846258c431f82308a621cc4b18c2198c6214c61869a0d7c10e828d11d2002407f8c33187a31662e790d4989723a400480ff186630f42e7835f03be0d340f08c4b082e108c6c6911f051a198c86a8dba989703fc98a8009186630f46258c6300d2077c0f08fd918b2447c5ba8c6121f7025c39090e721f53f6647485cf06be0d3410e828d0cc643546394c4b81fe14d4291847918963f641e7834d06be087414680ff262a077c0f09145108a00ca8a2c34d06be087414680ff262a0f944e14fd981fe00246198c3d11d214d41af834d0a56148c2989145051a34bc2e78fd92445451607f9144989709f413d80ff11d200246198c3d0b9e312c7ec91452447435469d51458a6a077c29181e11f8143ee62083da989709f429a81df0a4607847e08d2c987b14d40ef852303c231b461e827d21f530f66368c3d1b9e36cc98a8c4aa1f734d47e0d11f08f1312e0348417006e025c39087291a6e435c64a4c418b124592619c0091866342a61ccc391b26108c6e54c39884e10b46c84c338c3a4442617c09722da3fba60dc05d195d306665781b51af1187e92f90dd1fb503fe0048d0b122e0d7c0ef834d06aa078430f828d223e03fc60c8c43185e312c6198257055e30e462a8c4118353a8e62e8d611a9e31546434c4b842a077c0f08c4a81ff0d341af861f051a245c07f82571aba3a8c1aa82b3042a077c0f08229109b21340194b75806e00f463040ff869a0d7c30f828d122e07841af835503ba03fc12b82ae8c3f23a4234861f2446245c47484690c3e18741af835521f60acc7e08b74a1f7311c7e0c34d06aa0ee2623cc4705820af44e04c4793760b1c4e84c2b8bde4592613c5cd24952dd67e59105213a2d3416489f48c3f245c47485cf183218f430f81e103be16bc2d6803316ea1b346264c1da28a032a5bacc2f18860d7c1aa8b75184e306c15982a11839309e7e58c330bde095c62385c900860f1c611820d1f821d643b087e70f3e1a041ef4c1d988e0d341ad8257184630ac180827d05d22c925bacc2f188e1724621835f069a0d54291835b0a62309c157829f1882306c03690fb00b63074264830316ea30aa87dcc2718463f0432a8fee96eb12b41758b74922f23a4313891723e243ea910c03b006e31628f8c5cf0c7943ee0048d0a9973016c98249178012245c6854c4b87a243ea48bc5fb11d2189c1a6835f051a4ca429583551972312c29885fb03c2077c1a6835f051a447c47485db042a189c291835b0d9a) (ReplayFast.packedGroup 6 0xf44668843d1f960ab48b58d5d120200cc030808708de0d541af82ad1aba23fc481835b01fe025c390871f0ca61cc43818fef18ba321c6618707064a2dea381c5350a56148c2988c731ac244648ee8cda804b0094075c70319f5009638a90d707a2181c668802500ce018c643402586aa0f443038cd106be0ab40f081df0e2a00cc10a8d21004a022c68784750bfe19440754715804a022c687847507a2181c668835f06aa018404380830fa60ab43278d5d0faa00f404b87210e3e439c32983db0e2a1624366823f1ad91f566638d4b1b3a35c42f8916e8e2b00f41ed85890b9208fc6b2464f8bfe47a2075c7d301d6198c6c88c81007a31ba075cd3b1b3a00ec3eb40258e06181c00480ff004a01840138dab19a2021c04180ea804b0024012802701fe181c687808b0b9e0d7c1aa8b750e2a17fc6688083055a274c6ae86270c9e1f542db471580121c0c0458d0f106a1c525bad1510012018407f87030116343c21c8c63006e025c38f86530e2a17ec62c808100fe353c6658dc7230247946e147158cc636ea381c08b1a1e01a438180370fa21c5407f8c6718d2317c0dd809b0e3e454c8ed8c750bfa198c639918118ed1c5668787150e051f46234846f16e91c0e68787d108de1c0c3e880690c0e022c619825718821f4c04b871f22a6333c03480970e42439c68791650bde11d47ed8d9c9883085c1f7808d03be07840408033079e11344a64c3386be0d540ee82af01f6323c3e991648e071f44687808b0b9e189c31e846f08ea09ec1448c7b1a1e11bc2fd86270ca20a6438182ab18821f4e0898c328e07343c23a846f00d21c0c0898d530fa6493c85c8fda8e0701a404b87030e3e352c329924e98f701a479a8d29022643ea620c069012e1c8488a8c4122991f460048d0f011631ec62c807f010200942e785fb004e189c2db806901fe025c38f91530ca619443268299249e330c3e886af1ad131662fd862706be0d5462c91488e0f02c43834c7b80d203fc04b871f22a6194c0458c7b191645942c485ef18e6492c12b8cce98f703fc004808118f5323e2f785f71ac1322e1f78ea31aba493a63dcc4b22ca17bc6b04835804a009c2e786270bf616dc32687d58a560d541ad8531192d1c8e1ed90dd2299181e00b800900ae015402c80351a1e181c3ea8c7b1922323c0348c8b106a06d464980990e461c7c8a98cce9927367464681071f9120d600b800900aa00d465b88351855322e6c28c8b0bde4482391cc55036a1c8c3b04c8f9b1a32ac6968c8f1aea173408392589923005c86b4c7b802e002402c846f18f51f56045801700121f546874c7b98f610442118daa98f7363420b8d908faf025c39090e71fb51f562e7862701b618f2303c08b002e444c30380170012015c02a80590fae044c3ea47d78116005c00480570c0e016401a87d718f606dc04d872121ce44546488d711fee3492648c0170012016402b8035192234a48fe8d3f0d9a3512648cc551fbe369c6d04c7b9b2634c46be8c6d8b9a496262ac5cd1f7d31466288983025e2662628c135026225ea3ebc0170012015465047d59b2232bc79a8d791e2a372a303c017242e022e687808b0c0e1f5421784290fa51f56303808b1a1e11d46754711842a015c01946079a16022c687866b0c0e00f43e946078cd6181c0458d0f0faa1c44030808308de1f5c6a947118faa181c62887108faf32440838c6f0fad3146687835f06aa45ac86b82ac8e231f546288d5d0e22018c62a8c57820e025a62ac71f0ca620648f34c5181c21c423eac66b0c0e022c3ea8c510112041c3884c5181124c646178c33820e3242617c46f1a1d20d60838c7a8fab022c30383d119a201543358d0f0faa11bc65747d58c0e022c3358d0f106a1c8487387d4906b022404b809b00c606dc64993190e23198429a852b0a4614c486b91188c0f022c68786070e221c5601e847519e91c4668781db03c21c54335846f01be1f5413d82890f421c4479a47d584c21f4a38acd0f002e015438a90e704c219ac3e947158e2a077c0ee87210f4a025c04c8107034e33ec2f483f7099a435c0ce8c7b035231f238ac1e103ba01a403380631b7d1c4638a87108c0f022c3038d0f022619842378dd08c0f022c303932a8fa711bc23a8d908c0f343c01e866108ea3672045c0090116020430391e70012022c04086071a1e32647f387d30faa00dc98b47d58012018407f80970e3e194c40c829f0bd603fc8b28dba8fa7002403080ff18da35646f78037185d181e64c8d0f1fce022c6878627001201fc0408c9900c203fc30387d318c6353c6658037012e1c7c3298819237e0a6467f8dc28fa703fc00480611932022c040807f1a1e189c303932718ad181e6d98c6d1ab2335401b85f70fa6025c6fa871f19de33fa045cc990012018407f8d0f011636cc6478c630162376c802871f0ca61cc46008d4f01de0a641508dbb0c0e47a2045c00900c203fc045841d0bd2443c2f4841d18a2473c8a242618b7e0f6a045c00900c203fc6368c95006e373c04b871f0ca6022c66a80851ab209362fb87d48117343c64a8c6d0012373c62a8def0c4e03fc0308037012e1c7c8a9824d0bb63264013808d02ce1f440458df50c0e45c413082990d5e195a130cdcf00c200dc04b871f0e6248da126cc990012018407f8d0f24423f9c04b8721222a)) (q (ReplayFast.packedGroup 6 0x1474296847e9b57086c6d55105a592441c65850fb9a3a347c85150dd8dc2435e8648740a183146c95250b9a1061d1c84f9093025236ca84cc539213142b636d827106c942861c182330d260c0235ec55f0d7942560c09228a00b03740f54db38cfe36ca7fbc17b25313f9e24b91aa9fb715143704fc9873207f27e3c1df05aa42827e0c54506f63c640f24da78c32369a6f9c0f31be53efe118814d06093c6e0a992ec9a7f039c1cc8d3e9e3343248494f13a10e02d46c24efd86ca421c05c8d849d7305040a980329d4711646c2459d8b361672744c0bf0e813a1e1ac834b06be364a6fac35906960c026f9c0f1006537be2288469089d376e10390ad034137461698dc29b9f19fc6e5c61d0da9371e16b867c9b87090c1934dbf8c3a1b426ddc61d224d36de16b868d226536ce11383049b5f1adc8e04dab85aa00ca6d3c6930da1342e2a683e11a1613026d0c3790a8a336c86486e09b3b054466a4c758aa20e1463a87b920e21e5c64a8d97828200ca6c9d0bf1d120d926c8c2d706c91af607381fc83ef05dc0fb43078d7a0c1a6c6c93b226d3616103908700fe03e26bec029034135e63fb9115044135d633b85b69ae3114c91d844a9ad315ac1d886f69acb192c2db4d618d2a335262fc54f18bd35761388fd69ab304a46a9c67f19a9353e3ca83b69a9719549124d3f8aba07f269dc38701ba0a4a69ac16b03ed34b63248fd69a530ea41b24d2582ce072a690c38518e9343e0bb855d03f5342e296847699df0e0c0ab80dd03e533ae0a884c699cf08bc1334cdb8a8a4b9266ac3e1098d3346852854521924b92128c5b70d66094419346bd86b20a52359c6b30d7a16da667c2d31d71332e1c29070998f17ac78d4715881e1c52661c06719cd32de0ed930e995f0dbc9894cab80ce47e2650c41b263532662e68f1885ef109417b4c97881e464a64ac0192129316634a8c5899270e6c954484d8aaa2132129c08904a5324624b92d8991f157c9414c8d86e649fa645c3832525087e022821e808f011c78941d780da478208cc1d7023112561e6849484d70844135470584221c1239ac3cb0e6911561e584548e2f0f2c38b4c438abe310a617c397185d1d061bd8740990f01247ed4c8380ea493a640c541255d31f602391fc98f701e492e4c758a9e49ea639c3a310551ee60ed87b88f2f07743cb4c6f870207ba02bc5db00ad31ae02f919e98d30e8c97c4c67875e192c12390d098c715942c04c5fa0e207c405a90f898bb05540f94c5985a64642621c39d0dd131061bd85450e8e420c0f2928d212530e62a0812f06f60792619c243232d30be2ad9274984f15449774c238a864b9260fc5570ae52dd635c832893b3155429f8572922f31ac6348536802b02c401f8014920715740b681fa920314042bb45878ab215d489887d90c7e41fc2c380e103f923fe2b988e9a25a1ba2426c4f9215520d61d39266903315ac1d886f28fe7146c29287eb8d2a4a723ebc18307520c923eac3590692089c14747d187061f423e9c383044e1f4693e92928e8315140f3472380ba12f495146b58aa207c2238c6b523dd0a261d890c080af015c144823688c7118c23885368e2b00f42df87f30bd216fc8d0803d0fee1fd4873915307ba13f499142538c1a43bc2b48253040d1c4603388188903439c88a84808e0f111c3a0470380f2046c0e281a08a6b077c0f08710887b189c1adc6050c990d5600b910a8483193435b928081d70c4c1204025804a03ac60f40ff99ea34142068cfa81d71f4c68781df03c20d6c004846f08ea03ac10b803307a2096438a40eb86b600240ee918306b600243e98d0f0fa203fc204847503c2076c06f827b08de0d7c0ef8355055a03ac21e8c231096213221ec0ff0812343c3e9835b001211bc23a81e103b6037c13d87230e0611043838d9681d710f438180ea86b7028c07fc35b001203fc1aa807b06be01dc15687d50a6a01f4295853100f213c468781dd184e1f5c3f5809f1df91fae661829d18f91f5e62184691f8210542158dae8fab01f4295853100f213c40ee89d313b226a404f88e9130114d61ad80091a1e20d4004807706aa01ec1af82ad01fe245a1adc7d31a1e076c295853103c211bc06f87d108ea09ec1ad91df00c201f403d807700f213c40768723188617ec29a472383c2076c06f827b0e061c8a1adcd0f0fa611d43e8846f06b61c541e88cd104bd1c5668781e103b6037c13d87d118861c5469a8d970e071734381435b8fa6343c0f081db01be09ec23a846f04b2100c1ad8061106a01dc29a435b9a1e1f4c3e8847503b6100c12c81df069a14ac1aa852306b614c40ee80ad1a3a1b3436584c1060213bc1938163034a072a3e9c017009a00223e8c1db03c20a2406f47239b1a352c3ff8c8c8e2b076c0f080df04f61c1c2df87031d0d1c1e3358d908e070124391464f80ea1faa303c5f700ea194c8bd823e8a6b14d468781db03c2037c14486068a6b14d429585230a6235846ce8dd11b763f1c88c46079aba0d7c1aa82af13aa03ac21e808b0eb2194c7f78c810216321a21ecd9102163232075cf350216320a045c0490b9a4532012cd0f004a022c88284691b6d022e303808b1a1e0d7c1aa83d119a203ac00480ff01060ab4327891681d700946878475185e30e2012c6071a1e022c1af81df06aa078401287d101d6) (ReplayFast.packedGroup 6 0x27ba6bec0211af94f16011801702c54d1e3459346833707740cd820aa78743dc0e84fdb86f61d1c84187411fb602fc9c953c1a18a1b829dfc187049e0caa648c54f192149d603b927501594ef603f819ca777176c11b53b9810a440a9dbc381077d204663582370bb611da0cdc12106c903d607a819a828f035c0a381ea863f10244084121863e048207ac029004603d26bac8611aea14da9dac44f091d048609086798cf20b7a9d9c5d70d314eae2a8814727554ec60be9368a75f1a5494553ad82ee1de2802c38720094d861bf83a126c1302e6408c0a98bb153c1c380d718b91bb61cb86ec8d7b0e6c35e5363874e4d8a178c36905e14eae06c81ec8fe3083c3f8823ca74b0b2c9d253a986de1b829d3c6b1093a13ba8acc60922b13a8e2938ea28dc70dd437153a587822fc254ec3a704860e742af8c33153a0c9a9d1c3811d054e861149390a71b18fc9c6539f84861f5a9cec7e90a5a4e5a9aac0bb272d3cbe797909fa6aa427a9cbc54d08fe4e5c23e539b8052008c07c53998d6e470a37bc6b90ded4e5e1f0848e86370ccc18d539586fe0efa9c9c63105214e4606d828ca71f19ec24f82de85b70b6c193507d84860e9c83e538d84860e9c868533587264cd2250c4a10cf94e2e41986eaa713123c7c953878a8a4dfa9c2c6d905ba0d922d4c5a90b5e1932882d07f10524412373c63f0dcd1bb62ad86eca6db427c849812926d94d6e849869b26b54e0e9a990c919014e062b491c290670dec419537f866e42cc646537d845202941334833905a20cc9bdd3591a9d4de635f86d2a6ef08a406d8290a1870e8c861537582de1de29b9c2d906511ff620d85f70ff94dc67ae8f8f05d23cd29b3c25f26ce09929b5c5ff0b6d4aa61d492a8a3970e9c121936b0eaa20c462192c90d3618fc8e5536b873a157c65881fb01c2059c9b58834a6df0eac35c86f38df61bca9b6c67f21094dae1ac8c329b2f365c3a4535986f64d629b4c2d91865401e1539006a0f3090c1d19078a6cf01449704779872e1a8c3bc8c2ea6cb093c1565363a0fe20a4887835922094d8613690c7105a1d44882535f8cb61b829aed3370a5a44e29adc67f0d9d4d663a39083213e0bac84953578d221a2c324535585da424a9a9c3730a8604d40f253518f224d3e1c683b6a18f0dec2a287472106431a882c39d2209343e1ca8d0ea18f1d0486386e0a69b17f4362534b8e8e07929a4c07701f14d1e34885b69acb0f541e784c08c9319246b2415d802e0572761cec31d26040472353458606016c180534385660abc0409182a683157c1ce81fa99630e746584b558a9a11fc29684c8965f0ebc96647d5965e1f545aa4b2fa4422cba99fc81d21254cf613980d31e792d5616582c916a94cee31f80e105614ce624b933787c243ca0c9c193256908d62eb863c82a7054c11a8304a66b451437553338432085c15753318bb618f2376c6a30dd94cbe16986930d1a09423cdc6db0f354cb624b932b8a9a0f8426053298b4618f20c6c193031a00ca993c54d2109364636c8d90a2f701548bd511d8a9a4472992c3b11e25401e05c90069e3715441c28f1aa637127c29b41bd862e06f2597c2c3165d1d4e3a98d978e8606fa64acd21070a076c2a88eed0f7232546cb4b2f8faa0b245974d979b2e332a98cc21504360c0298bc67f025212ca8efc3a923bd4c560ed855110c1055e34a854f02ad443e2af839d20fe20a4887531385fe177c1814d2985a634a20abc15721094c3e0b3869b24294c1612f826700f6440a977c04f02b9066e03f819aa3cf1bec8f352ed874a4b3637d92cca137426c84952d98a9a11da957c7490e8606f2954c569032e082a90ac2d324291c263848098a54b0e8c83b50b3a1660eda94fc26d051d49f62a1927ca53b0b2c5f852938a860db493ec12f03c944860c392b4959f169c2d6864c953b1a6c0b39120817b149c06880bc8fab0b2c93e87d507422fc23eac2cb24fa1f541d28bf08fab0b2c3ea8bf094f70dec84f47d5a4fa0e8c3ea874b159e2a748f78a7a9b8f1274358868d1b8d44661ce855f22324b2283ec39d20f94a361698324a4b302fc92c5283840e01fc843527f903a463e4148c2ea2bb149410350dd853e3eca78cd18f04051b768ae86dc8fab089c1c1837b0faa3c6464547d58a8a0dec1ac87d521ba42c293ec2cb07060ee45f8527b809a02b2677c54f19dd49d600c80f4a4d301dc8c752678aba0e746178177223147be1cc91eea4bf3e5c7cc86591f290bce1798364a4bb209438d8c38a4b31c6c3a0524f835e395a91dc2d30d720c9a91bc079034142e61bd90b8a0fb09b415690d101c218fc83e8cb0a45308cc3e8522387460ee277ec56b1df948861d09076a42f102430951fd84ce097c8fcc07b231547d60278304a3df190c35e907da0fa4b228f3c6b9103147962ad8c92a12f37d484b51e182ce42ae27e90aaa3bf1afc0cb8328a33f0b4c85090a30db2467a78cc2ff0cfe04a478c909ea3bb0e3419a83b6a1bb02fc31890dca3b7153494f51c185aa046c17f51ab86de1b7a8cfc2d321460e9c36d8250a32f06140e551938d2a054418251918c061b128c0c693045e0c128bdc22d05fd45be1d7856b10c216dc6f9864b056d454603b807f0391452605281d0a28b353c419513383120fec27a51219886446683e81faa21f310c93481faa20f)))) (q (q (q (ReplayFast.packedGroup 6 0x313c6e48d471ade200440782e90d7e33941898910801b0f3c204861b0bfa1b2c235800d1f96017c0498357069e1b641b086db193e09042db8e03042a085c23482951a8e35bc15b8dfd05060a9446b409380be00347e58409101e11aca2486cb0126338c64e8feb1ada0764626807d0011076601b8cc2812710240068093001a10242fe835480bf003423586cb00be3fac747405f88d61b2c74d9449081200344078e65036631dc3648e9f18f20c4c049803500be3f4474640938126186c36485fd07da119c22e84bd2899024e2759280801b11aca2486c90d96024c0ec825b08d20a440068e9f1d223a3474e8e8f05d2172c13f82210eb2194c64183c105820b0c4e0400d8c3610240ec805307da11ac234825b05221b2c36494490126003480e8fcd20360ba4020827d04461d743af872b0f0634dc75f8077015a069c8c9833b05370b2c4de400d83b2014c20494490d960a6c00647399d9206cc750429b834e3e7c0d9914b1e1900360ec825b0d9600340208f42801b186c20481d900a60fb436586c928920a6c7dc84a505d23f7c3af878310121ce43ae872b0eb2194c7c2833b00ea320c15f800c8537096c3658f4283b30764706400d801a08fc2c4858f0d11003619c830f061a0a6c00641d98d963e7c20d8f84801b0cec1b782b90196033c0ec800d0a8a1e1409c874503c938363658e2e8ed3075c69b872b0ed11d963b291e2812711ac12c82571fea411423480931c5e06ec7cf40939c1a00ec7ef875d0ec21cac1968e13083601a474d810d0125384e01d8e91021a09f48a780929c1b383472d822304fa01043ae8fd10e560c2c69b8e131d76197472e5045a0d6397c20d90509ca339448229049082e416a822c41b085a4112728ce571ca2104c7225459a8b2395c0dc8e16a8b306ec0da8efa9feb38c4800841b1fe9511ea239045205e107c8245457884e00f480c8cc31e55515681784272091514e76484271d8140d681a8e3d1cae107c7285035a8a610b42139034a8a740f4211905aa8a3514472b841120795146206841b1c79511ea23903d0816416aa23c3ef0826511aa15d42b2001513e03b80aca89b42141ff544b8076025aa24c6cb1ed145de2fb9176a88f40d42069044a88b0ba413f8220a043408481f8fe91e4640340d9831305d20ce2a21c6890b1e3cfaa20cff92056418c0248fdea2eb45d4112543f85d240ea779c2ed1de550f603e9112a877420c630543989f22762a1bc54924dd50d62a48580a25b15642ba912d188550ce296851f098150c62b0928e91d3155c474542f8a9a13020aec02302b938d671a81bb084e408271ace3d1c6a10340d98e45101e3872a16c411035e41244078f2aa8573fd42068fe8a85305ac1ca92e6a84f151c84243078706089c18350e38a8a15bc8719092a84b006400b80a7278545a653d916903f54dd61679374a847155c1b785750fb21f6c414908325621b7c34d867f0da14a2e169928aa8430eb42b58837040e05ec6f9541f8bfe0ffa986c53f1341461e134918719254ade6408687256d3fde1b981e49a5b0e6c47f4ca1807632820fbc39503ed316609f8ff684eb09d469644a1870a31621afc37326190b7616e84a0869b0d7c0128631069a0a4a8e7c075239d161e1ce8586a5430dbc9504fd98a7a3f629e8d3d117d2141c52553d18a161414527538583be4e12914c38d27a117462e89228a25f1afc2774e398aae44bc2b94c058a02142c2838c04884338e42108e52a83b3fcc17f541b86f21b7a78fc13d1e3d50662ab85590aaa2c82816c0e72059505e2ab8559137150562ac9156a8270e444815411810a465283dcc410e820d6483d4fc981ce3f22010c021002e037a3a7c74f0ae94fde30685b69cc32d049338b529c1f15643a2874720fe1f6c0fe810b0ae9381e887881c96bf381c707810d1cc1280e51a850b16bd263e4c789890a02280a500d3f714014f8e9f18e0f02263aa2317c2770c5d503e296851f09895036407820491d323a42ba540b86a20d1c18053fd842a4ff2a04c3932261263e285898e817302e41b25407897e11e2929c49b24a5501624d81a4a80702440e05031885240c2694c1dd1a5128065008988a8031c7465853ff86da079a9fec219051d4fee40786d0a7f3400c23d53f78a1614144c6498f89fe263a9fac63100493c7e24f8f1e85770aec54282bf14fd0aee16282bb15254f869f08f88a7e7174c1f653f1a7e2293c2808bf4a7e3141c27c8a50a7df438c36f53ed873e0e8487453eb92fa141c4da48ff8aae23fa9f4c3851b560c0c18082151d714f9e2a88476a7cb0dbc47553d9842a4f620fcc5590e3a07e2929c2d524a53c7e16a8f1ea7c7041c0858e248d2f1a5c18053e19c4a10a47b653df9ad20ec44078206a7bb3e1c9edc66b1f294f6610b825ca0834104829841d1c8d39b67ca85e91ef5381e08381031c0d04169ec81051cda04047124105820a0424703474f8e9e07ea9eccea91cc2043c70752e78ab24b9c0fd4e7b8dae0b4c73d53d3838a081a9e7d3cf27a54f5e9eb8e6d021a38929ebc1110226381a946c07f01024a329eac2a1053a3d4a9e9cad715d20aec4d753d1866a32ba9e7d3cf15a20afc4d353cf85720b144d453cd8ab20e449e5c5750e9e07f2816c3991bd54026804829f20594ba62ac839125d14f263c685769403141c50053c7871a) (ReplayFast.packedGroup 6 0x1b5c0388f3f06263fbc2f1823b0fda37c22ddc9110ca6095436d83570dae0d742dd87f721ce195c19287f90bd6300440286d90a521b5c2978cc518fe334c03b8c7719c21fc466684f100ea1b147f7860319b91fc636d853306c614a4290821507a218248ac88010bb6177c6648cd90fe2337a63bccd30a5214bc34d831523f613cc11e8ccd053e101466e480580e23cfc8df823f1fde361c6c5829910091fe612a8cec8caf09542dd87f721ce195c2f185eb18f21e7a32bc9110ca61b6436b86570ff248941858c4d18ee182427686c498ef454c3298fef244a0c2c11f82990db21b5c63b86c50c0645e46de4c778db61b5c26683f718ed313667889110ca6027468c47f98cae095448891530ff20fd46a847f984aa35242dd87f90f961fdc873805106ae0d74626832718f2166c63e8ca71912353421d84f7094a49842668d570372143a644d0d91aad31f603c8703038a0fe40564c7984aa0f4402886db0db214842978215100216dc6a685df045e359c63e8ca7038a046c73e4c4d87a21b6c29983630a52148410a860922b220046ab85db0bbe35346af87f11acd195e32b8407189931de4028dbc989b0954626465784aa195c626ccfd00ea33b232bc2550cae31346764c4f87a2096c36d86d9042a181495c85b6989b33c418a8d188caf0d741ab8255064e244432986db06c21b5c62682ad189e31dc600829f0cae326a63bc6db0dae322415086571ac5313e11e8b7b191210fc6aa810b139d313612a89110ca6313411e8cec989b095436d86d7053231346b5829f1c02195e3028656989b0954676825512220a7c14c835d06ae0c9c03c880d189a02ac1e886db0db21b5c10a80f91afa13341fc86ab0b6e195c33685df1bfd313612a835d06ae0c9c5ea491184b609543fa85bb1a192016301865690031b6c36c8215079e17842db47f18b86129c1ec47ed8532195a3aec29f0c421fc22ddc6db0db208542dd83d10eba17842db86050cce1f3e330866b1bf211a46e9475d87a21b6c36c82150eba16dc2f186050fda1dfe3308d9e8ebb176c2ef875d0bd6199c6af475d8cce49446fd45bb8efe16ec3e7875d1002363c89f8db09003172436d86d70c9a180c6d291fb1b291f3e6bb85c91ae51e7e2f485eb1aa11d766a885c91a9916ee36d86d9042a0f3c2f085b70c0616ec3338d5f08d219ac6aa45bb8f3e16ec333866b0eba47ec6dc84691b591d767d784691ba916ee6c5931d0b7619ac3ae479f8cce19ac3ad477f8efe1e063308dbc8eff19843338df90b92367c234866b1ba51d766c184691af51d6e6ef84691b991cf62fb81d70caa022a39cc05104bd1bce13f914c8bfb09fc74045c98b7e103c8d0458f894e1724344458d89a617cc35544eb8c8644c21ffc48b01ce0d521efc3790c6e3f621aac5590a7a4f2a19dc5591fb10ade1bf90c6854b1d1c841878d053b0594849409387624b3202fc12f14f64394a1c4035874a1bca006c5650746081a002c6cb000a003412c8f56801b003420494490d9600d471a903d285a395a01ac6cb001a00d4a2894551c8900d636586c9289200340029451206a00d47e58e2f007a109ca29906b2032496c12b8721200244547ef4035a07e403471e902f04ae3f2c7f48ec10076496c3ad8fde800b1b2c0068f770d961b24a24800d000a00d42048427081a017c4078e4520a2096c2e484a7285601247ef87610f3e0f7a02fc6cb0d9251240068005006a109c049805f04b638ba0ecc2cb139d024e36586c9289200340028035081a109c828905f287a397a02fc6cb0d9251240068005006a1034253809328563c94174805e81271b2c3649449001a001401a84a70b92109c049804905d23f7c02f87590ebe3ca432988091f961a24750858f03ad024e36584090bfa100c71840358472102481e906b20b600d4a288e572092203c7e5945728a500d612d900100923f7c3ac8653006a203c82485f71906075c14c8ec901f6123c1009434806b3f7c3ac86531e561f3c189807120923f4411d8fcb053a1ce2002c409090640d4a23825b04b2200440784cd006a001481e906b20023cac024831300e23f7c3ac86531fde08ec834829d24063b22002c41f207e3fa48108f230efe0c4c03881b30e7a00147e84035a01a107c80c400d8d96003401a81d9012640620ecc1d908260a947288259201d0a96383842d1fd638ca0ecd011012709647f58e50806b003436580351f25017e0d98240806b1b2c7cf86cb006a104c7c24035801a1b2436582a5006a017c6eb8de71a8a10b412d8c4c80bf1b2c364800d00be0a9401a8409101e0764a24861b0bfa1c1c15b8e57200206bc10a9003094a090417580931df50ade36586c9001a017c15280350812203c0ec94490c3617f40d982b7085a3cd410a9003094a09041758ef901270ffc1e78092856f017c38386cb0d92003415280350812203c0ec83cf2892186c2fe8e31042a400c252824105d6385c1ff80938d6213ac04985b684830c4c19c877f0482194c2c642a5a0d6417c21687071cbd00d6a2486cb001a102440781d90626186c17485cb0e0e00d41f684a504820ce40d9924e84831e043bf88050ca6510a0eccf291e5610b43838e1c8127115c25e4035806a0174a2c8fd080bf00341e784092892186c36485fd0d960d3c36c86db1bd238146ec85b7085a104c10a82172632)) (q (ReplayFast.packedGroup 6 0x16840188027003e16c4016848f01f203dc3268549054e45ba5ffc3d11ef5255613e8e98915f4f24412485d8ace14da3b2c3150ec91d3e1e7874f10ba103420d8e2090bb0f44711874f079e0f442138f6a8e9f0f441e78f6f1ef61044713452b8ab20e543a7452387a20f54897444d8c661f9a145c58f115d03fe2c780ff0a9622ba07fc85d0b1e161407f85230a5630a44aa85ad0b4e0f441e7857f230a112c32685610d96113414586631f6511362d685a70c9a0f443318f7e85170f441e7844d0b5a1684457896109a6136c7cc8f050cb631ec7cb81ed051641c24aac3d1079e3e1c7bc857f089615843658f9109a62582471c74b11c52176246852b81fe2532291c1db1152123429585230afd03fe1e883cf10ba2ffc07f895497ff0f4467e840f0b1a34324aac95517fe0f442c6880097ff0f4c1ea857b0afa14da4aac85d07a23e142068f9e90bb25541e883cf17fd163e2c783cf07a23dac42e858d1ee210647b7458f90ba16342c7840d081e3e522c7c85d07a216347be84251ef516361e8858d18763e1436680051f023e0c7bd8f5b0cda109c711825b1e660ba42c74c3b8b1a103461d8f9e8cab19547ef4c3b8b1a103420880050d9a389c7cd8f9d1ebe17cc12d82591e6e3d340248075062a352c7ef458d87a20f3c7bb8f6b0d9a00147b98f751ede3d6433685f30836388412c8f4700ea0c542c6922497ff3dac2098f6e8b1b1dac3db858c92db0b4c1c192aa92430844109870c87ff0e641ff485d90ba2594490894c92d30eb4103495d86fa21de1698c4090bb2ffc2a2885d10ee0f3c3ed8747210630ec53d87412126318409480bf0cfe18c45aa895c90bb15d42a9885c90ef21dc4b48bff12aa25342a283d5189a424c412871b0f1a29ec094933712da21742ba4c4d90ee19fc4ae854d1ac930861e883cf0c3a02ac227487792d22ffc4aa8545270621dc42e85750fb61d1c8418a7b212612ac610496997fe15141e983cf0a36154c4b485750fb61d1c841874118c202fc318847e92d32ffc4aa896490bb0f441ea85550aae258442e896892ab31344aa83cf0af615f467b8cf510c131361e78f6c924312344904bff97fe2532622c7490f7e12c261fc393076d2ffe24183cf07a2187422549218a922ffa43bc8770faa248261dc747210629ec2569092986319fc0948fc098531b5c2b1886098430f3c7b74bff87a60f3c98184790c622b3e05f8959a1ae31824aac3cf1eed244631386290565163e2e5804922ea163a032c0651221249e3299153249a4892488c03b035e0262482c3790c6e14f4370480190023e547c384151ef5201e4038f0109ae3e0a403c4d509a63c2a254c4a91daa129c77144a9895612a47b948058b8e1bca400c8011f1210647bc48018856104c7be47f980920f723f8c60b0da11f3e75b8cc48f570dec85a8c608f4710ec8de479f97fe300c5ea926716191e0608680671f9d1dfe7f191c68eb71b6c2fd86d70c991cae18584cd0e05177e0348039036a02622edc643180512fe6d88ddd082a1d6a007c803100e1f9c395800f019508ee11d8215097e1dfc2ed860d0db61b5c2ef86670cc219346fc423b847633f23bfc6db0db20f449fb45d58a7a508a11dc23b184217542efc4bf04ae34322eac4bf0db61b642f4841d0baa0f3c2f091710bbe47443e745df883a17a403487a28bab01a464b85d51b46177c25f86d90dae199c6cd86611b3e2b3c99046058db21b5c30583230d89175620e85e900d21dfa2ddc03d0fee13de8738260897f12fc3c08d0c897f185c10a85d50f3e13dc678823b0db61b6440085b70b76363c01e84bf0c0a1b2c6e446059aa237148be876d065a32ac6d845bb8a520d5c36b835d0a5e16ec20887ab064e181430e8959124e1a8c27789548c0b35ac1b083570c3a18141578e01053e24123d5c5bb0822148429786cb0d92187426089511bd2129c70245bb8b7636943658da88b7735348be876d0f5647b46ca44f78f0208ec10a8c3f0baa185c4008c310f3e1b6c36c85b718521b6c36b87f10b7613da3f8c3d7097d1e7e36d86d907a24daa3c0c23b0c2209923bfc7a324a11cfe70086591f5d181636b8ace8b770d841ab863f053e0abc30e890486b71b6c36b835a89ef193462244bf897e30ec6d884111b2912fe25f8c310836363a25fc40d084e30d211dc255047610242dd84f7097e49ac302465780da331a302c35d06ae0c9436c85290dae14bc27886c50c061e0420c87f8897f13dc2dd823b04aa096c302879f081217c432b8db1200635dc6a88ccd1b8a135c39f8cad097e1b42302c4f704761024294852f09e646f227bc4f7047610243f8880f07a216ec12d86db0db2085436885df0b6e18143bf84250ff113de3f885bb1002181427b87f98cc2378227bc3610fe22004302823b081201442f084f7101e16ec12d834f08562014234846b05261fe2402c6611ba51fe689382368fe308ec2dd87ed8be233f432bc419082a199c3ad45f18be2103c20c8d948be336c42128d8e8b77096c686423b84b616ec2f8823b1b6917c62dd825b1222194c12a8d5b22a61b5c03a8c8323c645dc7f782990616313426691cd1be108ee12d82550b760f4448886531b02356c11d8cd70db614cc1b185290a42085432b8df10be20a7c11e87ed062a45646fb47ed9be2176c32e8dec8caf101c627423b8db6) (ReplayFast.packedGroup 6 0x203c6d8807519323654029914b038a131465992a32282377c3ac8653047e196414c80fd1bc116d614d85b500fa184491c86d08b6b0a6c3f68cfd19e2341c67687e3197d14d66bf82e91bc5129e6e082e91aed0ca60dd87fc8537343414d86d90db6007c9ec88a08537343468f823b069e0d7414d86cd06010a6e68f8d0d053601e436685210a5e0ca42e9805307da148c262432980f21b3429a852f0a42130467b8d131a0e129c5dc840d222233f214dcd1f0d9a14d41ab834f077214a429086d706ba14bc10386cb065213cc380857f053613042da8bb5174e2eb45d98bb10d4613ec6f245b584761b6c1b0834f0eb620ec2e7846f0b6920ee11d83610a660d3c1ab8521051e11fc1609343139a0b14592429b88d621f4234883b05362cca29ac6cd114e013c36585350d9a09641ab834f077208ec45a88a919d122d6297852909e60d741ab83291afe33146a48d8b0632135c5e882cb13e122a61748d12914f08ec4538d271a820bac65248a79b120ba41768ca89143185c908489d8476350c1738cbc911f019ca2545bd847617042de8d40907708ec447883b1a71223e13f827d18e121f611d8361069e0a3423a88c6907f08ec674483b8502316a32acc110c862e5a2edc5db1721168626983f08b1f013c29ac0790a47071405644db868e41c21e8c337114d0d3600f83a704da0b4c8518fc703c20d348bd8033251a4d92045d3f10115002600f853500110f3e00d91b681172fdc5fd84fd14a5007e32a801e804f136c7bd401f92a2163c045801f004e22a441f83cf1169009e291892b003e21f441f888f004e0f3e29e861d07a20f3c22584832845148e33f801f0a460b2c41d4523907e007c29e91ab104a209c3c687950e9e22742a985570b42148c49b489d914215d243ec01f113a20fc165887c91731a6c426489d872614f41b78893983e38e43ed90830cba1b821e1c53f183e0f0c145488f913a141c4b8486f948e1f6a434c369066e0eda430c6bf25b516b697482a11c710f4e046826685170db461f401f92860a2c3a5801e84f3155c64940ff873613aa018c3a121a1007e00f828a805b0ddc93e40278116223a00fc0270caa0f4c2a883810062007c838922102c1009e07f865507a6331c98a8551070216b40188027003e00b413c80f9112641c40b088610ad246d469481a090c300b401380f912ca21bc28388691d5521261ce890287a70e042a781db198e218496880ff12ca20fc2a983d30906488c1ef884911ee22e48f788d892ef0e6c8c345a18aae15544bb43d3999a007c01680df07a60f3c2d093e6999b0f3c2d0847a99930e049434cc7869e0d5c1dc4c9f8fb6326e841890492131c6437048c786c2326a434c8c71212039c434495181fe2592447c9510a0e223a64ec3972261232e9e092c88b4316b42d0863c90df21bc4654c9b84760a3a63cc39d1c71242e1bb828103cd21be48583ff10dd25867bc8f8709aa3c0a495c54f1ac9238e1c083b8907f0a2c41f856b0dae4c52453d413210223aa421c53d285120fe450883f1086156449586fb07be238c453492b914220fc42186550062009c4a18893074a0ad40ce896118f214044958d0f20fe1f642bb4c79874a1ae41948349191122862458868907f210c2ac82cb0b1e0f7c41f874b1091210e421848b114231e41ef874b117122862c788a099131bec1dd458d8b1a1bd2641c50102da4b9a63fc3c3076d31f61d882b4914f163c4534c798ab2231a63bd0e506bd13262a684c8989f0ea40c18fd4989b1a546754c3ba1a6209c1a08d4e984312a476d4bff86fa4a9a5bac3b125f1253616983ab16e91d761d88d848e9f0dbc8ee473da1ca15da379c39b1c711a9e24585748cab022c610894c8c9b1f6c2f9d083190116c61d5923a8b4f155c958458d8d9635a2226c8071e09102e2b084f0878b0e8c8dd42a78742457a045c08b078a106415383cf0b1a3dc21e2c3cf054e0f447b542a78116103421283d10b1a3df207bc54b0b01022e1e78f6f17fe022c2058f8681170f143a785b104b640045ff844d00ea0f143a785b104b203dc20483cf207a41946f48de7011617cc3ac8ec90ca63fbc1539068889b0f143a785b104b240621e2c5b10d961b343a7825904b603dc5ff83cf089a17dc03a86550b4e1d9c88a83c51fc2407c81d85c728890f163a785b104b210243658bff01ee096c366844d0bee193403a85a70ece44541e78655078a17140458d331a623af47e98ffd1ffe19b418a82a70eba3fea045c27f0115169e2d685a71fde08fc14c86a7013a194480446a78b5a169c32890668cab40e47fc8faf2056418c0248655013919365ff80f70e9e16c412d82590d9a1b2c22685f7079e075c3b391150c9a510481c464d97fe03dc3a785b104b6096436686cb089a17dc0eb8767222a0f3c32e864d0b8e09fc11085f3287e407a326cbff01ee1d3c2d8825b04b2169c36686cb089a17dc0eb876b0f6e16b47e98ffd1ffe0c547fd866d0d4e1b9432645f384fe1cf2226c3c5079e402c7e19013202a405c10685cd00921bcc33685f3089a1d62614c6c70de911b61d692f881ef11bc07b43d58a3641c207bc3d308da0f543188025185214dc20480f7091d30a62d685a1069e0d8411d85b5851a18f207bce6f005a009c2b280f71d56040c43445b19f2a0f3c5ff840f1edd0a9e2da85ad0b4e))) (q (q (ReplayFast.packedGroup 6 0x3cba438c331183d219643282cb104224fa192c391042e086c427833110a22ef4438855d03f6059c192832b07561a6c621887a8c4b151c95e426b8c4a09aa60fcfdb26a12fee07681cc97ef420c3a3837526b2427c7ee431b8d460c6a5e8c39107262342197c21704360ea40cb86bf065d2ef60c584ca97770dcc9bf4bb38ace4e625d4c21704361afc1934ba791a241b44bc4b91a21613d2592c1b31c4d294e140827d1e75291e3cc8c8686370b3c18d49f18b6e20da4b8c5ff2435259624289fe92a3122c4c542b38566143c15642b7856e1f6a4a1c2b3266616da49dc93b03f524de2a0877292570eb44154917890e15da3aec56b0eb90a1e37c8286921314042b948d98702152c93188d920e1148e84392830a451c562aa87e28d8700a401187148d831b0c360835a91ef14044ec48d9801a015463948c78aae14ec38cc719190122d63a3908326d922a626291a7098122862b28796913b41fc836487d872620fe1b493868ea70e443a981fa90771d1c8418a7b214e1b7a40bc39311fd0a1e2a592c6850b0a141438364901f3f7c3368759101a1aaa053c56301f9028605380a100651ff635f818b09e91fe614080ca80ab02d402a801e8fe3421c1a381f084a3168c16985a50b360942031c06318ad1fb68a184b70d3104267c88eb1021238b23f1c53b0ae51f3e41688310e8e1d540fe801594f600543a047a98ac248f23c1c41724a9007e00f90888eb7007ca10473f803e509238ac01f27d11ace00f8daa8ce3007c9e14649803e3ae2302c01f268d063600f818c8be3007c84a45e7803e4cba2eec01f0c91176600f93568baf007c64a45bd803e31d22dbc01f1be516d600f8d928b43007c7434535803e467a291c01f18bd11c600f84708a1f007c9904251803e094225fc01f0d65129e00f930a87ef007c87b43f1803e43e21aec01f22fd0d6e00f85b68067007c019400f801e1a2219cc10922c90a6e29e85571211092e24980eb8a824ada030c0eb238a007c25f835b067203ac10b829b0c2208ec36d85330db214a4290852f049634bc2f484a706ba0b841f8860b0b6e19c42dc88a7234201743fa91531d6e4c8c1fb8cc1184a018403791890646046c0e28c851be644021f8c52f0a6608ec29485211a5e129c69386d90da217747f98699194a12940dc87a90a1d0d7607584bf049614bc299823b0a52148469784a705360d6c19c8611069e0d741f8869b09de2eeca0e86d087e3007c07584bf049614bc299823b0a52148469784a705360ce410b86db0db2350c30585b70b720fc2253c23b099a134c26a8d430c0a3302125c01f053603ac1ad8339042e08ec36d86d9069e14a436b835d0a5e170425385dd1fe616dc17f85e30c16184c27787f7222a148c5de8bbb044a092c0228ba90d4632f2291c01f0536170407583390db21b6c10b835b094e17742db8ff30c1612fc29185a11aee0b9c6564523913a362a253c01f053603ac1ad82170c221b6c36c84a70bb21fc42db44a78536170407584bf067218442538d831b7237ec2f491a105d21fdc3fa911522a61b441128eb7000233641fb84cd0c09129e14d85c101d612fc1ad83390a6a129c45385e9234201743fa87fb22a60cb475b8cf105d2328466f8c49010a148a29ac23b06ba0d3c18083390c6e231c59a44bf86b60ce414d823b0a6614a4290852f1a6635fc2e084bf1b6246843fb9115228232cc7f98de30a6a3f7c1108041122e11d413f8dde86b70ce4075829b06b636548e2823b1a6617042eb8db086b70ce414d8d1f097e20fc67b835b1aee17a42e087152342436461687f70fea32a424091530f9d0d6e2e0925706b6179c38a8dc10b7a16d22f3c5c1186a175e8d087f70b7b439c643435b86b633f22dac7f7263a1b1c6e2435b9e2a495c2e086d90bd232648d082e10fee1fd487391530ff23adc25285b519761a642eb835a8b6b32fc240c11b038a013c24044bfa38a03aa1adc66719690ce6075829b06720a6c075835b238a184433384be86b7106421591c51b5a11a43338db8867347142f840eb8536184411d80eb04c50c4e198934e85ef49ac27840eb8536347c36b85b5107e1704075858f1a0e1b1c17b8d6b1a92329c2f39141037243643af91151e2235343e587f7076a014c2ee86130e020fb420c856d094a35442de850c85ef33c4075858f107e341c65185eb0b8245040dc82e721b21d7c88a87830fee0ce48fb8315085610643638dc51baa3694234835b0e7d03ae6838ced107e33c465f85c10a5214bc1898071102e0bdc0758767083244548a086c709e633dc7f991bd195916f626692608b6b0a6c11d85330a52148429785bd0b6a349c6998d230eb6229c2c78cc1062601c417b80eb1a5610ac20c8f351a5e0d6c2348d3d0cb234e23adc23b1a4e348c699875b198206cc18991b28eb708ec6a08d3306ba0d3c18086110a6614a4290852f0b1e131465284ab17721064368880f1a5d16d614d86110b6a1d6c2c788a70fc61b4440787ed1ace12ac65347e38a4214bc1ae858f098a229c11d834f060218445dc93fb0fc51fb614d85eb0b6a1d6c2de87e323ee1fdc3fa91150ca608941108001057a08fa3f1c23b06ba0d3c18083610a4214bc2f8842b0832014c6d68dc1229611a40e28db9098a32b423584ab18ca0a548ce475b8c22148436b852f1afe355c29a85eb0da2) (ReplayFast.packedGroup 6 0x38b47c18f5500721102022cf9d22363e0c0228f4104b638b412b8f551dca06dc01c841b23d5011677281151eaa087c7c8846b1f9639dc7c1827d008a0964716810d00d23d9c1108c3c843f3e7477281151eaa087c22484eb811a044c21681b703a2262210fcee5008a102422384391c5a3e0c08981b70f0630ac3908fb3222a0aac2bc8f6713020af410f444984b238b2220c5b31f3908860dd8f9c822b04547c182211c5a11047ba87071f4e08e41108e2d022a3e0c2208f750e0e13aa220c4410b8e3e42220c4491d62088471681151f06198c7d992030882181a2e3c4491d62088471681151f063f2c275c5d11f4e19847d94449844238b402481151f0601f42248f910cd648247d34449844238b42248e7700da04547c185d11f663fbc3b39115100a11bc7d744498b9a09f408180b10fad08e63358f908443023410e823904b9075e2138f9c822b04540eb8f75081a3e720ebc11503ae3e442098f9c83af045420485f700ea0874234846b1f5e39dc46f822300821da43ac8eb10ca63fbc11f8fb3053203ec07e848f0df2206208ac1150bee01d410e81d71c5a08847c8844909d63dd4234846b1f5e0a4473b88df0446270c3ac8653058608fa275c1d71c5a0fbc483872b1ecd075e08a85f700ea00ec3d28f9103ae39dc275810d0f02171c47e82991f5e306c7d947a5807604542fb80750f5a044c7d9888f0bf61c8438f91150ca6201411f8faf053247a20ebc46b1eea291c2fb80750ca63fbc11f81d71f660a6475880fd016a03ec767807f23b104567d387a70f4a445c08a87588f4f1e9c7d347a59f4e1e943d3c4191f391e9673b85f700ea1e94716803b0f4e194c12687111d620a6405a80f900fe3c2c49391cf01311e9e01d85c10e3e1d6404b82c922991e962e087a70f33194c7e28c011d61088611086078cd63e9a110c7ff1d62181c73b8fc50eb21e646438f75088e11d47d785c7100a09fc7b3804504423b941748ff31f6d181e3d686071f65189e7db86cd1f75181e3358fa70bf619a47d78fbb0c4e1b343038fb70eb23fc2395c72b1dca3c547ce472b8bee01d424087670f4a48943959176920f3e0c78592271ecd23f6447916d1b3123e677284810fed11960ed8567092e119464840058d9e001436a48dd892e4c4246dc48d25b11ab621386ac91a3006c00b81a0915724341af48a58726155c9c548998cfe20748d548758ea241fc84187d9275219a42ba487186da1e3c3c8907f0e8e41b40d681e4850b08ec14248658742238a1e8c36907a121461be8e8290970ccc9ba46c380361b0a41ec39f22490ad61a982b48bcf18e46ae45d1887e48d22e7d2831bb516f677685bc8b530dcc84f45a1874e179a275c04124950d862b593de865f173c2e842b586c2168210cc78f10d100c61d286fb0569009663f8572803b009400e803106fe086410a828d01ba086410a837f051a02fc9fe863112b22294161883c8063007449f82c1065e212a00ec01d127e009410b803109d61b5c2d4401d803a0092427c3af06c900763a588651156085447c884f10e20b2c43a801d10a121c61b68870910332c415092c88faf010460e914c853f4f54757829f1d4913ae1d08c48865f0b2c16188fc864b14ec2ba421b891613aa017c4f925cd0076455884f003a00bc10d81a7066e04b40ad8ed284370cbc42788ab06da085c10a821b064a2f445de8881113221ec2ac87910fad0c961d58ba88437085c10d83250d72236a192c32f115614fc427886506da2f44a0c883311ba22644688907076e4d643a887db03fa15d40858324920f2344a0c8bd10a7e0db410a878f0f221e4c83f874721061e345d381fd20de427c2ba816701c204a42418bfa91bb213c455832f17a2506443283b5042a1f5c3c8870117ed1f5e41986eb0a7e0db41db93590fb6169e3318574865f213c45587d707520cbc46e89070d36243c44c83931066169a487c87d06be25cc486c7470fb623da483c21704360c9a46ec6b911b923ee27f89d8909f0b2c42747d7842e086c3eb48458cfe211247cc3830436085447ac30118620bfa015c12926950096012802a91e7294c73988df850209fc73348dd842e086c46dc3ab064d235e2ac9136919f14f48d548bba1360eda45bc36d21664a4a42accb126764b22422c129284d204e41485570dd51f8e28387e2805700ac16582c7108900ae42a82c911bd009610d8215004a0d1c015830110264c7a451c3790c6e12147ec481f8a7a506a35ec5591f9116be2859428805700941d083a3005622dc15e88ba805700942d783a1074a156401588f511ae324c41887550d7a2112015c0250b5e0e8401582bd11f100ae0ea802507420e7c1d2838b00560de4499890f059e2414134881e805700941d0839f00560af447d402b8ab2075401283a10056241a2d7c865004a0e841cf83a5074623cc4bc88cf1262243448f81d50abe00ae167837512ed0096012834f0771009601283b906ce0df41c0802b11b64c7c1e088a3042e086c10a86ff0df61b2c47988f5064e23741cb85570a8a21ec41687db0dd6196c2ba402b8c6e009601290bf07020df400e802b263e037c2d791f1042a39cc7b183c11e76294c36688db05d23eb2624c21904360dfc9fe93f506c930fe2b29434986b0d3c8384c2d8a92159487f4c25891a46ba60fc5491e3921ee3a3908326b2)) (q (ReplayFast.packedGroup 6 0x1cdc3928137012a22444ad814b1159025620483c70016001c1e48ed71daa10ec70a82cb0129110e2ae839103aa0f341e58773105a1d440fd84d72562259a220c39103aa0f341e5854512be15743c487730e8a20b43a88a7b03f604a40b384d703964ac444d4439878e0f247bd8f6f087210dc9ee43f78abe259a1f9c3cd07961e1c95088310cba1baa1f8c569251d0f7633f9083119d0f6e08a820a87ab41fc414888087a711748cd912286b70f2c1e68772869b0e9c96b434586f63f6219cc54d1f82424c094882524b24752197c507190203ac41285170f1a1f8a196c565031a081a194c617044e41d419787d104e21a3405c4321873e30cc96d824306b21a6c37382ae863b155c2ac8b1e861f30e4283873c861b0b3c95d42a99efe134c7cc428589164bca022c045050a286c09a8a58850b04b40988abe808b2a9451f812f1771007600e804480ab007402a40a1803a028213ec01d0d81098600e89f084a300741284257803a148a126c01d11b1090600e834c803f007400f423f803a1d6a11cc01d0e7d088600e8d74843f0074338421b803a192210bc01d0c09063600e818c842b00742f8420f803a16820ffc01d0bb9075e00e85d8836b00742eb4119803a16f208ac01d0b6d044e00e8534821f0074238410b803a12fa084c01d1831041e00e84a681df00741fb40cb803a0fc2064c01d22a902e600e835a8067007401940b18d6e35a204cc54b235d025ea0593d3060901ce2ab806480df0e6c10d4067873614f410d406589160f7a031c53d25123202023c3831cf5011607980f1006606349b440438e72099201dc321063a0d9201cc06b01621c2a01bc039006e3dd401d8fa7084a3e7201ec3d5040d00e601d8fa70cc23ecc022803b006e00e4037844f00ca3d547ba8e2d007a3e9c8b582ab1d62018c27b8720807300ec7d380371eea00e47aa8f9d227e01bc0338f91087e3e0c01d8fa700723d542f580371eea1fd40238799008639da01cc03b1f4e01bc01c85e91f0610fc11c4039806e3dd401d8fa70b7e01cc330866b1f663e442e88039008f00dc7ba803b1f4e16fc3fb90e707ba12943fa915300de10fc7ce8f830efe011c75b8fb71dca3c2c0e2848102361d8c7a04073806e3dd4024833880df01cc01d8fa7006e3dd403785bb1c5901ce01b8f7500763e9c2df91a10c263e0c01d8fa70bd607fa037c03b1f4e01bc7c185e900ca3d5401b8f7504aa3d047b380730b923bc447c40739e1601cc01d8fa7006e325c7ba406f83fe01960328faf00763e9c01b8f7500ce3e442378e770086098487387f7227e3e72033c03b0c0d019601d86671f4d00ee01d82211c5900ee7b3803b1eaa00dc7ba803d00ca019c3b6832d04f9019e01d8f55006e3dd401e8067012e1e82033c03b1eaa019c01b8f75007a02642c485c5047e01bc7d74099806e0f6c7ba40978e4a09f2042c07f017203d2037c29900763d5460d90dc80d31e2c3374065806e075c7ba403b806e3dd412c8e2d03ae00dc7ba82591c5a00f47b382571e8200ec39091151fbe189a01dc03b1dca00dc7ba82591c5a00f47b382571e82085c03180651d623c2c02a861f1ced00ee01b8f7504b238b401e8f6704ae3d040da8c550ec20cb492d8eb100d23e0c7e58f910076108c63640698822177a01dcf91022638b201bc0371c5a01bc7d3803b04b23d5201dc06f1f4e00dc0858e2c807346847c14037812e3e9c0348f0b006e3e0c043911a806f00e404b8fa700763d047b38d1700ba01a478582571eaa019c107811b1f3a06ec10a81291a2a34641e4841b010a3ac403f8055003e39dc05780bb006e4834384832922c61c8438f84cd099e1ca432991e306160c3c18681a50232080425e900308863e4408780c901960ddc1348344810b00ec7a080971f4e095c7aa8f9d08363d9c0dd824d020e491c3b64069812e3e9c7ce803b1e823d9c0348f8310b2095c7aa40698072025c7d3803b1e8202340b381cf1f3a3d9c0dd85d300ba10e488d8feb1fe60fb40118f551f6e129412082e118d61d2c0ad403b812e3e9c01d8f831fd604547aa403b9f3a106c03483ef00760214785880703620fcc04c4085822a3d5410b8039012e3e9c7ce80690076023402e811b010a3d9c0198ca1050a02bc390871f1f6e1ca488a87311fe6110c7c882a91d62042410f80ef0b120af48a642a9842e015473b8e0b1fd90a162e5803b19420ba48e4427d99563e7204bc0970c2202341324097812e18441e9409788823e0c03485e904fa102401c8d171a3217843308fb3089239dc01b810d0cce025c7d7832d0a1e1fec9288fb7197219d43398463050a1bc415480fc8893023413e861108d61142220c27d086e08e219cc2551e8109f630880391fe61b420ffd1c51ea902e607c81ff017100e601c8fa700df01142348238808b199c7d740399dca0114758806f1f061c1c71680391fd63d5488d80871e16330c7b3406f808a3ac4772806f1f2211ac73b803f04fa3d542358e770162040c2348faf0ff21cb43b0825704463d0213ec46b1cee17dc2348faf05021da2037c06f044309647aa810b822a096c7a0406f9dca0114758806f021608847168ee509d63e72110c409088e38b47ce8039189606dc7aa80950e421c7c88a915307ea162412b8f671f7a3d0210fc41706710116772804500fe01dc04180811e16) (q (ReplayFast.packedGroup 6 0x16cc46943e787ce0fce2aa895e87cf052c29e83e705960f8443984ff10bd0f9e1e383cd079633cc263878911310cfe21c833f07cd0fc6280889087cf257c27f84f90a02155c3a583e707e2133c219883900ca22121f8c95f09f213fc3a583f107e6148e43682c511dd0fce3a583c719e60f8442f82c511c90fc61c985570a7a0fca1f3c53d0aae257c1f8850107ce220c6378841059623021f8c3cd0796075493b83f0899f438490c89450296222a219c0d301b2154410a8433129e0e2c915813b0142073a219cc6f03de052c49c834722ba4cda1f8c39d0a450f9e46684f911910e2e4a384f912890cfe19f85570a7a0f341e5838b03de3f9c1a383670cfe4be41f386de87170cfc2ab895b07e2061497c92fb068e0e2c1d685bb099e020c07c80b503e214748d6869b0dd220b48418432899f155c1e683c9079613d434d86e9105a33e449b43f19dda0fc21f3c3e710390fc62ab853d07e22074219cc8112310fc61e683cb07cf1e240ea88c486870f1c1e681d5117a320434388230f7e12d409481d0867f10e4448850b0a0e256c2ab853d079a0f2c19f81d50f121f642678574867f155c29e83cd07960cfc19e8343072e1e2440e86df0cfe0f9c99688c287cf4c0405b8924867f0cfc21988c4867f125c2a785570a7a0f341e583e70f1e1e44414878921061ba419f86df0d3619fc2628155118a125c2b493810b9232dc08343e79a42171c05b891510d224e205bc5691a42125c2a781db07e2421483884c303da1a441a3834f07ce1fb410380b7020d0fc62b48497028605542e48cb7020e00cc1fd83f08b9315a424b854f03b6081484387f1020e0d5c90e45c7917a21a446044cf8916219a21cc439063614f42ab83cd0796133a2e2c67f17fd16fe08393808a1f015410344dd9e26438221cc8ad09ba259c21c80950596258c2878873118a1d2c5ba9301108e20e44298637245116ee0c285b78292072a219c5690865162624f818f0282487a287c55903aa0f2c1e6853d1d6913de0a581ef275648041a480d318b20854019834722a2080a26fc3ad022a080a26ec31b0aaa0f341e5853d099f340c75a44b18ad610ca257c53d0ae5110e38093a488670e041d1825687ef101c7c2431b92c6025627b85bf06360f1c1e685bb0ab613740e9854309be1eec219809509f6110c26784b1095e059c3518129026a19fc00688bf17fe22f204ac55b06b61f0c2df831b012a230c006816708860fdc27e8925250a2232219c5bb0ab60c6c26e854303a60d6c3a884df0e8a16dc2df80950866343c9a9892525862452219c4dd073a16ec2ad831b0a86074c1ad87511206137c3dd87af03c616241e383cd079213ec2198443099e12c4046816702ee1a6c09481c70a1d137645685490b8a16ec2ad85b70b7e0c6c04a824d0b8e230c27d84dc8b8f16fc2a4922b025217142dd831b012a0f1c1e681d509be1eec25884fb129517162a0831a8b1316fc37f84830b0913762df831b078e0f341e4922b070204a41dd84b10f761f0426f84dd03aa1a8c45f450f8b7e0c6c43f8889026a485444344df879a0f2c2ad87888637137c287831b129218944a244df8636256c4b3856324e5133e1e683c9099d0c6e2df85890dfe0c6c2b2824d24da22c218dc5bb0b12171437f8095079a0f242e388c31192227c690838118de22f41dd8883117e140c0b7839706361dec26f45c78b8e1724637895a8b93162445645c7873a16ec2c485c50dfe02541e683c91122256c456894b02da0e0428184df1a420eec3e3891912521df418d45bb8b76257a2e2c5bb0ab6157c459824d119916262dd85bf0b12154c2ad927312d516262df85c50dfe02542c4839d03a60f341e585450ee61e1c416882526b61ba22c4c1d3079a0f2c46180050a8a19fc2c445c58b7e1bfc61f44438ab6110a2ddc5bb0b7f143c4a045bb8dfe16ea2deca7b0a8a1f822ddc561078e3ddc2c084670b0916de28786ff1281110e1e683c9088516ce36b85b286c320dc90183608b67119490045a1a1061d1c53d8845212516263c4933e8a7315848e1453581de00cc1f584c28a47026428bc4d71885144603085368a1f0b2c43344f7a59e259a184c609061113ae8d684f10d760c22271cc272079133e1ad9146812b30b404a44bf87ce4c1a253c3c7079a12062a1812f188a4a4a238c7471d11112616991de812b0254462433987c20ce433f8d0b286618c4567913888870d6c3e184de888319fc37086311a15025624680950b090fde1e683c90d46138a04cc1d5079a0f2c28c875703f5025637c83f70dfe025437c8443115a07544a0844107960f3449b895b12820dbc224816d0132257a224c391089224ec3aa8335066e20c4240847088830e443a8879103f64f940d981af078e0f242204099891a0262240d2c9078e18743318661091a0f8481944719246128449a444383aa0f341e5854506f61e243b987450f1e20743a88a7b24fa323436f9137025219fc221844902da06ac4758945284e251a224d34103f60e444a444438252110c9a0892317fe24d2221c3c7079206b40d484419ede3dec21d8e26812b123487a8095128110e64a084378062257a04ac0950b0a0f1c1e48f85086e3dda09bc54921fd02561c881d50df202541fb896707e614e461240958df210e4220895f081215b400980070886150428887c90f9a) (ReplayFast.packedGroup 6 0x2e8a1f9c06515bd0f9e37d93a2879b4854a08883c87970eb4495820702f60452196c3a9065a02d441543c98706089c16988f487170d141adc65d28110c6e3a3800706f6151453d81e7022e00fc39342eb86fa09f61698c41019507be1698a9c83a7242c630416582864cda09cc347221d032e3a8882d18864c3c9a040138dfe0eea007c609099d002e13e85be800f003c4b380cb12b6001c253889100262dd40054007800e2502005c00b063614fc0e983cd07960dec0f787890fb220742ba86690dc1032e0b281390026032c5d98197000e25043a78928819705940d3800b063614fc0e983cd079607bc0658eb483df0fcc18d416582ca0c6c1f9800b06f60c6c29f81d3079a0f2c3c484bb0e8a1f6440e81290e8215d484986e1017e05e6241859682cb004c21c8890827304e4448800b06361e4c3c688f712be16442ca831b00161e4c3c688f7001e162c0b284a50f221d1c29f8c8d2106424c3448803101a1a9435b803682cb04e43c88747000e002c1bd8165128a49f4445416592b604e4253889082731e3c00983b100160c6c29f81d3079a0f2c3c4855525f2257a009c1651189001e1ad800b063614fc0e983cd0796001c75a8555002631a44af40138636002c29f83cd0796074c00381791d69001e1c58031000e0594466838b074a15ac10383c90df60fdc01a400780160e2c1ad81a7063614fc0e985950026001c1e6858b0796155427c84bb0f0e2094849867f0df61b54367944905d607bc09c438b801e0d6c0b288d318d2003c4ba854f00160c6c29f81d3079a0f2c25d8eb50f0e04a41f384ff104a255c6a9909286b7164c1ad838b06350d6e2c9831b001614fc1e683cb03a63ad42aa843682cb0c6c2ac800b0a7e074c1e683cb0a1e0dec28c878706b61d3441287db212605944ad450f86361564005853f03a60f341e58787104a143c95985b28b77059c5d9450f8636156428745b380160dec2d9800b03a60f2c1e6831b0a7e15643c38825252916ce005831b0a7e15641e583cd03a614643a681e7017e503c1ad87db0aea120c8944593801e259a1f3c00f07ce0c6a287c1290975003e00581d307960f3418d853f0aae1e1c4128c610b2618c4007831b0aae002c29f83cd07964c243ed85750906074c3c388250a1e1d34416865b0dd64b2419e839703ce424c05f816521822324847892c8b270c6c2ab800b0a7e0f341e593090fb615d424181d30f0e2094287874d0b2607940f38129017e424c37085978cfe18c48ed459386f6002a10cc2272325003e448831b001614fc1e683cb03a6155c75a850b0a0e143c3a68c8d26121f6c47b800f0b260e741cb85970b66232410c891b125a065c35f92148b67002c18d853f0a1e1d3419e81e7017e07940948557079a0f2c98487db0aea120c9ae4597929e254c46188dd1249164e1e683cb0636002c984882d0aae1bac29f81d30fb615d43c388250cb631821dbc6952659003e4a0831b0aae002c29f83cd07964c243ed857503a61e1c412850f0e9a1e442cb8595000e16442c5859306da0e4c1db906f27fe044484986e102ca0bac485800e8a9f0c6c2aa855712e9148e34a8bfe8a1f002c18d853f03a60f341e585570a31133e877840701060a2225fc6bb0d6202e2253c31b0016141c25344bb8016074c1e683cb0b7912c633f92a6887306145d943c5874615a428783c487e302949d8833f813e00ca04ac569020e082a005c0950016258a12bc69b0069002e00588ac8433095c283821884af2254280896a81970fc44af40b781a6036401940998a9e065408380cb097d002e21c833f0016026405b82570a0e14044b7803112d5095e44d88950062086627c8896816f026405b888b0e9612ea05bc507099e251204cc53d01320e0410c850b0a0202dc4b380310df6233468d83bb0ab20d6c4978751226d08661c0889b00621bec44b8d1b27460eec2aa835b110622243a88d0e816f12c410c4099813202dc44d888b0ad60ec412b838709770b1c44240b78a16140410c856b0762095c1c380b7128e0b1c47840b78ad602dc35b849708cb0d84277421992ae02dc4ba40999a4214f41e683cb0132234c44d8949124607542ac83910f12086204ccd21013214f41e683cb097607542ac878906b61e3c3a884651116225c8368d0f09ae222435c80368977220c28088cc88cb14044a3891d066e4f9204ccbb302ce14f44a088c50722156404c43c786de14f461d88ce87172244280843683df12ec4058688801710e419f853d078e0f340f7800b12de3bb4282892308ca255a005c1ef0716002c267c74b0a45002e29e83c7079a141427c800b12a63bb448e84658d0e320441187bf096a0d0e0948578801707bc1c584f90a0a14f42ca859116ea1adc01b86a5102a483c00581798ab22312005c36f034e0f1c1e683c90796002c4618eed117a320440e878919f233cc21d83428017004c00583cd079607541c8878901321e3c0bc8317076d0e2e1c5846516ea133c2ac80311181133e5ba853d079a0f2c018894511821d2c77681d511c2244c3c483790d0e207436f4465871625244b7855127564384282922b01a6255c09d843381424b54019438b87164edc1f3c97509f225ba0f7d0fd18de07bc900834f07ce25244708465128e215c2aa806487cf052c29e83e70ab20e44692809887cf07bc1a383e725f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c3be8044820b039c5c440458ada1d2c232848f1f261c0435b85670dca0114038873b0c961c9c0e4851d0a5a127424f81890e1e11f48c180db0d8101c62b6848f01f601c40bf81890d82036c08241c989ea48cc9e281c88e4f13cc2778189246501162b6848f05960112038c56d091e01c439384f4820f116408386e3a7021aec371477d890e2af45db938317f91dee04f81cc808b4f4402245a9891e3e1a275c1850ad213aa232c48b0ada123c2b485a908ca3e4a2d4c48b0ada123c3a582cb0ada14f43be877f0e021dec2ab857520b61f6c282874721062adc2d4863106891dfe5ba93d11f0d1dce3ed87e50f2a18922d4cbb1156e1d042d487728efb2fa4559938317591dee5fc8bb527062aea3b9cf35017e4fe23b1c76314251db658f8afb026228a2022c15f1db63e1c24380448ed303bc2624465892e1c0435b84648ecf26749a989e08ec726949c189e8820b0294082476183be4c6a354c6b70e010c6624e870e80e33c0c266803709ea43a47a580710bea0c6435488150ede4892144c6b705111b0636080d500651d6e62889a3131a04b44f347578dae09b4427473f85260a4402d835c8e7b0e1c83847398ab24f2a39bc48b1f251cc674b8e4f02023b1a144c4f51ad2480c144472d9c92393432c8e4a8e571af45c447298ffa1c9e8e28bbc8e4719fc64547218a0e282238fc9910a0e284a38ec82d21064ea438bc8cf0c6219fc3e947138a3a3cb2387c63b0c7202e2360c6c100651c2e1c988688e13123c23c872308f90bce11d82f28e0f121c60146f19902299230cc6150c3202e21edc3ad07b51ba624e84f2865f0cd419b8baa826304c419746e78b361a62315c62b0bcd1b8e24b8217097e0fa4a1746c186ba3cf2352c49d0cf91a7e0c58f308d13089c04f92de86270da418946278312189a2c8c69f0b21072603e81c88cef0d4c941835c8ceb15a41d69087040e063c08a4673a10632045f64671892e15343f5466f8172195607e85e68c93073c316c07d09e9189e0bf80328c1705fc09d81ca8bb30d741b245c58ab21c7435e4317862e14aa267c023002e05821fbc50716d1059624d816487e70a2416ad33d0319048e33b81230945044630586c48207040c41083f282070fcc505810302220e8447182d482230b0c1648b2c82070fcc5058103058648fc5d0410387e6282c2ec874b07e6282c861837f0b8a133c08183bf07ed040e2ac853d073a383c3a0811102065002312c36f26b223aa05ec3ad04da0e1c0a3803d09be045410a80bd210d00f60bd813b0079187e1b981e68c27167c92246118a9215ec24685108c0f18c48834605817e04a49ce45f783061ae496d4147870e051a2f8c0b721c1178638b85908bb314f41d0837f2522488c47186fb283217642efd0c70bbb1f6c35345d994f2143c56645d7817e04a433f939c8b9b1d1c83d45cb8ab22c5a2e4c631272d171e3288d6887ef305c1fb8b208b8b2a6c1ff8a788b7f170c34488090b0500e61368d3a800f001c01c45bd800e1f3a00ac007002916ce00387128023001c0084599800e1eca2c8c0070b31160e00387b48437001c3f340c5800e1c3a03fc26f0319003652f821b17de066c563800d141616cc37f807f018a0b549b08c10818b158c9398c0924424e0c5e0407f941633449488ade801b2b1c0cd8a0b0dfe003403f80fb01fa195458b85911d9501fe505800d0ac64dbc03f87410e8a41fc2de84ce80ff282c062939505862cb2006c6ff0a92282c2b28c73001a2144963807f24da160c07c80fd0caa057c24680191dc202b402280911c5516f62c88b9717b60e6469a45b38aca1bfc428926d02be3b9c096812f178d165e2a086870dc5164e1ca816b077704bc8b4421b84362fbc0cd8b1707021bfc1dd819f1cf23c322c8c0e7172d161e22586091ae1086e0cd824d17dd064e78d838505a64a9c0c986c30436146608a933c8337066c1f9ca0b05962fba0d0cfc7214606820cdcc0f07e6066c1f38a0b272a0b562c98ac68337297c505819b07e6219424582d506fe2b1c86387db0b0d0b562c8853d07462a345b7848b0aae161c18783450fb62da4318874721060d7c3a08a7b21262cec05f81290cfe0df42918b5506062d1c1f5835905aa327431f894283370fcc0cd85188b2b02fc9cb459399a22d8a0cdc3e714161bec37a856b006a479c89a86d701262b1c66883a303ba33fc3168b6306fe42b40cd939b05bd153e24183388a33297c505854f0a321d2c245853d0b262b345e48c770b0d164e2ab85750fb61d1c07f8a9b06be2dda28cca0b0a7a14640398c108a33122c28c459180ca155c6688acc8a9f122c29e854f1a4216443a585188b2301944828557104a30543c685070aed153e563854f0b0e42e43ed458b817e04a433f8631060d161e29e85750aae30422a7c53d19a214665b780ff16590fce1f98a0a89770cd46c643f385960fcc5f7444188821b7a21bc33917d50fce607843707e648fc25d450f8916161a25dc5590976282a1f9ca0b086e0fcc28793b714f1143e668939515bd0fce29e941907e6122c1bf874b0aea29e4253d0c70fb510de50584cf086e1d2c2534437886e156429e83ff1536122c1bd85750fb21f6c83f8747210644dc0f28c8d21262e0409485c516ed133e1618aee897701945b144a78ab20ffc0328b2c886f0ffc51d43f787fe) (ReplayFast.packedGroup 6 0xa7c4ea42a1807600241bf83b9074a15b44b2848f01fa27547c682a11d5113ce3d88434897f44aca0140c581ca038c06242e985d23bca1fdc26d274209b4867824503fe4e143604329a26e2f5a153c24f054d0a4e36b885c842f147428d84f08417014c02784c283474714935832a820f2c640738b9a81eb00a400d939b0129002600483c100750026004923f0075021608286ea8103068c70a8e1f0372389a004c0850076002463480fb0c3a02ac133822b04ca4df4018837f01fa02041fd90e927da30dc16c86c08103113c228846b0bce11a425f829309ea44cc0bf835c801300ec042837f04164a1c01d80810152028c1bf80f50c3a186412f82270456002407d939b0ad20e8c1ae81070c0213ca040c37f01ea18741328081250e1862105c0850c3a00ec1bf92870a62028c054820b23f2095488186190da216942cd86c12382046c99c8698841700ec01880fd010a14c405480a306fe4a1c30e825f0476089c11580090416122c31685e7097e13d4368860f02ce085c29e83290b8a16a2316c43b087e18b49ee420b86fe15a41d1820b031e041c1ae91b90da114c61bf92870c3a0994874861d089e11442358b5e895b14c4300429d8ea241fc3a390830fb20a7207ac3b9250e0e8c07a435198423e6c2568f6e84673d747c381bb1c49021601d923f00760d44042863b06fe488c93a408586a20214052809f0d8205fc11986cb0c2e2e42119c08506a2029404f86c102fe00a401d803106fe15b494381cb0c3203bc12f900301fa123c24582330c5b3e247b68f4b0cae3aa2042c35100760dfc31686cd0d96185c12d864901b60212324c291051a1c3c1ac86a48c5b0d4401d80310ada18b406d80ad00fa01ec03c84f504be1aec358822b0cdd18b6247913c86a300ec31683510c7731a407d435180620dfc31d86cd0d96186c30b866f093a19f41a883b88c770dfc132808107724a1c1d180f50c3118b62b6848f27c518ae1138df521611866874918b09e9132e51c80e7144d0ca63b68b150a7a03fc1944199849e066426546018a5e4e3c1b245a98ab215d43ec907f26822e6a1fcc64316310ca657282a58262288a119d0570cc2414a083c4bf0cf242b2042c0ad00f218b2038d0e90d9618049dc84f4808b10c42128e36807700ec4fb8107007627dc0388085008a1dc439b410586f60a92042c0850ada011401d8071046603f42f383f9065204121fcc0fd149a3e7c7da85071716190c5fc43298f021df2119cc7d020b03ec0828eb280e30ca4022823300e10bd62438be6854b20b41528830852b1f8c8728c3883f303ec0828ea880e301c4042c03b13ed01c62b680450e021aa4083808503f2122c03841f996ea3c7c89980fb0b5101c62b68107010a1c045ba86e50d5201c2083c045020e18aa042c48b0ada011414a87010a7a159c36b86a91b8e00ec04280fb07f2059c0828eab03f22c1c2838a24820b041458240858ada011438085670dae1aa41c181dd260220dc1d891d91ad2021478982f4852b122c2b68701052a00ec9e885770fb241fc3958b04852b00ec2b6848b091e1dfa0c5c44b00a6114201dc03b052a4b740228dc704da1d2c165930d0c92062c30c83b71f3e371c1c18fb1052619543c480d50c7e18ec78f84328c77505c9f5871f07221c7437546198c7218ec30c84bf0da51e267da85e70c3219647d44655870642a2324c045007609b41c1867504624e4214ac295065315b43804295807608cc022418b8ada25949c4403b808a15b401d86490e02347432a8701052a0ecc9bc8bbd031609640e74295844e371c1c183290d761e043878271215a0a5406a80db0c4e4a5c35943298da6185c38783288cab1df432a87808c9300ec02282cb0ada1c047cf898b0a0e142c4ff83b7141100ee02286b700763c7c5ba80fb0b52062432445a98d8205348a4403b808a1adc2b386d7070616a424b81070d2a2ecc39d87e902b2051401d45a98d6e01143a582cb261a16a43c4878a87f31c4c97584f509e61d841fd83f90d821c3c06d83e5220d1e2e204803705c209ec113861d0da219fc3c58f371f2a17046bc931c8f174fac8d5881d104e41fc3ca906d1e1e4f923c4c0450ace1b5c1c181dd260220dc1d891d9010a3c4c1ac90b085eb0d641c1828d05260bd460d86d08f070e341c789ce8b530b2c2b68a0112ca16a23c0c6a9097e1a4c30d86d48efb46b424e818509ea1c0436786d30d2617fc337473b892e13bc04391c28c57011434a8497070615b4338932d0fd2056439d8061028a1aa43808567176613bc043803b86ba00cc88081e1007616c2083c56903ba1a5424b932d0fd21534a17815900c212f431581068e77011434a856d265a122c9c4472787260e3458042339b8e09b46d781ff046618ec83a40458e961c9c4d08045093e1d2c39389e513424e0c50447278e4e0b2c022874b093e2ad2393c74b059618945f69383156918961658bae893f4cb4618933888fb0e345dd4045808a27dc02289650e96011423e930d0ab215d43ec907f20da1f943ca87db0e8e127c31289a0893f059c4cc836d20de23ac09481ab0396260a23ec74b008a27944d0930d13664e0c5048497262227b41c6831317761e4c4c5878d087215d4232c557141d011624580450ada125c2478f930e02159c35b8bb309de3f940438f89246607263308f8c808b)) (q (ReplayFast.packedGroup 6 0x122c1a285750c621f6c2389106845f08bc34b46078e82318405f8606911f3344519488d8dd6285a023c04725da0bca443c7d90fb61f043a3884d158a4bfc5b0404785e615ac1d886d700fe077441b91d91b0a02ec4438103008e222e2aa8888910f0774004911d110d22264fb8065169d221e52689f7169e21ec5f6488589f22fb2179d2a505e5220ea1c8a08910313e4504430789f24bd2179c2f300fe2fcc18389f70a7e01ba43fc4ff0add0c1e9528eed15690bce183807f05e621fc55a806704f220b4841874b120a270243fc2f317e521ee28386ea85e70bcc43d8a1d058609e441690830e9624144bf487b86fa15b451089911a4214f4245887b10fe155442f856e90f71f6c841890510df1d2c51a42f386fa21bc4408d21078a06d4081887b11060ee44f682f31411220e28a8bd90a7601ba440c86f00ce2682437c88106fa21ba440c1030aaa2b243a58b6700ca283a43fc3c5033521ee1d1928d25ed21ce482899490df2b241e2c55124560f140f84583985e290a24ac5830b32125439a8eb490db2d3c4ae8b42860f14fc1838871073615b4436886f0a0e1404285819b10e601bc50448738a7e01bc1db89fe90df155c29f8e3925ea0ee2436c53f060e21c42b6886f0a0e14042858655033621b424f8b5890e3254407f486f873614fc3218e38860f298c507848b06f633445b386550aaa140447b8fd921c61f6c318867f0e8e1d0453d80bf02520c1a436c06f138d219e02f8b6c90bf140427c8a6490bb140427f833914b5002e1f583e900152166285857290af0e0c16b48538aae2b22427c2c715191d761638b608d9f190c7da426f84de3cf2357c695028b126c0a287e88b8f155c5b344a3a3b205ec41b8b750ad61b5c0ee855109ee1d7405d8537094616942d586af0b8d01fe03f86cf05960b044e647d7858e2cda367c6cf0caa0e0c06882cb0582265c14787db044e19e48c989d68d9f0ed43dd43a9870607741d482d3189e4284856810a85af1a549d7928b0daa1b3c16b934c87bb0a3c3ed40d78672281a068c149258a332c06b80d10a3608541029349038d01fe1da87d70a7a0b2c16089cd058e26ec32a87af0f7e273c3ed83dd00fd211e34a9326908b2dfc1db8b7a8f5f15541c6836f0a7a0cd43d748418a9a18b241ec50b122d14d62a68534907747a42cd90d4907305f49b948358cca3d82210c045084120ae1a48126883f0e241b24045883e01143f3441f883e10ac2168e3a90473b6c76681b11c291f167249041083238fa210c4211c8d1bb6043819c8b3b474c2ce869885e70bcc3e286ec85e7156c179481985b204fc94c480d880e1b42275c4eb25f5202e0c281ce8def186c115826687570eac37b4213827a053401942118422084c3c24809a18a324a118c2310065201632188ca90070b0415e8a2e8fff00c408142db874e090c08582da8ffb151c26247c98f92343a3fdc37b10751fe635181028fe3451495847ed858e0b2c4bf47eb8cc63e8a3f3d03320a6109c72447e19432293c09a8a3c8faf1f4c51b82cb13011f4e16082c3130d045e3218a38802b045c00a475783b60e1c3ab47d182ce14e23e6c7cd19191e6629e93a88a2b14042ab83970d461e6428a88fe8f9f155c3a287470e9a20a43ed882725924d7c2ba4799985e05bc3cc47cd825a365a179c16f0d4642aa03fc38303ba0ea416992a7268a0c0485690a105e6042c03f47c98eaa20c437647c78d2a1b523e1c63f06991efe2aa89088f7719f462345b1848616c2023c26f008e35f23dacd0f16811eb60948155028606fc0b383da865f0cbc3d6934f058a2d2a3d9c2730e390ace08a82b28bb3176443447af8a0200923d6c36b06d22cfa17fc2d3044e0bfc98b8c8a8f4f0d641a5830280ff01fc6674723a1061c8c46747a58fb61d1c3a047a1985e1e6635192ac8f1708bc0854789a31e1f623c0c82904f22a5a3bfcc2f155909461ce8c828483155460841998732320a0c8c11306c609020a9c6bf074e076c1c2825105a6371c79881990f3602e40c8820f2626054c019830104e60bca352c391097506ae1b6853f0ab20e443528573004a06ac973477d8ab201923a7c36b06d226f239bc55717e51cae5a2929315051c9e3f189b48e3b0e9c8b947158e9e2bfa352c36d0e2a1a9447587450366227238ad06f06da1a940dc88ea8de70d246e1426984d249c2375c48b115e2412194c3290ae51b961d188e28d83155c58c43298ab2142c19446a994c6142c60141ab835621ba083c107141d1a9629f88708cfb0b2c1d242f989162592179c2f905e519e627c87148cdf0f8446d465787221c9a32ac0090205192613688348c770e9c6e84251874e0942317c37b10f518b61bd88b48c1f0db445d4601872224ea120c383048115c629f85708233076c08c45d9871e0e4c1c88af2807714f401d45cd8a0e50a21dfc335077d16a60b3894c8a63156458243bf86da4d3a1dcc9d50c86283a1d2c2c9169d0d4e29e85748543116c3174195832a48ca14fc10d1c3d00ee1b78024801300ec91f8008851f420c94a85cc851b190c37940718cf21762004c03b0782002401d837f07720e8c07d400980760dfc94382a100760dfc038800921d2095412c83b906a60a34147847508de112a038c2a100760024874837f00e20ee4228844f06a611ac4734009807600241bf83bf01fa) (ReplayFast.packedGroup 6 0x1c5e4dc8a7d19a22b8a331c00902ae198c146867b85864faa331ca29163e2b8c28386628cef1b0424592f314e9198e14686eb137119061bd85591bd64b9c2b990e500290a761bd829c8c4707cc06980b70c4e1dea301c50513fd16b615c83990b5a2d9a1aac35502051796692906c886f15b4528808b0a1610da1aac07100420d54279853d07ba19542c8c2c7138913ce32a84ef858e2b6a23dc1052595116e2b386b7076e125c39d84ef2222449a1aac02106aa2c12222c63706f220121eec48b0b890d5600482f38ab2222213ec53100c901ae29f83990ab24b9c6f5857300d603a43ed9083214a0c6a0ecc4851619051e16082bd15ad04ae24589b280ff122c504407196e600fe038802103b2116c575812b0a7a00fc1be865500fe051c13e837b24ce0e742ab853d139e2dfc24587cf189a1a546ce8575068a44c41aa874107ae2dec3ef8659020213fc279414786f60e740ea85570a7a13e424986791bd638e447f829b1d6a1f6c2f6869d0c4602cc49086350bc101fe32a926706fa01fc0a383dd153207ae16993ae828f31bc6648b7e80ff499c1ce84f900fd04ae01f8af31dda156429e865513ba122c2ba87d9088a41fc6878b8480ff4b9c47f81670d3648545be403f88f600fc0a385590a7a07ac09589bb1656122c0a885750a4619c403f810282571564095848300ca228c4eb833913a500fe01f8146825715641ef403f8bca156408281eb2592310c2f6839d06f6078c29e88d51376122c3e786410aea1ce419d874114f6111431a803f02560bcc06285908bcb27542b8c559050911ee5688af30aae01944d4445ba5da0762187c48b061d0bce5938cd1139d0866331866911950766038845b03b22e241798219070600242b6870105ae11ea10cc655043219e416987230fb50bce0108b89059626a20ecc0710042116c57581d91711086632a83910a7a13e433c82f325ce1f6c0bb90831522233c0a48db283b3195429e81d909f2086423dc2cb13ad07661c892e702ce05dc4a681d883a70e0c0e9445b97120b1c59441338a7e0e442ac87d90fb641fc3a3906d03fa41bc9ff8133000f04ac00343dd953e499c54842ff8a7a2414242928885e70e0c2ac81d38a7a0f742b9401580d600540f2419b84260742065c53f0a762a62038cb730042074c51c92ed15d60bfc17985070a16140417f855906fa15b432a819b03d6116c42280cb10ee01c44cb445b8a0e142c46b8751172a1a542a6862d265a2a52179c53d0ab215cca148445170a0bcc1288654888b1f6c3ec837d073e0b4c43b910f153d0bfe2ac856d05fe1404283819b0caa055c4eb806516550bfe29e855906fa15cca1487db0f7a111432a8cef04a22e7c17f8b84888b156429e85730fb241fc0f5839d11fe4d0434d8167242a273c21dc065164d0bce29e8559285215cc1798b2723461f6a0e9ca3900420e1c57587bb07061954280816d03a60e4429e92e683a715644e88a930a7a074c245857107cf21dc3ed41d38ab215cc3ed908328522de40e987170f310e1e3a587ba861f05dc29542f394d6210c54841eb93ba019459841d3858e2c9a03fc7d90fb620a48418c2f214a2c9a010c07f00422dcc9528b88828f3bb454b40f58e9a209c4824071953e01cc53f40478c5a1f6a01ac1dd028e0e1c01e908f25064c9433b807103d60d946b491d324610086010807f008e430c5d74021808e279407a802100fe011c0e982f323b2059c63481030ad60ec42b686fb006a1bd434d860309163c4c6c286511076116c9cb85550a7a2efc27c88870add0bce1648b3283a703d4023807f276e2eba0cbc67b05bd03d601080f518d2011c081855500a2122c129853f25e601bc59f405187020e8c01e93ab21c2034c05b8215252d00860108051272a03d6023807f175d0146010804700fe014407a8983137a4c344f089990062282c47b87db0e8e420c0e940f5808e01fc01080510ada065c26680f484a701945404197833600c45998cd1154503d6520856d033615542808aa700f74bd459b405187ce2eba010c04700421954520853d0f7e1f644148051091603fc5e2405184f227a2010c04705e6290407e807f175e0e8c445802100a201ec05480f504be094c187844b21d643a42b486bf2552065c98886d12332470c9719106861f1024023843b07c60f840af8bbf061e1114081805f09162682222c569274e1a6436886bf23f90c3e79a9057204a414c77a85e51de1094e24184450aee1f643ed88290e8e420c129830f0c0e29ec5df812921e5094e13c8aa881eb011c2b680f480f7098c040815f07c2113c12990eb032e43a2028c53d148215b417c848f176e142c2bb87db2106014412f807b015a49ec029847b0c621b846308379150101461318f891c4a471420e8f7880430bcc0238a41111614f401088970102014497086d119aa1a6c5df85071a5a0b0c4f4489798d6057c65c922f285d0086635856d05f2123c5db93e100a24eec056802108f503d62838501177e066c07a815b2671222e0238a410ada187417c848f176e142c7c342f380fe011c3728bae81a349a48da4093801e10146b4404785e6024c445807f05e6011c10c8b750206034455a8bed21721f6c33c488b85e6024c02382f300fe2dd44458102874b0e944fb4895890a2f9a448cb5317ea49748524697968200b45e744718a7a))) (q (q (ReplayFast.packedGroup 6 0xd844278ab886c314f412881ab06aa22445a981290d2a228c66a8bea83b30b8402f801f03ca00b4122853d03b20fdc56f8ad715c61ebc2d88ad483b314f42ab83f715be2b5c534850106de0e2c334829a805b079401685590a7a07641b08293150a2a3c1b78391097621d483685a915050d862ac81ab052a0d845ab845b16a10d8614a8905104a1c6c53d8129108e2fb20ecc02d0ab20794170805f073a07641498a8506de12ec0f78a8285270b1c55a41d98ab20b8402f81ab06aa0a54094884705262d441d382d31c0e2412016c01f03b20f9422d8a7515b624144128b150e3600b20ecc01f0a7a07620f2d2ed03ca0ca6518801f144e1564032898a83cb0df41b081e506520ddc1f38b6f151e140447b853d28521f6c43b8b4a87cf1a5429e8251151a0d54094852319aa2d1c2d78b5a86ef156429e837704a2219c5474377951a0a545b4432983ca0ca429e8905104a1e343df8c10865307941b0839d0a7a320c08141e586c215640f28329151e14f414a8b6d0d2a153499684970ff6280c8ab432985c2017c8e583290d2a4cb442381290a7a0d5454185af150d0d5629e837b07f10ca629e83291516173454143298ab20a545a2816b11ae14ac88c87510cb650ea0f2c36105c2017c0f284e30ab20f9c34a932d108e0d54094853f06ee1d143a3907f0fb60ca21f3c559120a2074412907f0f1a235c3f18be283cb0b8402f91cb0ab20f9c34a932d108e04a429e88a306f21f3c0f28abc87cf24141bc8637103a0a6c83f850711ae2f621b0c37d003e14f4224836109da2b7c53483e70f7d13b6a0c853d07ed138e35f863a8893007c29e836128320fdc56f8ad50a2a2b8a1fbc90507be228c41284830f1a1f8c3df8b1b14f20ce45874361803e14f41f281d98aae0764534829515ba1a542a6932d092e1fec56c87db090a15d20ecc557003e0d8434a932d03b20f7a1f2c01f0e2d0d8653a829516290d2e1c8855902d612ec19a875306d614041fb42b5858e2d0a149c55905261f8c5f681ab05670b1c54542938fb21f6c83f874711ae0a4c163872a85271a5c55542658fc61efc58d42458aaa172a120c56d091e0a4a116d16127790566169871d04760c0208cc5570481007e08c82e100be007c2b68159045a1c043578260845b0c0c0d0c61d0f8d056634a815883271a4c31581ff0de90466170805f075a41da054c2470c2e0992049c417208d007e00f809305c2017c1d68db70dea07fc30d856b23b204643904093803e0774170805f0126044c22480a905a60eb40ee8385032602563cd820e8127007c68f885105c2017c14c81a1012602540da8103060603cc12280a3045a102430e8f571c5e0ad47d485eb0e223ee432987f524a106861d681dd04da0e0c11393a1219e3f1c6c882b3253d024e18180930153040c0d08f9e812718741d685690cea081c0548092860715b424782f91f250ad63468095070a1b4c8308ec90d8a4644304824720d2412480c80750c9e325c20484e2845b15b404584f90a02198a0d0c5010569024e1f2844f09da1b4a00fc2e100be1dec41b856d003e1b2c30e861b0b1a00dc1b0848f05f20aac0ff8f5d1f0e3d2c7bc8dc7180a1d9200fc77b05c2017c315883701e215ac3cb811923b20eb439080930d82098400f86b3060a0c0c12a834b055e1bbc16e81fe81270b8402f856b0232476439086d70f2e068441b92ed04ce099411682ab0cea35a4049810f0e7609d20d0c3ad03ba00240d0462b8d261a34363862a8ef70b8402f856d24421c0239dc56d1bde123c17c88011f0e42749e84721a302339c027913a8e3f28b46178a348b07160c52a46c1845a47d215ac4f9143e223c4c6422f86b208bc15a437786ee14fc0f246bd890644e417c463d8cf22764562429385f23e1a005c49703ba15341498457001518ae0ff8d688c53244411a4093810e024a2c4c2731e7902561d685891e36045499e8094828f167c2cd86c480bf00840388085028e017c97686bd0c520e7c169862b0e8a1f6433c863d0a461284094853d14f60f744bd46298d7a1554314907f0a7a1f644a885748d7b25f40338a288c7b26348f78a648c5741fc8878d3f1321132e265898a8c53343c35e89848b8b18a431e405f810a01c42e2805e851f0df4644405f828e0084038808525da14f43df87db210614041be805f051a24145718cef051e29f202fc5010a7a1efc14687db163e1ef4841805f120a29f4571900501ba04a4259867f0c5519de4828adc8333241456a4147810a01c4010814703321f4a2c5c61d04cd0666160874b0a7a06643df8a710fb60dec3a3908303ca079c370858b0dbd051e04280710042051c2e288028cc70b1c51945c58a7a066223dcafd0a2a2c2a042c08502050ede2ac8c9f0ae50d5654788a3158502160388355010a0edc77680310ce214f42e286630ab20f7423d8a0e8cc70f7450445c587ba26821dbc3b701090fe63e781e4876f0d540388021006215b407d80fd0cc60fe41db82f9091e3e342e28ea901ce4c322e2c5c50771198e0ab83f98a7a0fe41ee871f0e4221c21fcc399205a37ac08383b918f102161aa80710042198c7768671001200c41fc86c1162a2b6c33b89b913260e6c042473980aa073a391c6eb132519ee4d986eb15b5198e1aa8071004200c429e80090cc61c5c2ab828d0cf60edc56d82f907bd) (ReplayFast.packedGroup 6 0x4f61cc92e702ee0b045a040c58af2270a04ac2e1000e021401f809524ce47bc4df409587ba272a017c02f179d001e00f813d000e19c40818555028a03142778094828b007c09e80070ada19c48c9869502a2078c1da81cb212201e412d81450daa449c0d286b90e01078e0f181fd003e001c33881030aaa327c0ff41fd803e04f4003867102061554062815115ae148c59781ff15aa1e2438b4095803e07f404a8c6f045f01944c941fd94d231bc56b41e5890a2af200ad07f03aa07f41088014818f15640b8835302061f6483f8d0f056a040c687855903ca031a062c0070ab203140ffc01f02a21a541a9817199aa0be2062c01f000e05443ec907f0bca1f6c841801f000e1a540a880c50b6207bc5ff890516ad031600f80070ce2040c3ec907f1a1e1f6c0a88c9b018e2cbc5a583a106fa20a483f910510aa091c117868f0f4d001e062813d000e13ba062c13d000e488404acad704fa26ba017c39524ce05dc0178bf8800f07fc1638007003e07fc04a8171020609ac29e829d0596031214ec39125ce05dc14e426b858e0b34135409582920e140ed82d3074e025495342cda4ce0a7616589be82e305c4003426b8596272a0b8c171003d07fe91082f282e33c7c0a483851e361544311413396da13e45b740e596a213e45a940119cc22d5a003c011000e2712063c7b516a503164e384f90a0a282c0ff89c281870e441bd855903aa15cc97492e70fb61d1c49081330029001e09e8007002226ca003c0070a7a0eda003c13d002226cc00380111341001e00880c3053228242ac829d0c6e218c507895906aa32c49a080c7000d030e06182c717da13e42828be703fe2fba061c0311102282a008c32915120ca418285590a7a0d2c2b987db0fb20b2c1b080110206030c169895d074e443c5ab40c38ab215cc3ec907f1a1e1f6c8418b4b09160d14849837b0b8602ca008c361060a0b2c194853d0696007c14c84cd067a0c5c1be85590ae61f6c84187470fb241fc00f81a7212631841bd87411882170c06180c1059a03145a58b45073a23fc71c8cb126821a040728010818b15642b987db0fb207541ca92e71bd624843c28171018a09aa1b0c305065214f41a585590ae61f6483f82cb06c2040c687886d0fb50d2e182853d06522a24165834b06c2040c27c8b6086c300c45a7434b85c2007c0d3855906f6122c2ba87d90fb641fc3a3908314f6424c25588ed16da4d0400a8cb0862f15b43808b5716823da4245831722590ca63be8305827a2b6c182813d19a20ca40398716867b1afc34f432994ee13e4282810314e607fe6e386b703fe36ba182c13d0cf50c0e2f0930883ff369c0ff430193b219e454542fb860208ec0cd42978596266a149c1770c01099633f93ee84271fec3ed419b85a64484109819183c21eca09ec3ad003e04f40c9883701e203cc10983050f4e064412d86d10daa1bbc12a82ae832304f40c8883683271a340c94191803e053607880f3033504f6910801f0ada099409e8579032104f609e814d038a137a132c01f075a48840ee856d03a2073c09e814d042a045413990870a520664127c7011b960c0a0ccc2fb052d0646380830280bf421c139918c805b02ac30e81cf101a37ba00fc02d05c2017c0c882e100be00b4910865502b2007c29e8199049e290c1878986849f14f41658555130a06f643a8d0e833328940b5c2cb12f9056601682e100be056432a85010dae05ac68290a282d700b43a5801f005a00240cf86550a020b8402f92210706436c05f816b02da3c120b5c53d0f7e1f6c3a3816b27fe1ebc537416ba18e29c20acc02d05c2017c910856d0e0243ec2b682e100be4884380801f02d60564266816d033e3c320b5c2e100be488400f81590a0211ec32b87af0a7a0dbc4498b0082b3195401640b383aa15cc3ec907f0fb60e7471c88ff19624d0449086210bda1a7426c85991d6a02cc39a4157837a070a0a9ca7d13724b94571402d833205ac0cc8157005a3484775812902a614f412781411e360e140ed82e100be056429e855904ca1efc3f18bde84cb1f643ed907f210624145a394131681093e2b6834b011650a20acc3a705a61e6c1078159060209cc019824f0f1644920abc157065105ae29e855912a215d43ed9083120a28c20abc02d02a6040c2808199003e14f41288c830f7e50a419e87d90fb61f0484189050dbe19fc0ab84a11685055e0b68b43051e2ffc5b688b90799054e016819905c2017c0ab81530a7a05ac5a1855903cb01944f6416b82d650a4295850700fd066600f8a27003e00b40cc8eeb0252348429e838503b60b8402f81e5048a09943ed87bd2106241433b8adf15ae1ebc2598ad50cfe0e9c169863b0f361e2c18041e5803e0b8402f815315b6241441387950e2a2c120ccc01f144e00b478d801f05c2017c29e829302061efc3ec87db10521f04841890503ca06646178b2f15c507962aa83a1070a076c16984a10f36079433b4293803e00c40ab8adb0526505c43d831c85272414412878d00ca1c9a0f2c20f17fe056436183cd04e600cc34d91e1256900b601681e503b328c41638a4c805b079400f802d048a076429e836106ee0a4c5428a8d10ea504a1bbc53d05c2017c00f824503560ddc5a98b570a0250a42d88b4086ef14f448283df104a120c3c687bf086e15ca1b0c53d04a2)) (q (ReplayFast.packedGroup 6 0x14d2008c0510022040c2a681dd0ad2061424b84f123861b8c36d845709c903ae5aa8c6b0c5d035e29e855509fe0014132856e81930ce417a402d8aea23ec24180d68023014427b8010802f01945474011805a155400881830a7e01442b680170396073c09d812900423fdc3a387db0aea02ac17c4011805a14fc00880510a9a15542b689ed0d4e1f6c3d290830ff602fc630805f8a5a1722016c0510022001c2b68017005a2ab40c1908f25fa04ec2939199272e18c4564853d15120dc43708781103900b60108aa1030604ea00cc48b13c900461858051000e15b400b8019005a4b8400883e10156187413190e9089d0046016805f0746006475180210ada014400b80110a7e1534003848f05f203ac06491b503964664a0340c9802e4b842478f3500c21a441b984cd042a498406480bf03d20f0417386c7205240942699022819315340ee80c908f2080425b402d80220064010805f0746014429f802d040e072c2928129285e0f8417c80eb1fed00b600c802100be0e8c751856d00a2005c008854d042a488c1a7813d07c213042928f13005a4e5a09ec3730a7e15340ee80070ada123c17c88111e6a03ac09e8201016a1c241748f8e827b421c29287e9285e04a41f481e9017e0322075c53f0aaa4bc200cc56d00a2017c00b83a3002214fc2aa8007027605ec10a81150b12421c05f852500324b841e086cd04ce02ac17c87a50ae9006602880110a7e15543f4942f02520f8417c80192445017e3dd8051075a017c10180f301e203bc0e5405f800e014407583890ada0c2c00b805e81d715b4127401986ce4bc40f440118032004454b40c9a72e171479e401980a204f418584cd000e15b400b813b003203ac9708a8901d60eb42b6817b0e06045484386290a4a4cdc24782f91e6a0324173827f204d032613f8ef6803315b40288017075a04f42a68007039e07440c0817b042a04542c48459210e149400c92e1019218a423b858b091d0066003942f18d60f8423582f926e1005e00c8017029e0fac11c821f091e0134905413b89be04fc0e5405f875a07740bd8215022a459c02f40eb81d6137c09f849b0fd103ae1d6817b0e0604543f48525210d034e0a783eb098d031e27f82fe818b125c275407b807a128a028c07b018a01443ae8bec818b01ec2a8803d018a4bec97c939b068e07c405b80771015031603d8103092613e401e8021018a00f49d58551243241c40698347042a080c78c8077038d00f69d5803d02f6146410a403d875a137c103813b007a149441540c5825203aa03dc0c700f6001c062855502ee040a062c07b018a031c01081e303fe07f45a88a8b0df614fc7b493590bb907fe09c89f8818f078c062807b02722d4406381030aaa07f606280651411078e062875c81cb019454540c5818a01ec00380e502ef061435b80b1051216746df40e580f60314063cc69106e001c1c483b10bee36bc35b9007095a46b2062c07b076215ac07280c70206155433c87d90fb61f043a39353018a078a063c07b076215ac0bb82070206059c063867882ef2ad4072c2cb00f60ec42b58007141619e43ec87db0f821d1c0728767018b081c0b380c481cb282c33c87db21061d1c00380e526a60b1c4de40e59902266203dc0e500f605dc6068b61034b155c142417780f62822072cac500f703940d2938302ee01ec0038c69175d01ee00389e51782155c00384f900f5078e003810313c20c1c599417782ee31a45f94177800e05dc3a387db0cf2040a0d2c0e52706001c09982c5166d05de9a989e918462cfa072c17701ca008429d8853156a31a40f1417781ca0ed415d89a081cb11b4563853b08da046407285730fb6420c3ec8829034a05da0f1c0e50e31069697e80f103060fc40e74177800e32040bb41a1957630bc5554177955230bc5504149a00e474c16f841e828b30bc8398312827b001c55341398df60f02099c00713c9039627c8102818f1f643e080c584ae213204ac4f90495018e27c806280230af454440078a7a004417080070265004600882e1000e00844d3809505962b5a04ac01105c2001c01089a7012a4bb4571409585c2001c037803e8023007c062909901ca004404a82e1003e03140a48007010a133406382e1010a00fc16384f907ba27e2072c011012a0b8400f80c502920e14003803f073202142aa902d25ce15cc0bb87db21060ae44f584b1103d004604a801105c2001c04284f9003e03140a484cd007e0394063c6950942031a008c01105c2001c01f8399010a4b9c0b38177129a2d0a008c2e1000e021409c84f9012a0314266803f01ca128400882bf1396499c4df40e581ca0afc4e3413985c2001c01f80850aaa40b42b987d907aa272a04ac2e1018a001c01f93b719920af404a40c58a7a0b8400380c502670af401f40c585c2001c01f8399010a13340628133129a1ae40b392e709fe0a3c16080e51b762d32099c0c505c2001c01f8085099a04cc09c84ff0ada1c0416080e503422d3209cc0c502660b84003803f010a15542b985ad0fb61f641698a8516ae04e443b413385a60b8400f8007010a13341be93af027a0c0433c813305d62a2a09ec39f06fa0b4c3ec87db221e21dc54740c5812a0b84003803f010a007c976813d09fe05140a88695034a0afc06241a599aa2d320a2c4f90aaa133407281bd1689) (ReplayFast.packedGroup 6 0xd41ba853d0aaa04e415a89f7091615d47ec87d90fb618c483f8d0f149a0dd429e90830dbe19fc3a3854d001604e42b6800f01a604f40a78099155504f606780b526a903d63ed86310e8e02663fd861f0a5a165201ac139001615541478b050a7a15b41ba89f7091607e41ff85751fb2123c3ed863108121d1c026400b81320b2c3a580f5006a15ac04c81db0dae262c19b8265027a040c24b911d08b2002a09ec0990e9603d401a898b066e099429e856b06d20b8409c856d0a021efc3ed87dd21061d0c36f86e10cfe18c43dd87ad04c233540b88c6b091e04f479a421d8a7a15541b483370a021efc80280dd00761f6c09483410eea420c17786e1043a4e4a07ac0f501321d2c277800f013215643f68369066e0f4430085bb020503d607a800901320aee1658265858e0656007897f0262271a07ac103013209143a580f5136a0b1456e40f5801e0f44331409983b61b5c132856b01ea1adc05882bb223a2ecc22c91ff0132065215dc265027200d45f68131149903d615d81390206155413282e1059a048407a888884c3048411b80d905b6050c13042db89923354296848f27cd03d62b581db0dae40143ab8c5d028604541f980f50072118ca1742cd8272040c2aa8889027209940818555057615b406e89f7091614f41ba85751fb21f6c3189083272e1b7c22b867f046e0fa40878d690ca217ec36842bb82060ad609c80bd848a2fb201ac3b10ad60b8436b800f017a00d2149d0fd001d099609c874b04c90a3e09c8293051d0a763a5800e852714f41228b0707ba2e2a147c24513f101365498b870a7e3fdc30f83e1025202fc026427d8596264a137c00f145e4bd450c400b83ba159c36b911d001650cc87981290cfe0f1a11fcfbf047d09a600f89828473140425f823884af4c040814241a5ca4d4c5b642398aaa121c43f4237a8664e5a117c5011439086620092610106080a109c2391525080650e8a63072620cc13c8a38830f15ac1d5417d82fa061c88f40c389060ce468840158fb61d1c83787d920fe41b4841839106da156429f81a52126030c255801481870e4429f81a5018507c63218bf2838f0e3c29f8575034b0dcc3ed937b0fc9065e3218b8883030dbc29e855904320d6c7ec413b827614d20acc5410619054e2cf82da82670e041e24125834e0562042c2e1010903d60928196819f0354137403f85c200fa066c2ab07f5031e23383d280c714fc1c54003819e000c0664047890603d42ba400f801e011c0998063018e2d641f085590a7e054c2a7857482a7153407ac7db0e8e420c07a405f8aea11c4109404780c60804099853f0a9a031c02f81030062171c0238575090e271202fc063026614fc2b688fb0fb6420c3a3854d06f61d0437087fb017e017a007c00f018e2b6a099c0c70402018c6378a8881eb181c3fd40c782a6031c03180f50ab204ca0a9c0c70efa018c1008c6f134103d606380f50ae2031c2ac896507bd03d606385590402018c63780f504fa031a07ac065133d031e03180c701ea04cc2aa849f020504ce2a783de81eb08040318c6f038d031e07a820100c631bc00787ff0aaa08bc14280c7136103d6100806318de003c09980f51146144c2ab8152826706944d84073a19608da031c07300c62d82039c06300e6156429d8007138a122c12b407383e2018e039800f00c6080409993b7063a0192099c063001e282458a8559012b0a1456240739412018e0c0855900c601cc032813319022074414837904024edc2ac8095141602ac43291f30482324c4ea424183aa277413489f2812b0d0c04a418180c60604007820105924edca0b89b9190220744148c9310ca26a2031c0630efa001c4f293831341018e003800f04020a4c120828f0402003c0188062851f001c0078201052609049c1828f045d0a4e4c993831355090653682850aae155457d803115f101ce00782410a0a0a4c10093b70c061df40398b128527003c12082010a0a13e44ff8293006206942ac82851579069653981a516250a4e560848b161e1564979428f8aae156438b4281851e0a042fe428f92aa3fe2144c2df0b69094e129899884ff1ce40e84269872a09a213ec559114504d609a809484d70e746f584d7191d095e2ba82570fb50806100800f04cb14c444442198a7a086212bd08304ad098e245832516c1095e59b8c8116c10916326867883e70d240f94063825609140318102849f11ac261424b97f24e0c5da424789060ce444a423980e24d4c5c5417d82fa206211acc81155d078e41687510fb6078c2b94201859616420c3c187039904ee0f0813a829f1ae40a741ff95ea13fc57c41fd8c7e1a6c1a641f1801e2b6a0f4d07f1052078e28b934083bf0cc414941c7801e29d20c0c00f000e2bda0bdd35317d905de0b181df2335053e9df83a7107200ca09ecef505da4162090c12103ae35a2028caa513c64bfc59a400f802204e402880110ad60ec409e8439001d04f6900803d1e2504860eb8c28809b441c879400f801e004409e8007071247641d886d703ba048477e400f802204f4007804c81df153426284c709360fac1ed404d800e0e2400883b10ad61b5c028856d23b215340ee818102f6048409d879b06ca14b413980ef042a0fac26386c9046a4e5c23b804d276904f63dd80111ad201440eb80d3047d04ee2a6853708b2)))) (q (q (q (ReplayFast.packedGroup 6 0x19542aa853d05c2002c3b189a5034a00b2060c0032186003a05ec0bd0526028205ec0030042002c14e8a65048a299c0998a55057221ba058c53d158a141c14640a18016298a04cc00b17e5021600589b914522bec1af813111561d1c58f8b210fb6127c41e8b1280e319542aa8993136a19e412281050fb626ac617838310ee26b2037c55903c501ae005853f0a762b2a01fc37b0a7a0e6c2ab8575226223a43ed86470c8a1a743a390830ff6079c849849101821a14181400380d6000c01f86550132155c033806515a100fe01f806b0916000c0058555013201bc0508071144622ac280884b14d615dc57387db0fca420c3ca85d915d20e041cf853d06ea01943708ad10c62037480281431a760a4439f835904e208ac04240a1891609e4418878d0aee1404513406f8132155401f806b0916000c2b682930a7a01bc2ba807114d61f6c1a28747210618c47fb861f0bae424a04cc00301410216124810b064d00fe0358003007e1954007808500ce01c41528aec810b00fc32a800f010a000c005876c807f01ac0018099007e019c050c00b163102660358003013214f40378071048a2bb204cc00b163e091457d406b8006002c4dc94171352324c418878d00d626ac003801f010a19e44da8cef132623ec62683e1136101ae0059417000626a44dc8c93105a420c0358655120a269a035c00b282e000c4d489b9192620c43c6882d210619e44da853d06ea03fc2418485088226c2001c003007e0ffc01f839905c202140038383024a007c2ac806b094a054404c92671926190c41891190eaa059c0ba81731962494c0708cef019e4c3407f848501620734050885b0b7902c60f5899a8133007c0358151094a00fc1cc8085024a001c170800b10f214f467789a50c8213fc6b08a0680d7001c13d8085007e007c2ac806b1926190c416883122321d543c6816702ea32c433c80e910d60c6c2db89a280d700fc042801f001621e450984f900d60a744d240038132000c05886550efa2ca2058c003091602c404c80710ab214f41ba833b0aea18d43ec81e9016502c604c809b80162e6a04cc3ff0005012e0058ac8800727544f280030caa0af44e24003806a14f4128824506ea0e642ac81d51926190c22280ff051a20b4417883110524464465848509ae13542689083124205d40b9826b0c6a18cc33287870dbe03a422a87350d060c6c392872f0b661e742cc800307b217e4151870d01360b94171804a806b283c005c0350016001c00f80990016007c01a800704da0e0c1d7868921624d0c8c180cd055902660c9823e802b0e0c0c8819b05a63a2c89082308017002c04c87d70016026401a86550aaa006400a80b123b220dc078836f1fb21ebc31882cb13be4ddc0c640b18016290404c800b016214f401a8019002a0b2c1b786550aaa3f6431882750aea1f6c84188cf0cfe15ac005899918ce4ddc7ed822b021e02e416e83db022a033c10a4015802a002c57b40158caa155400580b10a7a026401a82990722320c1658999002a00642ba40b18132002c3a587d68133002c09c8bae806b002c03882c10272002c0108b05001601c409c83ff13ed002e01a81a700160b8409c8099066e02f41d891d9106e059c07a853f115604b41af8bbb0f9a040c32a87490682141c05893010712401c3bb82f10eba12b433f814881eb002c09c8035034e02f441b91d90762077404c82e10dae03d4081865501624c040c78389200e12b41b29167024205262a688a8824304c415940f5801615b401a80bd106e03d407891d902ce026419b85550a02052409087af095e0a5c3ed87dd0d72061c0c6849921061d0c32581bf038205c4439812901220b1c66a8a8682e30fac06d870f046d05262808337034e0b8431e87dd0e8606fc165875a81eb002c09c8035017a15ac1d8883703ba026417086d71d463c4c9cd80f5020619540589301029103d62b680f5272e1af431889010fb6420c3cc40f5826203d205ec099006a02f40d588ab09e502f601a81710132069c00582e1017a040c6d7817d0a9a125c5d981d7115105f605e8655057505c604c8139006a05c40d588ab0caa4f3a0b8c0350132002c09c80bd027b19543dd40bd87a209f204cc139006a02644558655074900d605e82cb006a262a05ec0350272293201ac035027a02f20a7c38d034904f609e85f7029e14fc00783690caa15542b68245059605c4090816b1fb215d431887db0e8e3fdc302861e82e3220c9e381a4827b053c29f8369001e19542aa856d048a0b2c504816b1fb215d431887db034a04f42a6874721061e0c3fd8fdb0d72060c1958607097209540be416b8a9e0be20a7c00b0596268207ac2cb134502f609c809906ea14f405e800f0caa15542b6854d048e3f6407a8574817b003c05e8654813304e40058ab4806b00d404c8655001e1fb204cc035013225440b8816b0a7a071c9e680e101a719243f640998aaa14f41b4800b0132077c09585750fb61f9484187950dbe1b84189867f0c620b2c00782450ada26d44d680d3027a053a0efc2cb0aaa14f40ef800b134102660fc82cb013107e616585550a7a26840efc7730aea0be42a78882838f15541b481df059626120b8c2cb0582260204cc2450aaa26d44d48993038e120c2428339136100d609c80350caa003c51789870efa289201ac139160a) (ReplayFast.packedGroup 6 0xdd40168017014214f42ab85730fb6420c05880bd04a2032c2a686df0cfe1f643e088290aae000c008907906421a6c0b384e1092222a2065c0110e4629a205ec011111902c60088872814348fc00140178022002c4d28017009b19543758a8e802f004400589a50006155491f801680430084002c003009a0014050853f017a0e4c05840bd8a7e155c2b987db0e8e0d7c52640a1809a026429e80bc800b033c007804d000a0e4c001853d01410016026855700220dd4005856d0a7a15cc3ed90830dbe1c0433f80051b962aca026c0cb01aa013406b8655059601aa06bc00b11560b2c52a404d801626444fe804d1156095a06ac0cb019f026c4ec87db26b23d7a065c011001626941658aba8187261c1898984818314fc005899108fa27ca026c00b132206ac4dc404b80161554455899125ea28d201dc011009500b6001853d007600b42ab85730fb21f6c3f288290e8e1e54026837301820d7c30f9353185e02fc522800f05364d64318828b21762f3a026c0110a7a00b42ab85730fb6420c3ec8829007608d46178655118e032a01dc0110a7a000c01685570ae61f6c3f287470f2a00ec1b9835f0c3e3fdc9a980bf009a1d6c14d935919b618c41458a3321761f82026c53d005a000c0078021009a14f401685570ae61f6c3a3817b007700b42ab80110076195406180cb81ca268a061c8c7005900ee008853d005a00ec05e815f0aae15cc3ed90830fb241fc00188c7143e2adc4d1884906ea0a6c36f8a770c6219fc45380e503ba0e9c136837f21760d9406d80d505b204541538032807714f4001800f007601361c980a08077003c0088003118e48fc55b402d8022002c3b180c3005a032c165824a805b030c005803b009a1d34413802d00161bc2065c0c30006003c04d80c986fe129c4ec40c38022002c5658131048a026c51040c18caa026c008853f0ae61f6c3a3835f1fee4d4c3ad92f5146502f61c980030163205c0fe8e3881434e3471c409980222ad2012c01100162ac41c68853004900ee00588ab007501ae008800b157627f45ab806b25e901fe005848b134901ae0058736809b195404d801100d6002c1af8241132100ee09a8a648043000c91f800e802300ec165804d0dca00440928021175d013629e80210022049401d804d00fe094432a877d166d01fe0088125004200ec026855700ca1d2c569404d80162bec3be874b167d00ee0108011024a2792016c131181900860268021002200b438587930f1a1e448418557066e0e4c29e8caf235615d4318867f0906342c17c402d805a0084004800b012900b6010810300fe1554008870b0f1e20a4958869b10960134001803b059600b44f6403b8042040c008807f0e161e4c3c68901007604aa03fc0110042002c165821d00fd0256165807f858e272a026c021002201342ab870b0f261e343f1807f00121d7203fc011009a155c010870b0f261e343f1810300fe2402033d1dd00cd0136010801102620132033c12500160cbc4f9404d80160b2c509403b804206040088021066e0da42ac860102ce1a941e8800b02062f7443080028073155c2b987d9105241fc0ea839d19624d049648c430422038c0b485ed0c421252010c021007600442ab80390a02195444440398076155c0018375053618c401c8888805b0e9c2a88243005a0c9c06c815503e500ee04c802190ca000a008c011053a00842ab874b00ca28c2016c01d05aa4b6a010c29d0141004614e898a8007019c2ab802d0022000c010803b0a7e0d7c3a387db0fc615d40618b948077025401d80030266040c010802d00ce212c1d184dd0aa61d2c008804d0876332401dc13d005a004400180210aaa14040338b89066e0e4c01d402d802200b451c809b8caa003a016c02d0022030451c409580222a5a016c02d0596013600889d4805b019c0268011005a2742026c011009a0a4c51c404d802201345ca40678022026a026c003048a0082016c56d001600b400180110e0200841ba8557152614f42458575068a1f6c318874701ae0132016c0110196155c24585750fb61d1c1658212802300b40338010807f02541314011802200b40018021007e02c405e855704f220b441890830f1a14f42ba848303ca0dd422040b1801603f400881a7005a000c01082e102be02c409686431dc100fe001803f001603f4008813314160ee42808f98817b0e6c1af87450c86204a01fc00b01fa00b42b687010d9d0046001802106ea14f40168011007e02f42ab8279143a20b4418874721061e3430f8ff70dbe1b842ba80bf025205e205ec03f005a000c0108279105a420c6408a5c807f003c01f90c3000500fe00880bd0fa600b400180210582003c32a8ab5127a04d45f6854d007e120c06440bd80160044001802113ee08040018021005a0e6c2ab800f0caa4c341228a091342069447d857509060ce44ff4035801e19544ce813513f100461618003004200441228a090526262a008c655001600444c5402d80060084005802d026200d405e80cf02060334025835f093e1d1c3ed80dc817b00d4001800b017a04cc3a58119001601945b340dd907a300a05ec0bd0069003629e800b034e11944d288ab06be00343a3849f0fb6216450340cf801622ac56440cd8016303205ec2cb013100b60508003001e430c0018021017a02641c782cb001e)) (q (ReplayFast.packedGroup 6 0x304a004c00317e1001e847851b21be03440e74005875a080c10380f101e6149428d8768800700341658019000a007c04d80070706000c0108009185e431c4164009800a007c04d8007001a155401081d309f215b4005800324421c04004800f07520e0c16b8016801b0064002801f0136000c910800b0ada14f43808011004a00340028007003e000c910800f07522f32012c005000e007c0018009001e0ea404d855524420e0c00589eb185e041416b89f8802314f400c8005000e007c001800f0752026c9108011155600344ce40198ada002c0028007003e000c91087010076006429e809b0aaa0e0c2ef4019800a001c00f80090136155400581d309f2215c509400f801e0014003801f00064884008856d00120e0c0058701004a006416b82cb00e100660128005003e000c91080190a7a003c04d89af001a2bf2012c56d00160014003801f000648843808011003214f4007809b0aaa00241c1926700de420c0c08aab06f6318416b8635005e13e4059401980060014003826d24420e0c005856d0e02347468f871c801f001400192210016003c4dc82cb1615003e0028007003e000c910856d00161c0468e8d1f214614f404d8555001e0b2c0de89f2801f001400f809b0006488400589fd061e2f4a002c019004a00e401a8557001e14f401680050022122c6688575068a28ac3ed87df0c621d1c84187b114f61d048498129017e19fc5aa83d707c2014428580910cce10d200cc025007200d400780190caa019c05e400f803200b40028003001e00241bf803f2446011c05e9361009a07fa023c0050032003c1bf8003007e488c29e80111332143c536403f8136155400c8003001e0dfc29e80050022002c4f485df155100d600289e4805b001400180250aae14f401c803f006a279c01680650916017c59c403f807214f40128557000a00442b987db0e8e29ec00c80bd001e1d6c97a8b39052a28aa00cc0050032189401c80250aae001403189e0807300942ab80050022000c4cc8253059648fc5514035800a141c27c809b0caa09a41428a2a805b279c1658bb0804b002c5e28005800a009401a8039008e00b408186550a7e155c01f854d0c5a1f6c0b58574807f4e0c2ab8011111e0d7c3a387db007d00b69c185570a0213fc52e802d14ad019e27f85010a7e155c0018067005a0b2c245805f149500b62a6853f0059019e266853f0aae000c2b682cb0916022c02fc2b70ae9011e01c8005004a00d49c18557008e195408193830a7e017c1af87470e9a1f6c413857518c205ac31b819480bf26344bf849f11462622023c53f099a14044c7898d067215341f08046807300d42ab8025000a0dd401080390caa040c008805f0a0e019c035850b00ca2a1a035c53d265a19fc24590ed0dbd019e00880e480bf00440328a16807300441174035804a0014005803b270600d401c8103019a127c35440398a7e002c2aa850109fe217c42e8a5b0a9a120c1f0805e806b0014012803b0022002c3b189910a02142c081849f140d009600780a1000a009401c803505960dcc29f809b09fe155400180670a9a013424585750fb21f6c41481e921061fec6178b030dbe149423884b91796060c33f80ee80cf221404d4035813613fc0078011000600d41bf922326c226c40268070806b14fc04d8555006a0e4c45281a50b4d00d60088035009a27d201cc025000a026c27f800b0072300c026c54d0a7e026c2aa802c8073001404d84f9019900b61f0804706710096002809b09fe003c0018025247e0084008802d05962aca016c099091618742ea4025813613fc001800f0022002c561923f001600441ba853d013615542b6870100fe15d43ed90831b9e1b7a010c0111341005e16589ee801b0e5c351848b11d100160168005002e00342ab80210a7e15cc3ec87db10521d1c1af8025017a00e4025c841020500e60058c2f0e3e4bfc4c240258aae14fc2b987db0e8e0d7c3f287950fb220a4008800b01864d641e1826f0b061952010c00d0aae00b40028017094a004429e8375053615cc31887db0fba420c3a186df0cfe1a1434180210caa040c24b932d0a9a4214a1788a9025231ac02e815b0052037c01280b10072012c1cb833311fe070c34d809127022c32025c281150500960088a1c80430014006853d0aae15cc3ec882900221dfa006c02d000a005c008800b00420ed4012853f017a012c0818497093e15343fd87db0aee298c383800c804b005c008800b14422ac44d2833306ea013429e800b00221efc0b787db0fba08e4841874315861b7c6ac81be804300b4002801700160dd4010853f004a1954081806b092e03042a687fb058a1e440338a34804b002c45589d91492053c52a402180220dd40058a2115760cdc29e8024802f033c04d85550006003c1368011002e00841d0837f0a7a15cc3ec8829220a30bc9118a6e8043005c04d85550022002c29e85730fb220a461782970341005e04d8555001e0044001800b156214f42b987d90fca20a43ca8313247e0682002c02d000a005c29f83730042155c2b987db0e8e420c30f8ff7017e04a405e829b212618c433f80ea804300b40028021002e14fc05e804b0206125c2a693110ff6505404240bd8006032432a4017800a00b400180170aae14f42b987d901424d8c05e80cb11ba040a05ec0050042) (ReplayFast.packedGroup 6 0x16c133825d0c360aac2a4804518c61b2c14480370c260aa44798a89059619745f680d1166500fe046803f1eb601640888f5882ab02d48c1867501f1054e70f8f5f03623bfa00ac3a70029050e2398142829f123489c414d89520d42087c10f1efa3e540858f7082973e7c7bb81391f51043e087812302723daa087cf7b021e3dba0a4d26f028f1474389926b081503367ca84d71e0d02fe2b080cd05ee02fa042c0851e0d050e20483f48027109c009413d8852004a09cc4250025023e0478012826b12240094133885a004a098c503002504b627d80128257107400941258836004a091c4190025048620b80128233105400941158826004a088c4110025043e20780128217103400941058862004a07fc42b0025017e884805e81ef16ac0a940f589d2048a04ac5d3012903be0228220803f46f4a0f801e806303bc01882cb001d03ce7ae88351ec503be37c9436806300c400440eb8a12004a074c6b10dd1009e013844c81cf150436e84b481bb158406e40918122004a044c60d0112158487740e580f248dc857819c8183100493081cf02b901ee060807a803f007c2298012818319ac0e4409381263e2c3358fa08127199c3348f8880f71fac7c440658476400c22e911c80c706e40dd8ee718f638ba02fd0eb24360ab202ad087040e173c02f80551869017e6be88d101bd01462288093002500567e38014802742f45f383c10dfe00f40288013157a3344007401380260394372806300f600b437d806523de219402f401381ca0e042a886fd00261bfc3a587b917aa49bc0818c030d4600dc0a380e707da03a406093e70132184c36240e981ca1bf400985510dfe49bc3728c0317aa040c351803707021d2c932846f1cc603a439985da81d31f247d5863715b1039e07286fd0026154437f926f0dca300c5ea81030d4600dc003819f24ca49cc292858508de11ac731942f0d161b2408892bf0742176c7a98fab1eca3e8c8eb8f0881cb42f45f340d7872621a43c78829066e157c1e88c4301ae180205ec33507260dbc41f80bc81af059c34d85390205035627e812f255e49f201ec03d001d02f630788b7266a02f43d5866d0c421a842df40d1a6a643242cb40698d020b4403440778a96206c838927b00ee0822037c06f0dca2a22049c0d101aa024c06b8e4081c74424885408b8bea022a070c1b91eb50376916858081b718741f0844e81af035420a8e5281ab0344049842b0826390a049c42f085a024a068c7c5208210c420d9042819f3c247cc81b31ec9033628e8f16819706ec78240c9904603240d481b71e09032671381ad1c31030e0cb81f1171d030628f9248817f1c4c8d7402b86da0e440fd87510056074205ec3930fe102ce010892b014a0532009c381002502c68278667209902862a491ae802f0b4c17d92a6800b005c3bc867f02ce001204dc66f0a4e469204cc59b26510256223805307d9022e18a866d101e1aac00088150ede0272042cf9509aa3df2041c24d006901fe2ae816d0775000e001850c80f7000c588407380062cf2038c003169101be0018ae080d7000c530406780062dc2032c003180d018e0018a0480bf000c5c9405180062d72026c39d0abe16844168751188607ec34d87d0808f158409b40458db21b6c05c403f853e39a201ed23f0077000c1618b988073020c2024027900e009c01b40358e9619f2017c003253900b600193a4804b052c900860b0396062405b401f8842011400f87e7084640da00fc42f206100463138033086613d40e783fd0805001e776800700220ef400f874b0fae2eba00fc011000e0ef40088287003e00bc07b85850a4a1d2c01c802d006a009201cc54b0296093c900402d805a2fca017c01f00220a1c2a58007099a00f4017814b240200e436681cb03a201e405b816509364984261846b10021e7a01cc7e9098e1494235857e805f00443a5801f050e009401780358596001c01e89ed059e0cc49d689b2805f0044143801f0e960094016cbcd185e19cc4164025812a2fca010c5650795007e00893ab0e96001c1d39285050e13349d882432116007c019881b24c609cc1a48c3318f60abc039825c803f4ec400f401980060dd45a48b6b16e21a1c2a080168023001c432800905960024001874b058e2722003c00700224b4c5b9801125a6001c1438021049a1bfc07e80fb004a279457b80e7003100860108011000e0afc9698bae804b004414392d3000e2f12010c01125a6001c4f24017a4fe1b7a008c003000e00443ea800e8023000c5e140078e960044003824d0f75001e00180071731002e0018b64800f000c0088007076a01ec221800e800f000c0088021004a110c6378007002e002c617882d2106302a00bc00317ca005c5f040078306001a012c00313f628548f28c6f105a17cc508402180064edc5f8401180220b2c4ea82c10021007e84580b68023004441083868033190c7654011800600445848af118de4edc58e8b23002f32042ad88088023000c0088b8d18de4edc5ce8ba5190220744148c2f18862e0c34d839f1072422c2f84011800600446378bf08023000c00b80e70aba1d2c00493b70022320440e907f105207dc6648c9317c9005e001837513f6276c4db8c6f0aba4edc5088a150d0e150493c8c928023000c1648b6a801f000c506400d941e1224601400b8006))) (q (q (ReplayFast.packedGroup 6 0x3dea02cc3c913d900360778115030603440818073001a3de47c380d909a6065401b400d81de05a40c68135001a26cc4fb9267058227b44ea907d00ab16444fb4045808a41740828e4e808b03fc0998e5880833e5408c8f86806334140918cfa805b38a47ca81251ef9006e1e7914a802700b40098105027a3dba009cf9500263dc2008c059020a04ac7bd400380660fbc0b280ef026e000c24b820b0326061c030805e8007066c068801100660fbc0cd800309ea1b2c0874011803600440cd401b82fe01e40e280b7243100460b2803307de000c08786cb038a1b340a6818502fe059c9d3803100360294008401b962a186c30b80b904ee006c31f91191819006e2f38fd70eba18c400d89f8800703bc0b2818308ba01843b08053067e00cc39483d700a6025495183ed20064234077818308d61174030804500aa000c09180312196497a001c03307de017c0c88491039604a434d80ef02ca16e401890cb000605dc3a58035027201044e389c1137e04ec0ac4041827200d40354003815e00cc1f781910922059426681a71dda025c84b8df51e7a03ec14c8f391f4239c47838fa51f2a3d846848fa3041a0a0c11180410bde188454487590ebe3f441bd870504361f2c18880690005017e0b2862709d2065a02ac05300c90116077816501a20442019c045013e042402f809500aa00ca02fc16f02fa125c22e818e806701140558729013e02940b283ed200603bc2cd818308d61174030876100661624982405580aa027c886806700bd01ae16389f90d0e18dc0734067813e011408480ab014a059407781830222019c24b80f500cb025484686d080bf059402a809f221a02940188045021202ac05f8149039611a40338ff3092e02541f686d1219649ac05886610cba412a02ac09f008a042405580a502ca061497c84eb25f602fc1a3849702aa019484686b500aa465a022c0ab013e02940b2805f18d219d40c292fb01d2051c07c806f008a1aec38787ba808b017c97d80a50cea027c0558185028e4be41a381550d6a0d5c3948619018a465c02280dd04bd017e04f80ab0142011405a803101de01840458729014a069c09f923324d6471420186d10b4a166c04c869900d60b8401b805f00d904fe0558045021d02660b280ef08be1d8401981e1032e1274273809903964ecc3b8835d033104ee3a582c7066226fa09cc0351dda1d2c4de82c713c103760b286d125d60bf40bb40b5815603440a5408b82ca125c879813f027501b67538eab02723ab202fd25f00be01b47b081391eb1017e7a88f4f0cb23d4a022c05f04b2011414c8eef016a3d240458036816b1b2c7c2408b899a1a6c18a85f5047a1dac3db86ab0cda03743668f80808b186c30b804502e6096412d80a10156027c0528165099a066c08586cb0d9a02d401b876100660784033849d0172067415085d11e923ccc0458f80833b0c643dd406d80da484a0cdc0ef030106661d98198832f03bc0f090b68037006c6d08b4e82c73b140828e1080ab07140b2804f0cea081404b939b02c5002e02a800a80e701cc00541959d0a002a033c0670015051e0a3800a829305240054193a862002a0c8c40b0015053e0a7800a8033006400540898112002a023c04700150396072800a81af035c00540bf817e002a06ec0dd001501de03b800a8137026c00540a18142002a059c0b300150136026800a831f1844005418da536002a09bc1370015062660f800a830f1ea400540a7814e002a0c1d1af00150606937800a82fb4b04005417ba57a002a0bcd285001505d6902800a82e720840054171a482002a0b7d1b1001505ae8d2800a82d3461400541658ac2002a0adc5470015054e2b1800a82871594005411b891a002a08bc6f9001504562c2800a82231604005410d8afe002a085c57d001503de2bd800a81e3152c00540ef8a92002a070cf7901fe3df206cc11502463e22068c6ff0015032e00585290a42160429983630a5e184205dc6c7004d02d688991fe81533d7c77f84d51eb5023e26b8f20811b17a40074083810638645928152810702340a981af0195005e1c18015002e1b6c1074075892613f4240400f80ea050a005c00b001d01fe1ce807e80ab152c2b280d9016e1184196811b031e136c02a4073814246f2010c0211c4e3dbc038c1111ef500860108013024a3daa037c0bb016a11fa035d183221a11fa033c57d0a21017e7778f5a80bb021c8ca808080b73b5c0708f7a80b3389c0918e22805b38a40168e26807f04d44c5403b8076298c01f9291008703f407d84cb022e3aba01fca4d0596262a01ec45d097900ee967806a803b192407b8243003a4ddc02186170e1d00be7498e09020a3a52016c1391c410086711810b1c41006e1648a888033072ca1394050ff9002e01782c9007a002a004c00702050016165800500120b0c5c44009904200ec002c01b005a0b2c00486fb00360b2c004803d05924a9403992d106924e7c03882cf03ea01bc2a2837318d2040c0338019185e00149ac882c80370eb40ee85651256008497c80a5003609b4114805f02061bdc2c580a903a209fc02e93d7052218e422f870f0a92450c077803f006e388c2698e26807f0434047803f1cde39d43568e6a803720841d692f902060084052801b125603c4450928501060774059821f0152074413f83892436) (ReplayFast.packedGroup 6 0x268416389c5001a262c43e89e500b20efc05e87910ab6012a006c03502f2031400c89ed141605144f2400b800205ac0014009800600d40048a0f1366268416089d5058e27140268a0b24ce41f44f64009941e000c01a80091a42002c1b589b301ae2792005c74b0e9e269c06b89bc8013262c003c0250011000e00a874b000e283c005800d136626842af80351412262c2a18003003e00aa006c00d002b164401a400d801a002c5078007002a005c1dc80fd006a0cd44f689b32232059c0d981af240e068c72a4017800200d419a833701de04343b889ab20fa277a00ac047000d002e0058007260200d4006833513d9003600081371ebe03ac504400b800e262c0c2800c800f000409b8a0f006a0ed4030800b141626cc504802f002e30bc4f680151342076c003898b07a2015485189e4802b00d41da807f00aa262c00a938313c9005e4d98a0b105a20c43a387552826262c00489a126a60b1c68789e5138a005c4f6400b806a002c017c2c113a9002e018800b141e00041d682191416156c4b48167141200bc096849302f21e844f6402f806a0db44c58a09026201d403880d48017002c00489a0801700044b4879701de04340888031075a086403089a10e9600cc005810f005e1ad436586f311a100e6077817a806b05cc4fb4031800204da017c0f10fdd00a60658d00804f05cc01a400182e600040a189b30002050c007c2cb16090006000800f004e47bc1658b888003003c0a9802700020ee400f9118801f054c50780270596054c0a1810701fa03ec007402782a6009c5f9802702a60b2c507402780020e742a98027188620c43aa8028804f009c0b2810324ce1a6c017875510624b243e189ec805f00041ce85530051009e16580268053007c0fd402782ca00040048ab50206499c5e68cd120fa2d3a00fc1670019003e0618eae8003009c000800f01120594293851b0a4a007c8de87a31cfe053c04d805704bd007e007801f02ca050c02e8082804f003c00f81650bfe3bbc87780870105000600780010052009c0008031001e007c0b280810182057487790f1005d00c6007801f02ca050c77581410dda020c014c165237a3bbc3d1843f0b0e1b42000c027001e007c0b2814300023bac0a086ed010601f40da4001804e003c044801f02ca040c0a18001079e067c04386ed080e498489d912521de02041a385a30c2a10fc8e0896d2662024a000c08305c202240b28143237a3bbc3d1843f0b0e35c401b85e3019a46a401882fd25de458407685c1242e1fdc3fa91150ca60894000804900bd009e00f803902be46a4013800f02ca021c0144039803e00e404080390a361cf4013800f01123bbc9b34039804e003c0b284cf005343bc2d286e6804f003c0b28029004e133c87790f1080200be30a86d0804f003c00f851b0a4a3ba40f68349004e0324093807d016d009e0078165004d00a6007801f02ca057c8d48027880e36fc930400f801e0594081802f001e0594081802701760452013c039001e007c0b2810302a600ec08a802712c21b2c8d48085031600a40b0811d0cbe033c0538c331cc500a601d811502ca040c00780270d96014401c801f2352062c4b080a3010a06d49778029023a322c06f818918a6197c067403b801e05940818115004e1b2c0204039801e059408180390a4a009c08a86c70d964cac0204039801e0594081802f81ee01aa007c02f0072050c0078165079e007c081803d227600bc0a18165033e187402d803b27b60c2c2698037064600fc0dc831f1e8900fe76e808d1da100ee7c38ed903723d72017c0f7005e007a007c03b007a046c021803b007a05940a1803f0c3a112c0cf8c7b06160f3c00f851b1b7e0c8c3f7805b08ea003c07981b91db23b743328ede801f3d34736800e808705940a1803f18f600ec01e861d08960f8c0a98eeb0d32433403d403f807600f408d915a807b05940a183cf003600849f980108077007c01c80f7005d00e60a181650072006c00f81030262389c11981211ef500e60a181650a4a036c63d9336805f05940a18f9f00c63da200fc01f028600ea00fc165020603dc0218a4d00d2019400f897100da507a00fc165020603dc526804300d2019400f803900f5007e0b2810301ee2934021806900ca01bc036801f248600fc8de802f08ea00f2034c165028608b4034406f81ee1b2c0498c5300f501b6021811b02ca040c526806900ca022408d8153056210f430e809280d305940a180d3033d019601389610d9619ac042404382a6298c0a18042808b050c019403d807e4154396804509ae0414793402f805e262a01dc03b03b100ce0ed846b0d6a48641c2803d018d003600681ce806301a47af400d815600341f7803323790036001810300ca00343658026801b000c08180270396019400680030206042c07b8061021e0214018845d0a6e00f408f40658156019408191bd00d73e7c7c284d51e190196019818107de085a016c0ef021900660a8806b022e03448c986952122072c11380790f7602cc00c806503de283c1648b6680230044016406b82b61fcc08840699dfe02a426b8eef0f46161c01b404f80ee013c2c7944f02e9008e0a1944f015a081401180e480cf3f947e5817480cb13bc582405f813a023c805402f805e1cc4761816309ae040470d404180be0364020405f81c2)) (q (ReplayFast.packedGroup 3 0x3ac3a4874302ad003e00080ef022204dc365800f06125032007c00101de043409b81dd0022043c22e80530a6e513c01184e90409002600084830059001e0b98007001a2ad2003c0030012001c0b9800f003e4d0488c8751210619746304007800605cc00382cb1499001e0008003026e00240b9800b001e000c0b9855f23de001c0068b8919a201345a78bed2706164c0758baf179a3414089400d8596000a005c00302e60b2c55a4009800605cc077817b05962fca003c1030262000c04881f502da389c00d8f04800700e4507800b00c20024001800d02e2001c022804f0026019c010400d806a002c004800310c6) (q (ReplayFast.packedGroup 1 0x1c00582cb0002000c0b98005001200a45268cd105862d3c5c48137001e0eb43cb826d003a038c0488037179a1fe401b9301030e2f345f6812f1872) (ReplayFast.packedGroup 0 0x8027000500060b98001001a00e45f940018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29856 : (runProg 6 (evenMask 217) (s29856,get4 s29856 0) p29856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h39 h56 h62 h64 h72 h80 h84 h92 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s29856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3841,(R (R Z7551 u64 64) u108 108),(R u1 Z3 1)⟩,⟨Z768,(R Z4861 u72 72),Z768,Z768⟩,⟨(R Z1813 u103 103),(R (R Z5763 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),Z6696,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z126 65),Z4054,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1111 24),Z5089,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u102 Z1976 102),(R (R Z6110 u16 16) u80 80),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u62 Z2952 62),(R Z6952 u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z354,Z4382,Z354,Z354⟩,⟨(R Z1355 u92 92),Z5257,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2249,(R (R Z6320 u16 16) u80 80),Z2249,Z2249⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7298 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z543,(R Z4737 u72 72),Z543,Z543⟩,⟨(R u93 Z1529 93),Z5526,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6512 u92 92),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3582,(R (R Z7458 u16 16) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3875,(R (R Z7696 u64 64) u92 92),(R u65 Z24 65)⟩,⟨(R Z905 u20 20),Z4920,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1830,(R (R Z5972 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u49 Z2682 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z176,Z4124,Z176,Z176⟩,⟨(R u24 Z1158 24),Z5115,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2128 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3017,(R Z7067 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R u65 Z446 65),Z4452,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,Z5302,Z1403,Z1403⟩,⟨(R u109 Z2316 109),Z6350,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3352,Z7322,Z3352,Z3352⟩⟩,⟨⟨Z562,(R (R (R Z4760 u39 39) u72 72) u103 103),Z562,Z562⟩,⟨(R u93 Z1581 93),Z5572,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),Z6558,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3641,(R (R Z7474 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3983 u72 72),(R Z7769 u108 108),(R u1 Z41 1)⟩,⟨(R Z960 u20 20),(R (R Z4983 u39 39) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1854,Z6010,Z1854,Z1854⟩,⟨(R u56 Z2789 56),(R Z6849 u108 108),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z249,Z4211,Z249,Z249⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5151,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R Z2183 u108 108),Z6240,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3037,(R Z7136 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z491,(R (R Z4523 u39 39) u103 103),Z491,Z491⟩,⟨(R u29 Z1473 29),Z5443,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6392,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3430,(R (R Z7409 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z590 u16 16),(R Z4802 u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R Z5626 u39 39) u103 103),(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2526 49),Z6592,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3716,Z7492,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,(R Z4012 u72 72),(R (R Z7822 u64 64) u108 108),Z88⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5031 u39 39) u103 103),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u102 Z1954 102),Z6062,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z6886 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z300,Z4327,Z300,Z300⟩,⟨Z1307,Z5217,Z1307,Z1307⟩,⟨Z2212,Z6288,Z2212,Z2212⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7198 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z509,(R (R Z4628 u39 39) u103 103),Z509,Z509⟩,⟨(R u93 Z1497 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),Z6434,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,(R (R (R Z7438 u16 16) u80 80) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4827 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u102 Z1749 102),Z5688,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2558 113),(R Z6640 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3762,(R Z7524 u108 108),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3847,(R (R Z7581 u92 92) u108 108),(R u1 Z8 1)⟩,⟨(R Z774 u80 80),(R (R (R Z4876 u39 39) u72 72) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1818,(R (R Z5817 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z6723,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z130 65),Z4075,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R (R Z5094 u39 39) u103 103),Z1140,Z1140⟩,⟨(R u56 Z2049 56),Z6120,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z2970 u60 60),Z6956,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z360,(R (R Z4392 u39 39) u103 103),Z360,Z360⟩,⟨(R Z1359 u92 92),Z5263,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2257,(R (R Z6325 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3320,(R (R Z7303 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z547,(R Z4741 u72 72),Z547,Z547⟩,⟨(R Z1552 u126 126),(R (R Z5534 u39 39) u103 103),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2490 49),(R Z6524 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3595,(R (R Z7462 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R Z7710 u92 92),(R u65 Z28 65)⟩,⟨(R u84 Z921 84),Z4936,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1834,Z5980,Z1834,Z1834⟩,⟨(R u113 Z2714 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z183 84),Z4152,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1192,Z5126,Z1192,Z1192⟩,⟨Z2151,(R Z6192 u92 92),Z2151,Z2151⟩,⟨(R Z3022 u60 60),(R (R Z7074 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z459,(R (R Z4483 u39 39) u103 103),Z459,Z459⟩,⟨(R Z1409 u92 92),(R (R Z5423 u39 39) u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2320 109),Z6362,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,(R Z7376 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z567,(R Z4770 u72 72),Z567,Z567⟩,⟨(R u93 Z1591 93),Z5588,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),(R Z6568 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3647,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3992 u72 72),(R (R Z7781 u64 64) u108 108),(R u1 Z45 1)⟩,⟨(R u84 Z970 84),Z5001,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1863,Z6020,Z1863,Z1863⟩,⟨Z2828,Z6857,Z2828,Z2828⟩⟩,⟨⟨(R Z269 u38 38),Z4227,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R Z5171 u39 39) u103 103),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2187,Z6256,Z2187,Z2187⟩,⟨(R u124 Z3080 124),(R (R Z7157 u64 64) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z497,Z4551,Z497,Z497⟩,⟨(R u93 Z1485 93),Z5449,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6408 u92 92),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3454,(R (R Z7414 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4808 u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5642,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6600 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3726,Z7498,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4020 u39 39) u72 72) u103 103),(R (R Z7829 u64 64) u108 108),(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),Z5058,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1962 102),(R Z6074 u108 108),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z314,(R (R Z4338 u39 39) u103 103),Z314,Z314⟩,⟨Z1322,Z5224,Z1322,Z1322⟩,⟨Z2231,(R (R Z6296 u16 16) u80 80),Z2231,Z2231⟩,⟨(R (R Z3234 u61 61) u64 64),Z7202,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z513,(R (R Z4648 u39 39) u103 103),Z513,Z513⟩,⟨(R u29 Z1501 29),Z5488,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),Z6442,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3501,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z696,(R Z4837 u72 72),Z696,Z696⟩,⟨(R u102 Z1755 102),Z5710,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2578 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3767,(R Z7530 u64 64),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R Z7611 u64 64),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4884 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1822,(R (R Z5827 u39 39) u103 103),Z1822,Z1822⟩,⟨Z2628,Z6740,Z2628,Z2628⟩⟩,⟨⟨Z159,(R (R Z4091 u39 39) u103 103),Z159,Z159⟩,⟨(R Z1144 u88 88),Z5103,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨(R u124 Z2986 124),(R Z7008 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u24 Z369 24),Z4422,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1366,Z5272,Z1366,Z1366⟩,⟨(R Z2268 u60 60),(R (R Z6334 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3326,(R Z7309 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z554,(R Z4750 u72 72),Z554,Z554⟩,⟨(R u29 Z1556 29),(R (R Z5543 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2497 49),Z6538,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3615,(R (R Z7466 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R Z7741 u108 108),(R u65 Z32 65)⟩,⟨Z926,(R (R Z4958 u39 39) u103 103),Z926,Z926⟩,⟨Z1838,Z5992,Z1838,Z1838⟩,⟨Z2734,(R Z6805 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),Z4163,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),Z5137,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2158,(R Z6206 u108 108),Z2158,Z2158⟩,⟨(R u124 Z3028 124),(R (R Z7080 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z475,Z4494,Z475,Z475⟩,⟨Z1414,Z5430,Z1414,Z1414⟩,⟨(R u109 Z2324 109),(R Z6374 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3382,(R (R Z7401 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z574,(R Z4774 u72 72),Z574,Z574⟩,⟨(R u93 Z1595 93),Z5601,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2518 113),(R Z6576 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3656,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4002 u72 72),(R Z7795 u64 64),(R u65 Z64 65)⟩,⟨Z980,Z5006,Z980,Z980⟩,⟨(R Z1869 u108 108),Z6030,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6862 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z281,Z4250,Z281,Z281⟩,⟨(R u29 Z1267 29),Z5208,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2193,(R Z6266 u108 108),Z2193,Z2193⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z7189 u16 16) u80 80),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z501,Z4564,Z501,Z501⟩,⟨(R u93 Z1489 93),Z5457,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6416,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3462,(R (R Z7418 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z4815 u72 72),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5657,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z6614,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3735,(R Z7513 u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4026 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z5062,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1967 102),Z6084,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2921 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z340,Z4347,Z340,Z340⟩,⟨Z1330,Z5230,Z1330,Z1330⟩,⟨(R Z2237 u108 108),(R (R (R Z6308 u16 16) u80 80) u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3257,Z7213,Z3257,Z3257⟩⟩,⟨⟨Z524,Z4672,Z524,Z524⟩,⟨(R u29 Z1505 29),Z5502,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2457 u16 16),(R Z6494 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3517,(R (R Z7447 u16 16) u80 80),Z3517,Z3517⟩⟩,⟨⟨(R Z721 u80 80),(R Z4843 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1786 u39 39),(R (R Z5727 u39 39) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2588 49),Z6660,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3774,Z7536,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R (R Z7617 u64 64) u108 108),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4910,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1826,Z5954,Z1826,Z1826⟩,⟨(R u124 Z2668 124),(R (R Z6764 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z165 u20 20),Z4118,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1148,Z5108,Z1148,Z1148⟩,⟨(R u109 Z2115 109),Z6154,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2997 u126 126),(R Z7017 u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z429,(R (R Z4439 u39 39) u103 103),Z429,Z429⟩,⟨Z1380,(R (R Z5291 u39 39) u103 103),Z1380,Z1380⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6344 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3331,Z7314,Z3331,Z3331⟩⟩,⟨⟨Z558,(R Z4755 u72 72),Z558,Z558⟩,⟨(R u29 Z1567 29),(R (R Z5561 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),Z6550,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3632,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3975 u72 72),(R Z7749 u108 108),(R u1 Z37 1)⟩,⟨Z936,(R (R Z4971 u39 39) u103 103),Z936,Z936⟩,⟨Z1847,(R Z6002 u108 108),Z1847,Z1847⟩,⟨(R u102 Z2770 102),(R Z6841 u108 108),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z232 65),Z4196,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1203 24),Z5142,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2171,Z6222,Z2171,Z2171⟩,⟨(R u124 Z3032 124),Z7085,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z483,Z4515,Z483,Z483⟩,⟨(R (R Z1437 u20 20) u60 60),Z5436,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2329,Z6384,Z2329,Z2329⟩,⟨Z3417,(R (R Z7405 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z581,(R Z4783 u72 72),Z581,Z581⟩,⟨(R (R (R Z1653 u80 80) u88 88) u92 92),Z5610,(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,⟨Z2522,Z6584,Z2522,Z2522⟩,⟨Z3703,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4008 u72 72),(R Z7800 u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z1025 84),Z5014,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6046,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u56 Z2841 56),Z6872,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u102 Z291 102),Z4316,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1292 93),Z5212,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2205,Z6276,Z2205,Z2205⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7194 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z505,Z4588,Z505,Z505⟩,⟨(R u93 Z1493 93),(R (R Z5465 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),Z6426,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3488,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4820 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1733 u38 38),(R (R Z5680 u39 39) u103 103),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2554 113),(R Z6628 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3758,(R Z7519 u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4045 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1091,Z5067,Z1091,Z1091⟩,⟨(R u102 Z1972 102),(R Z6100 u64 64),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2934 113),Z6946,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4370,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1350,Z5241,Z1350,Z1350⟩,⟨Z2243,(R (R Z6313 u16 16) u80 80),Z2243,Z2243⟩,⟨(R u124 Z3296 124),(R Z7271 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z536,Z4706,Z536,Z536⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5521,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6502 u92 92),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3575,(R (R Z7453 u16 16) u80 80),Z3575,Z3575⟩⟩,⟨⟨(R Z746 u16 16),(R Z4852 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1799,Z5737,Z1799,Z1799⟩,⟨Z2600,Z6676,Z2600,Z2600⟩,⟨Z3797,(R Z7547 u108 108),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3842,Z7558,(R u1 Z4 1)⟩,⟨(R Z771 u80 80),(R Z4862 u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1814 u103 103),(R (R Z5767 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),(R Z6700 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z127 65),Z4055,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,Z5090,Z1114,Z1114⟩,⟨Z2030,Z6114,Z2030,Z2030⟩,⟨(R u62 Z2953 62),Z6953,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u24 Z356 24),Z4383,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1356 u92 92),Z5258,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2251,(R (R (R Z6321 u16 16) u80 80) u108 108),Z2251,Z2251⟩,⟨Z3317,(R (R Z7299 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z544,(R Z4738 u72 72),Z544,Z544⟩,⟨(R u93 Z1531 93),Z5527,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2485 u80 80),(R Z6516 u92 92),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3585,(R (R Z7459 u16 16) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3876,(R Z7697 u92 92),(R u65 Z25 65)⟩,⟨(R Z906 u20 20),Z4923,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1831,Z5974,Z1831,Z1831⟩,⟨(R u49 Z2687 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u84 Z177 84),Z4130,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1160,Z5116,Z1160,Z1160⟩,⟨Z2133,(R (R Z6176 u16 16) u80 80),Z2133,Z2133⟩,⟨Z3018,(R (R Z7068 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4467,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z5306,Z1406,Z1406⟩,⟨(R u109 Z2317 109),Z6352,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,(R Z7361 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z563,(R Z4761 u72 72),Z563,Z563⟩,⟨(R u93 Z1582 93),Z5576,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),Z6560,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3642,(R (R Z7475 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3984 u72 72),Z7770,(R u1 Z42 1)⟩,⟨(R u84 Z967 84),Z4991,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1856,Z6014,Z1856,Z1856⟩,⟨(R u56 Z2796 56),Z6850,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z258,Z4215,Z258,Z258⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5156,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R Z2184 u108 108),Z6242,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3042,(R Z7145 u108 108),Z3042,Z3042⟩⟩,⟨⟨Z492,(R (R Z4524 u39 39) u103 103),Z492,Z492⟩,⟨(R u29 Z1475 29),(R (R Z5446 u39 39) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2336 45),Z6396,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3434,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z591 u16 16),(R Z4803 u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u92 92),(R (R Z5627 u39 39) u103 103),(R (R (R Z1658 u80 80) u88 88) u92 92),(R (R (R Z1658 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2527 49),Z6594,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3718,(R Z7494 u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4017 u39 39) u72 72) u103 103),(R Z7824 u108 108),(R u1 Z89 1)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z5035 u39 39) u103 103),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u102 Z1956 102),Z6066,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6903,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z302,Z4328,Z302,Z302⟩,⟨Z1316,Z5221,Z1316,Z1316⟩,⟨Z2215,(R Z6290 u64 64),Z2215,Z2215⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7199 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z510,(R (R Z4631 u39 39) u103 103),Z510,Z510⟩,⟨(R u93 Z1498 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2411 109),Z6436,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3496,(R (R (R Z7439 u16 16) u80 80) u92 92),Z3496,Z3496⟩⟩,⟨⟨Z671,(R Z4828 u72 72),Z671,Z671⟩,⟨(R u102 Z1750 102),Z5692,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2575,(R Z6644 u108 108),Z2575,Z2575⟩,⟨Z3763,Z7525,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3848,(R Z7590 u108 108),(R u1 Z11 1)⟩,⟨Z776,(R (R (R Z4877 u39 39) u72 72) u103 103),Z776,Z776⟩,⟨Z1819,(R (R Z5818 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2616 113),Z6729,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z139,Z4079,Z139,Z139⟩,⟨Z1141,Z5095,Z1141,Z1141⟩,⟨(R u56 Z2050 56),(R Z6126 u92 92),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z2975 124),Z6957,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u24 Z363 24),Z4396,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1360,Z5267,Z1360,Z1360⟩,⟨Z2260,(R (R Z6326 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3321,(R (R Z7305 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z548,(R (R (R Z4743 u39 39) u72 72) u103 103),Z548,Z548⟩,⟨Z1553,Z5535,Z1553,Z1553⟩,⟨(R u49 Z2493 49),(R Z6528 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3596,(R (R Z7463 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R (R Z7713 u92 92) u108 108),(R u65 Z29 65)⟩,⟨(R u84 Z922 84),Z4953,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1835,(R Z5986 u92 92),Z1835,Z1835⟩,⟨(R u113 Z2719 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4158 u39 39) u103 103),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1193,Z5127,Z1193,Z1193⟩,⟨Z2152,Z6198,Z2152,Z2152⟩,⟨(R Z3023 u60 60),(R (R (R Z7075 u16 16) u80 80) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z466,(R (R Z4484 u39 39) u103 103),Z466,Z466⟩,⟨(R Z1410 u92 92),Z5424,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2321 109),Z6364,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,(R (R Z7382 u64 64) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z568,(R Z4771 u72 72),Z568,Z568⟩,⟨(R u93 Z1592 93),Z5597,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),Z6570,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3649,(R (R Z7479 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z61,(R Z3994 u72 72),Z7782,Z61⟩,⟨(R u84 Z971 84),Z5002,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1865 u108 108),Z6022,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2831,Z6858,Z2831,Z2831⟩⟩,⟨⟨(R Z270 u38 38),Z4228,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5177,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R Z2188 u108 108),Z6258,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3083 124),(R Z7169 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z498,(R (R Z4559 u39 39) u103 103),Z498,Z498⟩,⟨(R u93 Z1486 93),Z5453,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),Z6410,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3456,(R (R Z7415 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z4812 u72 72),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5653,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6602 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3729,Z7499,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4021 u72 72),(R (R Z7831 u64 64) u108 108),(R u1 Z99 1)⟩,⟨Z1065,Z5059,Z1065,Z1065⟩,⟨(R u102 Z1963 102),(R Z6076 u108 108),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z6936 u16 16) u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z321,(R (R Z4340 u39 39) u103 103),Z321,Z321⟩,⟨Z1323,(R (R Z5227 u39 39) u103 103),Z1323,Z1323⟩,⟨Z2232,(R (R Z6298 u16 16) u80 80),Z2232,Z2232⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7204 u92 92),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z518,Z4651,Z518,Z518⟩,⟨(R u29 Z1502 29),Z5489,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),Z6444,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3503,(R (R Z7444 u16 16) u80 80),Z3503,Z3503⟩⟩,⟨⟨(R Z718 u80 80),(R Z4838 u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u102 Z1756 102),Z5711,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2579 49),Z6654,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3769,(R Z7532 u108 108),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3855,(R Z7613 u108 108),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4888 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1823,(R (R Z5831 u39 39) u103 103),Z1823,Z1823⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6747 u64 64),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z4092 u39 39) u103 103),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1145 u88 88),Z5104,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2084 45),(R Z6142 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2987 124),(R Z7009 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u24 Z372 24),Z4427,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1368,Z5276,Z1368,Z1368⟩,⟨(R u45 Z2297 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3327,Z7310,Z3327,Z3327⟩⟩,⟨⟨Z555,(R Z4751 u72 72),Z555,Z555⟩,⟨(R u29 Z1557 29),Z5546,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2500 49),(R Z6542 u108 108),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3618,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,Z7742,(R u65 Z34 65)⟩,⟨Z927,Z4959,Z927,Z927⟩,⟨Z1840,Z5994,Z1840,Z1840⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z6817 u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u1 Z207 1),Z4167,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1198 u88 88),Z5138,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2159,(R Z6208 u108 108),Z2159,Z2159⟩,⟨(R u124 Z3029 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z477,Z4510,Z477,Z477⟩,⟨Z1416,Z5432,Z1416,Z1416⟩,⟨(R u109 Z2325 109),(R Z6376 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3385,(R (R Z7402 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z575,(R (R (R Z4776 u39 39) u72 72) u103 103),Z575,Z575⟩,⟨Z1604,Z5602,Z1604,Z1604⟩,⟨(R u113 Z2519 113),Z6578,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3665,(R (R Z7484 u16 16) u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4003 u72 72),(R Z7797 u108 108),(R u65 Z65 65)⟩,⟨Z988,Z5007,Z988,Z988⟩,⟨(R Z1870 u108 108),Z6034,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6863 u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u102 Z282 102),Z4251,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u93 Z1281 93),Z5209,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,(R Z6268 u108 108),Z2197,Z2197⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z502,Z4567,Z502,Z502⟩,⟨(R u93 Z1490 93),Z5458,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z6418,Z2382,Z2382⟩,⟨Z3463,(R (R Z7419 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4816 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5662,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z6616,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3739,(R (R Z7515 u92 92) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4027 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),Z5063,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1968 102),Z6086,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2927 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z343,Z4350,Z343,Z343⟩,⟨Z1341,Z5234,Z1341,Z1341⟩,⟨(R Z2238 u108 108),(R (R Z6309 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3260,(R Z7240 u92 92),Z3260,Z3260⟩⟩,⟨⟨Z525,Z4690,Z525,Z525⟩,⟨(R u29 Z1506 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6496 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3524,(R (R Z7450 u16 16) u80 80),Z3524,Z3524⟩⟩,⟨⟨Z722,(R Z4848 u72 72),Z722,Z722⟩,⟨(R Z1787 u39 39),(R (R Z5731 u39 39) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2589 49),Z6662,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3787,Z7537,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R Z7626 u64 64),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4911,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1827,Z5958,Z1827,Z1827⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6771,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z166 u20 20),Z4119,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u24 Z1149 24),Z5109,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2116 109),Z6156,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2999,(R (R Z7021 u64 64) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z434 65),Z4443,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,Z5292,Z1383,Z1383⟩,⟨(R u109 Z2313 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,Z7317,Z3337,Z3337⟩⟩,⟨⟨Z559,(R Z4756 u72 72),Z559,Z559⟩,⟨(R u29 Z1568 29),(R (R Z5565 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),Z6552,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3633,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3976 u72 72),(R Z7751 u108 108),(R u1 Z38 1)⟩,⟨(R Z957 u20 20),Z4973,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1848,(R Z6004 u108 108),Z1848,Z1848⟩,⟨(R u102 Z2779 102),Z6842,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u65 Z233 65),Z4198,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1204 24),Z5147,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2179,Z6224,Z2179,Z2179⟩,⟨(R u124 Z3033 124),Z7086,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z486,Z4516,Z486,Z486⟩,⟨(R (R Z1439 u20 20) u60 60),Z5437,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2330 45),Z6386,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3418,(R (R Z7406 u16 16) u80 80),Z3418,Z3418⟩⟩,⟨⟨Z585,(R Z4799 u72 72),Z585,Z585⟩,⟨(R (R Z1654 u88 88) u92 92),Z5611,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2523 49),Z6586,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3707,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4009 u72 72),(R (R Z7802 u64 64) u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z1031 84),Z5020,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1917 109),Z6048,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2843 56),(R Z6877 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u102 Z292 102),Z4318,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1293 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,Z6278,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z506,(R (R Z4623 u39 39) u103 103),Z506,Z506⟩,⟨(R u93 Z1494 93),Z5467,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2394 45),Z6428,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3489,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4821 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1735 u38 38),(R (R Z5681 u39 39) u103 103),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2555 113),(R Z6630 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3759,(R Z7520 u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4046 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z5068,Z1095,Z1095⟩,⟨(R u102 Z1973 102),Z6102,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2939 113),(R Z6948 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4374,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1352,Z5246,Z1352,Z1352⟩,⟨Z2244,(R (R Z6314 u16 16) u80 80),Z2244,Z2244⟩,⟨(R u124 Z3297 124),(R (R Z7277 u64 64) u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z539,(R Z4733 u72 72),Z539,Z539⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5522,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2469,(R Z6504 u92 92),Z2469,Z2469⟩,⟨Z3578,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3578,Z3578⟩⟩,⟨⟨(R Z747 u16 16),(R Z4854 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1800,Z5738,Z1800,Z1800⟩,⟨(R u113 Z2602 113),Z6680,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3799,(R Z7548 u108 108),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3843,Z7559,(R u1 Z5 1)⟩,⟨(R Z772 u80 80),(R Z4863 u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1815,Z5768,Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R Z6708 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z128 65),Z4063,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,Z5091,Z1128,Z1128⟩,⟨(R u56 Z2047 56),Z6116,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 Z2964 62),Z6954,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z357,Z4384,Z357,Z357⟩,⟨(R Z1357 u92 92),(R (R Z5260 u39 39) u103 103),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2253,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2253,Z2253⟩,⟨Z3318,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z545,(R Z4739 u72 72),Z545,Z545⟩,⟨(R u93 Z1532 93),Z5531,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6518 u92 92),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3589,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,(R (R Z7705 u92 92) u108 108),(R u65 Z26 65)⟩,⟨(R Z907 u20 20),Z4926,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1832,Z5976,Z1832,Z1832⟩,⟨(R u49 Z2688 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4134,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1167,Z5117,Z1167,Z1167⟩,⟨Z2136,Z6180,Z2136,Z2136⟩,⟨(R Z3020 u60 60),(R (R Z7069 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4475,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1407 u92 92),Z5418,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2318 109),(R Z6358 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,(R Z7369 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z564,(R Z4767 u72 72),Z564,Z564⟩,⟨(R u93 Z1583 93),Z5580,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),Z6564,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3644,(R (R Z7476 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3990 u72 72),(R Z7775 u64 64),(R u1 Z43 1)⟩,⟨(R u84 Z968 84),Z4995,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1857,Z6016,Z1857,Z1857⟩,⟨Z2802,(R Z6855 u64 64),Z2802,Z2802⟩⟩,⟨⟨Z261,(R (R Z4223 u39 39) u103 103),Z261,Z261⟩,⟨(R u24 Z1215 24),(R (R Z5165 u39 39) u103 103),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z2185 u108 108),(R Z6252 u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3051,Z7146,Z3051,Z3051⟩⟩,⟨⟨Z495,Z4527,Z495,Z495⟩,⟨(R (R u29 Z1483 29) u61 61),Z5447,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6398 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3451,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z593,(R (R (R Z4805 u39 39) u72 72) u103 103),Z593,Z593⟩,⟨Z1659,(R (R Z5631 u39 39) u103 103),Z1659,Z1659⟩,⟨(R u49 Z2528 49),Z6596,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3722,Z7495,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4018 u39 39) u72 72) u103 103),(R (R Z7826 u64 64) u108 108),(R u1 Z90 1)⟩,⟨(R (R (R u84 Z1040 84) u88 88) u92 92),Z5041,(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R u84 Z1040 84) u88 88) u92 92)⟩,⟨(R u102 Z1957 102),Z6068,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u56 Z2852 56),(R Z6931 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z305,Z4331,Z305,Z305⟩,⟨Z1317,Z5222,Z1317,Z1317⟩,⟨Z2229,(R Z6292 u64 64),Z2229,Z2229⟩,⟨Z3211,(R (R Z7200 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z511,(R (R Z4632 u39 39) u103 103),Z511,Z511⟩,⟨(R u93 Z1499 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2412 109),Z6438,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3498,(R (R (R Z7440 u16 16) u80 80) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4830 u39 39) u72 72) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u102 Z1751 102),Z5701,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2576 49),(R Z6648 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3764,Z7528,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3850,(R Z7596 u64 64),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4878 u39 39) u72 72) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1820,(R (R Z5822 u39 39) u103 103),Z1820,Z1820⟩,⟨(R u113 Z2617 113),(R Z6730 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z141,Z4083,Z141,Z141⟩,⟨(R Z1142 u88 88),Z5096,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u102 Z2067 102),Z6130,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u124 Z2976 124),(R Z6958 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u24 Z365 24),Z4402,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1362,(R (R Z5269 u39 39) u103 103),Z1362,Z1362⟩,⟨(R Z2265 u60 60),(R (R Z6328 u16 16) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3323,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z550,(R Z4744 u72 72),Z550,Z550⟩,⟨(R u29 Z1554 29),Z5537,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2494 49),Z6534,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3613,(R (R Z7464 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R (R Z7714 u92 92) u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z923 84),Z4954,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1836,(R Z5988 u92 92),Z1836,Z1836⟩,⟨(R u113 Z2720 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4159 u39 39) u103 103),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1195 u88 88),(R (R Z5130 u39 39) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2156,Z6200,Z2156,Z2156⟩,⟨(R Z3024 u60 60),(R (R Z7076 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z471,Z4487,Z471,Z471⟩,⟨(R Z1411 u92 92),Z5425,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2322 109),Z6366,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3378,(R (R Z7398 u16 16) u80 80),Z3378,Z3378⟩⟩,⟨⟨Z569,(R Z4772 u72 72),Z569,Z569⟩,⟨(R u93 Z1593 93),Z5598,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),Z6572,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3651,(R (R Z7480 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3996 u72 72),Z7783,(R u65 Z62 65)⟩,⟨(R u84 Z972 84),(R (R Z5004 u39 39) u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1866 u108 108),(R Z6026 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6859,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z271 u38 38),Z4231,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1254,Z5182,Z1254,Z1254⟩,⟨Z2189,Z6260,Z2189,Z2189⟩,⟨(R u124 Z3089 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z499,(R (R Z4560 u39 39) u103 103),Z499,Z499⟩,⟨(R u93 Z1487 93),Z5454,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6412,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3458,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4813 u72 72),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5655 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6604 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3732,(R Z7500 u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4023 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),Z5060,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1964 102),Z6078,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u49 Z2895 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z322 u39 39),Z4341,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1327,Z5228,Z1327,Z1327⟩,⟨Z2235,(R (R Z6300 u16 16) u80 80),Z2235,Z2235⟩,⟨(R Z3237 u61 61),Z7206,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z519,Z4656,Z519,Z519⟩,⟨(R u29 Z1503 29),Z5493,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,(R Z6446 u64 64),Z2435,Z2435⟩,⟨Z3505,(R (R Z7445 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4841 u39 39) u72 72) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1762,(R (R Z5725 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2586 49),Z6656,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3771,Z7533,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3857,(R Z7615 u108 108),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4897 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1824,Z5842,Z1824,Z1824⟩,⟨(R u124 Z2662 124),(R (R Z6749 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z163,Z4095,Z163,Z163⟩,⟨Z1146,Z5105,Z1146,Z1146⟩,⟨Z2107,Z6146,Z2107,Z2107⟩,⟨(R u124 Z2988 124),Z7010,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z406,Z4431,Z406,Z406⟩,⟨Z1369,(R (R Z5285 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u45 Z2298 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3328,Z7311,Z3328,Z3328⟩⟩,⟨⟨Z556,(R Z4753 u72 72),Z556,Z556⟩,⟨(R u29 Z1565 29),(R (R Z5559 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2502 49),(R Z6544 u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3619,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,(R Z3973 u72 72),(R Z7747 u64 64),Z35⟩,⟨Z929,Z4965,Z929,Z929⟩,⟨Z1844,Z5996,Z1844,Z1844⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z6838 u64 64) u92 92),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z4188,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),(R (R Z5140 u39 39) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2161,Z6216,Z2161,Z2161⟩,⟨(R u124 Z3030 124),Z7082,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z478,Z4511,Z478,Z478⟩,⟨Z1419,Z5433,Z1419,Z1419⟩,⟨(R u109 Z2326 109),Z6378,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3408,(R (R Z7403 u16 16) u80 80),Z3408,Z3408⟩⟩,⟨⟨Z579,(R Z4777 u72 72),Z579,Z579⟩,⟨Z1606,Z5607,Z1606,Z1606⟩,⟨(R u113 Z2520 113),Z6580,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3668,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4006 u72 72),(R Z7798 u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z1018 84),Z5011,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6038,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6865 u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u102 Z283 102),Z4313,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u93 Z1286 93),Z5210,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,Z6270,Z2198,Z2198⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R Z7192 u16 16) u80 80),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z503,Z4568,Z503,Z503⟩,⟨(R u93 Z1491 93),Z5459,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),Z6420,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3465,(R (R Z7421 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4818 u39 39) u72 72) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5664 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6624,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3741,(R Z7516 u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4030 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R (R Z5065 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1969 102),Z6094,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2928 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4366,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1342,Z5237,Z1342,Z1342⟩,⟨(R Z2239 u108 108),(R (R Z6310 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3261,(R Z7265 u108 108),Z3261,Z3261⟩⟩,⟨⟨Z530,Z4691,Z530,Z530⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5514,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6498 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3564,(R (R Z7451 u16 16) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z724,(R Z4849 u72 72),Z724,Z724⟩,⟨(R Z1788 u39 39),Z5732,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2590 49),Z6666,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3793,(R Z7538 u64 64),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R Z7631 u64 64),(R u65 Z22 65)⟩,⟨Z883,(R (R Z4913 u39 39) u103 103),Z883,Z883⟩,⟨Z1828,Z5962,Z1828,Z1828⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z6778 u64 64),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z167 u20 20),Z4120,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u24 Z1154 24),Z5110,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2121 109),(R Z6166 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3011,(R Z7030 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z440 65),Z4447,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,Z5293,Z1400,Z1400⟩,⟨(R u109 Z2314 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,Z7318,Z3339,Z3339⟩⟩,⟨⟨Z560,(R Z4757 u72 72),Z560,Z560⟩,⟨(R u29 Z1569 29),Z5567,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2507 113),Z6554,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3635,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3978 u72 72),(R (R Z7753 u64 64) u108 108),(R u1 Z39 1)⟩,⟨(R Z958 u20 20),Z4980,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1850,Z6006,Z1850,Z1850⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6847 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z244,Z4203,Z244,Z244⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z5149 u39 39) u103 103),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2180,Z6228,Z2180,Z2180⟩,⟨(R u124 Z3034 124),(R Z7088 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z488,(R (R Z4521 u39 39) u103 103),Z488,Z488⟩,⟨(R u29 Z1468 29),Z5438,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6388,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3422,(R (R Z7407 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z587 u16 16),(R Z4800 u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5616,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2524 49),Z6588,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3708,(R Z7490 u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4010 u72 72),Z7806,(R u65 Z70 65)⟩,⟨(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R Z5029 u39 39) u103 103),(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨(R u102 Z1951 102),Z6050,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6880 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u102 Z293 102),Z4322,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1299 93),Z5215,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2210,Z6280,Z2210,Z2210⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7196 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z507,(R (R Z4624 u39 39) u103 103),Z507,Z507⟩,⟨(R u93 Z1495 93),Z5468,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),Z6430,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3491,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4825 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1736,(R (R Z5686 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2556 113),(R Z6632 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3760,(R (R Z7521 u64 64) u92 92),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4048 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1107 24),Z5072,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u102 Z1974 102),Z6106,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2942,Z6949,Z2942,Z2942⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4378,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1353,Z5247,Z1353,Z1353⟩,⟨Z2246,(R (R Z6316 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3300,(R (R Z7293 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z541,(R Z4734 u72 72),Z541,Z541⟩,⟨(R u93 Z1527 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2475,(R (R Z6506 u92 92) u108 108),Z2475,Z2475⟩,⟨Z3579,(R (R Z7455 u16 16) u80 80),Z3579,Z3579⟩⟩,⟨⟨(R Z748 u16 16),(R Z4858 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1811,(R (R Z5761 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u113 Z2603 113),(R Z6688 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3823,(R Z7549 u108 108),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3845,(R Z7560 u64 64),(R u1 Z7 1)⟩,⟨(R Z773 u80 80),(R Z4867 u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1817 u103 103),Z5782,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z129 65),Z4071,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1139,Z5092,Z1139,Z1139⟩,⟨Z2048,Z6118,Z2048,Z2048⟩,⟨(R u62 Z2965 62),Z6955,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4390 u39 39) u103 103),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1358,Z5261,Z1358,Z1358⟩,⟨Z2255,(R (R (R Z6324 u16 16) u80 80) u108 108),Z2255,Z2255⟩,⟨Z3319,(R (R Z7301 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z546,(R Z4740 u72 72),Z546,Z546⟩,⟨(R u93 Z1534 93),Z5532,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6520 u92 92),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3591,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,(R Z7707 u92 92),(R u65 Z27 65)⟩,⟨(R u84 Z920 84),(R (R Z4929 u39 39) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1833,Z5978,Z1833,Z1833⟩,⟨(R u113 Z2708 113),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z182,Z4148,Z182,Z182⟩,⟨Z1190,(R (R Z5119 u39 39) u103 103),Z1190,Z1190⟩,⟨Z2150,Z6184,Z2150,Z2150⟩,⟨(R Z3021 u60 60),(R (R Z7072 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z455,Z4476,Z455,Z455⟩,⟨(R Z1408 u92 92),Z5419,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2319 109),(R Z6360 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3372,Z7371,Z3372,Z3372⟩⟩,⟨⟨Z565,(R Z4769 u72 72),Z565,Z565⟩,⟨(R u93 Z1590 93),Z5587,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),(R Z6566 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3645,(R (R Z7477 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3991 u72 72),(R Z7776 u108 108),(R u1 Z44 1)⟩,⟨(R u84 Z969 84),Z4996,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1860,Z6018,Z1860,Z1860⟩,⟨Z2805,(R Z6856 u108 108),Z2805,Z2805⟩⟩,⟨⟨Z264,(R (R Z4224 u39 39) u103 103),Z264,Z264⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z5166 u39 39) u103 103),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z2186 u108 108),Z6254,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3079 124),Z7150,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z496,Z4531,Z496,Z496⟩,⟨(R u93 Z1484 93),Z5448,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),(R Z6400 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3452,(R (R Z7413 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4806 u72 72),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5632,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6598 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3724,Z7496,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4019 u39 39) u72 72) u103 103),(R Z7828 u108 108),(R u1 Z91 1)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),Z5046,(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨(R u102 Z1961 102),Z6070,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z6932 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z308,Z4332,Z308,Z308⟩,⟨Z1321,Z5223,Z1321,Z1321⟩,⟨Z2230,(R (R Z6294 u16 16) u80 80),Z2230,Z2230⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4647 u39 39) u103 103),Z512,Z512⟩,⟨Z1500,(R (R Z5487 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2420 109),Z6440,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3500,(R (R (R Z7442 u16 16) u80 80) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R Z695 u16 16),(R Z4831 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1753,(R (R Z5709 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u49 Z2577 49),(R (R Z6650 u64 64) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3765,Z7529,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3852,(R Z7604 u64 64),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4882 u39 39) u72 72) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1821,(R (R Z5823 u39 39) u103 103),Z1821,Z1821⟩,⟨Z2626,(R (R Z6733 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z148,Z4084,Z148,Z148⟩,⟨(R Z1143 u88 88),Z5101,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6134,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2982,(R Z6970 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z366,Z4418,Z366,Z366⟩,⟨Z1365,Z5271,Z1365,Z1365⟩,⟨(R Z2266 u60 60),(R (R Z6330 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3325,Z7307,Z3325,Z3325⟩⟩,⟨⟨Z551,(R Z4745 u72 72),Z551,Z551⟩,⟨(R u29 Z1555 29),Z5541,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2496 49),Z6536,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3614,(R (R Z7465 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R Z7740 u64 64),(R u65 Z31 65)⟩,⟨(R u84 Z924 84),Z4955,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1837,Z5990,Z1837,Z1837⟩,⟨Z2731,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z194,(R (R Z4160 u39 39) u103 103),Z194,Z194⟩,⟨(R Z1196 u88 88),Z5131,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2157,Z6202,Z2157,Z2157⟩,⟨(R u124 Z3026 124),(R (R Z7078 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z472,Z4491,Z472,Z472⟩,⟨Z1412,Z5426,Z1412,Z1412⟩,⟨(R u109 Z2323 109),Z6368,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3380,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z573,(R Z4773 u72 72),Z573,Z573⟩,⟨(R u93 Z1594 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),(R Z6574 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3652,(R (R Z7481 u16 16) u80 80),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3998 u72 72),Z7787,(R u65 Z63 65)⟩,⟨Z979,Z5005,Z979,Z979⟩,⟨(R Z1868 u108 108),(R Z6028 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2835 u120 120),Z6861,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z273 u38 38),Z4234,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u29 Z1255 29),Z5186,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2191,Z6262,Z2191,Z2191⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z7188 u16 16) u80 80),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z500,Z4563,Z500,Z500⟩,⟨(R u93 Z1488 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),Z6414,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3460,(R (R Z7417 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z4814 u72 72),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5656,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z6606,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3733,(R Z7512 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4024 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),Z5061,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1966 102),Z6082,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2916 u61 61),(R (R (R Z6939 u16 16) u80 80) u108 108),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z323 u39 39),Z4343,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1328,Z5229,Z1328,Z1328⟩,⟨(R Z2236 u108 108),(R (R (R Z6306 u16 16) u80 80) u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3242,Z7209,Z3242,Z3242⟩⟩,⟨⟨Z522,Z4671,Z522,Z522⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5498,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2456 u64 64),(R Z6448 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3506,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R Z720 u80 80),(R Z4842 u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1765,(R (R Z5726 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6658,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3773,Z7534,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R Z7616 u108 108),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4906,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1825,Z5856,Z1825,Z1825⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6763 u64 64),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z164 u20 20),Z4099,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1147 u88 88),(R (R Z5107 u39 39) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2110 109),Z6150,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2992,Z7014,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z408 1),Z4432,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R (R Z5286 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u45 Z2302 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3329,(R Z7313 u108 108),Z3329,Z3329⟩⟩,⟨⟨Z557,(R Z4754 u72 72),Z557,Z557⟩,⟨(R u29 Z1566 29),(R (R Z5560 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2504 49),Z6546,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3620,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3974 u72 72),(R Z7748 u108 108),(R u1 Z36 1)⟩,⟨Z934,Z4968,Z934,Z934⟩,⟨Z1845,Z5998,Z1845,Z1845⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6840,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4194,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,Z5141,Z1200,Z1200⟩,⟨Z2170,Z6218,Z2170,Z2170⟩,⟨(R u124 Z3031 124),(R Z7084 u92 92),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z481,Z4512,Z481,Z481⟩,⟨Z1425,(R (R Z5435 u39 39) u103 103),Z1425,Z1425⟩,⟨(R u109 Z2328 109),Z6382,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3413,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z580,(R Z4779 u72 72),Z580,Z580⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5609 u39 39) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z6582,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3670,(R (R Z7486 u16 16) u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4007 u72 72),(R Z7799 u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z1019 84),(R (R Z5013 u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z6042 u16 16) u80 80),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R Z2839 u103 103),(R (R Z6868 u64 64) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z290,Z4314,Z290,Z290⟩,⟨(R u93 Z1287 93),Z5211,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,Z6272,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7193 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z504,Z4587,Z504,Z504⟩,⟨(R u93 Z1492 93),Z5463,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),(R Z6424 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3467,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4819 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1712,Z5671,Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R Z6626 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3756,(R Z7517 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4032 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1088 93),Z5066,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u102 Z1971 102),(R Z6098 u64 64),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u113 Z2933 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4368,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1343,(R (R Z5239 u39 39) u103 103),Z1343,Z1343⟩,⟨(R Z2240 u108 108),(R (R Z6312 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3263,Z7267,Z3263,Z3263⟩⟩,⟨⟨Z531,Z4692,Z531,Z531⟩,⟨(R u29 Z1508 29),Z5515,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6500 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3566,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4851 u39 39) u72 72) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1789,Z5733,Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z6668,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3794,(R Z7546 u108 108),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R (R Z7690 u92 92) u108 108),(R u65 Z23 65)⟩,⟨(R Z904 u20 20),Z4914,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1829,(R (R Z5970 u16 16) u80 80),Z1829,Z1829⟩,⟨Z2681,(R (R (R Z6782 u16 16) u80 80) u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u84 Z175 84),Z4123,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u24 Z1155 24),Z5114,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2122 109),(R Z6168 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3012,(R Z7035 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z441 65),Z4450,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,Z5297,Z1402,Z1402⟩,⟨(R u109 Z2315 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,(R Z7319 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z561,(R Z4758 u72 72),Z561,Z561⟩,⟨(R u93 Z1580 93),Z5571,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z6556,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3639,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3980 u72 72),(R Z7767 u64 64),(R u1 Z40 1)⟩,⟨(R Z959 u20 20),Z4981,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1851,Z6008,Z1851,Z1851⟩,⟨Z2787,Z6848,Z2787,Z2787⟩⟩,⟨⟨Z247,Z4207,Z247,Z247⟩,⟨(R u24 Z1209 24),Z5150,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2182,(R (R Z6236 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u124 Z3035 124),(R Z7106 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z489,(R (R Z4522 u39 39) u103 103),Z489,Z489⟩,⟨(R u29 Z1471 29),Z5442,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2333 45),Z6390,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3427,(R (R Z7408 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z588 u16 16),(R Z4801 u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5625 u39 39) u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z6590,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3710,Z7491,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4011 u72 72),(R Z7816 u64 64),(R u65 Z71 65)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R Z5030 u39 39) u103 103),(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,⟨(R u102 Z1953 102),(R Z6058 u92 92),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u56 Z2846 56),(R Z6882 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z294 u72 72),Z4326,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1304,Z5216,Z1304,Z1304⟩,⟨Z2211,Z6284,Z2211,Z2211⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7197 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z508,(R (R Z4627 u39 39) u103 103),Z508,Z508⟩,⟨(R u93 Z1496 93),Z5472,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2398 45),Z6432,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3493,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4826 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1737 u38 38),Z5687,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2557 113),(R Z6636 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3761,Z7522,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4051,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1108 24),Z5088,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u102 Z1975 102),Z6108,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2946,Z6950,Z2946,Z2946⟩⟩,⟨⟨(R Z352 u103 103),Z4381,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1354 u92 92),(R (R Z5250 u39 39) u103 103),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2247,(R (R Z6318 u16 16) u80 80),Z2247,Z2247⟩,⟨(R u124 Z3309 124),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z542,(R Z4736 u72 72),Z542,Z542⟩,⟨(R u93 Z1528 93),Z5525,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6508 u92 92) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3581,(R (R Z7457 u16 16) u80 80),Z3581,Z3581⟩⟩,⟨⟨Z767,(R (R (R Z4860 u39 39) u72 72) u103 103),Z767,Z767⟩,⟨(R Z1812 u103 103),(R (R Z5762 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),Z6692,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3830,(R Z7550 u108 108),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29856 ok29856)
