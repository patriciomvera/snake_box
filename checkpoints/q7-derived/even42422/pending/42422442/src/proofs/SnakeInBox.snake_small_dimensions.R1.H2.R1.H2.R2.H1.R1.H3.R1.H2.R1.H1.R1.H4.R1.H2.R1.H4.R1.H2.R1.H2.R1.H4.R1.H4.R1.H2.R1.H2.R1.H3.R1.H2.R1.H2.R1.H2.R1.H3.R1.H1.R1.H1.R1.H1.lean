import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s37985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 8560117993903508357140) (lf 57349)) (node (lf 128105521160329) (lf 864783491727163408) (lf 9002947965552190685254) (lf 128105521160329)) (node (lf 1646665) (lf 7379562419573154644020) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 1130531063107223622) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740061023700435124228) (lf 3359091) (lf 1107999865461932054) (lf 9740061023700435124228)) (node (lf 1482805) (lf 6641584558137745408030) (lf 1482805) (lf 1482805)) (node (lf 936861435992506508) (lf 9371900858127027437632) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1957999) (lf 17180983304) (lf 1957999) (lf 1957999))) (node (node (lf 1225023080250834952) (lf 864780749256523806) (lf 135251071254566) (lf 1225023080250834952)) (node (lf 106115288703145) (lf 8264925063722461151272) (lf 106115288703145) (lf 106115288703145)) (node (lf 9003002017000365523092) (lf 936833943771676680) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805995245751) (lf 7231952416195958210572) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 55528894308389) (lf 918841539252813888) (lf 16509747288) (lf 55528894308389)) (node (lf 17114325175) (lf 109962706092076) (lf 17114325175) (lf 17114325175)) (node (lf 16980386013) (lf 1130537657895387172) (lf 16980386013) (lf 16980386013)) (node (lf 3482023) (lf 134149948997646) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3260743) (lf 1071938082557329428) (lf 1204363)) (node (lf 15772016811) (lf 11543085072) (lf 1071971067906162768) (lf 15772016811)) (node (lf 57729259970569) (lf 8265096207105371308084) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 16845209688) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476770955) (lf 3539325) (lf 747687704002871332) (lf 11476770955)) (node (lf 103916265447589) (lf 6715398556030482104350) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712209) (lf 9371900862525073948744) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 8560181037701221892104) (lf 16040927441) (lf 16040927441))) (node (node (lf 12147925139) (lf 864783498371137576) (lf 1153030367398641702) (lf 12147925139)) (node (lf 1548443) (lf 9298023796645367906344) (lf 1548443) (lf 1548443)) (node (lf 135254830145746) (lf 1130511268005314572) (lf 135254830145746) (lf 135254830145746)) (node (lf 2089211) (lf 936825695555420172) (lf 2089211) (lf 2089211))) (node (node (lf 6641602578041397330052) (lf 13423108168) (lf 882806689282687032) (lf 6641602578041397330052)) (node (lf 17248559289) (lf 9298167914032467279916) (lf 17248559289) (lf 17248559289)) (node (lf 15101321431) (lf 13154607172) (lf 15101321431) (lf 15101321431)) (node (lf 3211543) (lf 936826793724870670) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9463472261) (lf 3211609) (lf 11140382742) (lf 9463472261)) (node (lf 103365704188044) (lf 1135006070465789968) (lf 140753998102616) (lf 103365704188044)) (node (lf 128107132035209) (lf 109963377180726) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781959) (lf 1152998479547695112) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835723) (lf 107214061027344) (lf 7231952429390097743908) (lf 112711552835723)) (node (lf 31339772698647) (lf 7527136360068471586846) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329734856) (lf 9371909871923351961676) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880275) (lf 1071931485487726600) (lf 16577880275) (lf 16577880275))) (node (node (lf 1515657) (lf 918841537910636588) (lf 108863999754296) (lf 1515657)) (node (lf 532541) (lf 9298113868637915480104) (lf 532541) (lf 532541)) (node (lf 1007709) (lf 10403086356) (lf 1007709) (lf 1007709)) (node (lf 14093884496544902398014) (lf 8559955861018387841038) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100616656707719) (lf 1135023665269669972) (lf 1098979471933505592) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 9371765740242601426990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321425) (lf 16846340214) (lf 15101321425) (lf 15101321425)) (node (lf 3178789) (lf 936830091722407956) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543626759) (lf 3195235) (lf 882806686598234134) (lf 1543626759)) (node (lf 1071961176664260774) (lf 13422362640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551710789) (lf 7822320312737077985344) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108474212521) (lf 9002749773083725561864) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96217938911371) (lf 286736) (lf 1044925280483475492) (lf 96217938911371)) (node (lf 1107989974287311026) (lf 117658348077086) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 64327403610181) (lf 138552827412566) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513980628) (lf 76971719704588) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 999903581552459918) (lf 11678277678) (lf 114362497499206) (lf 999903581552459918)) (node (lf 4362592311) (lf 7822230229749414133804) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 138001057775638) (lf 2056395) (lf 2056395)) (node (lf 141304358772929) (lf 738668410120208398) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 57727112241161) (lf 16913031292) (lf 936856481880997956) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 8265096203806836424750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 936856485035114564) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 7674593213570546450452) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548871) (lf 3473729) (lf 1153029266679037972) (lf 548871)) (node (lf 8560118005452542083208) (lf 963862685005709328) (lf 108858899628102) (lf 8560118005452542083208)) (node (lf 40136939708425) (lf 105565196386356) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 140750777180230) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205152083120300038) (lf 3162487) (lf 130849266401302) (lf 9740205152083120300038)) (node (lf 31339638464533) (lf 8264898036627138740254) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449747531) (lf 9298167925027583557696) (lf 7449747531) (lf 7449747531)) (node (lf 69826438291503) (lf 828737105475076104) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5570207763) (lf 1008913529518686238) (lf 7674674288259443916838) (lf 5570207763)) (node (lf 864792845495992488) (lf 7822230227550390878248) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 65426915254343) (lf 137997836812296) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805189939383) (lf 1153022669072302092) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88255274414891845003001860) (lf 1008911876090257472) (lf 17181769832) (lf 88255274414891845003001860)) (node (lf 9371810785588483047582) (lf 8265060173910305767468) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1135030266232471756) (lf 16845684774) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3178761) (lf 7674674275065304383502) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 9003056024455457079316) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 864786790262095888) (lf 9003056057440805912656) (lf 59926403964965)) (node (lf 57730333745161) (lf 123157382692916) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 17181925464) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624500363) (lf 3441023) (lf 1153012775078117412) (lf 13624500363)) (node (lf 103915996881045) (lf 9297942726354516951070) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223433) (lf 9371909869724328706120) (lf 6510223433) (lf 6510223433)) (node (lf 17181819112) (lf 8560226073697495678984) (lf 17181819112) (lf 17181819112))) (node (node (lf 14295670933) (lf 954870334661230632) (lf 1153035864956862502) (lf 14295670933)) (node (lf 1564827) (lf 7896107275837910876200) (lf 1564827) (lf 1564827)) (node (lf 53332287348821) (lf 85221547114508) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675216444) (lf 1044912086343942156) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412526040113556504708) (lf 1144024269602144328) (lf 891813887195267128) (lf 8412526040113556504708)) (node (lf 581699) (lf 9372080991117006307372) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 13959913552) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 1044913185855569934) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 1044926379994693654) (lf 10000375941)) (node (lf 61026049777679) (lf 918834384642424848) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 9371864823832450269238) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1908841) (lf 6789041405042750504968) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 105557613084688) (lf 828752498637864996) (lf 918828891447050372)) (node (lf 65424633258007) (lf 105563719991326) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839151123) (lf 138552156323916) (lf 5839151123) (lf 5839151123)) (node (lf 2007157) (lf 1153056753664835592) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 1008913530458210348) (lf 12348915768) (lf 1269899)) (node (lf 8389107765) (lf 9298167911833444024360) (lf 8389107765) (lf 8389107765)) (node (lf 1827037) (lf 1130512368053829652) (lf 1827037) (lf 1827037)) (node (lf 141304358887647) (lf 747675606019391502) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 127005338427527) (lf 14362001475) (lf 9003056044246666379320) (lf 127005338427527)) (node (lf 112713432342661) (lf 8265006131814288850990) (lf 112713432342661) (lf 112713432342661)) (node (lf 17248821457) (lf 1130512370469748792) (lf 17248821457) (lf 17248821457)) (node (lf 3309861) (lf 1098959680723664916) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 1098979471933243414) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 13690830864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 9298059838636526469184) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 747672310840082440) (lf 7315742763) (lf 7315742763))) (node (node (lf 95667109314694) (lf 138549404860432) (lf 140748494929956) (lf 95667109314694)) (node (lf 1515577) (lf 9298167906335885885470) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632900) (lf 9372081019704308629600) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298262528114529304756) (lf 7231871351402665394188) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15033958558) (lf 1008905283517022260) (lf 134153707094086) (lf 15033958558)) (node (lf 4228309039) (lf 9297969755648862617644) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 16845045782) (lf 6510321749) (lf 6510321749)) (node (lf 17248821441) (lf 91268994875406) (lf 17248821441) (lf 17248821441))) (node (node (lf 57728185999369) (lf 1144052856904466556) (lf 107759388000324) (lf 57728185999369)) (node (lf 6912925767) (lf 9371909855430677545006) (lf 6912925767) (lf 6912925767)) (node (lf 1892515) (lf 1044942876092203076) (lf 1892515) (lf 1892515)) (node (lf 3522863) (lf 9002758786880050085908) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1153030366190682132) (lf 1138821)) (node (lf 3154485291) (lf 1144006672784883728) (lf 9003056051943247773766) (lf 3154485291)) (node (lf 57730333745223) (lf 7896107282434980642868) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 138002668650576) (lf 15638241477) (lf 15638241477))) (node (node (lf 11342520453) (lf 3187075) (lf 127550597431318) (lf 11342520453)) (node (lf 93089501971846011145191444) (lf 7527046288075924013086) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449698375) (lf 9372081002112122585152) (lf 7449698375) (lf 7449698375)) (node (lf 16040943791) (lf 7674728314962298044424) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161436819) (lf 1135014319085289502) (lf 1153022670817132582) (lf 14161436819)) (node (lf 516139) (lf 7379517376979811090472) (lf 516139) (lf 516139)) (node (lf 47834326425623) (lf 1130534357481406472) (lf 47834326425623) (lf 47834326425623)) (node (lf 1112522164304265398) (lf 8560172032700990390284) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125905692598437) (lf 13087801408) (lf 17181818990) (lf 125905692598437)) (node (lf 1441187619047702584) (lf 7896161321232462676012) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523620447) (lf 1130512369261789222) (lf 8523620447) (lf 8523620447)) (node (lf 3326217) (lf 7305793436785970806798) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 747687700647411734) (lf 2483101701)) (node (lf 11068532865973856059404) (lf 1135002771930857488) (lf 1071984262045827160) (lf 11068532865973856059404)) (node (lf 128106595147973) (lf 139650057355316) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 138005084799084) (lf 6912794663) (lf 6912794663))) (node (node (lf 3020005387) (lf 107214463729699) (lf 114360215797796) (lf 3020005387)) (node (lf 6936804533563976614036) (lf 98966650126366) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535388905489) (lf 138551887888456) (lf 44535388905489) (lf 44535388905489)) (node (lf 17181769936) (lf 1153035862943596552) (lf 17181769936) (lf 17181769936))) (node (node (lf 47830836371463) (lf 1144006675268616232) (lf 1098969576328855590) (lf 47830836371463)) (node (lf 2056371) (lf 9371846801737359360040) (lf 2056371) (lf 2056371)) (node (lf 12691792317210438565960) (lf 10403037198) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1153060609606975708) (lf 140746884317196) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 56628540203047) (lf 13691805772) (lf 9076689898154307928120) (lf 56628540203047)) (node (lf 1630403) (lf 9297969756748374245422) (lf 1630403) (lf 1630403)) (node (lf 53332555800657) (lf 15570526312) (lf 53332555800657) (lf 53332555800657)) (node (lf 3490077) (lf 1107963581578280974) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13288128534) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 900825483422728208) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 630859) (lf 117659958689846) (lf 630859) (lf 630859)) (node (lf 13282128667113555558440) (lf 666607518889443336) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 17043571204107) (lf 112161125400592) (lf 882795694166409252) (lf 17043571204107)) (node (lf 93696104730989123407855638) (lf 7896125284738862252062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916691) (lf 123159530176596) (lf 14295916691) (lf 14295916691)) (node (lf 13724904574675183108148) (lf 81373255860236) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 156136825651212) (lf 1135014320024813612) (lf 17181376568) (lf 156136825651212)) (node (lf 12953559221) (lf 7895990184446622285868) (lf 12953559221) (lf 12953559221)) (node (lf 1810587) (lf 137998642282516) (lf 1810587) (lf 1810587)) (node (lf 9445881521099733975230) (lf 936826793187524622) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8486322021408760414342) (lf 15033172035) (lf 7674737355146901635140) (lf 8486322021408760414342)) (node (lf 125908377247941) (lf 8265042160611307880494) (lf 125908377247941) (lf 125908377247941)) (node (lf 876647) (lf 1130531062167699512) (lf 876647) (lf 876647)) (node (lf 3260711) (lf 7231862348601457147924) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 140750642249750) (lf 11208351879)) (node (lf 92487031301390908245950482) (lf 1135023662652096528) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724082829) (lf 8265060184905422045248) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792478797) (lf 1153012773199069192) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9346855575561) (lf 139651063988240) (lf 1153055656032239652) (lf 9346855575561)) (node (lf 35737953542185) (lf 9372080983420424912926) (lf 35737953542185) (lf 35737953542185)) (node (lf 134705007206597) (lf 1130494775062216712) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975260727) (lf 108861046964236) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 352291) (lf 1144013269854871604) (lf 127557308317776) (lf 352291)) (node (lf 8523341871) (lf 100067101294636) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 138005219033110) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 9076545759876487626766) (lf 3195139) (lf 3195139))) (node (node (lf 101716168335525) (lf 819741997224149008) (lf 9003056050843736145988) (lf 101716168335525)) (node (lf 118210990497927) (lf 138550143057966) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 1130537660042870852) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 114359142055956) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 9002947938064399990804) (lf 1138823)) (node (lf 11745468587) (lf 864785690750451728) (lf 1153055658313941062) (lf 11745468587)) (node (lf 57729796874309) (lf 9371846808334429126708) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 1130537660848177232) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3416479) (lf 91270471270436) (lf 1138699)) (node (lf 134702591025331) (lf 94568603549726) (lf 134702591025331) (lf 134702591025331)) (node (lf 12322848423588385046542) (lf 9371864833728054919240) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 140203773485231) (lf 9002893888271801679880) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5704425491) (lf 783718705078321192) (lf 1153029267886997542) (lf 5704425491)) (node (lf 11585104751533025017898) (lf 7379562412976084877352) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 135804116164807) (lf 10403020812) (lf 135804116164807) (lf 135804116164807)) (node (lf 1024123) (lf 8560181039900245147660) (lf 1024123) (lf 1024123))) (node (node (lf 99517413499013) (lf 1144019869408149568) (lf 7305793459875714990136) (lf 99517413499013)) (node (lf 12953575609) (lf 8265105209906579554348) (lf 12953575609) (lf 12953575609)) (node (lf 6376054815) (lf 1130534359494672422) (lf 6376054815) (lf 6376054815)) (node (lf 3490065) (lf 7674737325460087685134) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 90165859352598) (lf 4630618117)) (node (lf 103365704237220) (lf 900818886352863248) (lf 134148204101720) (lf 103365704237220)) (node (lf 128106595147913) (lf 8265006136212335362102) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 6789032397843495747592) (lf 15638257831) (lf 15638257831))) (node (node (lf 5167521805) (lf 94562496643088) (lf 130852890460196) (lf 5167521805)) (node (lf 9002857884217955877012) (lf 8264961087021922041886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556937) (lf 116561923440716) (lf 123709085556937) (lf 123709085556937)) (node (lf 111830139851395719213236274) (lf 140746615881736) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10256777044238822162438) (lf 819749701120606252) (lf 9003056034351061729318) (lf 10256777044238822162438)) (node (lf 9224227824150015983770) (lf 9298077839840896450600) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1549291054346977352) (lf 140747891392526) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1139548161054572732) (lf 6051198666989325418510) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88859811120685952352403462) (lf 1008922877850550356) (lf 936849884811231288) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 7527091332868290822190) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 15973179502) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440927) (lf 747678904554274836) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 884758) (lf 1006706695)) (node (lf 105015105872015) (lf 1135012667535654928) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980235) (lf 138550679928886) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 6789140484234552836104) (lf 15638257865) (lf 15638257865))) (node (node (lf 2080514063) (lf 116553870237712) (lf 8560181053094384680996) (lf 2080514063)) (node (lf 135801968418983) (lf 9371864810638310735902) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 139652204838996) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 9395421196) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1288081174635470870) (lf 864786796906020910) (lf 127556503011396) (lf 1288081174635470870)) (node (lf 16980091061) (lf 9371729710346070769708) (lf 16980091061) (lf 16980091061)) (node (lf 1826971) (lf 137999715434518) (lf 1826971) (lf 1826971)) (node (lf 141304359002337) (lf 90169483231246) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 22542605918217) (lf 1144037461594194016) (lf 9002902928456405270596) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 7896125293534955274286) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 1107986671658254392) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 738671709997269012) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3342701) (lf 108858899480598) (lf 1122313)) (node (lf 12282388627) (lf 16912449552) (lf 12282388627) (lf 12282388627)) (node (lf 121510062301325) (lf 7896161332227578953792) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429788191944845590604) (lf 114358336749576) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1224988445433233416) (lf 783715955963707422) (lf 114360350015526) (lf 1224988445433233416)) (node (lf 12416639157) (lf 8264916056523206393896) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653364932) (lf 1130504670667014152) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13798732086116386390070) (lf 9396125708) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1400995) (lf 12215148598) (lf 15570108504) (lf 1400995)) (node (lf 12953575583) (lf 8265006130714777223212) (lf 12953575583) (lf 12953575583)) (node (lf 761933) (lf 1130504672546062372) (lf 761933) (lf 761933)) (node (lf 3293443) (lf 114358739402766) (lf 3293443) (lf 3293443))) (node (node (lf 128104447402121) (lf 1144001175226662928) (lf 1153055658179723332) (lf 128104447402121)) (node (lf 963880284776317062) (lf 7822239241346715402292) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876069) (lf 1130517868967493702) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7231952420594004721684) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 1153022669609173012) (lf 155653)) (node (lf 828755251310133384) (lf 900812289282998288) (lf 9076734941847163109446) (lf 828755251310133384)) (node (lf 44535120453701) (lf 7527136372163099492404) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852630117) (lf 1130534361642156102) (lf 7852630117) (lf 7852630117))) (node (node (lf 9740205138888510980100) (lf 3195253) (lf 140751447654422) (lf 9740205138888510980100)) (node (lf 31339638579237) (lf 6715371534432717832222) (lf 31339638579237) (lf 31339638579237)) (node (lf 990906280989769868) (lf 117660629778496) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8523735147) (lf 7674674271766769500168) (lf 8523735147) (lf 8523735147))) (node (node (lf 1204243) (lf 900827138461597726) (lf 17181229094) (lf 1204243)) (node (lf 12953526453) (lf 95668786282536) (lf 12953526453) (lf 12953526453)) (node (lf 1098999269653250196) (lf 1130517864806744072) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310323415) (lf 7674674273965792755724) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88253503491431971867082756) (lf 954868679756505152) (lf 2097240) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 9298059827641410191404) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 1130538757407031332) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 135249460641806) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1098959680724205588) (lf 1335435)) (node (lf 15771984011) (lf 1135001672419213328) (lf 1098992666073038928) (lf 15771984011)) (node (lf 57730333810761) (lf 116560312827956) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274567) (lf 138004682096728) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 3359103) (lf 8560036937906308562980) (lf 13624254603)) (node (lf 134702859493557) (lf 7895990176750040891422) (lf 134702859493557) (lf 134702859493557)) (node (lf 5436448841) (lf 8265105225299742343240) (lf 5436448841) (lf 5436448841)) (node (lf 17248936145) (lf 891787500258377736) (lf 17248936145) (lf 17248936145))) (node (node (lf 14295408787) (lf 900812289283219496) (lf 936839987864404006) (lf 14295408787)) (node (lf 2056381) (lf 9371810772940340330536) (lf 2056381) (lf 2056381)) (node (lf 135254360342726) (lf 891797947766325260) (lf 135254360342726) (lf 135254360342726)) (node (lf 2056435) (lf 9002947933666353479692) (lf 2056435) (lf 2056435))) (node (node (lf 8412526040113757855906) (lf 13422362691) (lf 8781532985775163473976) (lf 8412526040113757855906)) (node (lf 1153027620231151800) (lf 9371954890327439704108) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114603743) (lf 16845930564) (lf 17114603743) (lf 17114603743)) (node (lf 3277079) (lf 8560226076996030562318) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000343173) (lf 3277145) (lf 882796790993436694) (lf 10000343173)) (node (lf 1433647) (lf 1144013269854748688) (lf 1153055660595642472) (lf 1433647)) (node (lf 1044949476249747652) (lf 7896125297933001785398) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781927) (lf 6051171642093026263048) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835717) (lf 98960543219728) (lf 7305739405685070168100) (lf 112711552835717)) (node (lf 65424767508519) (lf 7822284265248361283614) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 123158993305676) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1098953083654602760) (lf 16577880243) (lf 16577880243))) (node (node (lf 12349243528) (lf 954857689941966892) (lf 114361557975096) (lf 12349243528)) (node (lf 8389140541) (lf 8265105207707556298792) (lf 8389140541) (lf 8389140541)) (node (lf 1007711) (lf 16845537300) (lf 1007711) (lf 1007711)) (node (lf 14093884496544365527102) (lf 666610817424326670) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005875314855) (lf 1144030862041055299) (lf 1107986671322464312) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 7527136368864564609070) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17248821471) (lf 2097307) (lf 17248821471) (lf 17248821471)) (node (lf 3195173) (lf 81369766215700) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3228003) (lf 891813885987192854) (lf 2617368583)) (node (lf 1071952929991475342) (lf 1135017065582231568) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928820162629) (lf 7896107289032050409536) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638012073) (lf 1153011673687425032) (lf 15638012073) (lf 15638012073))) (node (node (lf 96217938911367) (lf 1335312) (lf 90167201955876) (lf 96217938911367)) (node (lf 1107986675685277862) (lf 9298122870339612098590) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 48933972254741) (lf 139652339056726) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980596) (lf 90169349013516) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1581215) (lf 13087653934) (lf 13288276038) (lf 1581215)) (node (lf 4362592303) (lf 7896017206044386557996) (lf 4362592303) (lf 4362592303)) (node (lf 1663131) (lf 138001863180310) (lf 1663131) (lf 1663131)) (node (lf 17249050849) (lf 8560027918612425900046) (lf 17249050849) (lf 17249050849))) (node (node (lf 31338833158153) (lf 17046986878) (lf 9002947964452679057476) (lf 31338833158153)) (node (lf 1630279) (lf 116559910174766) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 1130517868833275972) (lf 1925351) (lf 1925351)) (node (lf 3408175) (lf 747678907909849108) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 891794095985967124) (lf 286739)) (node (lf 1044936279962468488) (lf 1008898681950502928) (lf 1071965570348023878) (lf 1044936279962468488)) (node (lf 48933703852103) (lf 9298023803242437673012) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564517) (lf 140754334302278) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205152083120300036) (lf 3252619) (lf 134148203937814) (lf 9740205152083120300036)) (node (lf 64325255864357) (lf 92369580261406) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449747527) (lf 9371954901322555981888) (lf 7449747527) (lf 7449747527)) (node (lf 8523735087) (lf 9076626821371245559816) (lf 8523735087) (lf 8523735087))) (node (node (lf 3422740499) (lf 10603487262) (lf 828753596807315494) (lf 3422740499)) (node (lf 516157) (lf 8264952085320225423400) (lf 516157) (lf 516157)) (node (lf 48934106488855) (lf 1044920334828765192) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050111280365782) (lf 7305793435686459179020) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88255274414894044026257412) (lf 12885426211) (lf 16375513196) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 112161729380396) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 828753601303609382) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 828740402667782158) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3457357) (lf 1153049057888632852) (lf 1089541)) (node (lf 59926403964941) (lf 918829986595848208) (lf 1153055658985029712) (lf 59926403964941)) (node (lf 99135754527527676485877828) (lf 9298167918430513791028) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 138004279427176) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 101166076067876) (lf 7453250302387237781643)) (node (lf 134702859460773) (lf 9371729702649489375262) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436416017) (lf 123158724870216) (lf 5436416017) (lf 5436416017)) (node (lf 15973810384) (lf 936823496532164616) (lf 15973810384) (lf 15973810384))) (node (node (lf 117110136283269) (lf 963877533915988008) (lf 1044926379995103270) (lf 117110136283269)) (node (lf 2056383) (lf 8265042157312772997160) (lf 2056383) (lf 2056383)) (node (lf 48934106603593) (lf 137998105247756) (lf 48934106603593) (lf 48934106603593)) (node (lf 14020088513050138345532) (lf 76973062422540) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1368103) (lf 954875284275494988) (lf 8560181064089500958776) (lf 1368103)) (node (lf 614467) (lf 7084360467899201519662) (lf 614467) (lf 614467)) (node (lf 17114587295) (lf 16846028880) (lf 17114587295) (lf 17114587295)) (node (lf 3391773) (lf 78072574050318) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 91266713174038) (lf 11074117765)) (node (lf 11142112669538808283150) (lf 954863182198259728) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044949476249747592) (lf 8265096208204882935862) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 57731139051561) (lf 8559928836122088685576) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 112161729912970) (lf 107215269134352) (lf 9002839860469435924516) (lf 112161729912970)) (node (lf 65424633159703) (lf 9298023791147809767454) (lf 65424633159703) (lf 65424633159703)) (node (lf 102158438002440724053245970) (lf 139651667968076) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329415253) (lf 78074720927756) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 156134677839884) (lf 11544059948) (lf 130854232637496) (lf 156134677839884)) (node (lf 499757) (lf 9371954888128416448552) (lf 499757) (lf 499757)) (node (lf 1810643) (lf 1130517865612050452) (lf 1810643) (lf 1810643)) (node (lf 141304358887615) (lf 9529638926) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6715398561535624495238) (lf 14362894422) (lf 1153049060304551992) (lf 6715398561535624495238)) (node (lf 125908377215173) (lf 105564793733166) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214564942032) (lf 101165472350264) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326245) (lf 6125057704176870785044) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 1107986671322202134) (lf 9597689991)) (node (lf 1466419) (lf 1135019264605519888) (lf 1466419) (lf 1466419)) (node (lf 100344237589254090412032012) (lf 9371846814931498893376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 8560036922513145774088) (lf 16040943819) (lf 16040943819))) (node (node (lf 95668115988618) (lf 138546787147792) (lf 1044925280752042020) (lf 95668115988618)) (node (lf 35737953558581) (lf 9371954882630858309662) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632852) (lf 139654889193596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041811574325428) (lf 7674593209172499939340) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1335331) (lf 1008913530995081268) (lf 135253218738246) (lf 1335331)) (node (lf 4228309023) (lf 9371756731943835041836) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 138004279394326) (lf 6510321741) (lf 6510321741)) (node (lf 1157564759124213952) (lf 6789149494732342476814) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 10920724715757726105608) (lf 756691601501437968) (lf 1098986069003272260) (lf 10920724715757726105608)) (node (lf 5839052807) (lf 123156980039726) (lf 5839052807) (lf 5839052807)) (node (lf 1990891) (lf 1130531062973005892) (lf 1990891) (lf 1990891)) (node (lf 3277107) (lf 101165002326036) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 936830092259754004) (lf 1204357)) (node (lf 3020251147) (lf 783720896249823248) (lf 1153049061244076102) (lf 3020251147)) (node (lf 48933166964745) (lf 8265042163909842763828) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 1044949473161969744) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490004101) (lf 3219847) (lf 1099005860212703254) (lf 13490004101)) (node (lf 93091568025198314593337380) (lf 7822194193255813709854) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449698319) (lf 7822338331533634011208) (lf 7449698319) (lf 7449698319)) (node (lf 17114718439) (lf 882780299661443080) (lf 17114718439) (lf 17114718439))) (node (node (lf 945853788618653843) (lf 1144021518340046878) (lf 8560172046994641551398) (lf 945853788618653843)) (node (lf 1007679) (lf 7822239234749645635624) (lf 1007679) (lf 1007679)) (node (lf 65426781003799) (lf 1130537656016338952) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144050110474928310) (lf 1153029266142167052) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 99517145063557) (lf 1135012670153392192) (lf 135256305746036) (lf 99517145063557)) (node (lf 175926223028284) (lf 8265096202707324796972) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338079) (lf 137999850078246) (lf 6510338079) (lf 6510338079)) (node (lf 3375377) (lf 882783598196326414) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 11006148630) (lf 4630585349)) (node (lf 95119232770189) (lf 1144009971319816208) (lf 1099005860212703320) (lf 95119232770189)) (node (lf 110514274869385) (lf 9372080995515052818484) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1130537662861443182) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167489035) (lf 1335363) (lf 11006574628) (lf 5167489035)) (node (lf 9002857885867424759972) (lf 9297969747952281223198) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395921) (lf 139651399532616) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913395) (lf 1044909887320686600) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447049751) (lf 783720904101576748) (lf 140748629147686) (lf 47832447049751)) (node (lf 1400987) (lf 7822338313941447966760) (lf 1400987) (lf 1400987)) (node (lf 12691792317210438565960) (lf 16845488142) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1153060609606975676) (lf 1153049057351761932) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88859811120685952419553314) (lf 1135019267223158860) (lf 1153030368606601272) (lf 88859811120685952419553314)) (node (lf 1663171) (lf 9371756733043346669614) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 16846225512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522845) (lf 9003056021156922195982) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13959299094) (lf 13221798021)) (node (lf 96218744414351) (lf 918839882200645648) (lf 96218744414351) (lf 96218744414351)) (node (lf 876619) (lf 123157516910646) (lf 876619) (lf 876619)) (node (lf 13282128667113555558440) (lf 74774038626312) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1140973579) (lf 112155286855696) (lf 8781532974780047196196) (lf 1140973579)) (node (lf 101717107957927) (lf 8265060166213724373022) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309215443) (lf 9298167936022699835476) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576213) (lf 7674512144379207122956) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1279072875734794252) (lf 1144008874291871788) (lf 108864805060676) (lf 1279072875734794252)) (node (lf 12953559213) (lf 8264925065921484406828) (lf 12953559213) (lf 12953559213)) (node (lf 1827027) (lf 1130534358286712852) (lf 1827027) (lf 1827027)) (node (lf 9445881521099197104318) (lf 78071231332366) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8486322024707295297670) (lf 15033983072) (lf 891820484265033796) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 109962840309806) (lf 117111747289221) (lf 117111747289221)) (node (lf 942183) (lf 138001058201656) (lf 942183) (lf 942183)) (node (lf 3309863) (lf 7305649324896429572116) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 936857579513495574) (lf 13355835527)) (node (lf 12282405043) (lf 1144030862041055248) (lf 12282405043) (lf 12282405043)) (node (lf 112713566560397) (lf 112163071557696) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478765) (lf 101164197019656) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 44531361898509) (lf 878294296917508126) (lf 101166210285606) (lf 44531361898509)) (node (lf 1405154423445291048) (lf 7084324435803647606824) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 121510330671253) (lf 10402988040) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975162455) (lf 114358605185036) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 417827) (lf 963877534855512118) (lf 13959528528) (lf 417827)) (node (lf 8523341855) (lf 7527136367765052981292) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 1130494776941264932) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 101164599672846) (lf 3219847) (lf 3219847))) (node (node (lf 92919941079177) (lf 918821190502694928) (lf 1153049061109858372) (lf 92919941079177)) (node (lf 127007083520135) (lf 139649654702126) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990819) (lf 140750642962500) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 9932832788) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1153035863748902932) (lf 1204359)) (node (lf 11611234443) (lf 900814488306286608) (lf 1153056757825585222) (lf 11611234443)) (node (lf 44535120437257) (lf 8265060178308352278580) (lf 44535120437257) (lf 44535120437257)) (node (lf 1099005867796758692) (lf 1130538760359821392) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1006739467) (lf 3441021) (lf 6789149506826970382372) (lf 1006739467)) (node (lf 99517816152213) (lf 9297933719155262193694) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920488879407054862) (lf 8265096218100487585864) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 140203773452463) (lf 1153029265873731592) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3556941829) (lf 878297596123529256) (lf 891803991590617126) (lf 3556941829)) (node (lf 1564861) (lf 7527136365566029725736) (lf 1564861) (lf 1564861)) (node (lf 135804653068487) (lf 9396248588) (lf 135804653068487) (lf 135804653068487)) (node (lf 1040507) (lf 9076689873965052117004) (lf 1040507) (lf 1040507))) (node (node (lf 125906229502117) (lf 1144019866924638272) (lf 7674728341350577111096) (lf 125906229502117)) (node (lf 17248559295) (lf 117659287601196) (lf 17248559295) (lf 17248559295)) (node (lf 1040479) (lf 1130538757541249062) (lf 1040479) (lf 1040479)) (node (lf 3195157) (lf 891790797451083790) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 1044925280483049494) (lf 2483200005)) (node (lf 95119165653132) (lf 918833285130780688) (lf 17180754008) (lf 95119165653132)) (node (lf 128107132035269) (lf 105565330604086) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 7305541231908302716936) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217707533) (lf 107213926793232) (lf 134151425392676) (lf 42334217707533)) (node (lf 9002857885867424645268) (lf 100066161770526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432137) (lf 9298113888429124780108) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 1044909887589253128) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777044239291965446) (lf 864785697394393132) (lf 1153049059096592422) (lf 10256777044239291965446)) (node (lf 1548349) (lf 7896161319033439420456) (lf 1548349) (lf 1548349)) (node (lf 1549291054346960968) (lf 140754333843470) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2089087) (lf 81373390077966) (lf 2089087) (lf 2089087))) (node (node (lf 100617059377319) (lf 14228414548) (lf 1153035866164822072) (lf 100617059377319)) (node (lf 97926681115943860034904130) (lf 7896026214343152943150) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585320401457315920) (lf 16846274670) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473695) (lf 9932292116) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 15972810774) (lf 1543577607)) (node (lf 131404458746023) (lf 1144019866924613648) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772246155) (lf 139650191573046) (lf 15772246155) (lf 15772246155)) (node (lf 15638257833) (lf 738665111585325064) (lf 15638257833) (lf 15638257833))) (node (node (lf 3154255887) (lf 116561319460880) (lf 9002902910864219226148) (lf 3154255887)) (node (lf 135802505322663) (lf 8265096195010743402526) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972369429) (lf 9372081013107238862932) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664461493) (lf 882782497342144524) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1288081174635470862) (lf 900827139535339566) (lf 130855037943876) (lf 1288081174635470862)) (node (lf 16980091053) (lf 7084360466799689891884) (lf 16980091053) (lf 16980091053)) (node (lf 1728715) (lf 137999849668630) (lf 1728715) (lf 1728715)) (node (lf 141304359002305) (lf 6789140487533087719438) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 57727112241189) (lf 1144037463741677664) (lf 1153030369411907652) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 8265060175009817395246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 1130538758749208632) (lf 1925349) (lf 1925349)) (node (lf 3375405) (lf 91269397528596) (lf 3375405) (lf 3375405)))) (node (node (node (lf 22541129293831) (lf 3162479) (lf 1098987168514752534) (lf 22541129293831)) (node (lf 16308953267) (lf 17046683664) (lf 16308953267) (lf 16308953267)) (node (lf 121509793800333) (lf 8265096213702441074752) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429720636300764741676) (lf 9127526408) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10035389073414974177288) (lf 878297595452440606) (lf 11140792358) (lf 10035389073414974177288)) (node (lf 106115288719529) (lf 94569274638376) (lf 106115288719529) (lf 106115288719529)) (node (lf 990909030104334484) (lf 882790748243132424) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798700558169410289718) (lf 130851279847436) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1466531) (lf 13087719478) (lf 884824) (lf 1466531)) (node (lf 17114341567) (lf 105564659515436) (lf 17114341567) (lf 17114341567)) (node (lf 1024093) (lf 891802896575283236) (lf 1024093) (lf 1024093)) (node (lf 3326211) (lf 9530179598) (lf 3326211) (lf 3326211))) (node (node (lf 101716168319113) (lf 783718697226534928) (lf 936857580050448454) (lf 101716168319113)) (node (lf 1035937878814244998) (lf 7896026217641687826484) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315726437) (lf 108862053744710) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 7305739396888977145876) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 7674728321559367811092) (lf 548869)) (node (lf 1044936279962468516) (lf 918826688060915728) (lf 1153035867104346182) (lf 1044936279962468516)) (node (lf 48933166964805) (lf 7896071253637961613364) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 1130537660177088582) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760605864921497911300) (lf 3228021) (lf 127550328864790) (lf 79791760605864921497911300)) (node (lf 29140480991253) (lf 7084306415907579953182) (lf 29140480991253) (lf 29140480991253)) (node (lf 990904631520952460) (lf 9371909865326282195008) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438324271) (lf 828737104132898824) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1543675923) (lf 918841536971112478) (lf 7231952430489609371686) (lf 1543675923)) (node (lf 12416622761) (lf 9371729708147047514152) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 85221278679048) (lf 1761367) (lf 1761367)) (node (lf 140204310323383) (lf 828739304498331660) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88255274414894044227608610) (lf 963875879145463872) (lf 15570141288) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 7822338316140471222316) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 11141341222) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 17181032462) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3342663) (lf 140747421188116) (lf 1597579)) (node (lf 8633859947400709554314) (lf 1144008871808172048) (lf 1107999865461997648) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 117659824472116) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274535) (lf 138005219033176) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3383707) (lf 747687705345048612) (lf 11476787339)) (node (lf 101716973625493) (lf 8264925058224903012382) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223437) (lf 117661166649416) (lf 6510223437) (lf 6510223437)) (node (lf 17248886993) (lf 1153030365385375752) (lf 17248886993) (lf 17248886993))) (node (node (lf 12147925125) (lf 900827139132686376) (lf 8560226090190170095654) (lf 12147925125)) (node (lf 1564851) (lf 7527172394363048755240) (lf 1564851) (lf 1564851)) (node (lf 135254830145734) (lf 936833944040112140) (lf 135254830145734) (lf 135254830145734)) (node (lf 2056427) (lf 9076734909961325903884) (lf 2056427) (lf 2056427))) (node (node (lf 8412490009117514285188) (lf 13423370312) (lf 9076680890955053170744) (lf 8412490009117514285188)) (node (lf 1597507) (lf 138550008840236) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 13288824902) (lf 15101321375) (lf 15101321375)) (node (lf 3293463) (lf 9076734911060837531662) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074084997) (lf 3293529) (lf 891803990382395414) (lf 11074084997)) (node (lf 61026049810471) (lf 864791188308672528) (lf 1153056760107286632) (lf 61026049810471)) (node (lf 936859236700815496) (lf 8265060179407863906358) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15503777959) (lf 6124958618387998687240) (lf 15503777959) (lf 15503777959))) (node (node (lf 94567463469188) (lf 107214463729680) (lf 828752497295687716) (lf 94567463469188)) (node (lf 65424767508503) (lf 7896071241543333707806) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 9298167931624653324364) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 140746616045576) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302683) (lf 954857684640227372) (lf 12348751928) (lf 1302683)) (node (lf 4094074925) (lf 117659019165736) (lf 4094074925) (lf 4094074925)) (node (lf 680011) (lf 1130504671472320532) (lf 680011) (lf 680011)) (node (lf 115457101795695841518534718) (lf 9002677718788222386190) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 100617059360903) (lf 1144030866671910996) (lf 140749837107256) (lf 100617059360903)) (node (lf 117111747322053) (lf 7822284274044454305838) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305041) (lf 2097403) (lf 15101305041) (lf 15101305041)) (node (lf 3227941) (lf 1044916484389912596) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 101160975794198) (lf 2617434119)) (node (lf 1071961176664260750) (lf 1144024264971190288) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535388872717) (lf 8265042170506912530496) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 91268592222216) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 783713206178758790) (lf 548880) (lf 1098968476817227812) (lf 783713206178758790)) (node (lf 1107989974287311014) (lf 9371909846634584522782) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327403610133) (lf 138553498501216) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513849524) (lf 7231862344203410636812) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1843359) (lf 1135014320159031342) (lf 127556637229126) (lf 1843359)) (node (lf 4362592287) (lf 8264952087519248678956) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956932425629850) (lf 138001997414422) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249050817) (lf 8781388847497343172622) (lf 17249050817) (lf 17249050817))) (node (node (lf 57728185999397) (lf 17046683715) (lf 1153035866970128452) (lf 57728185999397)) (node (lf 5839069255) (lf 9371900848231422787630) (lf 5839069255) (lf 5839069255)) (node (lf 1990887) (lf 107762542116932) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 8560036929110215540756) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 8560181044298291658772) (lf 77978150488493595035746308)) (node (lf 1044936279962452104) (lf 11274616848) (lf 1098987168514900038) (lf 1044936279962452104)) (node (lf 57729796874311) (lf 9371810779537410097204) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 114359611883600) (lf 6778560549) (lf 6778560549))) (node (node (lf 11342520455) (lf 3342711) (lf 135247849783318) (lf 11342520455)) (node (lf 64325255864341) (lf 9371702681051725103134) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436399631) (lf 138551351017536) (lf 5436399631) (lf 5436399631)) (node (lf 13503584176538450182190) (lf 1153022668803866632) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12013707411) (lf 10940039198) (lf 8560118003799113007142) (lf 12013707411)) (node (lf 499755) (lf 98967321215016) (lf 499755) (lf 499755)) (node (lf 65426915254295) (lf 1130531058946473992) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050111280365750) (lf 7674728317161321299980) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 99517413531813) (lf 12886237248) (lf 16509747308) (lf 99517413531813)) (node (lf 1441187619047702584) (lf 9298077842039919706156) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338135) (lf 1130504672680280102) (lf 6510338135) (lf 6510338135)) (node (lf 3260681) (lf 9076626824669780443150) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3359055) (lf 1098959680724369428) (lf 872488965)) (node (lf 59926403915789) (lf 954858784151683088) (lf 1153056758496673872) (lf 59926403915789)) (node (lf 99135164195684672269221896) (lf 9371954894725486215220) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986798663) (lf 1130534363923857512) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 3506559) (lf 107763145932836) (lf 1155085)) (node (lf 134702859460757) (lf 6715425577628246376478) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223377) (lf 9298167929425630068808) (lf 6510223377) (lf 6510223377)) (node (lf 17181819088) (lf 9002947931467330224136) (lf 17181819088) (lf 17181819088))) (node (node (lf 954862087049461892) (lf 1008898686447255592) (lf 91266713583654) (lf 954862087049461892)) (node (lf 1466539) (lf 109962437656616) (lf 1466539) (lf 1466539)) (node (lf 53332287348809) (lf 1044920335097200652) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852565098911132447113276) (lf 1098955282677694476) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 30239724216359) (lf 13691543628) (lf 891813888537444408) (lf 30239724216359)) (node (lf 680003) (lf 8264952088618760306734) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 1269848) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 1071934784022446094) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 12348489750) (lf 13221601413)) (node (lf 11142328842320922066958) (lf 12214255632) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1044949476249731208) (lf 116560447045686) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1621353597059760200) (lf 639585921125171208) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112161729912964) (lf 109962102112272) (lf 9076626836764408348708) (lf 112161729912964)) (node (lf 93694038668630720082395158) (lf 9371810767442782191646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430150867) (lf 9372081008709192351820) (lf 14430150867) (lf 14430150867)) (node (lf 68727329300565) (lf 6789041407241773760524) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 156136825323532) (lf 13087637548) (lf 134152767569976) (lf 156136825323532)) (node (lf 8389107757) (lf 138549740404776) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 137998642118676) (lf 1810635) (lf 1810635)) (node (lf 9445881521099734106334) (lf 828740400520019982) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486322024707362447522) (lf 1144031966183538774) (lf 1153055657374416952) (lf 8486322024707362447522)) (node (lf 117111478853765) (lf 9298023799943902789678) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 138001058037816) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 90169885884436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3260777) (lf 140749836845078) (lf 11208302727)) (node (lf 3691421747) (lf 1144026463994478608) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947084) (lf 7822338327135587500096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 747672312182259720) (lf 16040943787) (lf 16040943787))) (node (node (lf 95668115988614) (lf 138551552344080) (lf 9003056033251550101540) (lf 95668115988614)) (node (lf 31339772813353) (lf 138549069316126) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470319301) (lf 1130484879457419272) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 747674509863337996) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 12080021539) (lf 17181491270) (lf 303139)) (node (lf 8523341879) (lf 7527091331768779194412) (lf 8523341879) (lf 8523341879)) (node (lf 8389402717) (lf 138005084798998) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 747675609374965774) (lf 3162371) (lf 3162371))) (node (node (lf 10920940896786378440740) (lf 774706000279355408) (lf 140750642413636) (lf 10920940896786378440740)) (node (lf 98531217821732469624815622) (lf 9298167915131978907694) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 138001863508036) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 107762072190996) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 8560226080294565445652) (lf 1335429)) (node (lf 7181033515) (lf 810742494416699408) (lf 140750776795206) (lf 7181033515)) (node (lf 57729259986953) (lf 109963242962996) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 1130531063778312272) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490266249) (lf 3375485) (lf 1108019656671526934) (lf 13490266249)) (node (lf 93091568025198314593337364) (lf 7895981169550786134046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449665551) (lf 112163608428616) (lf 7449665551) (lf 7449665551)) (node (lf 16040911023) (lf 8560172030501967134728) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 774711505823563816) (lf 882796793678037030) (lf 1220629)) (node (lf 417835) (lf 8264961092519480180776) (lf 417835) (lf 417835)) (node (lf 65426780905495) (lf 1130538755527983112) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 7674737324360576057356) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125906229469349) (lf 1135012667535679552) (lf 17181868148) (lf 125906229469349)) (node (lf 175926223028280) (lf 116559775957036) (lf 175926223028280) (lf 175926223028280)) (node (lf 778327) (lf 1044926383417786406) (lf 778327) (lf 778327)) (node (lf 3408145) (lf 8560172033800502018062) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 882795691481792534) (lf 1409392645)) (node (lf 103915460010125) (lf 819754091852234768) (lf 140753058463832) (lf 103915460010125)) (node (lf 128107132035271) (lf 7527136373262611120182) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 1130538762373087342) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140957189) (lf 107212987154448) (lf 127554355527716) (lf 1140957189)) (node (lf 9002857885867424759956) (lf 9371756724247253647390) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750363153) (lf 9372081006510169096264) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679219) (lf 74774039166984) (lf 7852679219) (lf 7852679219))) (node (node (lf 10256777031044682629126) (lf 878297596391964716) (lf 1044926380263669798) (lf 10256777031044682629126)) (node (lf 2056363) (lf 8265060171711282511912) (lf 2056363) (lf 2056363)) (node (lf 1549291054346977364) (lf 936833944174329870) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 9445872513900345000124) (lf 1153055654421626892) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88859811084653856798556166) (lf 1144026463994478659) (lf 936849883469054008) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 7084369475098456277038) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600517712) (lf 1269868) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359007) (lf 1153055654555844622) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 720918) (lf 7231862348606289805445)) (node (lf 131403384971431) (lf 954868679756480528) (lf 131403384971431) (lf 131403384971431)) (node (lf 614411) (lf 9298167919530025418806) (lf 614411) (lf 614411)) (node (lf 1621353597059530792) (lf 6125057697579801018376) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 17043571204103) (lf 112163272884240) (lf 1153029267752779812) (lf 17043571204103)) (node (lf 135802102669491) (lf 112160789856286) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134419) (lf 9371954912317672259668) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576181) (lf 666609716570521612) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302559) (lf 1144021519279570988) (lf 114362363281476) (lf 1302559)) (node (lf 16980123837) (lf 95669054717996) (lf 16980123837) (lf 16980123837)) (node (lf 1827019) (lf 1130537656821645332) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 1107963581577740302) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1384489) (lf 1135030262339436640) (lf 8560181070686570725444) (lf 1384489)) (node (lf 125907840311429) (lf 9371846805035894243374) (lf 125907840311429) (lf 125907840311429)) (node (lf 843811) (lf 1130534360702631992) (lf 843811) (lf 843811)) (node (lf 3326247) (lf 738671708655091732) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 108857557303318) (lf 13356032135)) (node (lf 12148170899) (lf 14362001424) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301381) (lf 9298077853035035983936) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792429645) (lf 107761266884616) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 44531361898505) (lf 774708756708950046) (lf 107763280150566) (lf 44531361898505)) (node (lf 106115288719541) (lf 7379472340983537303592) (lf 106115288719541) (lf 106115288719541)) (node (lf 134705007206549) (lf 16845438984) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826975162423) (lf 9395961868) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1351843) (lf 1008906383028650038) (lf 134154378182736) (lf 1351843)) (node (lf 12953575607) (lf 7822284272944942678060) (lf 12953575607) (lf 12953575607)) (node (lf 761941) (lf 11007123492) (lf 761941) (lf 761941)) (node (lf 3260675) (lf 107761669537806) (lf 3260675) (lf 3260675))) (node (node (lf 128104447402149) (lf 10603446288) (lf 1098986069003436100) (lf 128104447402149)) (node (lf 127008023044231) (lf 7379517383576880857140) (lf 127008023044231) (lf 127008023044231)) (node (lf 1597603) (lf 140754334285892) (lf 1597603) (lf 1597603)) (node (lf 3178809) (lf 134150351650836) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1044916484390453268) (lf 1335431)) (node (lf 15772000427) (lf 918828887084204048) (lf 1044949469739286608) (lf 15772000427)) (node (lf 57730333745221) (lf 112162266251316) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 127553751547992) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3473789) (lf 7231871364596804927524) (lf 2885787659)) (node (lf 134702322573477) (lf 9371720695450234617886) (lf 134702322573477) (lf 134702322573477)) (node (lf 12322920488879407022094) (lf 116561655005256) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1144045712696983726) (lf 7674737322161552801800) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5704687637) (lf 810740302842593320) (lf 8560181054193896308774) (lf 5704687637)) (node (lf 1548467) (lf 8265006128515753967656) (lf 1548467) (lf 1548467)) (node (lf 1108007568553951430) (lf 16845471756) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007731) (lf 936825694213242892) (lf 1007731) (lf 1007731))) (node (node (lf 125905692565637) (lf 918844288233209928) (lf 882806687940509752) (lf 125905692565637)) (node (lf 12953559225) (lf 9371909854331165917228) (lf 12953559225) (lf 12953559225)) (node (lf 778271) (lf 12349300792) (lf 778271) (lf 778271)) (node (lf 3277077) (lf 8560181040999756775438) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 1098968476816801814) (lf 4630683653)) (node (lf 103365704237196) (lf 954862082686615568) (lf 1108019656671527000) (lf 103365704237196)) (node (lf 114912455598217) (lf 9371810780636921724982) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 7674476113383164837896) (lf 16040911047) (lf 16040911047))) (node (node (lf 5167489029) (lf 95668450738192) (lf 135250937036836) (lf 5167489029)) (node (lf 1499191) (lf 9297978755151535980574) (lf 1499191) (lf 1499191)) (node (lf 15101206733) (lf 9371900864724097204300) (lf 15101206733) (lf 15101206733)) (node (lf 16443662547) (lf 9003056017858387312648) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220745) (lf 900827139401121836) (lf 1153056755678101542) (lf 1220745)) (node (lf 4362575925) (lf 8265096200508301541416) (lf 4362575925) (lf 4362575925)) (node (lf 778333) (lf 1130493676355878932) (lf 778333) (lf 778333)) (node (lf 14093884496544902529118) (lf 7305577264003856629774) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 96218610196615) (lf 14227767363) (lf 1044936275599753272) (lf 96218610196615)) (node (lf 97926090784102505085681668) (lf 8264961095818015064110) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401323098192) (lf 16846323828) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3490079) (lf 882786895388655636) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 16509747222) (lf 2617319431)) (node (lf 131403384938639) (lf 918844280247222288) (lf 131403384938639) (lf 131403384938639)) (node (lf 1053954476615417994) (lf 9372080996614564446262) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638241481) (lf 8560027915313891016712) (lf 15638241481) (lf 15638241481))) (node (node (lf 2080497675) (lf 123156241842192) (lf 9076689887159191650340) (lf 2080497675)) (node (lf 855785096552530086) (lf 116558836432926) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 46734814781461) (lf 123159664394326) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664330421) (lf 891789696731103244) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12819095695) (lf 1008901984982138926) (lf 134153572876356) (lf 12819095695)) (node (lf 1135012671898681516) (lf 7379508371979579588652) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 2056403) (lf 1269782) (lf 2056403) (lf 2056403)) (node (lf 17249067233) (lf 7231862345302922264590) (lf 17249067233) (lf 17249067233))) (node (node (lf 31338833174537) (lf 16912769148) (lf 936856480538820676) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 112161863598126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 891820488761327684) (lf 1990885) (lf 1990885)) (node (lf 3391789) (lf 7231871355800711905300) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40133315338247) (lf 3285391) (lf 140750776483862) (lf 40133315338247)) (node (lf 16308920467) (lf 1144052852273938448) (lf 16308920467) (lf 16308920467)) (node (lf 990906280989769924) (lf 116561118134336) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13429788191944845393964) (lf 127552476479496) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1225023080250851340) (lf 819744752982736926) (lf 127554489745446) (lf 1225023080250851340)) (node (lf 12953526455) (lf 9297933724652820332584) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269653364884) (lf 1130511267736879112) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310421719) (lf 134149814779916) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1351717) (lf 900827140743299136) (lf 15972810840) (lf 1351717)) (node (lf 12819292335) (lf 9298023798844391161900) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 1130512369127571492) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 127552879132686) (lf 3350935) (lf 3350935))) (node (node (lf 128105521160357) (lf 810740295393411088) (lf 8560226107782356140102) (lf 128105521160357)) (node (lf 8486466154191170060422) (lf 8264961099116549947444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 138001997561926) (lf 7852597349) (lf 7852597349)) (node (lf 3506491) (lf 7674674278363839266836) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155655) (lf 3440961) (lf 9002893894868871446548) (lf 155655)) (node (lf 1044928033423917192) (lf 954855485616750608) (lf 1044943972181147718) (lf 1044928033423917192)) (node (lf 57729259987013) (lf 8265006135112823734324) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 1130538759688732742) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205152082650513412) (lf 3277173) (lf 7248478230) (lf 9740205152082650513412)) (node (lf 64324987412501) (lf 7895963155152276619294) (lf 64324987412501) (lf 64324987412501)) (node (lf 990906280989720716) (lf 123158187999296) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523735143) (lf 8560117987306438590472) (lf 8523735143) (lf 8523735143))) (node (node (lf 3422724115) (lf 1008895937332641822) (lf 7305739406784581795878) (lf 3422724115)) (node (lf 12953526441) (lf 7379508369780556333096) (lf 12953526441) (lf 12953526441)) (node (lf 65426915254355) (lf 74775045799944) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204310192311) (lf 9076626823570268815372) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88255274378863047984037892) (lf 1008911880586788928) (lf 134155988795496) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 7896125292435443646508) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 11141079078) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 7231952417295469838350) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3457353) (lf 1044916484659019796) (lf 1597587)) (node (lf 1417261) (lf 819750793317302288) (lf 140751447720016) (lf 1417261)) (node (lf 57729796874249) (lf 9371909858729212428340) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986864231) (lf 17181139032) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624270987) (lf 3408255) (lf 9002758795676143108132) (lf 13624270987)) (node (lf 134702591025317) (lf 95668115193886) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448785) (lf 9298122893429356281928) (lf 5436448785) (lf 5436448785)) (node (lf 140753462165712) (lf 936823495189987336) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 14295408773) (lf 918826693899681832) (lf 936839989206581286) (lf 14295408773)) (node (lf 1564843) (lf 7822320299542938452008) (lf 1564843) (lf 1564843)) (node (lf 1108007568553951430) (lf 1130517865075179532) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 1153035863212032012) (lf 2072701) (lf 2072701))) (node (node (lf 8412526037914533249156) (lf 1135017070347386952) (lf 1153029269094957112) (lf 8412526037914533249156)) (node (lf 565315) (lf 139649520484396) (lf 565315) (lf 565315)) (node (lf 17114587351) (lf 16845946950) (lf 17114587351) (lf 17114587351)) (node (lf 3326231) (lf 1153035863346249742) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221568645) (lf 3342681) (lf 91265370996758) (lf 13221568645)) (node (lf 61026049810447) (lf 900819985864507408) (lf 1153056760912593012) (lf 61026049810447)) (node (lf 8560226109437932765320) (lf 112162400469046) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 78074452492296) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112159649513604) (lf 105564055535632) (lf 8560118002699601379364) (lf 112159649513604)) (node (lf 30239992635415) (lf 8265006123018195828766) (lf 30239992635415) (lf 30239992635415)) (node (lf 7718232147) (lf 9371954907919625748556) (lf 7718232147) (lf 7718232147)) (node (lf 9224480056519836713138) (lf 1153055654153191432) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 1008900885470511148) (lf 127555697705016) (lf 1269907)) (node (lf 499765) (lf 123156577386536) (lf 499765) (lf 499765)) (node (lf 12765696389844770111562) (lf 1130511268542185492) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 141304358953199) (lf 738668406630432782) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 127005875364007) (lf 14362632278) (lf 1044936275868319800) (lf 127005875364007)) (node (lf 125907840344261) (lf 7896071250339426730030) (lf 125907840344261) (lf 125907840344261)) (node (lf 17248821469) (lf 1130511270958104632) (lf 17248821469) (lf 17248821469)) (node (lf 3260709) (lf 81371108392980) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 1044936275599491094) (lf 4764917767)) (node (lf 1071961176664227982) (lf 1008918473160097808) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928820162573) (lf 109964048269376) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 6789149491433807593480) (lf 7449976939) (lf 7449976939))) (node (node (lf 86871016292486) (lf 1597456) (lf 1107975676206186532) (lf 86871016292486)) (node (lf 1107989974220161190) (lf 123155906297886) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 64327135043605) (lf 139653010145376) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 91268860657676) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1843393) (lf 900827139937992756) (lf 13288439878) (lf 1843393)) (node (lf 8523358271) (lf 98967589650476) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 10402594838) (lf 1810525) (lf 1810525)) (node (lf 141304224555201) (lf 9076536752677232869390) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 57727112224777) (lf 17047249022) (lf 1044942872669519940) (lf 57727112224777)) (node (lf 4899528711) (lf 117659421818926) (lf 4899528711) (lf 4899528711)) (node (lf 1892547) (lf 138001863344196) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 747678909252026388) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 9002902902068126203924) (lf 1106053)) (node (lf 1400875) (lf 1134999473395925008) (lf 140750776631366) (lf 1400875)) (node (lf 44535120453641) (lf 7822320306140008218676) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443580645) (lf 114357464399952) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004103) (lf 3449251) (lf 17180590102) (lf 13490004103)) (node (lf 64324987297813) (lf 6641602572536254922782) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449747471) (lf 139650862661696) (lf 7449747471) (lf 7449747471)) (node (lf 17114718443) (lf 7305793433487435923464) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161191059) (lf 10603749406) (lf 9002839861568947552294) (lf 14161191059)) (node (lf 1007677) (lf 7084369471799921393704) (lf 1007677) (lf 1007677)) (node (lf 65426781003847) (lf 137997836976136) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050111280234678) (lf 882782498684698636) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 95119098552453) (lf 12885450816) (lf 2097260) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 9371864818334892130348) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 794719) (lf 1130511269750145062) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 1153022669206519822) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3408207) (lf 1153055654958497812) (lf 1409359877)) (node (lf 11068316684945203691532) (lf 11677319184) (lf 127550597431384) (lf 11068316684945203691532)) (node (lf 114912455614661) (lf 138550545711156) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798631) (lf 1130537662458789992) (lf 7986798631) (lf 7986798631))) (node (node (lf 1140957195) (lf 3539327) (lf 108862657576996) (lf 1140957195)) (node (lf 134702322458773) (lf 8264952079822667284510) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395977) (lf 9371954905720602493000) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753462165712) (lf 9076734907762302648328) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 30238650327047) (lf 11275624488) (lf 1071947978161979430) (lf 30238650327047)) (node (lf 1466523) (lf 9298059825442386935848) (lf 1466523) (lf 1466523)) (node (lf 53332287332425) (lf 140747891376140) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224719037) (lf 1107962482066653196) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 30239724199943) (lf 13690830915) (lf 9002902921859335503928) (lf 30239724199943)) (node (lf 1614019) (lf 98967723868206) (lf 1614019) (lf 1614019)) (node (lf 53332690018385) (lf 2056280) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473693) (lf 1098956382189322254) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 13153894422) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 1144014369366392848) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1663051) (lf 9298113876334496874550) (lf 1663051) (lf 1663051)) (node (lf 1621353597059760168) (lf 1152999579059339272) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1171471) (lf 109964249595920) (lf 1153022670682914852) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 109961766567966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309199059) (lf 9298122900026426048596) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 1152999579327774732) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 156136825651220) (lf 1135001675037114412) (lf 135252279214136) (lf 156136825651220)) (node (lf 1024061) (lf 139649252048936) (lf 1024061) (lf 1024061)) (node (lf 2056413) (lf 1130531059751780372) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106302) (lf 891790796242731022) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8486285992611741450374) (lf 15033720928) (lf 1153056756886061112) (lf 8486285992611741450374)) (node (lf 125907571875973) (lf 7896107279136445759534) (lf 125907571875973) (lf 125907571875973)) (node (lf 876645) (lf 1044936279022436408) (lf 876645) (lf 876645)) (node (lf 3211559) (lf 6789140490831622602772) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 107759387836438) (lf 13355786375)) (node (lf 7717969971) (lf 14227767312) (lf 7717969971) (lf 7717969971)) (node (lf 114912724082885) (lf 7896125303430559924288) (lf 114912724082885) (lf 114912724082885)) (node (lf 1126030764498567338) (lf 9002758780282980319240) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 783713206178758790) (lf 139646432993296) (lf 1153049058962374692) (lf 783713206178758790)) (node (lf 35737953558569) (lf 139648580960286) (lf 35737953558569) (lf 35737953558569)) (node (lf 117112149942421) (lf 747682759421771784) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975260759) (lf 101164465455116) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 319523) (lf 12080930868) (lf 13959364688) (lf 319523)) (node (lf 4228243487) (lf 8264961094718503436332) (lf 4228243487) (lf 4228243487)) (node (lf 794717) (lf 135250333057046) (lf 794717) (lf 794717)) (node (lf 3187075) (lf 8560036925811680657422) (lf 3187075) (lf 3187075))) (node (node (lf 10920940896786378440712) (lf 810734797835190288) (lf 1044942872938086468) (lf 10920940896786378440712)) (node (lf 127008023060679) (lf 9371954891426951331886) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925283) (lf 1130534361507938372) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 108861583835156) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 936830093601931284) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 819749693805658128) (lf 9076897071433748742214) (lf 90068884478223274941366282)) (node (lf 48933703852101) (lf 9298059832039456702516) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547813) (lf 1130534362313244752) (lf 16443547813) (lf 16443547813))) (node (node (lf 900812293645844612) (lf 3391869) (lf 140753863868438) (lf 900812293645844612)) (node (lf 101716973740197) (lf 8264916051025648255006) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322920488879407054918) (lf 9298077857433082495048) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17114718383) (lf 882780301003620360) (lf 17114718383) (lf 17114718383))) (node (node (lf 3556941843) (lf 878296496611885096) (lf 9002893904764476096550) (lf 3556941843)) (node (lf 1007659) (lf 100066832859176) (lf 1007659) (lf 1007659)) (node (lf 103367511432038939215151174) (lf 140754333794312) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056315) (lf 891789697939456012) (lf 2056315) (lf 2056315))) (node (node (lf 125905424130181) (lf 1135014321366990912) (lf 17181884534) (lf 125905424130181)) (node (lf 175926223011896) (lf 9371900847131911159852) (lf 175926223011896) (lf 175926223011896)) (node (lf 8523604055) (lf 137999850242086) (lf 8523604055) (lf 8523604055)) (node (lf 3457297) (lf 9002893891570336563214) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3293523) (lf 891802890870751254) (lf 2483134469)) (node (lf 846771849111306380) (lf 864790088797028368) (lf 130849266565208) (lf 846771849111306380)) (node (lf 114912455614601) (lf 7822284278442500816950) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 76974940848136) (lf 15638257863) (lf 15638257863))) (node (node (lf 3020038157) (lf 94568939094032) (lf 11006738468) (lf 3020038157)) (node (lf 9002839869819446395028) (lf 7896026205547059920926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396644407632368042000) (lf 8265096220299510841420) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7986896947) (lf 1098953083654438920) (lf 7986896947) (lf 7986896947))) (node (node (lf 10256777044239291965458) (lf 810742501865848876) (lf 8781695105466144456742) (lf 10256777044239291965458)) (node (lf 2056347) (lf 112161460944936) (lf 2056347) (lf 2056347)) (node (lf 1549287205854937160) (lf 1071941932995690510) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1153060609606779068) (lf 1153056753933271052) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 88859811120682653817520134) (lf 1144026468625399884) (lf 8560226100085774745656) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 7379517380278345973806) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 2056300) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408159) (lf 738671705165316116) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3473761) (lf 15570108438) (lf 1105927)) (node (lf 131403384971407) (lf 12885426192) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772262603) (lf 9371954895824997842998) (lf 15772262603) (lf 15772262603)) (node (lf 1621353596925313064) (lf 90169080578056) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 25840603766799) (lf 116559171977232) (lf 891802892078989348) (lf 25840603766799)) (node (lf 135802102669479) (lf 9298077834343338311710) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309182611) (lf 138552693194836) (lf 16309182611) (lf 16309182611)) (node (lf 134706483601589) (lf 666609717912698892) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1288063580368977934) (lf 819750800632234030) (lf 13154058308) (lf 1288063580368977934)) (node (lf 12685058221) (lf 9297942734051098345516) (lf 12685058221) (lf 12685058221)) (node (lf 2056415) (lf 1130538756333289492) (lf 2056415) (lf 2056415)) (node (lf 17249067261) (lf 6125057700878335901710) (lf 17249067261) (lf 17249067261))) (node (node (lf 31338833174565) (lf 1135030264486920288) (lf 891820485607211076) (lf 31338833174565)) (node (lf 125908377182341) (lf 7822338317239982850094) (lf 125908377182341) (lf 125908377182341)) (node (lf 106994141370981130044981282) (lf 1130537659237564472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457321) (lf 8560027921910960783380) (lf 3457321) (lf 3457321)))) (node (node (node (lf 891803995215036551) (lf 3244397) (lf 1044943972181000214) (lf 891803995215036551)) (node (lf 16308936883) (lf 15033171984) (lf 16308936883) (lf 16308936883)) (node (lf 114912724033677) (lf 9371864829330008408128) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 108860778528776) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361882121) (lf 878296495940796446) (lf 108862791794726) (lf 44531361882121)) (node (lf 101717107974313) (lf 7527046293573482151976) (lf 101717107974313) (lf 101717107974313)) (node (lf 134704470204565) (lf 828747552714588168) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975031351) (lf 127552744914956) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368227) (lf 1008913531129298998) (lf 17181573200) (lf 1368227)) (node (lf 12953575599) (lf 7896071249239915102252) (lf 12953575599) (lf 12953575599)) (node (lf 8389369933) (lf 16845668388) (lf 8389369933) (lf 8389369933)) (node (lf 3285391) (lf 108861181181966) (lf 3285391) (lf 3285391))) (node (node (lf 101716168335497) (lf 1134993975837704208) (lf 140750642577476) (lf 101716168335497)) (node (lf 1035945575462789314) (lf 7527091336166825705524) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8929278100447367282850) (lf 936857584546742342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211577) (lf 17181081620) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 81371108933652) (lf 1597575)) (node (lf 11745452171) (lf 954857684640038928) (lf 114356457766992) (lf 11745452171)) (node (lf 48933166948361) (lf 9371864822732938641460) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 138004279394392) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3506557) (lf 7305658340891777351716) (lf 9597722763)) (node (lf 134702322573461) (lf 6641611579735509680158) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879004368910) (lf 9298113886230101524552) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 17248936169) (lf 891787498916200456) (lf 17248936169) (lf 17248936169))) (node (node (lf 10182981059645083369476) (lf 819747502097350696) (lf 9002902911963730853926) (lf 10182981059645083369476)) (node (lf 1548459) (lf 105564391079976) (lf 1548459) (lf 1548459)) (node (lf 122060220809414) (lf 882790748511567884) (lf 122060220809414) (lf 122060220809414)) (node (lf 2072827) (lf 8560226075896518934540) (lf 2072827) (lf 2072827))) (node (node (lf 125906229436549) (lf 954873085252239432) (lf 8560172056890246201400) (lf 125906229436549)) (node (lf 17248559293) (lf 123156845821996) (lf 17248559293) (lf 17248559293)) (node (lf 8523603999) (lf 16845832248) (lf 8523603999) (lf 8523603999)) (node (lf 3162391) (lf 9076689875064563744782) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 3178841) (lf 1107975676205760534) (lf 4630814725)) (node (lf 846771849111306380) (lf 12080021520) (lf 140753863868504) (lf 846771849111306380)) (node (lf 128106595131529) (lf 8265042165009354391606) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 630578720528236552) (lf 16040911015) (lf 16040911015))) (node (node (lf 5167751181) (lf 95662008287248) (lf 17181212708) (lf 5167751181)) (node (lf 31339772796967) (lf 9371765731446508404766) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206729) (lf 117661435084876) (lf 15101206729) (lf 15101206729)) (node (lf 16443662515) (lf 1153049057083326472) (lf 16443662515) (lf 16443662515))) (node (node (lf 1515669) (lf 918828892922937388) (lf 107764488110136) (lf 1515669)) (node (lf 4362575917) (lf 116559507521576) (lf 4362575917) (lf 4362575917)) (node (lf 761931) (lf 1130494775867523092) (lf 761931) (lf 761931)) (node (lf 14093884496544902529086) (lf 666610816082149390) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 127005338443943) (lf 14228676692) (lf 1071957873766629432) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 100067235512366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490641) (lf 16510050422) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522847) (lf 891794094777614356) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 2097174) (lf 4764803079)) (node (lf 855780147877691534) (lf 954873077803057168) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1679437) (lf 7527172407557188288576) (lf 1679437) (lf 1679437)) (node (lf 15638241449) (lf 738665112927502344) (lf 15638241449) (lf 15638241449))) (node (node (lf 3154370575) (lf 123158389325840) (lf 1153030367264423972) (lf 3154370575)) (node (lf 9076653869361651925158) (lf 9298113863140357341214) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135158293) (lf 9298167937122211463254) (lf 64327135158293) (lf 64327135158293)) (node (lf 134705544077493) (lf 936825693675896844) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14966579343) (lf 1008913530592428078) (lf 17181474884) (lf 14966579343)) (node (lf 1564735) (lf 7527082324569524437036) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 2056214) (lf 1728667) (lf 1728667)) (node (lf 17249067201) (lf 7305649321597894688782) (lf 17249067201) (lf 17249067201))) (node (node (lf 57728185999399) (lf 16912449603) (lf 8560226106682844512324) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 9298077843139431333934) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 1130512371275055172) (lf 1876163) (lf 1876163)) (node (lf 3457325) (lf 7305658332095684329492) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 114355115524118) (lf 40134926016521)) (node (lf 8929043885775664726162) (lf 6420223629252828135454) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117504253868195217548) (lf 9298113881832055013440) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429788191944442740780) (lf 134149546344456) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1225023080250851336) (lf 878301993499017246) (lf 130853024677926) (lf 1225023080250851336)) (node (lf 12416639145) (lf 7379481348182792060968) (lf 12416639145) (lf 12416639145)) (node (lf 1098995421161226388) (lf 1130512367248523272) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310421687) (lf 17181016076) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29140078370853) (lf 918839882200670272) (lf 16375513176) (lf 29140078370853)) (node (lf 12819292319) (lf 7822320301741961707564) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 1130534359360454692) (lf 15101305037) (lf 15101305037)) (node (lf 3416479) (lf 9530343438) (lf 3416479) (lf 3416479))) (node (node (lf 128104447385737) (lf 819747494782369808) (lf 936857581392625734) (lf 128104447385737)) (node (lf 1035945575395639430) (lf 100067638165556) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 1044943975603830854) (lf 7047258181) (lf 7047258181)) (node (lf 3522875) (lf 828743701202665492) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p37985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1934434889111121be29cfc1750096068253fc3650b264d0a375c0d901b629fa372c6eb0bba1b929cec7190aee02ec99c8677046222743efc87f0fbd4e6e3118652a73318640d4539789de15929cac09f01894e4e35d86e2a7231aec30a86e2a71f1a74355538d86fa0b72937c24f0e3649ba9c5c80110e1061e0b68037045a061a9c4c6bb26f94e1e04f80e48e271c8438f876a8e1f1c3c2f2871283a705dc32181d2a70b0ddc977538381d2086c04f823ea7030ebc2be857f07c14dfe45787ff8632203c3ff42d185a222a645487f3911e1fca9bec63b0e8e1c329bdc2390482086c06353798a3e1c2a9bbc09f018d4dd60a480c6a6e7133c36348839126220a9b8c09f01cd4dbe0bc821b00514db616181b6a6d700742fb5369875201a41f648878f8e21f4443536784e60ce29b2c1770c7e17da9b1d2750f114d8619085648f871f0c3c5c8930f154d7e93a8868903b20744488788a64f006c993535d8432097a6ebcdd7051235529adc5f70e461b042b2535982da4b340c5535786c60e3a1dfc3a7077d4d56448881ca6a70b0c588535182da061a35ec7230d794d3e1d385ff08320efa35ec6bd0ac94d361448601007606223fac5ff083a194a3e6c2f30f9a22443fa534b8dba1cd29a4c4510ad611aa9a3c5a902c103362d583870ea5032e065801101994d1625980fca6874ccc2db53418b060f1423f533f8e42169c3838750a67b0dbc06f815a90870d8c421533b8db21b4c2fb5339869a19dc3955337868615b42c693358b724cce1c9876190b2216c40547378e421d841aa85810e6d4cc62d187210ec24cbe1bd8752a65b16dc272814ea657161c39b530f82ea011430b82a703f6069a97dc05107b54afe26a80270036148428f864107f51dce010801b0b52039a3b8c00d0ee61dc282dc66b08b903260518471019141662dc874320a7228c42943ff870a1d52076c61107b101f630081868013016c004805f20a101ee1c0874e801303dc02d905300ba002402d9040801301ec32281770762016c02e805f00b2015c7a592fb20b64c441ff842f04ba413c97281cf05fe016c03e90550a0a4c3c7dd80591e96015c12e80e9014a008400880ed02be057403c820d20aa14146af8d5d09e20b6419c82a9025a416426c8469001113c6170852104e61334096407b80b6017402f805725f64c442179057209e016c03d807d0c3e4afc234905889db13b42788564a65316b40b453278042039a992c27b06714c8e2c1848290870d0c1c947f7a6261fda3bbc86d09b214de3bb88430a6d1d563908754a6430e2c0b4531f875e05d40298028a63b13342b252c3800e0004961479b91261e6a43dc869112221ea98dc35102d14c66989886aa62f186402983dc9033214440c52c3823e4b0c29b531590824c4e44987c2a62310d43e5c6372609043608683388efb1df43e540ab829202aa987c4e301720022986c86d261721f44215309814e039a983c28d18450fe61d883f8a60b0ec41fd52fba0a20ec497d53038c7a191413052f987624be2979c18f00511ed697987b4a6031a0413252ff893249c63c087ba8f0f1e1c3da4831a4e220c297ec72103a618fc3218754a5f7414482092f98c8a0fea97bc17703a54bd63af83a2905b20b4979c8a510a54bc6091812700514bbe10c8264a5db160c27d52eb8b1e15bc24c878710594ba61d883fea5cf0ec432283fea5cb05dc32281d2a5c70c1c1a983a2a5c3229441652df902e1e7643e879c90ef222c43b52dd8d761b82299d2c50a654b0e961879aa5b716041ac92d98e3e1cda96bc89310254b5632281d0907b229441e52d38d021272968d29510a91e063c088308fbb22643ee47878f0e214c2dc52cf912e2152966c81910a21f22965c58709094b261a992a48013002400083bd258f14dc962c8132587224c42052c18fde223c3d647ab90aa1dfe3bf87ab029d1d3e390874ea57f002400085ff077e4af632992bb9026224c43552b9828a0524073489b8fde223c44d52b78432098295ac219032208e2959c5d90e194ac63d8889ea55f02b495252ad8c761c32955c12b07a6140a954c2e7065a09a2953c17902f60ce2952c21904794a8e3e6889110214a8622c8564a53f0c7c130529d8e3e0d6c39c52798e3249e294dc06b012e0044073527b86c249ea94cc7810f2e03f294bc805252b22643d55293a4fa0e3a3ccc80b01fa1e0e3c18798a52306341ab8236a51f20143f6c8990fd94a361d983b50ac94a2e1a6857b24a14a260618199047d4a1e08a86c909f94a161399280a50703642ce9266a50308641ab8338a4ff15ec0a7527d912e20125dbc36306c22eda93dc26d05a149e62bd8728a4ef18541ef527591221f32075c0eb003203b2939c803071d217e457880d871e1e163c2880c8fd31e143f4476f8ede217c2eb526fa4de1d0a938c87f115549be45587e590fe1f923f0c8a50fc149b626684fca4d7064c10448979132225a934c06b01cd499e1b2839324cb056c931c80324c322943da525f82b6497645687bd90b61ef2451c8a51145496e1ab8238a4b30e4c92bc8a3114a200a92ac36324a70d041c980b7101605443d8c7830f61494605b8151249f03f4926c7ab11321e52925d24b171602e4510524b816e02fc53443978b1e16e21cac39706160e52924c56f0682053a2dec45708f916ee2de853d0b75) (ReplayFast.packedGroup 6 0x40fe81c8509207d3f3e8608fcf218e0904862544983f201b404b54438c6a501aa0cc1770c7e074401482790225229645290aaa78313ec2ad847ea1bb142c28690dc8caf195c7ac53bf8f7e151a32bd3b72162123485746558cae173432a53b989ee49da9dbc06f07f14e762548a0aa6f312a446e534b8e221c2c1bf93498b56058299cc459015535ee6bd8d7d0ac94aa61be92a8a65b1de43e952fd88ca0efa955d27b0bfe00f443592d7078149ee2ff8650a4a311949a748a5a16a077c84c48998c7e073a448c79d00190ff632283fc911f15bc996488d8c864de2445c415276d22061a5925090ff01a4446487d869a4e72433c17725f921961d7944290c71044a0c485b875e4f0242cc3a9277101f60b6807c90a31c6499c484f8e3e4d2a426c4a52691212e2c192aa8e5b1c64396418582da06120c5c16d0315060e0b68182831305b40c443bb874e0eea1dec3a707790f0e1d383c290930bac93d41b982de06e21f6c3a907d906d60b781b4836705bc0d9473f8e361cfa3a2c71b0e891d0638d87408e7b1c6c39e47298e321ca2395c7190e551d0e38d8742901f10749df47bf901e1efa3d9c80f0f65200642d8858842f200410b477b90021dea3c8c8010f21132e42884ca8ef321443bc484590a22112411c85110451e9642887a4905721fc415482790fe209a3ebc87f0fad1e5e43f87968fdf223c3f747d991321f623bac8990ee920a644c88288d73229435c47eb914a1faa3f8c8a50fe109c643e8270906b222c41a476d91221db235cc8810d71175e43385d6906f21942eb47fd90c6175a2a3c84f0a8d1fee42685468fd721242a347d99096151a265c83709950c663fe83188eeb1fec18c42718fd609c210bc7d9042d00363ba800c8edb1db400647798ef200323bdc77b0019511e31e83f6a79f01a49e753e388264f8a15dc3b105754e660ba9398a6e71c8c9b941878c0e061a9a3c145268d416e1d9905aa6571c7c995533d8b3a4cf29a6c1e526994bee1d792faa65f1c8499740ed875e03b2089c14702251b1e39186c6844b05e4112474d8e421d323a8c7210ea11d4e3908752839f05dc0e741cd82ee073222ec3b308b906a60ba81a8834f05d40d341a382ea068a0d2c1750349072e0bb81ca87b70ebc1ed43e1875e0f82337c7250cdd1cd638f87348e671c7c39947318e3e1cc21fec3b107f909fe0bd827e834305d40d04161828a058239cc71f0e7149e61a7927887bb0ebc1ee43d9875e0f6299fc381267d033639080cca5cb01d49725317875e4c5aa22c5872539510e23b83dca8830cb419382dea863133428e4241883a50c211dc23b063e0902a1fc43326094ebe032816f27de4ea49d7543d8c824c12a1dc06f26094efe01e93bea8730084062543780de50d631e9304a50b0df494247d590021f529f9c1df27e550ce22c8482a83718eca0d5431807a1fd495d93bea763077c9d8535fa6be194aa17c771103d1e9e3d38138a85b05dc16b864303994f660bb93d8a85713a442a883b913220ea9dfc3a70bfe4efaa14c033010d509e0aa8168a84b4e2ca0b5423a52e0e32a0ac3a92829508632182d72759507e010812c821f043c2b2539789e64e5a1e0c3a7078106de0b781b6a7e705bc31293f2a83b0d6419c541b8e8e1c2aa0cc5fd2735505e0178086a82b142c1f652d582ee0b5c96a541381461592a08c07325d14f6632193d8a81f01d4973538ba7161e429f5c51b27d54eae03293aaa81b160c27e50598b224162449c4f3028521d644988748ff322943fc83188f471e8c43e878ca8170414271803d023d50261ab82b8a80f1aec385488d8a162232a02c28d09ce047a446c3a91119500e1ac82b0911b0774318940305824f3a1fdc3b10c6e10e41fd46fb82ee4b52281c6fb111a1f5227fc4ff0a96140a045c06901151e9e3d38801108d0f7e1d783dea8074f241f65401865a097a9ffc5dd0e154ff631c81f927f710fc9ee53f9807a138c08283c127ef04e4408879f91221e7a9fac04902594fce16081b6811718b49e4816f0115204e40984e31126210429d53f18cce19ea9f7c10502714f269e48822a7db016c043447b88f611cc2b253eb8a3215929f4c049018d4f9e44988130a494f960af80e6a7c7017c31653e185b20b6c19c488d90022232430c89310c2175a0e8c17703a14f7e31b843127bb184433253db800604e29b6c16f00ba022e317936c81130224000808aa7b30b5c0e853d7a52a1eda9eac22106711e2e3c58812a7a700cc29253d182de18bc16581b6a79f05bc31881b68c5b0ea4316850907d94f360288142a797208c428886f0c9921c643887d4a7630b0414687cd27614f2642887d2a78f155423e53c58bd61a72292c3a70c1213841e045238a46154c29252f980ea4be29e1c4cd0a414f0635d86150bed4efe27183c0a7774eec09c5277875e49da9dec04926ed21c640088710c9d4eee9d38820a77318b428a83eca76f4e6c02f878f90de021c172c8510f1d0b8e171832505c94ed63078664a69b05b49a653b38dc209dc37253b182de4ebe3128065036d4eb635d871087ef0ec41fb53ab82de041416081b702724ea63e893a790fa1e8a15dc07307f50ade15d831d056d4e9692e8158a5ab01d496a53a38b5214829d0d3a118160d345ad53a186860cf419f8b689113153c2a483810ea11be631085fd0d66)) (q (ReplayFast.packedGroup 6 0x704105484f8b0a0d6442745378a1214dc31655bb8c8a01d4a6855b9817e0542adbc1bb2b6b0bfc10555b3825256c61828142ab3f14bc5305505876a0ec428f4807894a15ac05f81512a0a567a323c1bf0c8d1fce3f98806ab5f1c94ad6c66b0ac956ae0bc817704bd56a625d83c90899569e2c8871b0ade1f62ad2c4cd09f5099e1578266ab47087c13255a1875e0ecc23e559f8ad611b2acec6d50db617daacdd0530b6d49be10880db24dd56662f285d90dcd565e22684450c6e4ba2937c3710d1649baacac1bb271a082c196869f04c1564e2b7957eab2315bcabf92d10b6d563e256858f2b1b15bcac5d57f2b134b442dc55878cb20fbc22155858ab61554290558382b656063da85b6aaff0d2c05b8150959b16442c98accaafb477c754840923f9429672f90eb03c24292abdc0730a4d099e30b81a884c7099c1938262aaf313143f555778eba55c634b9570aaeb1c1c1705573982a0bac6205441837651041305571870a1d4aab7c68b049d55b61c7956ba4ae1d02ab4c7e10495559e32181ccaacb084443e556389aa044aab0c35525b1557e2a58520aabb01c40e5555b86e6167c3a155598b4e4cba3f4c24f0fd2126aa93c1152a4d4c0606793008fcf1ef43f35557835a092aaaac1bb04c1554e3f0824e90a315dc428489b8d9e226a236c45108d955460e2938caa9f1de441b554d8d9249e2aa5c3670e8155261789356aa8f0d243678728aa8b0d6ca9655438aaa120aaa0d2930e5154fe1c7927d0e5554f627e953b8ab6120a44dc34911361ca23dcc7f30f7154b62c0952caa7318541ee55378c7e0732a9ac697070a09840388264aa67228c3a1553189a2044aa97c1d921f954b63b192d8aa5706341595529899a147a454c74111520b3aa93c6c9056954960d682ceaa47114424d552180e200a2a8fc08d041949c6938849aaa3b0dcc92f8740aa3719041fb55198d161d0a44dc89b0529545e3a18831093554561968238aa27133427c5511864e08e2a87c6f70e81543613687f8aa1754142355509868a15c405f8153823a054aa83c63903991fa63f48832aa0b20ac3d755038c8250eaa80c6ed0e8153fe30b81a2a9fb11742b254fb8cee214405f889d105611b2a7cc04f034153de37682e0a9eb06ec12f54f38f021262a78c61303454d1605d80d702b64d14a77c7970f75207602e84130c62021c40e83eca9db138c01e92c7078153ae30994e9808a0692966d4b105160bca292c03f29624b3429254e78c6206d2a0ec6e70dc209cca0e4f5b80e23d6aa72c7c905ca02260448086a9c3189402e8f65036e09b41b494e0a9c7027c07454e18eea1f8c12754df80e650d2a6ec6a10889515627394549e8f01c47a347f58c4a1fd2a47c02f083e523aa6dc8030725060e1448182a9b3109c32854c18c325302a6bc00f034d535619c94d38d7e09faa68c61900a65222a67c1cf250a0742a66c04f0c2e0abc0d354cb809a0f6aa64c61900a60f8282dc0a320b5531e3368224a98b00c404354c38bd6176c373408980120222a60c05307bd439e8738188a97f09247b254bd885e2192a5dc611087621929dcc051277121960268864a91707d4a4554a78c22529aa5cc50525d152de15281a6a9630a2ca5854b585ca0202a59c60d077d52a631b94a8a963182c0c452fd8c1a4bf2a57c129056952b622b866e8fef09cc17042f38fee0bca873d0e7023d52ae31b8431276952a621a82baa94f10c41ee54a58c8a073aa51d2bd077d528601e82890311527e30b81a6a63300fc203818926324e6aa4ec27306fa0b82a4dc5490a4152662ec9304a92f0d5c9525495825249b2a49c1ff008a01b4a4554918c2606923bec03f0c1a523c144881b0efa0622a47c4e307815236285840b07d9522e31c8613291307440e781a7250a0692a43c619034d5216193823ca90718640d2546b8bfe51aa1fdc06f07f55206a0a850b0a6f14dc410542f875250bca0a547f90d61942a34c04503414fe603787caa5cf01bc21c8096a1cf1e743e3503f808e10fc04b4f678c02194a7b2c62503c206d2243c05d03c2505a240c4810a9a121a7b0ca7514ee3d7e2948a6e9eb7097431f92f69e8f097444c4f39a07e142c873465789ae1b0c089406380c601b4a34865725ce3d7a32bd46900c6195c20080951ec24fe47b286291e8e019c285941510424e9c036813d02823ce47ad93ef057a0b140e886431ecd4fe67b08095075201b4200863f03a20af409e8f391e8e019c28593ef274e2084a0a85cd0c464fe47b1843f1eb950560339414a8fb214c2db547b8b6e1f6442a54798a1640caa37c273056151a6a34946ea8ef190c0e7546fa8de42baa3ac2210bed51ce435864ca8e313dc1f0546f80c601b4973546d85e228fa86ed0dd206d51ae4078241a5761932031cf5928d2195c858814100c610e48574063891a42644528063080242cc8578433048242d29a7c463269d51a624690b0a8cf0e0419c5465a6162082a2fc62d0a12517aa31c5810e6151862fd864ca8bf20849858538a8bb18f497453f380ca4fca7e7c7eb0f51204e409880e848319544349275027a18947e793f3206a09047db545b8afa13ea7e7d0c70c4a3f3aa2cc57f08f9494601c9250a8af0e8c18e82dca8ab18241e05453a166143485e545186360b9aa27c047289b18441ee544b8c6a1992873c51521cd) (q (ReplayFast.packedGroup 6 0xf1409484feacab06fc102565386c259461c9964f900a593694a9648ac972e8cb24c57b2afd591e1e284feac8b0cb411f5643853608fab20c11524fd58fe127963d8fc2200ab1dc0952c730634106563786ae066caebc219047155d634886950bed4d161b79344a0b31c6c82c53618b0e4d8294fc377253d09062148240a9a307cca68552b8c4a575a403c34b100d206602e8818a633183498c4813883a204a9b5c61f28c12bde2fe8af69bff4dac6ff551d870255d2937c59b24dd52fe2cf951c8feb077c3fa548d86ae54aa243c429090d060e01d8182a5fb019ca46471d80ba52fa01bc03725f91ae638e86b889970eb4265427182e609c210bc171042d58d61a595b8ac5b167cb16550f86da543ab03c34f2c0d57d603795f4a96700fca5954e780d2539aaa3c5732a8d4f4e20f93d2a8ab00f4a2a485980ce2162a38c61528e1578e1d895e2a907014ca4154eb83fe53aaa27c43f289d0ff603a83fca733014c9cc53618e3e11bc9b092d8ac670e1434d81bf256d56e62bc95b8ac6315e41c892972b7158be0e0806b040d58b61b98740aa4f0d3c2bd9295112e053ca939278ac570d6409486dd056958a60dd938caa1f165ca8756278b460e043a856258afe12f42e55623867e0e32b10c5752afd587e2cf9261114605641628740ac0315e4b00561d8b2216dab0dc1bf0d2a4adab0cc75f265d34ae2c6856f0b6d34a66958d290ac9585e0ad94ef01fd224604d803511214a7e94f83a2ac2b16dc829d0530e8153d61be94f4ac2716ac1c38750ac2311442b88546ac1f0dfc16e560d865a0c74b05c18d047154861308265013e5482b04c3572a2a0acab03c57b02a15816193831b0479580e2848f52ac0302e40a855ff870a1a5c3a755fd870e4d22afdc36104220e3418c95f9857e092aafbc1f127b1222e01985ff11151a36333868c9ecb01747b242418bfe09049e955f5886e5792a38c05128e157ce15e82c1058a3da47c1864303a157c601f860d07815346036864329a157be172886f0ca9572e7238f7d03c23da2a50cf591ed207647234d9d828e05246ce535f801e4c126fdc3c5089906d69af81b49bef233c06c89029bbb52846fd8df7082e3772a50d4a11bca102c6f054a1880a100c706536bab9637dc2038de0a6a300fc30693509b9f007c9b54db18c1a52826cec175009600a26cacdb103d236726c5c3f10a3d36166c281dd1b3933de6c28d7503b233ca677cd8b1a1633bc0ef8cf69b1736546e781e11b1536560f481dd1b2937fe6ff8e12abdb18d49fd55eb80c24fbaae1c443012d37feae18dfeab9b051c0a495cca1cf182c14790e6abd3285405f8a3aabcf0ccc1908149018e032c0258238abcb010404b55e3828e05240bb807500515786039844aabbf148497455dd854a13f2aedc401010557662cf815aab93013cae455d78bf6078432840ef80e203baaeac64d25764942ae9c06b257157462bd834f0e5535be09986f71add529603a94a4aa7f15eca9f542fa7b21482939c14502d136b66c281e11b6136963d988a10e55357693092729a330c0c1d148919122047a40ec50b103921fe31893aa80af010c19985590652157c68c80571a6203c4679806d00de357412f8da51b5a147c285814110fd350606d8aa290ff36146ae8329065e05146ce82dd05822adc06b8bba80af015c035807300e233cc6d28d851aba00b40b786311b5a104c43f8d9d015e04fca1781051a81573e29093b6ab9b177c2f08028ab97103420c8ddcab8b051c0a483af008e00a2ae1c4031bd15396182820284cf013c133548f817e284a044c02d011136861d783b108912bde31086529283078c043481983ba021a021c333064208f44a08db51a32010c6d0804719e636b457b8401082610a440c4af7808e33cc0288d411b5a014c6ba822d005615642af948f03aa079c0f181d915ee36c46ce8d8527b218e46df85211aba07442868b91023a0be45b1548fa9ca061a57bc04719e6014c6ba80510aa2157c1e684fd15ea079c0ec8db11b0a18e49da40439a3236d44a0802b0c0a010c1168d75008a013c6798d411b5a107ca47881b0f2202dc041805b1ab92066ae28db0808715442b183b7090a34646da846912820c84199823d0086013c6a083b70aa2157cae18dac808715442b183b7090a34646da8469128200ac1908333047a010c02a813f19e635d423486051b3a078c0c38af70f92083440c83bf08021024ae2c7cb1b49010e6ba80431a82571414481411b395716190832f16be050415855c389f6138c5c254b5a96a1f22adfc0e704c9560e2c995829b73016c9f749419282570c1908333047a158c0a383290aa205240a28db51a3236e46ba95c5045a12141d7802902ee09846c295bf049203bc69855c386420ccc11e8563028e15440a481451b6a34644a08d75045a57142418485075e00a40bb85e911ea3614ae581d52b86061c6d287c10c6201a493a81b5048603bc06f8d30ab9705dc6c2891503b61a846d855c59aea08b40a381492b8a119c2348da91b420ebc01481770bc236141ee843d087633cc10381d91229250668c8db506420ccc11e8563028e15440a48175263e00a42428da108d2250405b88d4ab93051c0a481a502ea177c01455c786ca0e42ae2c147029224fc4a08028ab874c14ae0c4330862081aadfc147029224d44998028ab7b) (ReplayFast.packedGroup 6 0xdbcb3b5703ac1e5c0c0e7572382d25c261c08721028a583c19c95fd043601c4074563b8df2321a3a4d2b124f11be63a48c2919ce5c24b1d86f902d15b2e3ef87ae8fc7033cafe46f98df25acc1a196cb07251be6b3187e30df25c8cb92cb4705de314ab91d68b0dda5acc1a18393100a200c3f8835717d6549c1358b472a4a314ab90d60118895c7eb008bdaadff5acc1a18393100a5be694a83572df91be6b5983430726201444b929510061f84b318357070e16ac20086812dfe1d1c34f95fd019e1be4b7c824f041e5bea9a4c19926ed1be68799147229e413416586f924f11f8e06683870d261a3c34096132cc605143908357254e5acc8a896f901b64d2432e87e30e225ac49a347e3868609dc35d8339056a083c08a824f0fc64a5493f53499f0a1ac406686930d1e584c25d8387028a1c841ab92a726925ac40cd937b001e4e0a9a4c357070e051439082770d760ce415a82b3043604a4a64934901d15c7604a844a92bf452c87982450ff1251e4a385f70422257ab8dc4a701f958eeb1d8168ae33549c3db556986c6210c1089569100558ee139960f07020b8438295fd00e2073c331963b2c9f2facb278b9eae2f1b8415a571581d257f2b26cbeb173e0d8c108964cadaf58dcb6b5709ae12339c3a48c2902d21a5c1c2968b2e2a594e5cf83432ca6314ab8ac219256e190cb3196ceae13339c3a4970918515c4e94b8392ae1b160cb4b56838cc65a0ab84d70902d1536e93094daae135c34b845711900a0e52b87c3c509015c3643e86972d1609cc4e789d3198612ecb0795fd04a61aacb37865d2d0d5c26b848b9eae170adca4184feae1309cc34b83850e42086494096af2a6a4ae23a5c6970e955c1e1b1836515495c161ab9643865a590a9a4c08f2d824d22433c8672e0701c4afe5701a4c24cf2b7fcf5b02c15bf6b7d832d2a4d5beeb3c823cadf32c041778bbcadef083c19c564d849e59343f156f5835a0bbc87956f3878e5a6ab78c32d063e0ccca3a56ef865a0c7c15956ed81c200a2b75c1952dd3025410656e78bc2177c196831f043e0ad4159804f2dcb048401456e3ac9a1edab70c27712930acc15a804f0349251e4a389490bed5b7e06780feadbb1cacb6dd66d11415b661c98805252a052ab6bc21906ae4adc1329497047205dc04f80712bce06340cc94892502179cb6ac27500515b4e1ab9281254e09dc2fb47498e92321a6d2c583078a596c27c42c78cba1ac20abc24b058e055a236c5770cee11b244ec34d0af63694b24446d8176214444e882b08d956e61a685770cee1cac44f87b12b7111fe053809f08fd5b4636482b8ad0f1c14b4347838f06202ab67c2612d720992b66d6cb07295ad610f8268a8eb4a9ca3a83388e93339c61487492d6a0ba417c83432d660e34b65c805252a5b26b248b9ead8f012c9ca56c581b62ef2b59c3632d655ad661483052d695b0e1b09674ad6b339c61487492d6a05a2b60c07308915afe03893d8ad7b06ac0f756b980e20742b5ac697070a0ba42d583ff02c2038c9ec8261065a0c7c0bc822105f2050409f96b509761aac32e86592d721c44b5dd5050bed5ae635d86fd0572520cacb56b7a52e0e52b5ac343072a201494a96712c922e223a4c749190d5ace1b08bbcad63373c2fb802501d15abe1c292eead5b09dc19c56ab81ae056ab53d601196d555e2ee85d90e215096b2282b88f8b21dc3e24749abee1d24a12865d0cc61964aab56a586724a9c10e85f6aaaf0ba41ca880324c25a9c174839510061f8439081450b560e1c3aa8161019e5a94aab969186ae5a42b52c3570e4209cc37f8339043608746e780e8a84b57dc17486ab0942509417b818d047602b4b52884310121e5c07e80cf2bfa5aa2a12c6ab094257dc17483951006202493087e10f2e5094b5356a981b6036455256a797d64cf4573542586ae16ac1c38755284a058406780fd015a08f4aabc20f285b2fac5a38c5306c6555aa12c3870b5605141ab872104e61bfc382833902c2086c10e80cf01d203f46e780ad033608ea3a5c0cd02d11d26a12869f0d461d2c3a481692bee0d5c390814502820584af0844b052e01cc19c821b01d15096afb942501d650b435091771f0a03d40a08e80a85b03ac18282f9028254dc74091891f0a440c0f086eaa84b57dc17487210b560e1ca1286a122ee0e546e1880504364a540b080e900d63a0407b9606a84b584cafb8401060a50b4881918f231204fc0a0905f1fee3a0403281e1284a54aab52c343177a0d841c888052d474a54b0355f786ae1c841c2869704324adca9a8239052e57dc94085590ea957869c195e100d64e0ab50c6c10bed5a7e03595fcad3b06b4881569b889a110c03792e8ad3301b40e55697878a11f2b4ac0a504495a4e06c859d02b5370e1ab8dc32d2308e4b47c29706715a36340968b8b560e1c3aa5689852e08fab27d64f10855a1e37f85f6ad0b1664933568383760254105446d894e11b2b40c21d29594a4e1b09292acff593c1ca567d8d2e59ee33186aaacf302b4b0356778b32056ab3ac3912ce72014b38d2952c01499e06c9266acdf1a64a56487d8686214443e88a1062259b63c28392acd70dfc19c5669831a599eb0682b0accb087433756638cc658eab30c2e90729597e099859902b159761ab818d2c1a0ae2b2dc55b08f9596608a84feacaf)))) (q (q (ReplayFast.packedGroup 6 0x5a2a5e8d29519be0d645e886dd0e71546608a8129029e052c2ba80b71725337e2c3858517a1257eb3983948e97257c17c95190e96337aa16d7011005337ea8c895f04e650b466f871f06b258acb2081690702051406683392bfa1a3cb4a4cdfa85a02744af82730682337aa16d51912be09cc1ab96cd0e3e4cac399942d2e3f1b5436d963cad9b0d5c04e895f04e65c8c67456538376583ab20cbef174633542ba925499bf33a45f68ba12a3a0d8c1088cdf0726200c93087e12e4e2ba4b0795fd0356033c125563d82d20514b07837f06720b84321821d1b9e073a4afc95f2a321d2e3a58ce6ac630d04b1855f7812a1302a8cc09d19ce1d5c672542d86b206349bd960d1b8704941584bd186825a9cb0096211711257eb59809d19ce33941a083590eae0e4c4029295265632ba4a3c3412c0119a65de81ef8b36546204ec09d03de1c9c39d876b0cd20be4b2982191b8a370c37cc38302d119a617482f9060a251c1a18367072220243cb8805112e4a545a3866917a21be4b9d8b4706862f4437c895e995f58046614947860a0ba41a183670722201494a82f9168e251cb90971f01b61be24a3c30505d20d0c1b38391100a4a5417c8b4709762facb03894701e203cc0a08eb0928f314c37cc1ad0d1658f20f7c09d03de0ba4b6641ef813a0be418281ef2bee251a0f7c72705021be404e82f9060a0d0c0f7942d02d107beb598bef195e315c3b581ef169550b61c3814505f20c14afe80cf28592f46b598b01177a59045e8542d8e420d5c1a182e92d660e3440292952e6a0ce410788030fc250b2b9ac357065a0a5cb3c8236ae130d94b49570786864a0aa80d2f90a45091637d852281ff0fc4291409d813a0d0c07f8367048a09cca808392a9ef53dcb1655019006228c1be9500ae075304b7fc54b0ab61212b6fc383268d5906255964081ff027407f824504e606ecb078168ad9304a413a9530848b0914b294b2b82fa0ada07fc2810df2091407f8caf1696592c5d1807f0f5e02dc3cb84ab020103fe1a180ff2d924a54402839306ca2b9a07fd5fd019e2cac655807f2d921ebc3cb84ab01fd2cae57c974b16555b16afe8168ac9b05ecb6a494786862d2c62b82ef128e0d84a1143158d2e0332122c315013a0d9c1218244a603556c98095d8aa030b842cd950097331cac958960692ef4a544a3d607015a525a39fc5492a850c5614086f9013a0c546578357048609141af836506c22bac62b814504e6583c0dd92852a4e2d2c2ab84ab0f2a01fcb6f8160862b027434b8385256e05dc390973104325abc1ab8243048a0d941b08315157225dcb76819904710c563908217a4e64a1204ec315042e02741a1964d06ce0e4c40292952e7a0d9c1a1839310064984b278805252a5cfc1a183670726200c451827306fe583c0d5817705c21bb432187410e7e162c2cb868102c2033c0389569039e2e643808946ac9b2fbc4218805252a592a04ec315068659345f7836701395936b268216ad571c9410e8338ac9b0d8c1ab82732c99055e93087e102ae1fe2b28d6a92bb1593e2cf96aa842f085cb27564185de01fc1c68ca38f0603fa5a1c0d715d507be06d82ef035a01fc1c6880310121f843cb87d704a203fc0f7868109421924353421782d2085cb5982458686027210bc843100a4a541a196411086201444b8217019e0d5c18a906d19ce553415a82b7064a05f49a396c5108620243eb8805252a200c451950f1686581c17781ad01e207aa10bd6b30686091404ec3930af60d5c11388052e6a4a5444b96072c0249e4395809d0c06085a122c3431086201494a9641108620243eb8797100a225c94a880311460d5c18a8343048a41b4aa6972d056a0adc192817d2ca25bfc4af950f168606b465156ffa68e050c888c06b012d328e6518b4305de4442b28cc57195e2d2c17781ad222301fc0f5506d86ae59a2122c357062a0a0437c966310865acc1a187270ed65c947c7955d20da4444b2882452e69594640188a30e7e0b2c629564d86865d1c1c94315862a0a0439d86f90d025bfcb26816904e6583c0d595fd019e5d34b1ec36304a258f4421564dad665bfc1a1964d01b659445a9564d862a5bfc340964cadff0d5cb7f82732e450c56140873b0df20c54b8482732a3a5c0cb83834307262014ba092952e795d06401880524c24a54ba0570384e65a2cb0787050dfe06ac0bb95fd2e06033c4a3974d96a62f44ba5c57b2e9312ac440494786860d8cab48843100620142bd87e1252a225ca9396710496053c394831f1712045436494ad056e06544a35709862a5c240b45747aa4e2012b84c35704e65c22ba2c15b09565d0e94c87ba862b0c54b275741ae7e5c9cb248b98ae7f592454b573dac922d4ab9dd64916dd5ce625583e509315cde26086acacbb0e349318158987f0634102487995125c9c5a1431582d21c842d5838710ce051418a466981b62faa18ad6b3062a2faa10bc669042e21e433d495f987e12ac2bd9279029e03fc364811500fe597458a431586860e4c40183570e325cdc1078339062a5834b924315862a257ab9bc34307260d5cb9ac80510061c64a93826b0ff15cce1b7815aae63051c13a9280ae5f15ec1a78749029d5bb607196ecae5b066409282b6ae5744a484182c123755ca67b9955d21e55b8e06b836f0b325b8c0ad572781ae) (q (ReplayFast.packedGroup 6 0x8e411e819926ee2fac0d6966681df03bc34c83770df133be1a796008d3303bc34c837b070e05a234cd7510d32321a450ccef0f662284aa64cef822a2d0e1a7927e93b73dac1628f4892ef06b406d8f688d3303bc1cc80ef064e0d5cb0580ef06ea1a640d58ce506ae0734aae96990c720dd41bc835f064e276cb54978515122d0c5a5469981de0c941ab897701de0de41ba835f064e33941ab8699177a2ae462b8b43ac9e1edc94a96fa93b72fbc55296fb12131ea493096508d3303bc1bc839b06be0c94672835713b61a647c2890916862fba484c0ef0736440c077837906be0c946728357035a2a942cf976d2a4e0b2cbc7469981de0e6c1ba80cf0d3224245f74699819e03bc1cd837906ea0d7c6729763019e06b434c49db96022a245a597192c9d25de0c69759040524260d697628d332a9467795d881df391c1818ce5291a058c1ab80ef07461a640bb8ce52ba607140e396370ebe5b4c48489db06e6167c4bb56d3aed21c8c39285f6aba703bc0b1835707463394ae9875f15d65dbc62b497781b225dc3db815aaba73394077816306ae0e8cbb9869902ee0864ae9801f00e201b4132869f1b2a5b4aae9c1d10d2a4e140678ae706e6574caec560d8abe156428f4cefa4c25e0234cc3030d31241e2038e9c8d3358341ab80ef0746058c10c825f256e241c34c801f003a01ac3af869f2da633bc5a5577395122c54bb7c36b2d26574e4bb87b68d331a6495c976e8d3308641ab872101ce4ae49b88025046e066c34c49078432097c95b9725120e2424544869f2da6574c677572586e65c92bb7c9db13b25b4a077d75101de0c0c643563d869e58f2b33d6a91ed157ce06b977c9e9702b4bb74b99869e15ec5cc46698cd23a02077c0ef1c8f5d4464340ef99ca5234af98ce502c603ba43cce471d9603dc7bc40ef86ae0e8cbb98f4b04e60b8443c8643039e01c4b3386a52f0e5aa40778e471ee63de419c81e301ee3d641198ecaaccf5aa472396671ee521e6376827310f21bac5448707297e2d2a6cacd9519e55e3e3db81589f0733d46cf81e91b653d2e0d581cd2ace557431c978d162a1bac7a59729058a3e0abc6d6a92f095dceb4c806d04e65dcabc5ce471c6e03cc73c57898dc20acabc3ccf51a6603d46d557859c8e5ca4b33c1e91ef957ceaf9960d831a599c101548d831a0d5c1a7960d291a0ac4364811524f24ac493f5667831a0d5c09e9666abe757ccbbfc27305b921e6b8c8878abe757ccbbf8beaaf030d3c1ab87a9112a49fcb03954d022a02b415a832d04795dfe0b1835707465e0458a8ab901ae03acbbf57838c6a1d52bc0d6a9168e06b48798ae720820b14a5f875f19cd5dfe7b48e4703ba3dcabbec0eb1ed157ce0b195f300d65aa47b98f4b1ed20b0462955f382c639c4b548f731e9657cc6294e7182c603aa731ce631ce15dee3218071039d3a367468f08aef318d4386577780d6025c00880e4a49b581c92680f8a74b16641b9950f02664e92bbac29b06715dce0e7864305c15dc608a8142aedf1ec4b03576d8e82549c453576b808208dabb4d2852e62052402b80290186579a077c14901de34c2bb3d55b115a1ef4b4957258432097c95b80cf0d025c94aec5765ad9e18e41305763a20655747c25761aa6e559c3a7575f80da51dabaec26504be18fcbadc06d03a15b4eb1b86910d2a5b4caba5759827a0ac2b69c7232da55d5e77a8e7b01e23deabaad29502995d4e2008652aea30e2c04e5725a4ba556a34cc3850d314a061c19280ae3f0e0c34b962b2d9d5b661c98803114607bab6bc57708ce1caab68d56725ca148a731ce6303b63afab34d64f15d158f693f9279022a5b42a9ec1152c792f462c1953c910f221c36848678b560e1c433474b86861ca233fc7070ea9118654b964f16a5085e38d8c4b188a2ae42b884dd08c2167c2a3409d842e1d2c04e867f06820d9c1c98bd1100919fe1a0835906ce161c39c86dd0726201494a867e995f1bb4b16467f8cfe55fc5cf4217842e59a41748395100a4a541a08caeacd3027410b9445054e1b741748395100a4a541a0823b015a054433fc57519a119f63bf88048cd33bfc0788f84842f0274b348217022a1d2c1b3867f0e96027410b866904e60d6438f96d70cfa0514b07837f05c205dc19c8643043a533c00f80712b3a05842a48738adaf1d2c04e82170cd209cc1ac871f2e3e5112b1ec0ad029519a608a83670cd219fe34d80ad06825b62334d725025204541ca8805252a0d046688575029d085e04e871f0cd2085c04e83590cd209cc158818d056a1b6c36a871f2c7919f61b38beb19862b9c1a096cd2c9d173e33f85cf0cf919a6334809d2cd349cc10c83590e3e58dc11c949702ea06640b48383250209dc14e94452dae031c01295748cd302741ac96690cd15d3e94b9356aceb0d04b3a46698e965c941ca880311460d9c3348beb072a036c40187e106ce2d1c0d6868b04a15d3609482b699a75884669564586ae59141584e8d81e23a3234dc18d0475027604e8ce487ff1a6c1ff46998d361a64b69574ba4aa159c39c5747822a04a40a7857519a5150eb4980d92e85055e93080d702ae150c0ad5741ae265882b9ac37d028a583c19c82532bf95c8e1a083632e435c4cb0056cda7ae580243cc879160159ce9eb9692ac83064c15b562b870a1a6c1308cdf8c86) (ReplayFast.packedGroup 6 0x587c3d4571b8b3e0dcc0ac55d986b21b742c28738a7af4f5cb104d19827a2caa077c3732bb1027604e837701de0d643b28d18adef0f4c09592ecadcf160c242855b0a012cae5958045056152ce20094b2ad5b0fbc22556a9891e1d0ab53c3610719592e309860f056d03be723830301dd590634080cf04c558ee2f585e30e21572626695ab878a4bb2acac19f056d52b6321871090bf217c3a147b982f205dc13042cd8f720b3292fd55b06e6167c92f53d584ca0984038937099a7079c7394b2b856211840d24ae980d64dc24ebc1bf04c503be723816301dd275639293d4849f094c9c640ef86a203bc574824f0d024bd43f38ce8849f5cf412780ef15d20d2c4eb89d504e602741bb835125ea33a4bbf8607038e1ea4b1a8cd32e8e331415a84610dae22742fb47e786e65d9a077c24f04e65cf404e837706a203bcaca81d50fce0ad41598949027a184caa88f832b925b9c19c489d844252b2127c163049d0c662668583078a13e2127cce506a24bd4b9e824f2c960d4404e837725ea1d2436487df03aa03bcad580cf272a015c364834d0e32027405b96490af6227468e87b111022cac250826b065a1aac13081f51dc608a4b208318849f0d4497a809d06ee5cf43f3963b2c921ebc3cb80b7013a093c196826104ca5b3c067863901fa59ae25086aa849f0274077824f1292083c2ec96ceaca709ccb29559586a202741bb83a304e602741bb83510e921b2415a813d2b2a2d1ab34c36b2d250b261b6859f2c5a0b240ac564b82c658ee3408ce715ce58ecb24564199ce0db462955ab86a20ddcad5826504c6568c19682b5024a04845a381bd13a600a2b1dcc552ab557ee39196acaa9f099412f863f03a14c762c1931ca98f0294a634879af1621e407880f51de5546694a957ea9ef1aec95986e0813b02741818e46a9df13542b24c65867e0e4a4c4c6bd0dc1181e45194f688c30ac430b82b4857f09ccb35426fac9e1ef418c423181ae52fa0abd4ef01f102760ab809d131209bc63283590eae181c1a580b7042208c415f826b04e61184ba587f90e36322a63dc5870e7131960ab8359013a1cca137c98904dd2caeb7b82be95d7228cb16498982ae0d6404e87650e6524260d582de8fbf0494b2047db812a198c1054157aea2055a0d8c367072506be0d881af2a9d08c61a587a90fb6052c118822e857f0d2c15982b502fa045415f476f86e207ba15fd6cb029508c608a8b2a82af321c1a892f506a208c40b1809d01de5df4b9e834b0422093c135827302ae08441a5871b0ff21dd43d487b72c9259a2127c0b7069603bc15982b502fa5b2ca8c415799d2592c57581570f5108c607781631211027612782bf046209bc303809d0eae0d6496c8567265631c406d971a84df02745e44231849e1b7415f80ef04de181c05b834b0dba0a0404e8c8b18f6588406d82308c0f03bc04e8b7884df2f245a98bef17c20d041b39740849f0afc632423186e21c6c10887a90f5e4a543d887e10ff21e5c3ef8805049e092c0b980f9046208bc344868500ba0764303803103121f0493a81b704de57ec4c4876e99a75924669556fa4fa49e2632c0ef050202746448bc916f215ecb2487a90fc255bcb1d8c6501b65d22ab7cb79179208441b880db2add59462c1847c95b7190438642bf82c60afa230c36906e2315a15fc4610dba0d44b9e9651057e1d6c99596a92d4e2b6c56985752e37129c44056a7ad4e5c06b8087a8857f5cf4b2886dd06a203bc3b2932b07460dd4065977d04220d2c05b8eef2d525a9c3d487e10496055c5758ab90e360afc3fc4157a4c2055cb278c56ad4f0d2cb1096a6aca35cf436e835117c202dcb1087af0f2e59443ad932b2d525c6c5ed5651ac421ea49308aa517de0dccb28573d81de2e7aaa6c6430e1911860b1846098ab1ec445647e78d921d22230c3510d925cf497a977d2d523154139837508c208443a48ce915d25dfcb2781ab0fcd1d263a4964898ab5cf436480ef2efa31545cf8ce52a9a1d24b9f554d869a08440ab88952a995c660ab87a8ad975b2c11755f98f6e1eec3ba87e52bf111860778ba117465c64230573d8d9203bcb9e578183ca43f2926c0b724995cf65f687492e795df61b7837115d54bd61bd92f4aee75a5419c47e78fce092a735c60f0d4d399e95685229cab399c72a81e51cd55dbe34794acaedb0dacb3957698a9213eab9dc55d0a9e13ea484cbef154a0dcc4844e4981ee392262acc552e76315c55c87a906e24984b27490997da2fbc55289092e795d8e3199782aeb3129cae9c0db01f94e1e9c3800f26ed54beae990b52a5e39f2ae9d5d303c2079c84c55178b36545a3e2c7c503155bee035806d04bd5b4e196829d0471085e0788e7281df391c1ab80ef042e0c040c687652ccf54441d1560b9d02440c0ec90beaba7395c0ed8e64842f0c0c10b548d87c253240268236842f03bc1ab82171eff0ddc3b283a2842f058c0778357042e0dec7b5c75b07453d261ab86998db61cca10bc0ef042e2a241ab876526560e8c1938375047208f455c8199018e1a6400c81ca842f3d2407783570eca213c99583a30e660c9c1af8375047208f45de8c5703320abca6480d72c9e4ddc79d87bf1efe085c7ba4f49968e0af47a481ab039a5574b4c86392f193d2634c80ee829b02e40a6469986ae1d9499583a3064e))) (q (ReplayFast.packedGroup 6 0x627630883de98ff15b42b48c7ea4c7498c632589b98ee02e452d589986ce5b6ac4bd06523860b2c885586f80a661bac4acadd0a522b82b69c3572da5624e671852919b162461ac959d0e7158562c89614b11f42cc87d81d91cf562362c3847cb117622c4f6587b82ea61eac45d63513e562262578a6884eb09d4089588786ca0e4ac42c04707b9144628887eab0c70a94c3158838dbe0aca9b9c6d726e562062b6856b14d5317e2598c5ead4b0d5cb52587f89a61bf4290587d98e658d45bd56e580925b92c3dc177040561e694a9634b0ef47ec90e84151d4d61465649851151561d61c086ff2fdd5a3eaf38042ab0301bc0228096a8cf164cac08158a1370d949324e87808a444272ec2a12d1d3966390827328cd395672e8e871cb2076c0f38e549d0f39740f481df1ca9396672c81e12135397672e8e8703ae078c72a4e87a21a07647434e5da18e428c0ee8e5cb0e761ccc3a81db03ce39a2c3ace5b03c24282c39d0e11d66076489558718c2a1b82c37c357009a0144a12586d865a0c7c15c586b86ae066c30782392c120cb409f82b8b0d361a487990fd03d23992c34d8691cfa077c739586983c207748a35849b092320aba0d7411ddd619e038977eb0cb15b42b58ad6b0c74c5c15384feb0c315b42b58c74adab4a9cb6a8338987f0c1461f585f900216e293ed27d0729567eacf8a6ea2fb09248be585d8bca1764370578982ea05ecbc4585b80d6050ab6dc3432db61d2aa72c18d29c95e262f985e12f1161668bd8ef5045a42cac2bc59306ca61562dc87b502b5614e63e852f18cd61461778abab09f0dbcac1584da1f60b0482a584b86c6210c6328a9aaa4b0da4a924cbb8ada15ac2b48cbab09314a463e5847856a1aecb8bc4612e2d328e6518394b08b163428b58438be2179c38858418036003c096583fac6a60f694b8c64a73f520c9cf8480b0771544ab05831a52a581c056823a85a70ce4169825eb003185c3715783b00260c42fb4f8faf062c5458582eb16393a367468f8ea9cf0044a735839828254bac1bc011001e039ac1ac1a70036177413f56a1a51a5a842b2583385e2321ac18cdcf004a0392c17c27f067160b6a7f8730b0573b9c71b81e11ded60a617e83a2b04f1b0c13f58138b36036cc094153868e054ac12c17f1639054e2ba8152b0470a2485f42d182660b429d4d3a9037160860f09102a83f507c9f4564f86e2593abcec37d2f3953e6a7f939f273253e4b73581fa9fe1cca14ac26d052960761249102b0370cf419f8b64b0330d0c395535b8c824d6ac0bc36b06e6315ac0ac211068a1dd2c09c68b2fad60462f293c492131edc3dd87750fca09ac484824ab01f0d6c99542cf84da0d84b5387f3059d5b36b669692b01b0d6c19c580b83760bfcb07580987ca4802c03c6150dcd60160c88204852b0d1c14a58038c2a507214ac2952f296006011801d01c95ffe053845caffb008400d80e8aedb5db4b0057fba72213f2a86c3692a195fe635f86e2afef064411d57f58e0e4f0a362c6c509aa09fabf9c35b2efa5112bf8d77d0e655e6e1bb83532f355f4664397d118a55fbe13d82deafdb06ec1be92b690bf0d9c42f57eb9d023bfc07b9176afd3050410357e78e4609f419c537f84fe004e0108013018d4c0693088a3260107be1a0839282774dfc0f7413790e61e7c003c13b000e04dab90c3412e415f961a096d8a51f09b4175928eafc71bb429157e1a52a5e52958d7952562551abd8d2952f615f761a797dcafbf063c048820cafbb229c45797dbaf162032becc17502ee0812bebc451094e126a14ac11d05295f560c780c304755f4e0748160a4ff01040634287912a1ea41a3927f050e49e2be8c2eb18514cb61d4932caf9f16a49e157cd86c20d9c62b57cb812a050abe4c79907295f1e11587f8af8b0ebc1d9973d25955f0e18f93d4af831aec38657bf86ee0c1c1d157bd860e4bd233fc3810cfd5eee31b85f69bf7198c6fd42518d920942a73c00f01d150e61bf9346a7eb0124a1c93f4850b1aecacc870c845f0a14117532d80d24cb4a7357b3af6653d2bdcc7b72d255ede93097a8af6b098417f97b3865a58a2bd8c80503615e2e1a7978aaf5f09e4b1457ad86c6588aa63c3612c45095e12b94c685a30db437b82d12a1d1dee08b811b0ef55eae3af8314af530dccb4957a7838a097abd2c2392f47012cbd0c613034d5e7e09e844caf3b49844518607065a4c02bcdc2190fde229c3db930085270dccb39425182fa0a4a126c25106220932bccc61304755c3e25d970eaf2f56ac2ad9340a19f49fc867828f24f15e561a385752f2704740a7489b8af6047444d5791900a5a9abc7c5a9099a5e3a3f7d2950fdd4c061b99300af1f1bb4290565f86d6597abc6c5d90dc51fbe95796068f5b014ca4342918f5a1fbc148578ba52a225c93f828d24f14a3e1c6928f05255e1e30786e2af0b0d0cab7d56f07195e0ebc18bfd05e230e2bc1c2ed05de301a960c37707450a569608294aefb08f411c97678096527aba8c023002a031aba5c3b5075e13e2ba4c04b00920ac2b29c75706293e266298ce70dee3372575caeb10053a0e7818e8301e23e2210bceef042e3dca723c3052ca5027604e8e46ae8f4dc4039806b088d5d0677382c11db15cfe0af928d2dd9473e38791ceae7b009400b80c49b87064c6e1561f86da) (q (ReplayFast.packedGroup 6 0x22c0ea80890e3b1c746de4e31800a49d443487d305ca1f3c96b995f0c4a022c0ea92bb28e202246cd8e30a5774aeca38d4711b4636bc9e98dbca8e31c8c38f9470a577022495d842f1b4d4aee30c83350646153c2ae94c110ca13f411e995c9c6353646d54005b2be00142148dae9b3717ec2fe8e3090c700cc431400583aa657c0028af78c4a01746cd8da290c717fc391871f054e185c37484d907824aecc9e4005b2be022c0ea87250ac21c8c19b85570a9e1c7c0ba83af0c320014431935b1b822bdc6de9471854e6002431c0051b4e1c746de95ef01111c764318dae81131864391871f054e1ba427b8d43090e36ba002d94910d24d540028dbb0c7a18ec6d38dc127c636ba002cf6504861c746998089000a36aa044c86f05ca21a4312947101123472a38d3550c3252f46d78da7054b50546af400590de0b9443588750c320ebc02e862502de1c942b083370aae153c0ba82a52732089ccb08085000a00bc6a18db70bf6199c245867b10c2369c22f935b28e237043598dbcb2c303dc68e809f0916369ca0bc07301d10a9615294171a85657e04581fd1b6565761529398b2b70c149cc5573aae6319acacc5c91c21655eae78cf4af771c9439183b12f75654e31b820ab29b00b407b8084a4f707544454d9ba4f621bc1728d9aa85310446844d9b884250a26b8c41f1c3d35962fd864e92f710a46fe49739c3e1054684408bab9e082c32d808a8e2b382c6fa84091a2d022e0ba833106560b74ae7820b0c261c543928723329217dc1d8833106560b740ea808b19f236346b08dcd1b9265346e3408b8aae15741d885270116356c6c88d931b361424162897281170ec4b5d897b1ae235a40458d6492f70b044bd594d80662072ca5c6f71bb6366c1608d70ad775aec6848dfd0812379ab5dd6bb19fa104c6ef56bb880a107c67f47158e4a1c8c2ab87210c6a5aec38a55cfb2961004ca695cf2a06654c6d359559b9a10446e455cfb29a652c0fd81f32b9e155c2ae852706620cac16e99531bfa37246c88d651c0e0b042868c50ab9f652c20085570aba573aca9c4111b5d6546ca884070822379aca8cdfd083a377aca6c1ff1b65652e0ff8db3329607ec0f9994cb29f37240348d8cb29b362493a8d9f27e6357aca5c1ff03aa21a432a8db2b2931c943918175075e18642fb43bb8c06138423183bab28f17fc2fe8df0b28b530425c94c88ecf0d543b3594380da01140f98096b28312f406586a31dfd64fe30a926cb27b189432941b58c4a06d2c9dc3650b264cd2c9cc0d9095a615ac9bc805101664d694a8897100264ae4479278a6b318349ac5767854e5d9a441c6d111062102c94c4cd09f21524a9454b1b25264ac75247c38f8652c2c99c32f06520b72c98c51b2a351f363e693ceb25f48fc763841324314816c979205241e103c913520588261094902592f9d723ac42058ea4b247648c90291db082e483ac96c28b16131394584592ba3b6107c9075929b2523ae420491ecb25310142098e9ab247648c8f68403244d648e1f1840b3245649e16082f2b24b075c88153698c624da28d9d1b3080a469ac91d1e5080a4812951d2a3037164868a684e1227d647eb899248b23b14a4695556b86ce165cab581b0b2374a545a1585f8b22617caa551218afa13e288cd121080a4462c8cc55b0a9a13e2c8bc54909f164562d09528b22715f427c99118aa6172ac87d8d72bc964361b690538b22414ac85c58309f14d669ac83c2b213471487481e31d71599e1a99666b20f15fc9e385caa1ab437c20290d4b20b0d5439947678ece1cd2936c57d24d950961ab818d28495a261ab832d2d11640e13982f9295d64063ab8730b1ff0d543b2932ab1fb18dc1fb556d86ce55b2c7dc6d90e7163e606f9270b1ef0d1c0a758cfb19e108420a9152a9af07340e585d929ad068e0d081a3001e17640e858f58f0a0e520a6c57902995a0e17f9682999f0d0466757af85fe5eba3efc3050fbd54c60919530acdf0884b3758f386660c8411e54e183c25382a90c7b92a4163c61e696c90051638e1a098e2afcf051cbf355338b2254cc2db4bc186ce0d8c1b08bc0b1df3a4c20c8eb2931316244c458ed85664ee415858eb9ef645f68be90fab1d30d3439458e786960542c72c5910b262a32c59c31b05c1333e1a598b2993f333c6538529193d333e296852f199d638ea11815084eb048413a58e19cf2076487c58df8b22164c2c68ae4b09f035cc2758dd8b22164c4fc573381ae5ccac6dd87b0cc9636642a85b8b1af006400780c4b1ab19142fb58d3844619bac68c1630ed5633e8ac840922c963368bc8e7b03d24512c37d86f07b5632e2c89334b1930d0499a47a39d261e8c75958c79cfa39d42038e76b18b156c2a684fcb1870d2c0a758c186b21ce2c2fd85f1159414e82985b8aa6754cc42958bf8b22552ac5ec32506360acac5dc59106ce4cd2c53c175314d4d261ab8239269208f2c5cd52f1cba36cc67a98b783c23622c5ac36720b12ce62b6856b167162ce1a78b7cb1634b941055515818e0664a8a9748a6e709dc9b958af88424772c56d5fb0e190afe0a282be910315bc44058ab815a62a61a08150b14f05e411c47a3880e3a7a0d8c343036109d626a8274826b1e8c09a58a5896a12cc64a58a39cf2077487c58a18cb64bdac4fc60f0c260acac44d88914c1) (ReplayFast.packedGroup 6 0x90423184a112f632e427384e1027a353238ac24107620224392872302ea36ec31e85f70c2e36243128dbd1b5e1c541dd486390320ec412084a112f6022400287250e4605d46868d1119fa18f423185f70c2e344c431946110d64b5c1dd8d0890c73434312862119e2345403a93d91f0611345924715a5ae1c5240cc2410d0259aa38ac86b28c109061208b3a85bf372419583310c6a18e470382df1b21090642c8db31b5620641208def0d4637d2120c8191b56090415289290e2a218c6884241903236ac12082a51253345c7014241903236dc2fd80051252352c4958e3315ee3664312824095ef1bec16b8e350c4209061208e22836b07840da492b8e4a1c8431e869d048624acc5b80891b1206d602e81b492530ec440c80890e4a1c8c0ba89290c3a17dc30b864900f23e0c95d49298c9201e47c18db70bf6022495e83b10e4a1c8c0ba8dbb1b5e18f49e985f70c2e36f240ccdab1b6e17ec32480890c3e2c9c59d8af71b4633d46cf8f830066354432892d710de0b946d78241101e20646de800502ea185ca6689289aa3187c2fd808928e52bde59d8b2715ed352e00287230e3e4d6a57bc08919ea24ac6c481e115ed34fea958d8896770a946d34b27854a369c38ac0050e2924ae00285570aba191437d807505ae577a494cadb1a7d1c5621b9580854b2cec28082a50d3e3712152cdb30a021c541528495891a34ca152c0051e8e34746c4804b092a0a941f1800503c233d403595c28e2b368c0448db30c4617fcaea4501891636ea24acda3054a25ec0028db7092a118c59b4495964e184c24a8115054a022400281750a025cec391871f0dc1140608a87250e46153c2ae85011c3224ac27389290e292cee1528daa964f36dc3028495007a0a940448db30c461944955886b09c64b5c9a78e108e2b19642fb4495800a153c2ae8495299a13e438a492b964e138470847158e2a12541528005299a386470884e1167d1c5638a84631b6d1c5600282a512f62cda24ac2a512f60f8c04480051a961c54592973b092a2ccc6a6844509c24c3c6aa471588c6354224acd4d054a0f8c044800506461c7c19881752e76125430b861308c235542218dd2892b0f8c2ab855d092a14746ab85091689125624a83e30e4a1c8c2ab855d0a3e24ac59485f70c6a110a24ac5051a961c8c390848b1aa618ec38542a58e2a125431182a51b5e0224ca38b3b1ac7194c4349355282a358a59dd353092b0a946d7849507c600142ab854f0aba37ac99684f91c5e138428f8d6b0a162cea996c4951b5e022400294cd26590a9600287230e3e0a949b68617299a5cec37482a702854db624a936d1bd60a946d783e3089202242a7855d09f238bc2708c9c8e2b185c38a536d9b46125415280050e461c7c7c1935326b7185ca6682a72e761ba29a9cdaf054a188c6de824119e90a9600282a5299a368c6a18005011212546d782a5299a4cb4311946aa65b37ac6a784e31ad6142ca4085cd29d94b0e28492c30a6d0a966d7849501120a946f58e2f1ad6182428594ed027a353a700c1df1b3d37e66ad81df1ac10a96ca386231b5e0224152862301124f2a6e9cb2f164e1b3c58342df85be07749a94d9b809e52da6c9cdd303d2343a681c1dd26d91c5600287230e3e5334b9d86e0892b1a946e240898802022424a8715262e5aea4bdc5610a9e11f24b9cd0319fe37e42128dfc8e2b25cc4bd87152976364a681cd9b1a06102c6844d9b881e104c708471592e6125404485610a9e11f4352871492f700142b0854f12f6520c242497b866a0c8c11e497392f612540448d0d1c02104c4b9497b892a02246cd841512f5366ea148cfe892b02240028045092a5e843d68d9b32a238026cdc089000a12543d680452f42366c203932c9b3765446f54d939b2636ac2058dae9b2702246d34495811212546d347cd93fe036454144959b360a04036849508224d6c6c98d690582077c3e6535b811210042a7855d32a26554a60930f2bb912566cd806b26b636cc3198dbb092a34ca9adcd9b003e1c943918175329217dc3098deb265b101470f4d9b800a01146cbc401012d363e0b7932c8c9f193c6c78dfd080638426c7c417080a37e2327cddf1bc6102c6f340898802193c04480052b0135c62118dae8c9f193c42c8db28c9f35c420084291b2e193c0f08d9b25f2363a6cdc1750c322b6c6c4464f9bce652431e8e2332921874327931708be0014a41822710d621d49f88e209b2f35c41d887250ac20cdc2ab854f02ea17e432585fb15b64d6c6cb8de7000a0cac19887ad1b360a9c16f8dcd1c4a0b0c58b40899ae233f430c80050802520c42c8d0d066a0c8c0448d0324f7219411e4d719ae210746d745d78ef6175a6b8c00510b235c468684012b0121660ba86132f750016002885908024be493d4d178d46382a42cc8591b4e345ccab800503ea07540ba8adb0c2e36cc95dc0331b7a19546d793e710d5345e6d18859000a05d468b527b90b2369a718c033269d345e30c8da715b71c9439183b131a9218e3518d1690b3573c67a800503ea36cc0ea84150caa001443199490c86105443493551b8221646af4863a4f6368a002cd892b9e001467a471d8e461c8456d408b9a0602262118d08800b657c002927510d238c40ea808b011210546d188630e390226caf8e31000a49d443487d305ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1592462c3b1075e231420284111d2921ce1a892f48d9b1b34439403f807e4d623d1c3b1075e1e8a462ce8f083a3a822e0c3b3076a1702439c3b1075e21cc7498e9f08063a9a439c3b1075e21cc1d883af23ba10248fd43a592d60e94458c8b107620ebc4a688c51bba12842e48d25080a38224a6c8b107620ebc32784a10b9234842028e0a918b0ec41d983af076a3444c9185c18b8a17042b248b187620ecc1d783b515fe1284c9185c70b86193c6ee8564874b0ebc1d883a5118a22c44b588e7082e454a473c3b122c122c64b583af081610148aa46cd8d9a0ec41d788b0918b23144b588e70806241e1d8916291cf0e948b748df8842241a462c3af22ad22c64588e8f08163a42458c417080a3a72439c41b081e474a366c41f133d115617c977e874b0e9422a8cfd137d11564b5840109810f9e0b881730ee90e96250896b13a614bc2dd8855252a2d0c44b927909be1b3408c9607006a574442b882710a6237c958857b0e320e942c787eb08a2114c22a896311ce231445895910cf621cc3b6800907ce10b2473d2952c0e02b4a4b88e72b2225324b1c96312d6274c29788df0bea17b42f385df0be25ac41d788e701b63e4a46fd2b109422cec59388550b76237a4b5cd1f167216fc4dc92b111bd236e26e87ea8b7f26944b58b3917322bdc00b8025018e16fc68b8b271356236c05c84bf0b8e3c9a68bc5c50b8e489a2dfc5bf1a2d349670685c91c4d3486cac8e289a2f005c01289a512d6031c59c8af71356236c05c84bf1a4a3c9c69385c3251916fe00b8025134a25ac0638b9915ee2c9c2df8d17136116fe1d983b51a523c742df8f3096732ce468f89d299fb0ebc1da92ed114233f268fcaf70af60e5c68f89b1134a0ebc42a92952c0e02b425d84809a3f2e6468f8855252a225cb0384692ba1347e57b857b072d345605c950a99fb160cba54b9995ee2bfc2bd89d3173234540568d17075e33f268bc0b911cd345668a8af715fe274c2bd8b99ac0e4a545cc4d1591ce02e44d284bb13612e6642a839695ff2e642e485c515fd2e661d791e51bc63784688496b897225aa57bcb9915ed34261b383909733239c00b8025094225ac06389b1075e02e45cc8f131a3e170c6844af795ee274a4b5c57f2b41237e46f809d12d534261d78f131a423422688c5c31a13171c9464af789420ebc57b8855252a33e4b0380ad19fb12044d84af799fa128468489bf15ee33c2684d91d139533f62508cf12b421524a824cf9869e4a5444b96d72c0d33c625684a511a933b62d4851e973311942318b9896774a5444b8b4309ce49e259cc3af076a15f459c88a109f52ce61d783b522412c9e27084e32e5d2bfe1d78df31bea17049464af787660ebcb28499f87620ebc212841323a1259e4d3899f2562259a56dc55b2ca125ee27383c29283460428a90548c43188420e946a810303c4040408580b203d421380849257016c0188940925353743324859899a5da4a944819b19e631a3b3c6dd3205194627d953909f914de8b881e52285121e01f83c0854b16043b342418c82216a044c053000a578cadd4005854a36ac1208537085e14dc4958859090e25ec328800504821eb440c82a7299a0a94ca4808912520a04191871f0e420cc426c83c515b62d1c5a78b4d167216442dc952710a92b6e0f481df19da33fc67892c30c863452495c859000a09043d68819054e02242ab832b066210f474399432b025304596952905ba37e40b08ca5188204cc5674859848214dc21d8db28a6f090430c800529060cd4191927a890f194400282410f5a20641539949011224ac67c84871ba2216431a863908760b7c6ed994f2982136429b492b8ca2001412087ad10320a9cca4861d011210f4ac094c11b921364a408d60890f001412087ad10320a9c30c808902ea33e42438dc915b610bc6c681e11659121e0028819299a09043d682a71a8a33e401786510c320ebc04487250e46017c4958ddb27c62094411879110de121c0438d8d1b264d949b58dd49257001440c94cd04821eb41538d450ca26524044892a92f7090425e84bf262d24ae3218d8d090e0784af74651800a0904a41892b000a2064a668d4d04821eb41538dcd329218740449317087a10ec2178d091c3e37f401781e900be021c172886f0ca217ec710492b866a0c8c23b823c9033001412086190a9e157440c8d9b09fa24aa40cc241103224aea60892989765322431d4151ac1206600282410f5a0c8c19894ae902f0d3ca9f479d9c02362224ac433276d0a961528cf5102e369c002824129060cd4191823d092a001412087ad075e0cc42ae81750f39205e0028241086656023cec06b013e4c7cb7281128e2b147c38742a589420904ca482a510b218f435542a58482652438a80050482520c19a8323047a02b403c84a132921eb4044871f0e42112c355863f0d2a0a9457f8b2f166215ec1a7815118aa1dba38ac6331b76122c6d342a580f20cd419b832b31723e0a120cb3b0e2a216415280790482128422692f88e2b368c1208db701120a9459d88591b6638c496b886b1a7d0a96152871510b2369a38acb3b1b6e0ec412080890e4a1c8c0ba881910c61c546f58e2d0c7a17dc30b8e2f1c3e0eec40b879d027a05046b58d4f1ba20a34a0547159b4605d438a8adb0c2e36f40ba871515b6185c2ae854f09f2) (ReplayFast.packedGroup 6 0x42d473e81e3228d08961d0820c830f059c4e9856f02c626c4250816713a6061c45a83a50b2623b445d97c5133a23520c3c18702ce274c0b1958f11ed061e0b189b10942059c4e98187002e17b20c3c9b10942059c4e985930b72215494a885324c2061cb27822506ee498407780cf1196179c00f930104c60cb40e882fd0c0d17b64aa89130b26562a1d8c8a512b6075cbc04379937e14a44e54225918255fc49a41878bda061c1bc816713a626c425083b0830f007c2f381870bda0dd497b8167060e26c43b282250fb613022f6c307136212840b389d302c617b41d18355076117b64d884a102ce274c3b283b19222164c1d8426f8e360dcc13743b18ade0e94ac485ec830f061c4d886a5003e0c1c1bb88cb004a0ec20c3c30706ee232c00f8025030e0ec6960831f02c656fa0c3c765076202540c343b187620ebc2248187830e267a6a9c37b0e9d26c64d898ff1349352e116917299e302e477949b1934a1d944d89176936f3ac40ec91289363059c67889d293530dc434580db2a2d269e0b180e6932f0cd44d34981b1c242c24add0f303b6451a478c9b7017223c2465c8cb120b16fc4e948cb8d0226a44d8856f316a1a044ad89a913622414465856f1302164482c85b90616265a465c8d51a96232a482c9b11352256c34089049363256c67849a99362005c4ad89b71aa61a7c00b83b1075e355422189a89aab0ec41d784af22e2455420391609aa7005c4ad89b7094a45dc4d8c01713ce1a044ad84a1136224160b189049363256c25080170d0226c44c889e71a9715acc5a4d2782fe3b8a4b5c5ad0981256e4ad8d4b0d4608924adc01712b61a044be856f074a41644b5837302c624424adc4a11a96256a5ccd3ad0ea12ce61b28c6493d3163c2da49a7800a08e24ced5892c69265eb38885492fb0e944f4496b932e62d44f44967800a0cd4191823892cb0d547b54951ae86056a482c56f0b2241642dc830b06e6215445a9671120924f61b281ee92530d0c9a149258ade0d04c9d491b874a2592481c3a511d923fe20a8e9091f70e1469348f38ec20e422f6c8ed2b2625422efc36307250896c0797c4804f12942dc4017934a005c1c585ad12ce05a200bc93d0bce177c00f8017004a009c2f6896b01ce25f411288f31252073c47d80db1ef23da40d688ff1206069c7ac94a103b6025c2208f7c922f036c440439d83b242c2112c01f004a039c06c801f12520ec41d78187073a246c492933d0f6e4a54ac9891706a64bd40a082fd1b421114350822492531d7c1bd86972bfe349c13193d9063e4bd21cec5e70bbe0ec400f83af039e0e7497a814105fa089449495ca873b179c00f81cf0bbe005c1a9839d034a3d647b981d71ed125f6994896b82c626422f8c7b7252a564a2f6c5ed0be2198c04a8da092cf007c01288cf8b560e1cb2997d28be3061c4be45ed8bbe005cbde835306a206a42f682fb0be2198cb7445f1af7a0d441aa818712ce2ce44d345edaf7a0d4cb9e8351002e177c0d485e7003e0ebc112869725ee058c183858f040a1a843318481030e233a112c75f06f658643a785a73085009e46583a511da0d54bde83a511da1d7c2f3801f133a009c0e895710d2e25ac131402786f60d5497a875f3076009400b98ff018e1c8418185ed0bbe009c00b85f1004a069c13f8339047608924cec35505fa4bd249eccf1127a63fc4adc3a5173124f625688ca92230e94488490385ea21ca467c8cf127a2674481934512b535460029488876b0ec41da8cec9a9f0d6c3994d4d86b64b626a5c5872b4134fe2ef85f10dc61b9c69dc5851a731d94ab04d278d2e0992692c765109d34861a195409a3f14548454d17875e0ed4688c58509f533f60c682b6973312b44764b3b86ce5852593d7d725c21ea257fc0d706de585a403c677100d2bde42a88972a8d2786178839493730bbcb5349ab896616e2483c6ed317d1ece3d996108b7f16fc2c089a48b7f0e944f087630b7e0ec41d784bf088a177c2f892d90e6204f41ac89070dcd26961d289e08beb07fc0d345c18b02168c3ac85ca8b7f061c2df85f5134a170438f89aa934b05146fb45f5830e16fc2fa85c91a7217d42e48d3b0b8117d62e285f5004e007c00b802501d24ae4073973f0e3e267a2dfc187134a16fc4d395450ec6172c2d28903127a007c01288cf01ce5cf406c80b71d9d26ae2df89a6934b16044cfc3a5134d25064a0916291cf168428f48b1a2ce42bc1168ef08d9b0ddc9ae4187830e239c20588b10d9a0ebc8aa46cd830e239c20888b1075e456435286cc91cf22c41d883af22a522c60c38405082e239c3668187083a10141d886a522c91b363668401003e005c04b86cd0282061c458899f03aa061c36683b1075e26948ed841d027a484c83e901103fe07e486a91190512649c6d849a583aa0ec41d78405082247cc09e81f920e2402443f9118933f0ec41d791b2920f0ebc1da945a9163061c29688b113a523162c087a38b42172a0c3c8c50d9a1e8c10081f9120e07548a290fb030e1f0493a984d279d061e1d788c50d9a1e8c8ab81ff216645ec0ea9351030e089cb9e8ef48f47241c1d787a292d7007c01293e492c73cbc28a8ee0918b005c00f8d970d991e8e8bc840722ad1b361d783b10f46633c36686a529611e8e36689630d4a23143d14963875e0ec4a58494d8b4e)) (q (ReplayFast.packedGroup 6 0x155c39083310aba18042808615277217dc158861d0c86194c28e886b262601f45838c19182206240e1803b17ea1bdc6ab407d802e0b7c30080850e3a0804391872502ee121c28086150bee1874329886d261621a49aa886b26261c7c002833106464ee415886e909b215742ab86430a3a1b246d78721042a1494316850900022ca46548ca70a6201f40df856d31d22f3c38b88948a4b37241448d48842b08546ed4501810a0b7c3008daf040214942808623273621a49aa94151ac20a2c6b64525800a0cc419180850566080460a44879b5e080416f80851362022c30084871b8e377c0f286231ac5121e30084871b92188c326862310d24d54431448783ca14943be84871116369a243c6010e3e33fc689931927360a0443592d7090e1364372477d83ca1df409e8d4293634be438e420185be1c746d7841104011e7602093948e3b1c7404282df0f3a37124d0c78505d65a9a4c8c62527551e76195833105ba001432482050f3a155c390855d0e261c542e4852113222d3c58b8b450dee38942118e1a8e3b021416f8163000a1924102879d0aae0cac39083310aba0b7438a8521168a2d3c54593a5162d1c562ab87210aba1c7438a49918e422cc4195833105ba2c442ab855d0a42652c59449738e46153c38f855d0dc61b9430a84fa8c9f1b949c884fa8a0338141458dc885bf36cc3278dc5010a157438f87230a025e1c2a782df0c2213e43528daf1b7a36ac4c88da319ea13842128c0e85bf005c392872305bd140600b87250e460c8c198989f05bf2684bdd85f70d4a25cc32d850105be33fa4d0c5e931b526460028d9f1aee0a2c6de464f9b660214002872306460cac38f8331027a0ac4327804128920b744c889a12f0e26fa4d0c55d0aae1484002833106460ac46cf8daf06560cc416e8d5f1b820b142868bfa8c9f0014198808506460ac46e283350ac2153c2ae8237124626844d8944f09f6193c30789bf16ba2d841dc8de71be213946a349bf800a26fa327c55d0a9e13ec38f800506620c8c15887230dd21a9432789bf937e35e46c0828d1a79193e5ae89372f76193a4dfcdd705160a3c6a249b18a9e15742b083350646001411b8331010a0ac46e2871f12462684a278b8d16be13ec9588b8493431a942414923800a35dc68e822d1b6d1e3e65a8c19256232823c5c63903f25d6a10ac0051b060a246ab4037806e1e2cca641f780be104ca2f4085810a07dc6e24201a5f2369a0fbc3a10b921c4a045c0051aed021600289b1010a18046bb4085937e07dc04589b1316e1e3c6c4805d057a0014042993d10d221bc9aa82e5040253146c1420180ba0014390871d0e1e14149b494c51af902164d881f7011626fcc5b8d890c4a51fc1008215136207dc6c4862502de4c4c0428860840307dc100808b136226fcc5b8141000a081c491471791461dba10ac1f7011626c44df98b70f1e1c843788cb2810b37140fb82011342022c4d889bf316e36240a080050e4202141038b30810b189400287170ca621a4437927505ca3d9434282151c2e35fc018818900fa02141a294e08f1f26fc4d8808b1b8a08040fb89a1000a1e3c6bf8d990c4a01744e2478f937e26c40458005139626c44df808b03ee1e3c02d8d5a8f1f00146b980310c3e1e3c7b349cb80ba35dc30f89c5836e49d44348f66937f050467a49b1840236ca045c201011526866d98dab1ae236cc0028d770c0236240ed86250e422cb46598653040e21a493a9355134250dc6d349a18e4601a41f693cf0a0a1bdca0d8dc08117022c70a8e1f084a0504686408b8282022c21384291c2107de10089bf1b6626846d58daf1a6607dc4d8848d1b4d07de21180051aee07540fb8cf5006257bc04249bf84021aaa4d8c07507fa155c2ae942e934f15ecc7149a18e4a1c8431f899f84ba1a72100cdc5133e1a9431b85610a9e157410093df276a13e423e8daf1b5636dc6d18dbd08c6105c2708c92840308046d78dab19ea10944d0865f2f7526960028d891aee076467a499f9b8a369c280c69f0d4a14046d5499d8c6a1c2a4c8c7230e425de24bec5d90e152596256839692b70d941a0856f12ab5c4c0a84935802e08f411c809f25e524a600b837d043209cc9429731029263ccba4802930ce5e9a48dc32d063e0ac2489c0532906525ca434911802e36740214905920a244478e84631e1d2446233846923b9241690f8f2b08ca47a2481c56f06824d0a46ac76f24ba4cf22dfc33d3275007e17c949c802f16fc00b801f02d10ece24987ea802f24144d283b3002e16b446a89e706ce0d0468b88f7822a647a1dac3410ade0de62569334802f05944e983b506f2059447b83b5002e274c2b783b32c3a21743c281ef86ce07ba00bc9d30ade27344e2852913a6005c9688d2a802f274c1d98341002e054247bc16511a923c61bf82f90fed0ece00f8990875f0d9c2c8856d1251005e05683b3075e005c4be92cb11e123b62b7961d0ec222ea46ac01713a5232e34595329183168c3a648bb8682342245ac3810ea50bd61ba82f4830f0dec4b240259f0a60748c8401f803e22d40b389d3002e058c488890312fa246cb2787bd115a1dba00fc1871196007c01289a7270922d60c3802531fe1d946a78d3f06a60c0ca8a9485074522962c889aa8bdb1d6c99742f585ea1fda2f3ce6303b2079c89d43a58742) (q (ReplayFast.packedGroup 6 0x26ce4d98579068205e40ba8151015a08da4bcc69d0d4d22ce364880518320ada3bfc8050361175e08a877e82d7253cb1889b2826317a42f9870b12f2278c4e38dc50b2e27742bd88b306ce0d040b58165121a571cb2e88172ade19f4c7188030262180c93088a31b6e056cb16955b12de026c37986ef0cce175a6e2c17705d20b8a6c0c17b02ea36024bcc9e313ba271c4bc86f72ad536ce2d18db29b83168cabb4dbf8282582a6dec34325261ca26ddc13f24d936de0bb817b02ea0be4bbf831b1b0136ce3ae96249b5f15b43a5494b828a252a6d5c0ef2c82556a6d3c0e511c5368e2c3990091fb0d941b088fc9b430d8cb184d9f8d2e09826cccb431b2f04549364937867a0cfc49b4d838b221d0a141cfc321160a3c81c40e581ca0c141414d1b8ada5b6a4a5c721070e4a9a141c13b131a005401180c501ca0a0c1748175129625e44b78d5f067e0d84a63826d1dc6346c402877504523be24f4c80b126720044b2428385fe0392137cd99231508c625689e881cb05dc00e817b02ea008cc3d813d1b06365cb0782dd05c658a4499831b0702039415888e304620cfc486896113c625bc108826f01ae3d641418f729b2f365c4714d9d8d4a47126cbc97902ee365c6af97409b0704ec4c64b8d90063192575d68b0d3e584a1cfcaeb117504ee6c1813b073e0dd41bd85e90be61c340bb8303170b36745c68b8520992e361658b8d21e536768a78b8d20b9360e6c1839e9b3705dc0ba90bf324a45426c1c37512f126b634080248277252c09d839f06f60dd41bb835f12de278c4bc8961068a1c6c13682110ff21ea4b1a98ff135904ee1cf894b06f60dd44ee897913c60d341bb896f12c2084438c835f04da04ea491c4bb2d2d0e7e1cf894b002a008c06289229b030ac40949788873f252c6c0839f1b06365c77f8175045a42fa6cccefd045a42ea6cbc015004603126c9c17702ea3b9c71b81d91dc536060bc817b1b020ce26c4c9dd1b1225ba6c8c419294536368558e7303b243ca6c4c6cf1375360e6da92a7073e463a6c0c015003a008c06280429aff0d6cc534d7d86a6629a6bdc76f24ae4d5a6bcc2eb072935de17598312f2135ce44b9295069235ca4abc36106c6255a6b9d78b219d226e136889a9ae312e42e54d6f802a008c062980f2ea135b62c09625097a550a6b5cf3921ba435a499c5e902ee17cc0bd82dd05c60e0438542f385120bcc9a648f5a1360e52118c6ed02ee05ecb0788f52a3a254c9c682311265358e18d82dc9ac302dc48a4d5f816e252a6adcd5b0ea615242aa92d9063e19ba6adc31b064e4b642a6866e80f7218c03d4cd38e06304214ac2eb05292826048818f04051c7634b87548a9f1b74a4a432f8c6e504214dcd5b31e6153c1bb973104320d4419797490efa0e8c14d82b50562063434f871d2df6334c0ba8929271236fc6ca92f514122d3a543c5590abe1472504d3890ab2157c0a28a0915061bdc28e8a8694131a042ac855f2ab622b429387bd141235bcbd489fe94135ea45044d5b8a9e0ddcb98821906a24a9cafd949724b6066c02587170ef935666ab954e932f12944f9429b8432153c1a8837705365c14c7983388537153c1bb973104320d441d180490efa1a7c1bb821924b60d442a7829b06721c7466980492e621df41d186a3132d334e039807504bd265e10c925b06a20ddc2a7829b06721c742a889970ac611f4b7d819b0092112c09483de932f0ddc10c925b06a2153c14d833902925452300c09d14ed0e961d2860103ca334a300ce5703d242aa2a7c351132e0d44198800505620acc39283350ac21c8c2a783770746356416f80cb04ca097c30086150d4611f23dcc2650f7226c26acc3510662001415882b300fa1c8c38f813d02521b84c4f96eb1f06248c57d4d578032003c0634d5584e655426a4c1f32eb5351e094926c9a8b09cc17c82b49a871c642b987d89a7f0d94a6d9732964f2c9cb004d3d8b2a12ac1f2849c9a673fcc7dd850b1fdd34761b2834124b1345e29684b50b75344e30792dc9a1b5ea467fc7b512c933d605680fa996b1c0c37e85f49953495c45d4ca781d63b2a650c5932e65324e1a196dc8cfb0d0433e88ba98330454c8d47838f060402608c5a70e99303e94a889716864a1c3944bfb8b024b625fad8f9267900de20d8036979f18d436185f4971b0b141609100970b4174161904096c3024c047802896bb520c2404b29ad6e55fa040c07307f1016602c802d01012c46240939921612c1e1a1988693cf15a42db489196862244b0349d38e2239643854017802e63c24e6c0172d49272e00b9890938b005cb2649bf802e5b524d8c0172dd9222e00b947490d7005cb784863802e5a1a3bec0172a411c7600b8d9c8e2f005caba46e9802e4bc2329c0172b3918b600b94188c3b005c9b74601802e4d922fbc017267517d600b85f68053005c0144201a60a178c22e413580b6041409a82008a4b14947d6848d24151496245848f1f351406037943e890f01142fa42df80924e52042c04707b501f603e82df010a367c00281e51aed0856a3b82e1039501f638e92f900f9080601893ec80fb36bc03e855d0ac200142ab854f1af6085410084870dda147465244878e3a01f42ae80050aae1c8c390888d1b050856002850b1ab101f600b808505be1c74243820102ee001439287230646) (ReplayFast.packedGroup 6 0x4fc49085e90ec604c22f4c2e912420e544029295125e05d40bb814103aa0e2c1848cf70bd21dac4c989cf06ba15bcc55823a8bd30ba44908395100a4a540a08e1102ea05dc49781d52a5e1a944c0838b061235fc3ab89370e5e17a44e785b112de5e4c4dd45e98bd205dc2f9817b0b0a13f439c84cd06362772397c38b124224bc0ea817502ee05041848cf7134a1cbc953837f02d13856491855b2b553846497817702ea623a703c5870e612486490892e9b4f24bc0bb8175215e43dc0eb9140983314248b6492f8be605d44978e191c0e306409f83051b4e5e1c8ca8ff7217e417c8c18ddd89ca00ec6ee4da7925e35fc6d34c19925e369c0bb8175040604f460c8e071c2225ba703c92f1b4e385c1ad8e071c2a1dac440801d00465c540b44e19925e05dc0ba97e92fb1385e49798a71b4d38564978d7d1b4d38460ba915130463fda705c33d3175381e4978da71afe381a704c5a125d1381e0988167131938162478ec09c074294701913503b23aea701c1e703b639b2265c3590dcd042608484ca9c0350b44214dfd865215643a94df985e258c246bc2f112dd2346720822d1d89179e2f38e632152078487748cd91a20d0c09888dd0af62d0c93c888f0b72045436488d726f2591c4664915922a231a6fbc9e90729266606c859d11e9264e3908381254d25661b189018ade27a41c945ef8afa12fc2e545e18be617842f785e92f0600540118169018a04c448088c7132624ec4ac80d72c9202dc76787a90eba4984b2789989beb15b44b24df3a4c232826dbc3851b6d37c602188e29bdf05dc0ba8d8c9bd7520c02784fe8e9b54dcab3874c938b06644e24de780da011430b8d509bc70414030876c9bc309e4ab1492b80ea370a3e1c92b03c61f0a6efc42f0575221643b88849bbb04148734ddb8aaa154c9a0953d2b55375e2bb84510a8d37563078730846b08d411993e09ba7041416281388a6f14dc8584dd1868215bc53f4dc98b4e5fd23b0c76118c9352e6a58ef2859f0cf41674d6f867a35ba48bc4ad122d248e2c189229adb1d8c6b64dc7828a4a024bdc03d12f5237e20c88de8777105c1dd4d658c3e35926e2c00529a1370e002948a8f4715f43d14d5b8eae356a5e7c17b179d36fe1a992c08e3b0e1438e4dbb8afa544a3b3c3590ecd36862c398fa9b37183c9c9486b864e21aa6cbc0052925121e30984869b2710dca1b41af82de06ba6bbc3692bf10b4e1be82d2859f0bac1674d6f86c24a3a6b0c7212e69357e2ca973893c7001472e49d9860a370a435c33510d5261e2d38cb50ea125d613d86c68fd31d5c995449b86c614f429f849b0fd220cc186966c91e723cc2db496984f24e324b0c75917f5257638f980c901b0ba44064953870a0ce2498c3411aed0b4613682d0925b15e4c7149279afa04ea492c34106ca164c492839301e6499248ec56f119f0d04c5d48ab86820474c8f488182ee05e46af423f86b6575a021cd610e3e010c1ad823f254e35f4939423f847e0e6c6b78d96847f0d7c440838306fe08fa3adc341323d08fe48e875b00860d6c0bc8175047e02b44f189610ede22ac3cb88ce923b35844ba875b13b202744b48987067a0bac1c68803114624723adc04306b61c7c493837b0eb660ec953492780860d6c4a588808087005401180c5008524860bb81752c1605046cd491d8ede2572467c4ad2ba5010e6b08043139d22f609f84fa808712b4021958f117a0d042b7801d004662ec46789528087010c48e491f8b220d9c1da491d9ac224721bcc34106f124764c38915ab1e24ea45ec881008763fc02148819ac205a2072c3472c01010e0728043027a05044408915117a24660bb81751dc63b9c0eb8eee922b05d448a8927123a02ec7718ed105123bba440c17b02ea500a021c0e5027600740218d610e3e05dc0bc8175123e22f40b48ed11dc6364c4968921122a249c2598881019e24c418d835904be247448c82891b4124c6953894b06be24c248fcdbb123d24c64968921122a249c498833f0ad6632a48fc0e502ee04fc6df891f122a249c05d97409b7f22f46c94dbb827635840bb817b02d204fcb074d618ec635bcaa28dc502ee05d40728d611b7e36ea6b0cf091b3635826e2d5450ec635bc17480e51b3636ee6b08efe9b6f168c3a94d9fb0720ec26ccc3652e41365e0bc817506aa08dc09d4d898ada324a6c0c3410af2053a6afc3851b3d30660bd817506ae0ac24eec70b05cd27061a7894385de0e4249fc52d1a5522ce1a083612d4e22ccab7490d86fe5dfa47ec6c91b2d05aeaaf85ca826304c42f485f3121a0ba449f82f911fa250c6a386c913661c341a0956f1b6605aa4d9c5a12785250e098890d127e0be447e82e9068217842f986e1136627042bd8391100a4a540a781151832250c92988e2936717842f986e10262243449f83410aea0ba417c88fd0722201494a814f022a3064c718d5f11c523f60b288fc82d70d040b58357284626ca49fc5e10be61b8c6dd89dd12de4ac44dd490d826223e44ee8db70af617842f986e306820e4cb6d88051b124a546cc48f993ba05dc6c0831b2efe059447e81750af60d041c988b32db522f605b80b9127d04c609881651b8237146e3890d11f25a4c45e490da67a24326e3c34129b537161b2836302ca23e26dbc36502ca243260cc17b02ea50224e3c0b71b25)))) (q (q (ReplayFast.packedGroup 6 0x7bc1c3849707520eac9a383ad11c90c4e1898497136227242c6852d134623244d7890f078a0e9c4ef48e98c8227421d3c1ef0ff60e9c1d48757019a476c34989d09193125c4c9898f094a23a4472449f815a638a189c7fb03de0e1c4c984970ade0ea41d58bd10b6e214c189849f130a4d1c46483ad819e32d2189cbd10682125c2b783ad07560c4ca3d4cb5895a4baa5e8c58f092d25fe3d48853112a581cb6b85b8921f1c6424b856f075a0eac3f5897f0f52214c44a81152c0e16e493c80ad09421b245e847fb8ff6243a4c9c7fb13250c4e189934296c3169c26685850e3e1cc496c86d906360c8400a95ad0ea5279630a83d883df07bc4f247fb91ca125c2b784ad0ff5264e0b1890e83df07bc24b85910ade0eb41d595a710aa16e43db88a702c6264c48741ef892e15bc1d683ab2b4e21540f78965119107be24b83ad0756569c40281ee93bb1614021873093a34ba403995fc892f125c4e8497f875a0eac4bf449f8b2a0eb41d483ab25c220f4afe8517019e1bb4b46849e8eab0e0437f8754939f3d2434785f693971a3c6ad49c7899a16ac29049c38e0e1c724dec0912f5e023401149bb843a086ca7e49b5abfa24e403980a7076a03a24d8c9c90a5226f24d4c69319a526961c387070fed266e1c39346932b1a5cbf648d9887e481a24bc167092e263a3fdc3ad07520eac46c80d90b3a0c4c3fd4993aab6123c077498d85964eba4c1c457005125fe5a1857b1f9d23f644b9295168623f493c497182ea008c1e984fa9277013493b4497892e268c4728165127525be286962c927712ac49d890e92c30fdc1fc85d9001e0f724a5c3dd1b7523063ae83f72a3623024a2c7630b9524ee1b288d891df190415d48dd87b60f64007949891b3036446c48d38dda145a460c6931181230e2ed845c917f0f34ad248b98e0e5f3a419d2952cf120be13982f92a39125e24b8165121d151e1e288dd0d92369224bc4bf0a8e20cc24b85c11325125e2a383a90756230c2e08759094212e447780d911a6167449d88bf1b6e2584340835b092e22e4c3c882e91df0d9446c48e9874e0eac4a385791a2923661d483ab0b3a4bfc0ad48c386ca20cc477859d118620cc2a380d92d261edc3dd92950f02252c4da87632c4a4cac6b6855506b25c34056897102a6270a461c83307520eac250859d11de036497f96929067151c3b1896f0b3e0ea41d588c3094212e441988d29187230c46c859f06e61c6cb4987b70aea23a246cc54711b2603c46185810b9616842aa855306e6059c4bf89451306261e931969292ff0f14ad59341027a635cacb48d992de26ba461c5470b02172c2aa896f0b3e1c6c1d683ab11a64cac1ac970d11862364bca85751f9d25be2a3896f0b3e1c6c1d683ab2a8a22e42bc8fcf2c6925be06c859f0e3603bc3db857911d1252e1d483ab094e1262419c0d9093220cc3df80ee91d70d0cae3454791d6151c4a585730e320eb41d58167119225bc4cd85a3130e16743f587a919de25fc2bf8d70930f059c464898712df0eb41d583730b3e350cbdc494b929615f44b7898d097e172c2d1899382ce266a4c6c167130f1d744cd496f86e6167c38c83ad0756059c464857b277e5a4a4abc7070a4523ae2ce88ea8a8f15ec1d683ab0e3216742a38785160d253e22c81748ff753cc3fd494b82ce260a475c16711d626541a092669277167406f83a90756128424c88330f7e4cf249cc5a92a5124d61a89366925f1904280449b8322197c106430d81b60d8c256858f09364cd44b2830d2aa6214a494d4392695249e1da816092431294535491984320c7413c8239254a012c01148b799aa33a49588c2c8a7f22dc29f89a8922b229447cd2d101c923a61d583ad0fb1238e1be944091bb160cb979279022a227c7a593c091af62f4bbf48cd985233443678ce4918f16e42c8859315dd22de1b884ad0d164162452c56b114922ce19f98ba910f3a040ee910291031434284906290c7218c74281d92189218e0eb81dd1cb5216e85081e322151cbe02797a08e2f0e1495b46e9a0c641ac284906483130a3c4438188802b00544c3407b802a01ea329c01516c117de00a8cb48beb005449445f3802a24d2120c015048117a600a97ba802f005400b45e1802a272a2d7c0152d410ed600a89b082f700544314179802a1c5a0bbc0152b8905d600a86e8827700543294131802a216a021c0150bed00a600a85f480470054014401d80ca4f4200ac177125e05d41da83b103aa005400e85f311c6010c0119787026237bc85590f3229a4b9c81f80971b4e44fc20091450c621384af8881126aa505482641318276235c497402391c6010c098813b07160ed44978177002a05ec0ba802306ae23e4062891902d202dcb07894f12720bbc45941318276238c021813111c6010c0ba8179124208e409d838b0ed6252c440804302760e2c2f0413b876a04ec6be898c827724bc00a8023027624ec06288c7016e24621dac1410bd205d40bc925b124e0ed42d7872f11ba37c4098472f808604c404e45af802a008c062892f1276271c46343b58bd205d40bc925b124e2454490892f0e5e17a40ba81770d4a26040bc925b0d3e0be41748e110b5e0ed41af826112ad0ed61ca880b1002201444b9295076a22dc6f89631119a23a249bc1291c291cbe497817702ea367a2f4c927131a) (q (ReplayFast.packedGroup 6 0xc9c11e8d5703962e146218b85177626ac55b45ed984e03e469c8549123a353c1bd81870bda1d4434982fd27592d464c38c2701f22474c07856f06aa29d4971832706f608e40c68543997e12cc2a188c695cb0dac551c3472d99261e0b180f8923b309c3b280f88a87215494a80e5184913760bc826086030e6418094d481f3309c26e8a752a8a1d8c2a184bd26560d6448e80f91ada36ccc8380ad078a261c5518e0119c62f645704aa39afa2d8c5c887b7252a054a4c3cb77158a31e464293d72f511df60bc86ac81f3309c26e85810ec6150c39884bd320e18546b6804d07be1b4caa280c50042635c1fc96250b1602b46d9891d26560c7c18d8a75130e2a8c07c9205194903e60568a7500f203e46a081790ef92a8e5518792930f2b146428c6301b20dccba24543923a2d4453a8c2709ba55147148b9d1c02150c5729721130e2b425cecc6f158a389c6424b5194ea309c26e95451c52032c6e0891d1a82329a572cb871c4e2a522a1ccc115ca2e7405d84a70a85253e06c89508fbb1f74402491d82ca137626e8cdc9203370c13144dd82d2240426e8a75123a2d42491d70f12463854c6b894e923b15bc256891c96a3240426e8c2714ea31443ab9653019a1a04ac7830d16a124066138bc709ba29d44808da58d7e05a2657c4ad119d25561a0895492030d6c3f48caf0682240235fd445047e185c1ad92a5009608640a287b90706527c4ae961b0d7e05e4602d6810051247639d88b312392f667128c64978f13745e3891f14e92f1e26e8c2714ea2f1c5ec8c512ca605a25eccc2717b21d5c7674bd9998232bcc1f8b9c978f309c53a835b0ade2f1c11f8219254a012c9bb88fb17b12f1e6d28a748fbb4a544a344dd984e29d426e8c6f1cb61f74642856f06b622144b28bc710a621549529261252a02b4bd48151158a0d1c3dc8c048fbb1d5cc078e5a845f1f7419e8363042208bcc0a4bd997b2330226eca7509ba309a593c347164d13762b7896510a6215494a882909b9386e0828e1a89bb163c2b780b92c0203940a6884d08a20c3c60287eb2bb2137463c4e23867e4a0a70dc1391bdf4e9c0064db786ce15bc929491d923a2e726d2cbe72e4632fa4d0c33d1341347668e962c9aff0d0cbc595c699c34f8436194ac99a75e2c45d4ca1868e0542613c99519c12fa61a08d3e9357328493088530b2615ac4d54bd9928e26c694a885512c926564ca8167132a29d44d88dc119060d0c0b28e010726200c551d2611b4926c64ca8a7513622f646578cd31006498445181651a822fa470d876f15452f6653a834302ca35fc6d98bd92e4636da5eccdef17b126c64d88c85178e26540b288d5158926c64ca8db314ea2f1c7118c6e932b26541c589b0932b33740b48c831d8229d44ca8c271d0a0d9c628d58f1739309e2b68e8506ce259442a885d252a225c3f78785168636bc1ab8395051a309a5a2d78b072926566418ec114ea26545a249bd8cbe26f4adb4b45ab1e2e6a4cac343196a0d5c720839507260d846288995184a0bc45a24ec19d823372657c367195d3b064d88a751d0a0d8c5f347fd8ffa4fc2742c34307263906720880a936326c46418cdd14ea3b042568a750ada058c74285b910aa4a54b248b9a9d9f29d40658e291dfd3b0653a84ad06a6058c742856d139216e2742c58b31be398e3af95709cbb1de441b4e5bab1e2dda717c56d1c5d38b671680269c8320046fa4e3792ca1ed63da96689c6b15b42dc92cf10a137ce71688a49363320c0b18cdd13620c1c17e8a7517ce2d1471a8c5106f61d7cbb0969c936329d471b8be70ada26c42568df29c6f2f9c1a992f514ea38d64428ce29c674a54b7e49b18b2626c26f9c5b92b1a214c6f98a949c6312d4ac64cff99fe32826a0c0d91a8138be4b28e2d90aa4a546774e29817202dc5c347878b261e1c6504e27894e03646ad4e25af6e200a711c0db094e387e05c8d709b4b2b841b28e1e897312e46d24e1fad262b826becd7d1529386eb498ae49c331924b5e4e178b36217a708c723264938061b3836515c937c633d87fd90ee1ff26f1c76d0f8107be0f78de2912307bc448477b83de1dea0d7c1ef035d00360f7800c8edb07bc3b647fd83de1ff241bc1ef106d21860f788608ef307bc3bc477183de1dc26f7d6cd154536de7008ad09b4f0f3427f4d7f86ca0d8c5514d7daf522e725f4c0ef267a2fa26bbc59d01b22c9a3dcc383028a0d5c10c9637292e57ec4b380c302f25cc43dc4d71a49e581a6add74301dd350e22186412d3534562e491ec99a7210c0d88be8996b08641c181450e4216ac38e86972c560ce495b86c327c21c42657c36317d12f461b182112c7e588a583c85510ba5e2cc7a49df84da5492418d81310621dba4e9c6e522fd2746afd89d292b712842a34885895a14fa368d3f1110a1b42492c92512b527263f7885493632a8c48b8a94869b0d341088d7692130dcc38d964f01ae0844a5f86ed121126be4518cae934716442528451267a037c345927093270d9c19f96d8931f5f8442a498582f20992496c4a50d1662d2487c34f31752396a1683929193201458342c986e61c6c93088a305921fe20d0c1a129fe37aa3fdc9672509125e3b2830325810eb63b2816885370c0c14d43ab8af20dcc496961f31510ea61e996e6874f1d5c6a643138792565a0f7c3130ff6) (ReplayFast.packedGroup 6 0x572460e8d791172311a24ec56f12ca215494a98a9015a251c42e8785026e270cbca849d156a2eec65c4ab5a52a5e5466b8cd319b112762b7896510ba1e146bc8855252a5e5442992e10b1e16a44cd80cf093a31324e1c9c317222ad25ddc587288a5664a6184bb090612040989584972330c46348b90956b15bc617890f1861270e2b7896510aa4a5409b89c306b6251c3f48c1c938715bc4b28855252a492408a885d0f0a225c4e1449d8e0e127433f49c38b52308c6178fef156a270c5ff4ab586820d84b5389c105d25f2c586493b98d2317c39c4907920e4e8a450c3191142572224ec5230d020f8c24e4137826e295c09b893b0952298249dc5ad284e04dc4fa8ab5026e2eec49d959f0b762f1e42a929517c92eee2b7858f0b72215442e8dc30f0a13346bc88ef176750e45264ab5826e28fa54fc5a7138514fe55a853f153d2d8e577853f154d24ce56192791266227a561cb6315d904de2d6813702d11e3e6868ac2826f12b409b84cd0b52051403e85ad127623bc9d18939133650e432095030ed64c14be08019001e1e3c2d684c1018e21e249dc1450b0a0d6c6a687390eae31a462f478f8b06642c2b2847b08de310a09bc4ad026d0a1629f8bca826f2eccc2985bb10aa4a5460088570f2e1e3c1ad815517762f1ca229599298604dcc0786a517aa04c41428701197a033c47782bb18c2633c67a413788be1c9c113850520fe487c49d85cf057a04da5d9c78f176631a61ad83830d7e08fc9529009268d2ece2d6878f17760d6c5d984c1288a56645ea82850e0232f437380cf11de5ff4a73861718c204b49c180ad30b60ba4be44bd5ab324e8c29184d305761b9c9a386172a212ece3c78bbb06b62f54a1c88ef29ce152c2ad873924ee62345d94bd592762ece2b78bd5176524eea228587050a5614c46893b09052eee4cd8757215223ba5dbcc332f2a336a5bbcc312f2a33623c7c6e50b5a1e3cc298e2918d248fc9118b770ed51e3e37282270b5a2eec260845f219e1e3c5bb8f4b1f9d2dde26090cf13363b8486e88ef2ffa539c28c812d16ee3184060847700465a7ca584b778d4a1a8c6309681018211dc2fb80230c36616c0c883088f1f1b942b781550a0a16b45bb82bd21ba1dac7a5878f247648fc84798b50c0604dc9f84b77868215bcab98bb716ed2eee2d68fbb1fe60e0c9a388ef01c603845dd855b09aa008c291907d21e61daa7f9cfbb21de266c77090dd11de539c2a5855b1fe611f41ef86110d621d1c3554ff39fe614bc66b8e2f19713eee2b78fbb07064d1c4778bbb0ab6148c37690f330be1e3a879c21921ba1a5cb8f866f208217da7ddc34121de266c86e80cf11de55cc7dd8bb70a96156c1c88483101202b494c50ef8b5a1dac7a59226a1bb1c1c77050d5a98208ea867c5a907064d1c47792bf18c2030c49350c5b082050a630d703047530066309795180142a61ad854b25b123be2d493a311de147a852c3df0b79426e83f8505244a148c5a892f9000e448c3d287d3003941f69028047324541c68bb8f8501ea3a02835c0b918e5410632f86aa9e9715bc7a58c15193a4ac4658500980964dda5f2d79514dd2f1ec298bc70b76215494a856f17ca30225d9c8cf176616ec2598cca97cb0394c7b811d18d92ece42a929517ca5e545d94bd58ade62947a588cf17a93d2e25a8f4a9fe73eec25a8fcf8b76215442e9295112e1e147e78fef2f2a30ba7f7c8432a8e2eba7e7ccd710862f8a7ddd57306822edc1c88805252a225c60b8c9d2a8e30527d6c4b30f0d307e42a885d0f0a35fa5d9cc1f2e462eca7d2ca3714aa4ac452c4f6b8f6e49844018d7e982f325c0728c1698d3318460092b118d130366408c0d25623242531ca6314e53d9e1e684489afb35f45374dc3a52a225c6e18a712f2a29027b2d2b114f1298e52192b114f928e652f8a392562298a7a5d8530a5e308c7058cd8997b266ca1c870c9933051ca77489b85d6226a635d3e902852f566358bd52e4632625f2ccbd19025c8c5f24bd997b23d2606080229e730c14b314f31a67a28a2797c02903365912793d123058246d2792c68f0052066cc35987292a71c8410c895296a341fc291922505964be48914a35946a2d444fe4a3585e20bbc51a4f138d4a61a2784c59330a93abe7928eaf01e23e92770c5231d9f5a2ca6f95fc9d8309f4ab14e8d8cd65ffa5b1cb6315b93a160c6925a9cb73d1c6714e41847a08ec0cd8199005218749a384d32af538a66048c8d0d9e31f2713c68f0cdd389646a8a2e9c0323545184dcf8a96526a6e1ca3f2a8e29ba6beca790d9e28fa6a0c66f0051338e13982e697b32f640114cc18e121c046e74ca78f5a1122652c2730e122732642c0730a4531e61f094c90c22578247fc0052ee9237eabe88df11fe4742637c61d0155249e1c1892698c71eb4a4f84f898bf1c7c2d484cd2f9e24e436985650c821c34021943908b6505a628ce8d2ae612d4621ceb11f4e03c47934c25ab5e5a025ecc61d26712f1e25a8c5e97774be4a6f92b68d8f134c3634b9d864a558a5c8c885175d2e164428be296ef27a41c84b638d9e2ac25a8c2eb13fd2ade03980228a87247461380f906aa353c5a885ed0a864a949609767047d17b61ba98288a87261c2f68c27123a603c2b78a750a8629d448e8c27301e261c5a885ed0e1e03e41aa83030746))) (q (ReplayFast.packedGroup 6 0x27162528a5c91b7152cb2d45cf825257220c2c9f51c4a29ea07fc21d0051005e22494c9047601349bd40078b5a05a400381370f72005a003c017030a16b409b824102d216a493988db000e173c25d8f39138a147c2a5855b0aba134c23e89cd078e03fa4e2c27506ae1904a5283f117760574a7384550c3a62b22e7c6ed0ade567c4e240ff86fe3292003c017030a16b409b824108be05a40aa88db0ade089c28293a31b9e561429184d30156567c97c80ff247644cc920908f00ca18bc16580070f421e9443a87d30b9e06e41a1836307eb163c9a140ff87ea1daa055cdcf2b0a12ec07f848301562eea1fad4450db62cec1fa8bbb29ce03a41ef80c125952eee13a8357268e2f641939288967700a49829681001e1a8c85249cd8dda15bc3868a7b139a2934c2f82ef0942283404a8bc0830b16b409b8017048205a446d899b105e219c42682b9030a12bc2fb484d843a5dba257c4bb06ae066c1e3865d27065a7c226418585721c0c37e83570502089cacf84af019a44cc847868f00ca17dc2fc819b270643a4b4f8f251d72061401894b4895f23bc2ad854b05721c0c15d959f109a0d5c2d6830f03364e0cb4f8b3b093612bc7898a0c9677066c2d68305095e128435285bb30e61abe42a9831141d12be23e861130e6280c9ce987685733b846e7958501fe12ec24180ab818203a200bc5ad02d204dc13a85a90156133409493c30a3e190415c8383124e4d1c008800f0576194c00b814309fe5cec14c8dc6857316b40b485a90156133428f93c3026e04a41ab839d2bb21dac49d94a50d5e16a49e184cd0a3e1904477950328724d1c0a197c1064a618c15c439d8b5a05a44e78136815716b40b48137015608641c19349268d0a7e09b85ad04ea05a44cd968b29ce4ddc34984ae815716b40b488db0ade04dc05584a1053e0e74376985f14f6233e390849e873b1284b09856f119e29ea14fc5ad026e0a7c05584a102d2236c2b787130d460e74376849f1675273653d8ca9317d127e939816906ae266c1c386fd0e06539c9a4937b065a066c4e6439dad16373cac285230ed663041f7966502750a7e4b580ab91b615bc09b80ab053e3ce41ce849f0dda2f5459dd85f14f5271659d8a7a893f148ca5289c505c6127a4e2c2f9093f2f548419129245a0b2c526439d8b5a49cc0b4813706ae1c844cd884d019a584ca738c790b121a3c74685f727d61974221429f8156236cacf9889244d02ae2d681690b5249cc46d81370e260e7479c89c50ed62eec24f829f015524362528a6c853f3ce436a86db053e024c04783e128ee561c486870c853f1b541ab814317820a7c386813b06fe5aaa055c6ed04ea16a42b783572e5a63042a5854d0a3e0fc4a5283ef0c3a008c486870d2bf6057405580ad14f662a462a98be893f09d4174813f02820be45e097c1093d2f0632086350895127e5e0856f06ae63042a5851f07e20fbc38682770572066430e849f04792eee2b78dcf2b0a148cc6083ef02760874337868117762f562528a68977762d453d49c582d209d4939835713360e1ca73937718f2561c25786fd177627142ed865d2f3e3cba4e2c6fd0e8e0d5c2fb89cd043a590c11b866f30b6029c4e24bbb82825a24226986b139912be1c385a906ae5a2c3478e40873b16b40b488db0ade04dcacf8bbb0ed60e743768b3b14ca29cc53684af0772477447bc3d90c2a61ba1cec8db0b5a05a45dd959f02aa04dc6e7852331824be41ce82e3178223dc0a1806f178f50d43e586aa91ef0d0447b439d82820a9cc44852325f2448c84d839d1d4d2eeeacf899b29ce0f6c9bb8bb3920a29a25c8cd5704792afe2fb8c10861f1d1c18742418b0613341208168956b05e49a4826494d704dcaec84cd0b5a04a49d18939127652944e7876b14d61abe357827305f2583a357c64106ae1c34be085eb04ee0ae427f869d0332529c21786ae94d74e8c32085ad098212b447793052a06355c62149cf899a4e8c49c864104ea0d5c4cd86fd29ce01cc9c1861d136a066c7138028848305142d48c25099a04a49d192ed281a090449c493bab660254a81490786ce0d8455f48db8ade04dc1ab896510aa4a54c5480ad254a0d042b7896510ba1e1409b88db068215bc4b2885d0f0a177c25698bb17e5236e41785df07260d845df48a18c6e148a426c5a9070e1d5c3a889cf019912762c385e0861f5a042fb4137861e295c2d68169109a04dc46d858506b6051449d4137893a2134266830f0ade04dc483885310aa217497092950f0a49246bc8bb3022a033cae48ced07c6270c4508a6a9387163c22884a50931241e2c784cd004e228453585832b925c3c09180c119da0fc44b848a1914229a246dc84d117316141d3484d861e12745e388b9061e163c24e884d0ade009c2dc8a6913ea603c1b28a6f2f2a1ea493088a30eae056cb548a7a91730c3c24e884d178e163c2b7802714d2603c53797950f52228c6348757145e1dbc53d484d9eca29ba24eca3f061f04dc426830f093a15bc1a3896510aa4a54c7b8151022a5724835484d861e12742b7896510aa4a54bca8c7c861f1274604414d8ade163cb0080b908a2053418788db1099127625685ad02d204dc2b7896510a621544519295128e492408a849d099a572445c8907199522e62b7896510ba1e1442a9295128e127409b9249022a) (q (ReplayFast.packedGroup 6 0x1bca9440c7802e001c1cd86c506a6031c07f849b2faa2f543808709184a00a411e968101821a7c0a195bd02e903fe06380070d8a005c0c786a52c72082c250849b0eca1d7c1cd934725ca1334a9485230b164e4ca0681150ade16e407f8855252a2d0cc7b8bb0831f1b1460040ff8b721e1c42a9295031d031e00b800707361b141a985ad018e1d7c3b280ff0cc658e4a1c856f095a08945d78bdd122a2fca112c78716c503fe07f84c110f103fe03e849b044a070c97c95290a46156438080ff27c1089624d977f05c6082c1018b3b05ba4e4c98b8233179e646433740c7802e133400386c5018e1d7c3b2849b0cc6082cb1c92e508961284a948523127215242c586ed272613f408a856f0b72214c42a88a3252a063c3c38bd6831f63dc29f410da97e3332063c5ad09821b1424d8007021a0f7403e8017099a0e6c1a9887926ea1cf46ab80c70042086c7428339304e1f2ca6999170a390436007818f044a62841014017802e231c0868ab381222d42086c8c7002e0434003839b0d8a1a94351849b2faa082cb408bd50386305a463cab3002e0434250800706a6058c048808d027a2f6413a9563065a1d7c3b2823d0ade02b44638855252a581c6508bb7110a2ec2559c10d0d8a1a94b1c820b218a074a4b5d60719422aca00bc10d000e1b142d6896b2bee0e6c1a984c10d4a126c00b8bbb047a0fbc612c32d043a0b8460bc701005125d6269897492d704342d695f7000e0434362835312d61a94c58801692d725ac0864bd7ac5a2fca5eac2e305c209e40e08bd8978b5a8c94a8c168e7b355c105873d0bca4bda39ec39b06a65f7c112963926ea031c1198021305d0e761f88076821b001c1cd86c506a61d7c3b2839d2faa1cf40868c0116a302345e2410dafaa043404a808d027a2f648369563065a09f411c84870d5650d4733410d82860434c20818d2c725394b0492e51267344c291473d90f208ec240809529810e7600387650ebe0e6c362835319760e74056816312662eec03c8041012a49fc9ba807d0436028c70884ad118e2b3442985911146282429186ed0e124f8439e81370d023502504d2f92a060b8a499c39d000e355c0b180ad0eca32ec3af839b0d8a0d4c50480790082025409e927f26ea01f4a6581d30042086c09b8339276612b4463885510ae4a543cb80fb1266148c67e98269267074c04a9503286a24cc8be8b51177d28261ce86c51aae074c0a18a0929ca507a1cec0070eca32ec3af86c506a621e40b1809501220f6c1ce84ad22de231c42a92951266148c380870917a924ce04a92f918490e7643c809501220f6c0468cbb03a612b48b788c710aa4a54612852329ee0e745608cd7126633bc3c38bd6984b023404a93050f96617461f8b7715822e12086c0c317b2074c101800504660432600c879015a15bc4b2814310aa0454baa4bd5847608f40c880fe978b04f46f08bd892eb1c044ba4bbb86a6050c02493e926f600840c6812c96771a7c1054b31ac0e05441a38c328be718742f945898b12031c9ba9412964b169c972851e960b4b248048238959b2aac07d87930f2a4a54414960719b605346664aab81b2036c55542b9857241645824863affa4d1a42dd8a322850a16142886310b52b0656084e109c604f480c4ac1a3c604f42729004951b42c454681e503ae4492546d1b703b64422535d1b503ae448a514c07100d6082a257c8df095d273e1e38442935b03ac467c163000d1e3e10c96fb012e0114bb547138f6e498494a889710a664aa362c3a1000d12be5928b311be62cba086c14702190e760c696ef2521074e97281d30a450ae63c38a8d06e226b482c428590c639a2120c55d0d8a0ce20ccc7ad047104de32f9804815710a420e8e90800f16b409b828504824ca40cc800714a602ac09b8285109e29642b783570572163c0138a5b10a6215445192950ede581c9578a2883330a1409b85ad048216b40b480ab026e0d5c0a2819914d60a1215cc5a9050a02acab8839c850b001c52b85ad02d20ae400381370f7212bc2568284895f04dc15c80ab000e21344cd8387002a460c3dc84af30a50ae62d68169015604dc1ab81450572066610c9637070657ec0bc81988573001c15c80ab026e16b44679612893f0d3c5e2430f81be3c22055c1370b5a02ac24f96372bb21dac2d3871d061e1c4a24fc007093e295a389c219269223ea24fc0ab026e16b424f87b902d1127e055849f0432001c09b83570b5a15bc389876b047e4a940c68d572bce4d24942954f06be0e0c56684ad0b72214c42a9261252a20a45dd878f2d26053456047c58b52249a24fc0ab043204dc2d396370e3a23ec1879348815704dc05595d90b5a1dac09b80ab0b5a273c0b440ab800e295c00384ad01560a161428c8e857315bc4b2885310aa4a544148b3b053f221464740ab800e295c09b85ad053e0ae40b4899b015612bc18742b9800e12b4c29829f026e20bc1ab85ad02d2266c43380cf11de0ae428c8747061e17e40cd93832d3e117c14082270b76215c3cb849f0d4a53946309873015a11dc58c98cf01f5127e90f90b124423a9c333867b00621f1214fc5ad0e2616b409b849f053d2f16453993511592eee640814d18ed2cee5e2814d1785153e2c2854e9203110c023844a833308641ab949704724d243548d57033224024e6c3572511) (ReplayFast.packedGroup 6 0x2d4680e81df1fc5233e65385e68d8b4cf44fc421d8e025fba00bc007002e087436292c912d6058c9b88073119d2cbe467807326e24b22467c3530bda0a6c1bb82190a461c5499388ce92d70ddc10c83530d9a259c14d85ed2a9e1bec291801b119f609cb0683388d8b0874003801706a65efa00ac68f002914763478028890f0d4c0a092f4844b3dec07a8e7a843b001c0b180eb043a089400380170a3a0d4c049808f028204f45ec8b9d0745089628e8225043a005c00388cf0d8a0d4c2f6980f028204f41d192f52cce148c1928327165e08f43548477090e2164c2348cf800e005c112851d06a617b4b4c86b10d5a4fe431984ad0cca4fec307986b028204f4c948b508a3b233c075821d119e005cc07800706a63e1483884a112d64bd428e41cd839a54dc31c86a892d715bc4b28855252a19a4056830312d62d8e06c8f8496a3406c91391bb2e5648ac593c28d09ca2fe24c8c1df132108960038353002e058c18383a306f612b411249ad827a558c5ec421d895a001c00b821d2ab2058c0758f850a3b03645b140c7818e148a1ccc0db01b22a9a01fc469007d0ae62c79522843b26b410e42418cbe00a210ec017000e0d4c2f682410c660ae4597869d0d42087411e823900962e1483892e70a450ae6120800706a6005c0b1837b074605041838303129a1a8443c97a3095a260428e4241800e0d4c00b85ed048205041d1837b165e2d42120c00706a6005c2f68b912a6e058c3408241074661a497a835f0ade41c425082b88483001c00b83530bda2b341208b2f0732604418183530bda148c31e869d043a5aac9bf823c8483001c18185ad002e0d4c2f68b912a6e2b342d3837b0ea21a3c09f85f70d621304593851f00ee112426a8241079e1872593c5ad000e0d4c00b85ed0b4e0dec3a886b109821a3c2fb8721172254dc0b18acd0d0214641f88bbb0026609c19c82331b3e163c5458b37161a03645934bbb847a08ec0ce8bb697230d4c2f6830707460c9c1bd8b2f17222a1c5a8cb510a452e4631f8b9125ed2ec64b383532d220e8a5c2c1ff20e100561bd801496a3364c3584b2fa55a18ec9e248dfa1f2076c8b8477786ea384206ace7701e23bc2068c0d501a21de2257d2d90e661614acc4017800e005c10c837702c64b249ea84af000e005c96480c306a6086411c8967015a1d943af87770536058c1bb825d0d461a7c99393712df601cc54381a70f5a177411a974704fe0bf4c34856f31ca12b42dc88df10aa5a8c597427f84324df413f85210abe0ce2543c30704151dde14d837704320d4c9c286cd12ce4b2406180c104721cf40d385dd0eee24660e2891912220ce23bbd54f0df6006c13f937d150e0ce239ec219256a06f40bc97e717b112be0038017160a005c3bb800705fa2e14566821906a60ddc14d8163270a1b34a7a92a5038a02b43af87650d461a7c5a8856f04720b643d684af095a373c226858f027a16e4ad2885310aa4a545bb979d12d512be256878f260a1cf42574777800e005c58280070742005c14d837704320d4c9c286cd0c7e1d94351869f259208e40568d5700963524aa7849b03aa12b42b7850522e2163c2dc885517621004226865522de1ddca464bb1a60a0f7446f8bc4970b071c0e94b0584320d4c5824b5186ee08641a9896706712cc612e82e2959b579c02b4957838a1b32309c4cd2b92049c0918d8b17b1005e3098016929b52944ab96d08d87611c17a453f8e42253229bc4cd1a21005e4d6801687370fbc31a8522846b15249e34017895a001c0b18bb10eca1d7c1cd83a10a6e005c1a9853f0126023c09e823517b2135413a856f12ca2edc4298855047a498494a80ad166108d600380170a6e0e841cd8bb10a7e04f41a98b5124fe028c10d853701264dd4056800702c61d943af801706a6259c9bd8339046a45bc56685230d862e1434f865d0cde2f3a5c2c6ab08864ab422a87ac959b024c03c83ef087210cc355869d0bb6069cb6984ff15822e145664b51811e024c5a8823d176f0cb4089861c8a7f36a41a988792286216c29f91710cba19640e68967184a24d4bd24bb1895a001c00b81630a392d4604780930ab6135463786529567169c33f48c78bba4aca29bc5370c27001c3af8163094208962b7822516c514de003801715660e6c1d08b5106a6184c25685368c274fe429186350cca1774309870d047208ec020832d28920b7229bcb51000e005c55981630742231c1cd807d0a6e560402285231b521aac31d869d0bd6176c3868ca5034d2d463af8006956701f400b800706a616b41d0839b1566128426086a50d465a040b1851d1e260e946ca823516a108966868224966315bc4b597a9166108d6a5296d1046a148a5a8c23d065a5b44170821502863304a66819b0c326104b7f990a9567001c1d0801702c6231c256873d8e7a450a463c4ad0a391cf642d853f22e218e433286132162078c73c46c5abea560411d453f83d239e228ec56f16061e1c545422595de1e1c5f94017800e39c400b41d38e120b8a063c4d30e19005e11280c7002e133436280070eca5f54046813d15662f640e9940d20da558c09b97f8844b031c00b86c5044a02542668091027a14742a486508a3b2824a944225818e005c00386c50ebe133404a8091011a04f40e9813707ba13ec27f88591b9e063e32097c081ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf444c14d639ac6398487681e1214d2d860558b609b230c74a284d8186ba0ce26b1cd6303b6079c7374d63a272076475e4d4d9a9a358c0f181e51d75358e74481e7238d353686490eb03d2397a055cd4d015632926a6c4170846109474a4ca99d5261dc2088e9c96c363bc75349dd80a20f724d7ceb5245e0784896464b952e192c55749a9827e5fec45e42dd919a473210ac21505b92556193832d05fe0b72472c70f11135f0432089388fdb094445347798b0a1b4c94e474f8b0a32a2399c75713961fa44ee831b0d261d3c31a86a68d6f0c746b1468984f254c2342ce6b00f50fae3ab89cb2c26033431d89dc83df1d5c4e583eb03dd19fe585826d162919d6266853e8c9705fc54445518902120c1e98459004508be94a98e70296150411742c9871635346144271a8020b9a128c7ed0eea083c1284247804605d445f42458eae2d820f7c9cb0eae27720f6c75713521cca0f5c9cb0eae19d433f888883030d041b288e4817b15e44aa40b3935e0912041c3410aa100361a0859f06ce1c6c1c997b1100620144048cbd1b02498445187d7016602f4b8d815b2ab658b4082806103de1a24342824704921de400687890eea0b2435b883704e2060417881ed03d6192c0414d8b8c7211226a6d833168d09461ad82508243048409280229a935d3cbca417182e205cc3fc4d118b2a55e23d9c4c50f6533f62be84fc92870d8c4a14c0f869e303a67ac3812c4e1d4c37f87050d1e09043584ce182f6589a640c57b24a52ec664083f68e2f03b43584551af2a0bc4a114301973a1c5a169c21906ee0d4c38f87651a7225ec6a792c10aa22c145d880132efa0b4c1804ccd817e5b2cb1a4cc1ae0258d265ec579315132ee2e491b699530d6c39c95d92ef9329e1ee8011001e0802652d1df243a107c7544c81810218f463cd2f904c523ae22686370889224608288908c170ba447543ab81720eaa0c4c60b0311317e2b698188ceb1d5c4e5867507d717641f5467f8cfe05ea1f5c69300f50fa61f483eb1cb9066e139819b06ae317a637ca69197258845c54c69843e008a632c35325e9318617b977e84a308e4128873886170c2cb0049538eae353c4e59613019a18ec09d430f894a0c3a38bc21906a60dec39086970ebe1c5c6fe874f19c2254a62fc897252a58f20cdc18d06ae0e0413981452d56066c0bd968b1cb657f2338c21f17ad131e1f583e9098e19c262ac32d063e0ad261fd635143130cead18022984b543c55d468b8d162a9a600c3b708891d1626187ea867f0cfc19e8a148d9b0dcc93088a301de033c9c286cd0d021becbf1874493af12cc71a46958d2a275a5fcc1bb041109164519261048a36aa5ebc37d26cd2f5605f89ec979f0d9c577439d800a0e725ddd399040d25fe1a7856b12fd2e762d38e6296631d7c99f40278b1e4b44013412b8dbe04acaca4b2f8172523a592c0b9017e289245fc585117d2a1e2c78026888f12b42234a3995562e72496c56b125924d638c8dd6804f15ac01348ff807a50121d2c3a107490ae625282b885530aa447f48d9886623623e1c375126900c601887c283e707cc6f3490786ca241a4bdc35b2549150e00385429257578c49546098c1225ea4e0c5ff1b2125ae1a7993692330d844e042f383ca0bca487c03b21cd24360f292cc8beb0d5c2fa48cf8ade16d239ec0df2b051cce3ab89cb06b204ec3994735895a243233ac35902761cd2338d6072ba202f405986710cea3972362c3630d890c3e1b7830e8d8b19dc6c446af86c6319205dc0bb2eb11a6648b8b7a8cff0d6434c4613879a01522c4c56d121d111e2528a5284ff116cc694017868e4e8200acccf02a1001e0038353002a005c0b197bf165e25aa00bc007002a0ddc10c801706a61d7c0b18589259203044b3823927aa1a7c13f82fd073a1b349b896fb145261a4508972513d50e7610c891884ff058c964821906ee4f5434f86a301860d4c11c896705360e74993937104ba5bec54381a70f5a177411a827e873b1a7c35186952592030c1a982190472259c14d876506ee1b346a4873d034e1eb41ce86fb0bba08d419c844726fa4f0c6ff8a388b13005c0038765310200543af816331ba0ddc10c8a7b0b1216e4429930113e91626490979b132d0e76c1a954e833b169c33f870716610616af398f2802b001c5e7816301d6005c0ce856f030a005453d85890942233c1e282350c25005600383530bda005c0b1858f01d606742b78d3b099a169c1bd961925ea121c59292e3002a04fc1ce865d07962eec35884ff2ece12842f386af0b7106165e78017000e06740b184cd030a169cb0c8693002a54a498286c509421ac4bcc860f0c22642c6ab46c58b1e15bc36285b8979f005c00381630ebe0612467ce25132d16262c785b910a649844678588978b02543318a86973b28cc06f89f8919f38944fa485b9e26216a3a6d26117211b164299261172227d22c4c6c5146506760038163002e0614003801706a6169c3af961925ea005418384870e9a06746a786170c1e16223a8c0df145d16262f38a0c833b001c3af835325ea0c1c3a6837b02c603ac09f8303090e169cb0c80150ea21c84003801706a616b450691832b3e19741ce86b10bce233c25d819d0a3216245dd4b91a67a28ba4fdc9fb142223544f54887910e45423a6c5a7267e1d325c2c1e7217d) (ReplayFast.packedGroup 6 0xd44c7f8a750ade4bd4c6f87e52e663eb43db9519170d1f9654a89d115a11dd6adc8a788d8b198c22545cfab7227444fb43f596aa0fd4058819b0b9e0dbc2b788d514723c24339c4ad14f5173e181887287eb2d540cd83f48ad756442c88aee87eb001c4fa8917153106064fb958f153502c60c08b55033602c42e781af06c60fd457186c50ce62a521fac3630ad60d04aec989507e9173e0c08b550162066c0d78ac4816306040588cbe861f2bc4adc8a9c835f15ac1874181835e173c0c08b548b9f02c42e7854f30c206bc639830f16a91c4e0038a592b72286235ac34f0b26560ca3385b725a222422e7c0b116aa06bc2c986b50b9e31f235acc8d18e607b44d18c8e8ce72a1c1ab834310aa21744068e32835f02c40cd8b550ce61ad456a83630b1e06ba35ac6b515ae61941b18d248d6b07b456a892d15dd19ce0cd8ac88b9f4cf4297c34f0e2502c605880f8849733642978cb281632d5457080b10496150c2b78673099a160c09485cf09fa1b2406f933d30ae1edc93084a9112e200c3a586af170519ce99e83410b261edc9309295112e200c42986af174a36bc4478b948497150c0f688d5267a498440186af174d084604f802281632b845aa80b1020f235464740b195c22d540f680b10ade160c2668c8d267a303c3db40b183da150c63f859301be4cf43db87bb24c24a5444b87e510a620bc667814f02a2323493c888f186e2dd444b92792ba2180c38c803506de084405887750ce6092c35a810695c32d540cd8ae117ce2b24003984b101620044fa8df515d92f9e564856f03da001c5f38dd1910a27d2692c4a50b1e63225f3c9f924aa2a725d7c89f0f625dc45a148cf86de233a5afc56f0e7b0dbc39e4b55896a2eba4f3c4ad2b19275e25685b88fc304940a14767892651ea25acb5f0ece066c553830306a228bc3f08be3096a2d542a185930ada2f9c49f85b917a61284259854717b912d6517859313ae56345ee84a1096a151c5e947e186060d443f085430a52164c4f38be790a6215493095272cbe09cc5df4b5f83362a9c4a9cbcb124a28ba464d295119122460308891029d1d9e0cd8767154e2fc44a98d2531fe28bc5f18bdd0a522f9c2a181ed16aa2fcc1a583732d99254e2b787650b260d442db885310aa498494a8a2f105a17b42a1965f177d1d9e0cd8953154e2fc45af8be70a522f8c713876717e64e945df4b5f9796153c5f18569327228ba4a9c19b154e37445e5493784fe00a2467c5931205210e17c870905c61914291424d86b24caa0cdc24d0336058c5e547e1908628ba2f2c5e52f1909360b1824d0336302234dc0b9016e2d7a34cc8e928ba5a2a126c16304990a7e42a991c849b066c14f8e1101f21a644a9824d0d36320c52b8c8d1c5e24dc639469b92a6163452b8c8d095a036c71788cf18e6214c970883d126e319c2dac3e51a7a357c34085451c8109361ab8e351c2203e4c24856f12a6163452b8c3b18fa323425680db098a1c642da885310aa1f8441e87eb252a581c056869b163e06b4126868109223906469968a8d33058c34c4e35828a09cc17c88f11cb2583cafe80a52ef60704074469983361a62713c757109d38460b180070d331a6452b4df38cba5bca6f8c1953105360eb0380ad2dfd0b1e25d82c69907320c2968c66853f066c0b1829f14ad346e1f28d5f0a8a6112671d59116f52d66294959096073c9c83f4ab38dee29324e8c4b32b19269625d85469233180c6f848cb8a52308a274c35909d120ee2448d8285ef0e1ca1c8ab3134a1c1c67182f71e8d06be1a0856f017a324c2339334833706bc5d781af033628ba274c6dd18f5066e0d7819b1196150c2b7896510aa4a5441d894731522f740568587288a1b2436e8be30a52131427483b7090a113cad3895317e5232e1c585ad11961d5c70848cb895a2d62421d58f16a9066e0d78bf1095a37d442a885d252a1e14416858917e6225c6d786c9252a15b40cd924931522efc08a80ad12325094581482dab262d520d7c82d035e28fc18688850d0230c43ab80cc905b06bc51f81af0716210c2a1882c908716341b18c2f1086346c99b896b2e461d6c36484a1096a308c60e8115318a5c3460a41af9be606bc4e880070ade0d8c4a995d90b5a29ec7b088ca93a30e2c7138359028a16b41c389cb03da1d5c06689d12c25389e510899314f5389692580bd14d13846b0980cd070e0d640a289cb03da274634989d12d2a5b1267cca7914421b1453441af9be629e41b181af0a86001c67c493b899a24e449d93a2835f29e41b18e10820f041c0d74e1186860e4c4058801100a4a5468d856f0eb662a42c7811524964cd444784a914de38545304dff8ed6473a67cc58d068615bc2d683931a364d0c99a88050d9214b47b08a6119f2595c5344dfd99b258845d34d89ab262e925d4c58d2b192d662b783413176563c5ac49e993d2177a5abd58f16ad1b465d4959314f90ebe1b3856d075e162429484b3068616341c996db1b12200c45186d092b30d8c25693368da3180cab587430dde1b42416d3a112b108c6118882d1a7937ce1a089589bcf15bc4b247fd8cce1ff26ebc75f0d2e4a7a6e3c7050dfe260a6e1c57b0e322e3440b97c731c525c62c189709b530d940414d959b361aa26c9d4f10d5107860f08f56859b09b40d6965f02660b324c1c4812646)) (q (ReplayFast.packedGroup 6 0x16b43b5856f094213042dc829d13460f34126449d8b524d1c0b088ef099a617424e464781f2489c40687348c67313ca878cda8497327c52f874916fd04d609a830502c60e0c12587df09d21c3c2c496c926e65d3463f81950c66191c011808d037a082a319c1f50c6513a613a87c4849704d41c1824b0dbe1b5c2748c7f0a4e191e10f89848a4f5b24011808d2b6513a609483050db90b1e48d8984849704ec09a824b0b1e058c163424b860a0e0c2d4934704ea24ec3e294f730ba0494048819302c20aec29384d30dc2592c1064135826a058c12584e90b13163c163c0f90ade191a125c24b026a04ec0b185ad0ed60e0c9a382750f8a178416381410b12460c256959e8b130e0c9a382750f8a04ec2f080e30942058c2d6876b079223ac0e88589230609d43e2813b02c616b43b586d5232a09d43e281251fee139453746d5afd6012cb054589895a2832125c135049613a6b648129109650342a989268497058c2b7824b01f2163c27485b8849704ec09a81630b5a1dac14082750f8a049436a91832b3e092cc298db70b122e9236ac40107921b5425d922b2106406c8f2940b25be515236ac4bb244d16c62b78e110b7225942c88a7a858f04940a181611d0e0ada09ac13b02c616b43b581350bc21c3c163447d937e03e42d6876b08fa14b42d88c8319666264658447da38a12b454e82ef14ad04d609a813b02c615bca7b985d08fa03e42c786479a4a16dc274c85310aa228c94a84e888fb12841c1934704ea1f146e785232b0a0aec1e4847c858f37c407c413582c604ec09a85e101f21c3c36b85ad0ed60b1c5d88ac4849b093404988870df6362a14ec56f053a16e22f0d6c90fca1f1209ac13b02c616b43b582bf02766174a7b81630b5a1dac1c181550a0a16a49a3827501c2038cb5c87c5024212740a082a70a460aec20084bb026912760b082bb018d0afe6929182849b003c04981d1110d0586049814282771c7c1ac816104e60be4aa882bf271a087c0e38121027505860b1816110b603e42c695d90ade349412685b7095a2602126c16302c2216caec8d250ade03e42c685b9130216b40b0885b0e1e0934065916f060a0d6438f84c1012a198c48b9756849b0d641268c7b197e178436a817909761a9444e8bb10c8e127242dc3050b5209d449381250dbb02440a1416182c6058461f86dc901b1634256856f2b36216a39cc0f90b1a34942b785b710a621544c088a3252a12cc406950f2b262db236ec16102c61ce407c858d14a234942b781290dba16e427f885510ba520c94a87852e9a5984c3e4a518e72058c07c85bb2bb2268e42a929510a6228c2b7880d2a1e30ec4598b709303214c4518a7b10b7543c52644e9901a543c54e429d90aa4a5442988a3152a564c57d416182c61ce407c835918f6161c27486c91a4a0584250885b0ad26474262829d10aa0edc94a848108fa02b4c6b844f08b2031402083b7094203e42c689a32b2e106c2568a5090b712b4537429d8ad26474262942a82c3058c39c84e91a4a0d6463d86d5197e05e444e849d049a1c3c07c838311420a740a082a71c4e3a9c912907f216226040f3851502c248748fd94ab04690a7642d813d16560a74713922520fe42c428a8a6b281e47ea713c4bb17622502692c0f90b5a624cc24852906ce15bc7b092531729216e42d86a5319922867139893309215bc4598afa8e73058c4508739187f1cd42238367095a389239cc7390196492c779498186b21c7c1c1814505320a9c19c825313012c9661f8a528e7315bc13a8383268e038c0708121019e16a41ac81630b5a1284260888f0ca6050c69287391b9e1bb45928a4d321a29ea592c3590e720ba4250856f1b9e1bb4717985f2f922c946654e2f8ade259442a929530f9349617483590e3e058c1c1814505320a9c19c82531b3e15bc506896510aa217494a87852b260e5457948a18a9e0e0c9a383590e3e058c0a2824d18f632fc36a8179113a00a46928299054e0ce41298e2f0d5618d44504e2f894212ec3528d9f1c4e567c12598531b6e2bea713ce110b75216e355863910b5384642a929515f6564c5064d25997e0d6463d86d502f20e0c9a380e301c20484708954d1a4a0982708c35918f61b5465f8179113a00a41c1934701c6038409081430a462cac196930294a362a45284dfda10648b428692269be3417c8c1850d232d34961968b2b02852a765b8958f14991d9e2db885324c20dcca99961501de5c6c289876693f327e4abf8a9c9a0f520cc364cdf8df65d6c667c6430a452e1e1c287470dfa2e1a65fc5d90bb612725ebc27317ae00141594c7fad920ed2634d303282130662079206844b08948b74be78a9654ea5c3c86b2d9d2e168c48b851d012e0e7409821231118ce131825f0c6621aa4a4c32d063e1df6c4f8948858f12ec163877c95c331a4aa74ad1a0fe14548fd46db865a37c443545e186b231ec2c386db0daa05e444e86ab0cb61782562d1831832465a54ac9ff2a1e284209dc383028a275409d82b4937f16b425689be9473581cc738a22937f4e7450149b784ba337cb5c4135a162406c84189b7026a3ac248bc0e301c20e0c0a2820d122e082a4d1cd0728f5245e1298193137d223e1cd9311018f031c28f480d9bfa29ea3f2c4cd2ded0fd666d93a5189d02c62a183f501622d540cd8c270606) (q (ReplayFast.packedGroup 6 0x44e08981350456563c163c56f057f38dc5b8426b8a522e52115c30306a20b1c0224113854e011403c803115922bb454c835106060ddc3a4924d0d92033c09e811318aa5d720cfc19f0ade0a9c52b835106060afc2c985b710aa217453c856f252a28e444b8719069e549cae8826b04e6288411587ff06d6293215fc03113ea067e15f8593054e0114671819f0ade164c3da85b6833f0ddc18183510b2615bc2db88532b222dc4139860716562e9c390819e857f0a9c01882bf15910b1e1398d18857f2a64ac8856b0b16398a157c5ad1ec10a9e1c58134854702e405b8a90852f563c5794045808a0c0c09a4285895a0364784424b8df6074431c844a808b01142d680312636092c9608168849716b41d64045826a0ddc14b85ad00624c6c02292c10496050c08a8129024a0a1415398691e261a7c151826329ee32141574285808a00c43878c27050a1bec4a09893312a4e9454e4285806261a4789869f29220a8c14286c9312a14a4b9783f4855f0ddc09092b9043e0aa41d2869f2ec90a9e37d852329ee55342ee96e0854709844a486aa854342c46a58afa853b1bec66781d08497050c2b78a0d049604544d88b42852f16b4018931b02860454094819f003e0cdc19a8bd70d92344c7c1972f0495067e1399551033e04820e4c75f2581071ec4f8664833f052433841358b5a00c40b4411386fa09cc00f9551271a071c6a2946f08c21aec00289111115011601885ad10e605a2018c03102c616b4b6296530062067cb4f814101c2048408982f709d20244022891b2e3d044e018819f2d3e0384090813b0282044c72380912aae0ed4293865725ba1c4462a962a822700c40cf969f01c2048409d81410226555ca7482b712361aec095d62b0e21044e0b18031033e5a7c07081210b5a04ec1c181410e420514139938d026a1bfc382825304ba0cec08996c918fe194c095817b0cca5dbc26086aa822703e42c6856f0226650c15b86c9039216dc12bc855252a225c394824d9b1229e2125cafd2b1e283a089c56f04e6163406780930ca64e54089824d056e50746898615049509362b7858d29d6520c125d6ff0d5612842dc885510ae4a543cb824a833f00c4b2980312bfa095c1828163006204ec126838301c2038cb5f8121033e5b241da8297053a178426680cb0c2623ba14ec2e90b56555c47482992ec6512c9d68da6853303e47b3829930e614b42b78c8314c22ca45c042999ece16b42b789bf053214b440c987707a6130214bc2a71bd5067e07180e10242095c182803102760934390829d09d21bf4381819f052e344c151429780621c8412b829d09d2058c09d86fd0e06067c2b780e301c2048418296bf05d2093414b9305054261ccacf8df730a50a8614c88190e060c54b8f8b870c2a61b214bc13b0e060c54ad480cb00aa0f3c5c3419f870605141508297033e222a14ec031062a038c070812104ae0c1409d824d2aae4b7414e944b0d4a565c683971e853b00c409d824d2aae4b7412b80e301c20484182829d054761b4b8f429d82c600c409d80f90b1a095c474830505d2520c40c8449053a12b4530429d8ade16e442e8785072a319a14cca0316322ca457a4257806257f407080e30242050a126c27305f25544afe814301c20482125cc6f053a02e407e41a58eea29a209dc5ab0e3904d61398d60806304d409d8163006209ccc0582f9027a4e340e388f10b5a1dac0d282b7008a53a427493fe834b04f413982f9271a071c47886bb280e24a427481610576097402388591a261aa2018c13504e60be49c681c7301623c409d81630b5a1dac1268143281e1c2ca038129024a177469281a5238a3ae4847923f21d200c420083df29610726296824a826b072409d813502c6095c04a809109d20a62125c52904950a6607c85ad09821dac3878dfd04d312b4c44425783920c1409d81630b5a1dac126825702520afa12bd5b1039109363f084e8839304ec0b185ad0ed604d41268141027e072412b80f90e1e1624b6484ff04d2249c2a9854909f909a62d6800f079a13041fc8dfd240a12b44e2425782c604ec06585ad0ed60e0c9a384e904ae015413484cd079a23ba134c4e9019616b409d81630ed60e0c9a3825700aa09a4260871684d313a406585ad0276058c3b58383268e095c02a80e304d20a642568a69053b1dd451042998276058c2d6876b22ed09a62d6876b094210ec21785b10a464f642f3425781c616a41c1814513c6095c35686a9111e13020e4c24d027e0504174813502c60e0c0a28299054e0a8c4ea826909d20a74b6486df0dae31fc49380290aa615242ab88bd06720f7410f802303920fcc03b42698d92058c09d80cb0b5a1dac2b78011001e015422e861504d203e4387829d079a13041fc8dfd240a1cd422384a5192e0d9c690429d81f21ce414e4269828a16a44c488e5278509360b1824d04d213a42c481292e150a7669289a30b7509a609282b7008a050a126c13b02c616b43b58135049a13a41348129027a0abc39c8d2532122282134c135049a13a409d81630b5a1dac1c1829d0c8e349436f86d718fe06940bc891b04d2050c3c586a6853b0934274816301f2163c2b78383094216e44d186df0dae31fc0d282c6849b1b2409d81630b5a1dac09a8383024a127407c870f0b1e09340a1809308fa37f2126c13b02c6) (ReplayFast.packedGroup 6 0x2784476885f1006201424488a32b4e141cc5f42bf84ee093439a42b59af2293a13bc277049a163401882af16ce288448a8b8a855f15bc0188a25171e2dac153c8f90b7109de0b1858d2b1a15bc12685b910aa4a545929635116629b2126c24d095a058c2b7827700622d9c1a38ba731762dea13bc24d095a2ea4126ca21049a04d4254892314c1093612681630ade22cc52b424d82c615bc09a803114860934254892314c9093652d858d0b72214c42e824d25c21e1452786af13c20dfc5198a112d060bfcc0581bb2f66299419680cf07ca4b4c130426b8952291a089c56f02250936429885d11461e14a878d7914b508ae2968a6083d705d4ad5419fa102489428592028303311c5b8880718b104d609a8a6f2b1e2e5209ac13502c6295cac78b7a826b15a409a819b2f2a4a54402885512ca056e517814d8d5e288209ac14d026a266c2b4815b030206764d89794830300c4ac78b6682b7056cbca9295100a35e41ca82e9033a29320adc031147d056619e885510ba4a543c285df105905360ac89870b1a647442a92952f2a05320acc15900620e2c07c858d0a52647442a92952f2a56445b3415994ea647442a929500625e5451f413582c604d40ac815b123e563c5ba415bab1e2e5a0acca6f026b15a409a81592f2a4a5442a816312ca295a0acc03102c628dcac78b5a829b058c01880f9146e2d645ad4135826a15a40188133252a21544b28a7a826b0d9c45583670b2215a41bc85910ad200c450a819f026a16e41b385910e360d042b4875b0726136c40187eb114620ea09ac3670ec104cebca8a432c422daa089c4ad1c1502c6a8792571af10116435866e806305340998045050200c4058819b02262bb4adc8ad50b1a0932089c281022604ce2b78281006202c4099852d029a12d40228129026a0a0401880b1026614b40a684b506de011409484d90b1a056c5d2834f02b249e209ac13514f22984adc8e1514d1056e5108b810d923eb4b238b8a829b57640224133850200c45af84b4808b0a0401880b10b1a14140cd8045312a060414081138062066c54c4045822615bc14080310162141425a804504e60be40998135055e34ac42a885d252a1e14c6186af022a295c1a886c2826b17c4b9341338ade0532089c281006202c42c685050336044cc4a81811531044e09981eb050200c40588505096a044c09a8d25119e295a089c281006212d4058856f026607ac0a682f904e60dd4089414d8a0a09acc278a2082670d642b78281006202c4282819b02666254695885310aa228c94a8829184a27e43f4988b2b262a4c0a68a90826b15bc1d6984e82670a0401884b5016201162b780450a0a16b4ac78f610e79044e1a585050b5a044cc4989091ec1044e2b78d2b309e214c3038a7a808b0dbc282826b309e519c0998a1680630a9c0ad8135008a00c41158c270b1a044c2e78ad5049b06040e4c52d15da26945674181ab2227d20adc0450a9e133409a81290062044c0ad940d0d9206044fa415b826a00c40ad81c91591056e08980450a9e04d4018815b0b220c3c56c415b8b9e2b52089c1350225056644a889f24c21ec40ac92610e32056c0b88890826b00c42d69321006216b40b4856f03920ddc1a8822b08fa309c1fa83f3074a0c142c98045025216e425081350f52225412698e90d925d3415a8c55032a09dc0bc86ab03ea098209ac3050252498415f81352cbe316a23ec0310b5a05a42b78351008a13341fa83f3074a0c142c981290b72128423e8497112a63a4364974d056a13fca06819504ee4c5c0bc967a892f07241d28305008a04a415f867288fb08ac23e87a9049911f60e483a5060a01141158129057e563c53e43f587e60e94115885310aa498494a889707ea309cb2f813518760e94182822b008a04a40e482bf08fa0e94182822b008a04a41a881c9057e1b44c7486c93206564c52743f590aa4a5442983f3074a0c141158045025200c42d6816903920afc1fa847d8ada1b421fac045099a215444b929510a60e94182822b0252072415f86d110a263a4364940d2b2629b215fc37706a2228c93093011b5606fc15f43f3874a04d4163c2c714410f3e5be8a1919de2dca15fc6db0dae31520decabd15e2543c57140458456011209ac37d07e5044e0188a98808b01140898a20808b011409a419f8b2205ce1b38902808b15bc022834b0b2616dc42a9295112e05cc53f98e90d92630c08a88530226067c52b830506ee072462a930114f505ce0898a78808b011409ac113006227d2022c11314f2044c53795b902e6164c089849f0a5e04d41bb959f008a0abc53d8a691b56025433182752ab603bcad481bd0d02033c6194173822629e42b78113057e1c64140834b0b260f3c1b28b8d24c205640ad80cf11f6083c3fc8173307a22421e7c1c914a90afe15f859312d62ce215fca5703930d4418181c882270fd42b781132b1e0f3c1bb83f3057d0fd6018958f15310fce0dd845484d709ac5cd43cf924a2dea1d6c92530910e96022822b86b200c424b9328808b044c53c804502520a9c0898a5706065c2c3648031045627d42c9856f31d2227c40085b9094256e42548a6905ef151c530422b82262882022c113033e0a9c022803113ea567c52b8093011e08ac157827514f229341b583770b2629bc297815b019e2b820c0c7490301)))) (q (q (ReplayFast.packedGroup 6 0x279c0f5826931fe29a40139508848f563c00a826931fe15a412341eb802a00c40f58a3f0b2609a4c7f803113a230720f5c03103d627ba16cc569023a0b62173c98f32390b662c987ab0b6d0b56980947c857f21a46b242a78df654ba13bc59104ed0a862948cb8853300f40b68de31b610a5e57b991c84ef0d9c479426b86365f0a134c0152651099e2c9825789660a9a123c58f132e5624c4541eb8062563c547418186e61c6c2b790590b723c24429885509261d14607415b86de037c2548f0882b34984451896f2e3505360188b66826b1bb40d582ce825731b408e8c02821f0e041734055825a051c08740179da60a3c791401582c6005c0f583870b561c8409a8145006200544cd8dc9099a147c43194e7138e01cc4da982701d214fc05285851b01005600b815904d6005422384ad19f228ba00ac159130e09ac2b7858d002e066c2dc801510aa4a54072957f171500562c6856f0b7221743c28855252a29a4592814d165e005200bc15903d616ac09a803102b6005c2b7824701c2038c0ba8055088e04ac6e484cd0a3e23bc0c08143012a10cc27f86c9095a248451a927d0e51060625080312cfa0c22095c15900aa111c0f58247026a03840ad803104d204ac3298689095a06041b08e2480ab07ac2d5824701c604d4070817502b60154266851f11de099c21984ff0d92095a133c055048e04d426688ef03d616ac28f871d0e06372407180e102ea056c26c803102860c240ea82570d9213fc9cc8ddf079a42c40118103121e3fc212bc56f072e15bc018801704ad01560f58247026a038401880550256025432995310d120cb4b8f412b81c61a640708175028604acacb844b079a198c0118689061104ae18a85ab0e3a1a947b380232a621a2413e832d025501560f586970b561c7412380e3026a03840ba815902b600c41ae838700aa050413395571ac20cb416c826084cf4e4cc4284fe80ab16b40ac84c103d6261c2d5871d048e038c09a80e102ea056c018835d01960e1c39081450286099c34487050dfe0b541da888b07ae13fcc00805484cf16342b785b910ba1e1442a929505d200c400b80cb2aae4e4c27f93992162352c1e796a70301091eafe81ea82b7594c0f5415982c604d40f58159057e266a0acc15b095a00c4135835d02b607ac4c3858d070e16ac3908135028a09dc14c88e92bfa5ff4a73939506a2371c25d815906be5bfc09f813d3216091c6cd826700e258bcc348819165905660f5813529ce4e546e3819b00624e641e8817b2ede1a3c11180cd01d21a94038962f1b3e15bc14b81590b710a662c196132d161a8c34f95fd2ffa539c9ca855109022c44b4f80712732237c10382a084ef00c413581eb0b5604d409d88e92bfa03840718175067e366c35d939127266004aab89bd12460d7cc87939502860ba4a10829882b707ac1c38721026a0514018826b06ba056c250827706f257f4bfe94e706a24e546e34379806204d40f5826b02b609dc25085830b5657f407080e302ea0cfc9c88adb0c9d09de0f58987026a5a2c349892307ee08ac4a0415b8ade261c13b815a86bf5bfc976415b8b1a16e442e878502b50d46b1d98272ee509de0f58277006209ac2b789870b1a04d42c185ab2bfa038407181750b72215494a8015015a0cfc32793912dfd0cfe2c184fd09fe1344157c3d3124d09de2b781eb130e163409a85830b561c840a296132d161a4c34786a3124608ac1fb8e0f0b6647ec91288550a1e1f6422785652ca2133c1e8802884d707ac1f58134849b049c091892682b7056c52b42478b06159422c897083d7058c09a824d01f216a49e181eb04ee091c13584ad0ade1bb42c885b930be215494a958d079d09ae0f58135049a03e41238031002e16a49e186ed04ee09ac490844706ce62fc45388a3094a287451d978b050e370a135c1eb026a093407c82470b524f0c37682770ade617c3898a52848f04d412680f903d6091c09a8585049a03e426685a90a3e4f0c32086ed03d609dc2c880310ade09ac9a39439055e0d7cbe084470e8213f419f830f8bae229a135c5a927860514266851f0b0a1c7c9f5864111de01cc053845d02ea17ac45f870d0d12008a0f5c163026a09342c18145006216b407c85a9099a147c9e180430ed607ac15f9347287226a419588e5263a0c64c85950308f611bc62841eb826a093407c81eb033616a49e186ed04ee16442b782bf268e50e4157835f11ca1d0418c88af14ae268413542bf83d613342d4851f0b0623bc03980e9078a12ec23f42afa68e0d7c82941eb899a16a428f8383268e23bc03980e103d5010e26685a90a3e4f0c32081450e3e4c7422b8043063223bc9a3831b18f509de13b873514f6563c15742478b524f0c266851f028a1c7c2c293eb057e50e434488ef00e6029c12342bf8b524f0c0a284cd0a3e161438f93eb0c82032c472870d09fa13e42ee85eb024e0f74497845d085e029c43c42af8b1e0aba13bc163026a09342c180f90b52133428f827728721a244778073078a56ac4b882df08b2121213bc135049a03e42d493c3099a147c2c18a7b028a16b447287150632642c9f588ef095a540c23d846f268e310c18d8c7b0ed509361268277057e12b42528a1c857f563c0b182bf04ee093425280311476294c0588a4906961634254899314ba28acb418a0505e2) (q (ReplayFast.packedGroup 6 0x542a182f506be07ae5aa81eb17c50d7e00a85430ade26ac150984e85eb00542a182f516aa07ac51642f5802a150c2b7831d06de4e942c98a4d1ebe0a7cb0a8a3f0dda0bd44818a56863b045c53d42978ada34320d7d295068e63dc1f3877a822f045c0d7803106ae001c14b8cb5033506be0d7811706be066c2d5871d0dda1a5c00a8543000e0864b578cb50ade1634a9a831d06760f3438c83cf147e25b46fa885310aa20f494a889702a22d0c62f8daf016a02bc36486030752232c61184c51a220464365851708a60fa21e7c0150a86163451f8e2d18390f3608b835f0336594c617435f822e06bc5588925147d06be08b81af18110d261d68df4861b0c742f942b993ee036c55440df81b2037a08bc2b9002a22e408b4257846203e42c6856f14ae095c63942b98572005408b8587074d0ae60d782f7052e06bc11880f9053e16342b781170eae594c25680cd0b721a0442995fd25c2033c18682b917b90a7e537829f17c90bde63e80152f2a150c14fd295053d0abe0728c34852f06bc9944231800e005208bc3cd08fa06bc00a800701f2163408b8231052e15b42568b070b710a5e00a821908fa06bc00380f90b1a15b438c8a6911c225fc97088fb019e2a1c22889c310aa1fac94a88970992131a118c231022e121c23e4231822e0f3423e81af002a001c07c8297069215b4537823113ea16ac15f8855075a4a5444b836131ee05443948a4d022a02b43648689055e5b9a15fc58d0ada0d7a118c29705ed045e23e81af002a001c07c82970b1a0d242b68c7d14ae262c7168c73095a37d442a8857252a225c41398f702a20b1c3958729022a046c05680af18ce320c36483e52dce0edc216842b022e03c4004807f04621db415f43cd879e11f40d78015000e03e42c6856d079a127c4ac8e2d17b9127e23e8a69145e0d8c1d68a86879b0f3c23e81af002a001c07c83cd090f2c1c6fa43cd852e16342b68a2f14de0d8c1d6835f8b6e16e44ad822a85ef2384537835f079a128417b43cf835e2f2c23e8015000e06bc07c829718fa295c2c6856d1c5a31cc2438ac91bea214c42a92e1107a4a541638c6719060f3a243c56d309e1e1c4ad8c8288fb00540d7800701f211f42438a79093e2fc409d856f0dda2594429885525c220f494a979501ca335c66482c72bfa32c4067852d1a35127e19e85df10162004c8e8d1719ae32c419e85df100a4a542b79723058e33221d4c0e12a6205d41da80c30751121e23e8a79124a2bb223ec1af19190f3e06d85b4859b150c00a42858ade33fa0d7c285035e1d7c1e78014850b00c41818c64835f058c0d78301002906be07581af16aa1d7c1bd801525c611f4bb0828513de2a044bb8aac850b0dbc2b78285147d06be075875f06f60054632848725c611f42c7813f059a15bc0d7866920e202b425085b910aa4a5465041af93ea28bc0d78a68859b001c61380eb059a460c838852d094212ec2b78acf0f0e2f4a166c56f13ea3d941668a2f1c2a08ac39e43cf88fa0f3a24ec0b916e5125eb3497091879122605692c881bf037c518447fa49e3282166ca2d14960b345034291868e0a040be87ad2cb20a421e7c007079d01eeab885550a921a5cbb786a9090a184403d447d86a617b2118c52d0461118632e84bb139d113e2ec84bb1be5111e19e96a686231c6c38c8cea85b337e40bf831105b10a4614898f687eb0c74c5942cd85da0dbc16643f38702272c3a986850a921cc21ebc8e92c250f3e1bd876506aa34e46a78549095e2e621e6c3650ade14b449f8c1f0d690eb61a388552fb621721d2c27308c10e5e1f18c0085ab16442b782d487272b246698aec87170be42fa4379867a55221afc56d0b7d0d762c1855085b30d2c66642d38b3a2fd2134c9b72ab9099e1aa8f7e834b63fc169418996aa2eb20a6c227029906061ad97f082b7153496c40278076062200ac14d002a15bc16c80270302056c2c98e2d1441056e0188a8f02b627b20c0c0311536288c1338b68804f05340138b8a82b723e4543402784d206942b780270b0605340188181078a379c42a9295058e056c5b442c7878a63dc6508115015a0d7a0c0c181029a2e02134c1a50302009c0a68a23134a286a0c0c027002a05340c081a5184e2a641348dc9058d09a62b78a211a1a2e9a0c0c93f10aa225c94a8853107a4b84930856f004e09a400a814d0062069454c965f03020d741a7960716861ca405681150d925b9c9cc875f16ce2dc417e8d7286bb14b42c68a232e4e03641f2875f16ae357caff854511a50696c7f8268830314b42c9856f174a1c643b38ba6829b563c0a682d903490536013814d04d263fc25d85472b1e29e20adcd83181d05360a6958f14c105360a6856f0b26009c1348e3106ba1c9c0c083790952056c18385b9145e375c4298b9d03764984613965f15390de63af8031147e28340bf815b145e2e7434b8bb1184e364c1f290de830356e42c98e3114d229ec2c1818086bb05342c98e3114f20b661348d3b004d06766a590b0830312a40c0414d802a563c4fa4027804e2e5401382d9004e067413498ff0b2615a40a68a2124962e2c0a983518966562216cc03116ce4ac45d241eb8a520d1c16c419d804e00544f68031151e15a40ce4027ab1e29bcac78027006207ac9588a3e848f0fec29141eb9eca2902013c2470b26) (ReplayFast.packedGroup 6 0xebe0038bee875b001c5d143a9800e304a1c9c8fd114e58b437689b2871702e463a438583ca077c8534351a27243b40eb91c8869301acb6043378b92113218ec6e50d8d0c3e04f927e86170d9c4d342f786165a4a17ac75d267d0b9e28f943d0a410b7638183fe84cb05e4435826485ab1c8c3928028859b451c89f840722810b1e00392b119350afe2cb83670e3615ec5c6926111465c6c077962d2ab6144c1d942b5800e30a2157c00716f23224638956517910a8623b94ca81572d8405582a1194a106c8f342a1884e62ba14fc0070dca0b7214dce73228603dc777429781ea3dca142c00716f260946034277a28a451c89f841d04ed09e6003864a84ef001c8a29147227e3fac40784e30a65095e15d8c78849b001cc0d4231800e29da115c00719550726b328028838b0df40e294012aa106f60038a9708da2b4a09bd7ed03760bfc09b817883371a5c1c281bb05fe238cc3a82610e0a087c4de886a82e706ecbda4159800e321a04ec007013905360038600810f10040434117956629ea089c0071f11030e1b18d5d2e4d00c62cc8d3e800f044c003803106ae08640618145070657ecb1b87b91569030e003803102260a6c99440158ff60cdc1c54007800e044c00a82cd0b1a030c0d2811702c6053414f979b119627bc0e48296829b001c61740c3829a0b3408b80c302b2001c1d780071811030e08b856f000e05640618caf1815030e08980150b5a369408b800701864a5442a88a51839030e00380c282b3001c51f4117800e045c61840c3983a30244a38a3e800f06f40cd81730226005416683530b1a14b42b78007045608c40ac979b0fde229c42a950f0b7212842a3807d159e030c620415999620b1c3d4815902c62bb2118c113002a0d4c00382cd0b1a08c4bcd824d02c60a5a126c16313e908c6664891514f108ae0b982cd0a520054089819b19ae5e6c0b18adc800f0b342b7852d0b1a00540038113022e624c659822b19d6151c3f784a131b106f62b781bd03360d1c0b98015059a001c296827704ae08c41268df510aa217494a978b0f0a0b1c6848c82849b0b342968113191a32c449283c5097638540e48235049908c611882cc84af0b342c6856f04ae0d9c13c891519920eb44eb427994d20b545434277822e32cc67589a5045508c653c82d5057d08ae08b8a7b046233aa0dec1730336045c00a82cd000e14a47af98493126335c1b383488337066c08981a50029066e0cd81bd0456005416680b10226293448a8925188e1afc55d422b822616b400a8da504ad066e0b982cd002a0d6c0de8113045609dc2c2929d0ef2066c36c817884ef14a47af8915124a0a8435f8adc8457005408982f704f2095a0dec3cd037a044c00a811715de316c6478a7b06c20bacb3a86bf199506f616681730a0a044c08b989314f600541d482790172332a0b9c22b04ee05cc0898117002a0b3400382191a56214c4518285055e0ddc14f930103790abe1668d2b10a6228c142950f0ade215494a98f7022a225c08985ad056a5e2c93c88ed0d92291417a82ae856b0b34695885311460a14a878c58850b0b3469588531146498400a8007022e0a1414f8c5d2cbe06f2142c56f059a34ac42a929531ee045442e8785112e0d1c2c681130b5a0b9c93c86c9056a580414282f5a81a154c19f8168850b045c1428d7918910ad608b82b514b50b9e08b8c911af2317214fc1130a860d4c4e48d2a82e705cc0898015059a15bc6958855252a12246504173853e16440b9829f045609dc2b782cd1a56215494a98f7022a3284056885d0f0a225c089801504321a242c8871b06fa0b9c93c82570d925b9c3b383d307260ed4bd38bd885cf09dc64642d594ae0d9c1d68a78853f09dc1668d2b10ba1e1442a8117191e2d14675427986b61614a228da10da605e40cd4277822600542b782cd053e34aa115c113022e08ac2b7827705ce16442db885310aa217445192950f0a0b3465097952a1e02b431980152f1622ec9648c3684ef08ac2b782e70b2216dc42a92952f2a0d1c089801504f20bdc1b382772a660eb417886812fda2d0213cc113002a08642b785910b6e21541be835305aa1fbc0b18ade818705141be821906a64b2419c80c3018209e41da895700450b9e1158117059a0bd41738d2b181a2c1c66d42f58226045c00a82cd06a60b9c69589c919b508ae1158591022600542b785b7053f215494a8ca1015a25ea0dec163037908ae2b78117059a16342db8855252a2dda0f5d3a51489066e94e82192fda5df2089c1eb02c60a7c17a822b03d6044c0cd422b845628ba17ac22b17950a7e1e7822b86a208ac44282f48457295c0f5819b05ea0fa400a85430ade0cf414f831d2c3a08ac3b7830f1c290a7e14f854287d324b4534431d867a0dc49994231822e1c9c1188c270b1a15b47168cca850b045c1428a5a85eb0bd418e81eb033615bc19e89e885eb07ac0b182f4875315bc4d88ca086a3058c0f54285822e626c63b856f06a232820f5c1eb050a2a9a14bc56d1c5a2b52142c1eb1ba207ac08b8aee83d707ac1d48285079e0a5c5f843cf822e2fca142c28507530ea451741eb83d60f3c69d8952879f07ac69d88d5079b0c7449282f5822e323a0f5c2f5002a07ac2a142f5850a0bd41d48b55145a4ac451843a991aa0c7217ac5ad05ea0d7ec7f816885eb))) (q (ReplayFast.packedGroup 6 0xc5c30385f5094a161404182b480870c5cc7f809d0c0e0fac02183090bea03e4089870f231a3764099824d124653e41c690cd100613a4115822d04523c1c3fc990f0c7201fc7454133b1fe181c35f83951006228c117950f0a5a0ebc36184a8823716fc118818704ce0274c7f817d2ca61afc12684e9000e046c089804302b217d41c88805252a58842c2411bb1fe05f4b2986bf049a13a41c18243000e075413681ab062e17d41c78803100a228c3f89295052a14b42c88133016e21242a0814b0ade041410782130236010c12f8d8f0e1e31a48b54317b1fe0562126c24d068e14ca136c007062e16b41f4853304da166c1b688a8862f13a400385f5071e200c45182950a5a0b3c2c842958a7a1d02128c6ed0a46044a0bed8ff000e161c06683a7288a0d8c364809d02fa16b41f4842d0a6609b41a3871b0fda1dba0bec09d06820d8c003838f1006228c117817d056908be349859082fb0e3c402826d1ade09440be8317047602b42a040cdb1fe001c04e822f0eae0fac06696130fd2368c0ac95990d021aec19d86c90be20e34388880513364a54067858917a214a42a382950a0d08be00386af013a0e54126880506c214b41d7822f07590d861ca880311461a4a133c5bf06be061a11ec0d901b6175a0c3c2310b7e0d8404e81690eca0d541838267030e0e8c19385b71a7608f46a78d57095e530c97b869d178a5cda2dbc0cb0a2216d60758ecb01b610aa1c3c2cb1e990d8611885bf02c60d840ac8007070e17d41ebd6750b710e1e2dc965301720e1c2da8579094e036c23f43878fba35e21b0c163000e02742d985450a660d84b3a413b897602546fd4135870e086409d8697026a098219cc5b907ae0eca054c0a90671165606d842c8a2302e42db8512867b0cf4117c0b7045d093e196824e8923058c0ac813b046216fc0718a9f0d32309c38c8697000e0e0c39c92b705ae15ec1ca85952296450482688030922144239cd67f09d11cd604e80e50a651ad622884a708d51abe287842d24de0fa2349c76f08551a1634286af0d261ad474f47238e462d32395c5dd12f91c965c194f12c151c8e59f86cf16191c5eb9784ac84e30df4138454186c235e4175826d31c6200c2a087f88e27001c0ac857916511c16268818905e210b22dbc0b7017e16da381c3711295127605b849c86e336ec028926c8483196c120436386c610b41b883e886c70d9c1b183ae8b130624bca85888db730741758c468593138c164458f8db615d42c746df86820ebc2968d490add1b76319914c8a7b14f492942c78ed618ccc9782c68db70d044a3814f0db3151408e858e853f1dac14f46d78a9e114cb7a85b08dab49fc63546d3808e4f32368d2fb07b6011c0a146c78d8e466c8ce8423233d1b1e36391b5083246f2363c41d082e46da252c4b3096a136c2529795088f4a5c22346c3867a250c3f989de820f2b240838bca83c307847258f6f03b23d8a0f0c1e11c8a076c72141e183ce078235ac6af081a3aca357c6850d26108c2058ea08d27109c2128c188bef17dca8d4685995261dc214841323f919ce44091b08bbf443c0ed83508ab346848dc84651e09121e72a8b1e86670be40a14331866626ea181c3db24ee31ea0bfc4e902fe0ad2038c59305da0ad202bc16700ae0c1c181814100e20cc423e407180ae0bf47ad8070866333dc198800f122101c61998149028a0ddc130806b80e2039a02bd2b906660c842ac814506ee01c403592c11cc61da4130869f167661a402b84a9098e5c94c6b405780ae33cc0b38d85090d0cc667b97a11b5a33ca158c331000a0ac21ebc8310855066e1a98238800f0534339867f02b2001c0cd842b0682177c401880507ae1d5c15a978b0b7d14be94a8341016e5924117852e87af19cc33f933f01f205641188007033610acb9185b924c24b84b9385512bfa584c06683d7019e1a04347817b08c234f411546738ce619fe0a685f28ce705640a683b3000e0ba40b483ff08560d8cbf246718ed61aa21ffc37d0376602cbd9895504f60384aaa89bd02f10ea630886b0858f0ffc16383a88c9f0fdc1fe99528c9723245a14647887e011c1ef403f845a00fa164c41d258e203a003c007059118e6003867e8c67001c4664613800e22da0fbc00703ed181e0038f8e8c03001cc0b45f5800e5f322f9c0072fa117c600396b28bd7001c40945e1800e2d4a2ebc0071549173e0038bec8b7f001c67245bb800e33122dcc007198516de0038a668a6b001c29a4539800e14e225bc007096d14c600385308a77001c29d45b5800e2ef22d9c00717f916c60038c448b5b001c61c4593800e314a2c8c00718ad163e0038cb68b1b001c6254589800e2f822c2c00719a115be0038cd48adb001c66e456b800e2ae22b4c007155d155e0038ac68aa3001c573454f800e31c22a3c00716c915160038c1a8a87001c6104533800e301a297c007185514b60038c2c8a53001c5b74527800e2e8228bc007152d144e0038b888a1f001c5bc4507800e2e4a274c007173d136e0038b0a89a3001c58044c9800e2be2263c007151112d60038b148967001c58e44ad800e2d22254c007169512960038b3c893f001c59a4487800e282a23ec007168d114e0038bda885b001c5e4442b800e2faa1ffc00719590fa60038c8a879f001c66343cd800e33a21d9c00719cd) (q (ReplayFast.packedGroup 6 0x3c49341458b5623a438e404381c608ac0a2819702ca058c2308231013a17cc021830906da16ac38e93932e3e086449186dc837f001c1b6419781c608ac25d81970792236c676419799da13543e2414581c608ac25d81118cc65c72071c16502220da40718401028a004c39382510e4216acbd5871d029a0c240df82dd0dfa23bc98295290a96156c26a966f0dca16bc1da824107aa065c30d41bf84a216ac08897ab029a0c2438e83150e42004c393823106d2038c20083f9184e555cb1d9393037e1a9412086c1053e160c13e429f935209f631984ab301106fe1c18141028a0ddc40c846f08ea16bcb0d81bf177509460b1825108020da407187cb29be004c393867084a309f400987270802058c3b5814d04a20a7c90d8ec90826490214fc70f118e4e4c49c82c684fb0504088c111033705940b1867e82230da420082cd02ca004c393811117620aeca8185a902c6053416e93c3053d0446166811106d2038c200819b068e025c36380e301c2008c13e825d84ba1aaa13ec383040a530430c827d2a610d1e023834683370b341b480e30802066c888903f00820e3a0cdc2cd0f160594009872706d203840718401070602440ff865f004609f4a9883df071e1e743dc821903364adc34b829e84fb0cb413e84dc871f04442404347a282450c201913e859b05941b4811108020d1c07187cb25f261a4105847c822304448a886a51ce6451c21491448223454425e80130e4e634425e840106d2038c09e815f22a201f435286a301c21c74b37950302220e3c118809d080204f40af839d008e0b321cec0e3124e025c32b92bf2aae1c440d496548223051423c80412bca11c449380c52c6615942d781112ac6555a1c7c383256e650c11d437b8e4e004a1bbc1410d090da60b2836886db044c6ff4369adbe058c07c84011762004cafe872702261c3c3b583e524350d86489823a86bf03d40798e38869b0d6418e4347a28639cc2079140863b1d8c995431988961a14115431785fe0ffa180c5591e02118c78142d3903208aa168c3b904550a8e0538ab6852b027403882a3052a151a151c2a3050201c40bf42a3813a0a5403884c8852b089c149c17f08f909b62d084cd0f464d8429b42338eba168c67a422b94c20a546338341046632cc115826d159e167c69f8bd305462e04aa28cb10af60a4cbd480ad0f6e4984a4b88031afe3052151c2951c46319a149c23319662b3c1498150846709b41518c95159e08ac530823318ce4cc439b868119620d3c6bb42a3959e298414a8c672e121eec3cb87b7252a036411582a319621d64c078b81016e588407e8c9d09421cca151c29514c22b3cb838c66852b059c115426d82ca08aa119c23314c1099e2a5991082d716840b5424d8d3657a211fc2a317aa27ca119c365192a0d04b66422fa98263b2114c45105a5086e1ee993f07b5083e93b8615026213b422b83dc835b4fcc0ef887082e70df40b9413786aa17b2072c719069901c609b821b045204dc0b180e5029a08c410781d500e215442c9842b01ae06b41d09728826f083c3af83b3026e058c1ba82310aa25c941178b05270a1a043f3422f84320dd41a9819b259203041ce40e582c6086c02b84a9029a08c426388d509b613441bb82192f364c0425687a92fe6039424f405780ae04de21583b302c623542a8405786a6086411494f500ae1ddc09b422982c61544009979b0765086e3af820f8462083c10d83010855086e107821b013a0d4c2f6801302c6154415a842b07665efc6df859f05d20b442b686cd0f521224b03421b86a617b42c9420f86a617b41078592842702b4b02420f841e0754109420f82c60d4c2f6820f00260ecc2a8847d2c9e4b8c3db88332c09084e1a985ed0486027410994d72d32541c5c24213835a058c12195f30aa1083e1bd83530bda090c0b192e32ec2164c12180eb06f64b8c4bb847c839b16a49e188890631072eafe96530921069606c827883471d8c462418780e651720a5c187023638a41b2814b2ce65e520a5c6330296061c7148cd702363dacb84411b8236061e0b38632823718cc08d814b82ca2b0a08dcc2f1c520d0c9418a3e819b1c0413d93c30639004e2df82310236033404e817d06b6004c3b28d3b034a64140b18181039a083c19383a3027e05040a58347085616cc2a284db0ad206b405c80d71dce4e1c7b4414b8856052c0c385b30b6216342b580b9023a035c76893871e75061e0d68fdb0db206b46c380b92c023b9c3d49767270e5434a5080d70ad1052e25a814b093d004e118809d0026012e1a383410a65004e118811b019a0274009860709b612d424f84b3088e5802009c11b046216fc066809d0c0e05f4009823b12f6061c3d694d70612452489f84690dad004e303835b1aae004c025823f0472072c10d927f06123632025c6070f5a012c119949f0e9e04b41848feb227e45342738584830f0c24777417d813a05f40c38607049a04cc06585110426349ca3494f1034660aa109c50f0a525b0c2894187813a061c28985470a52058c5728516830f027428880cb0eca0d54c0f817d1a4e16cc2a2834b02c65db42b4417d813a132424f8713096a136c0b18ae5098d052e1b484c72e325802099c5450e26151a066c2310b7e046c021835e81075c2426340438b0e010cb2983a70199010e04e98ff0086) (ReplayFast.packedGroup 6 0xf241d7850509b2510c2e086e080bf40cc285805e8877099c473405f889242b402f80792166115c21d84792169115e85f83e321660c6422b848390424c2c1e444798c4611c61e48469a8ca0e9a22bc3a70c521a7c85c44478d76111a226c4e127a64b141d7444987c601e41db844908421112223c14d0dcd10b69c59752885300741658502884f051461344258c5218c485c8f472131108e97c820288431a9485f441f859a08ac85a825121591076374841d235214548e1441d8a1619ca1f5c7b724c25be4401860a80af0fac02b441b897e068a20cc1670461105e03f838315fd0eb6b1a83ac882b29a4510867714f1104e8ff82dd23c10fae1f58d1f24791046364926d0e45103e3c18394881b05240a386528817011c10d42f78a96373ca8188e681f702e406c84a701f61e4c3ca9261252a0bda1cfca01073e2842204cf151e3a142c76f44079e36143476e4405808e10041ed4403880610148f182dd2445101618a82cf23d5100e90691d903364802200c57d0ca10ffe8f8819b24650fce0ce9859062a22c21f6cef51db2142c77841f18b4207c4a9443eb8a16142484a43e9a2b2459416e917887cb455c19f915287ab100432643c9880214e21e0c401096d0efe20083c0877b10041de43b988020efa1dac4010a610ebe200853a874f10041f6439d88021952115c41f04550e3e210822a87171074115407f80fe08aa1c3c4b104550e0e255822a86f7128c1154377883608aa1b6c41904550da6212822a86bf14ac115434d882a08aa1a3c41304550cfe208822a866b103c1154331881a08aa18ac40b04550c4e204822a8617101c11542dd880a08aa167c40304550b36214822a858f109c11542b9884608aa158d7a9092d01ee3af807a835b18940d642a9928e1cd2152c33506610a7e1c58a58852f532c86a427d8eae0fca134c34d0299097619182b084b7184432342598af6303a12ac2d50b5d094e9db98fd0155094630889dc83e315f42d089b3099a49b432084fb260a003c10740df81be0ae20cdc4170455061e0c3819b1eaa0b047c6419b85860e1a0c3c9db1ee103a696c84cb0e61027e48e80f92ac2309a044c9410a16142482e4057a42e483483d85230a1a03e41528c2680a741444a0850d22d50086029892b25f210bc35586450c32015c010823104c2014c9c092f9085e172c04f80e880af061c010823104c218640299381000a578c97c842f0b96027c9728057011207c432280750356115c33695af25d21354a1c93eb17b24e643e187f707021d8c5178a79020e0734ab48a20830f008411882610c32014c9c095e325f210bc2e5809f0c8a01d41f080e92b5e133497440e98eba1a7204fc61900a624acaf192f9011207c401080570376027c12d82550c8a140403a81ab046209840b3898525d2134c0a1852105521bb451f8a57059e293204fc42f0d55015e02992f9085e24ac12e861925f2008402b94c9013e10bc322941125ca191403a94e301c32f9c39f84830a42115c60b409f8afe08c202bc09f09de015c00280530042048caf180750046029c11882610ac9027e04481f10c8a14040a14057804215f41184021800a014caf192f9085e02240f886190c8a140403a809f10f200841f080e100ae4b943448023014e03a4449818681d3014c010861907c2191428092f9085e027c0748878830f15940af80ea80af578c322807501d2050c09184f302ea0ed405392e9272e14fc130805702d10576038816881d31334a0840e18042186402983e10c8a140404480a5ab664e62010c0050c32014caf186450a024be4217809f10f201d40109399013a4e0413080a50aca4ba422b8459261200a401180e902ba3b0412982a8814b001402992f9085e18643228501013e00849cc809d2702098443c855b014a3264a0840a580424e6402986450a024be4217809f10f202240f88075004602940ae80e125d24b9428c87f6814b014caf186450a024be4217809f10f201d401180a500424e6404481f102860aa412c80ea8043014c97c83c50c8a1404217808903e2027c14d818d030e00840968142830f1914280842f10f201d407380e90376066a04fc0532bc6191403a8619000a094404f802326ee5b1c0c3847b0ee64ba20c3c4d509ae061c60242518112014c322850125f210bc112892b04d210040ea807504a109a67be8e7d01ea45c2130c64500ea3822128c65510da4c2ca5c8538849f450c14b8e72846b3a0c1af8e491d9907361cc875113e902ae055844d045506fe9db864e836b001498b94c108de4c720cbc8d5075905161f2822a822f0df4130824f04c5044e3b7852c81c733643678c308087045c53a401b82c608c404e80e3045612ec02181130b561c74aab801b028a001c0098727184e4e4c0cb81b50b56001c09e833f0c6646bc8e0850b20d106d600987270976565c1e286dc832f050436283088227004c39382310e1e06fc3b581131e6e48b407b81411d91010e05680e3045612ec1c18043268e066c0b18165002605340da86972cfa09a495b8309032e0b7c0b041b58e4e0734309830b02b1010e02180e3045612ec121940f028a1c3c12885a5046a004c089843308621c9c8c681630ed63b2489e92450bf606d2128c043281e038c11584bb0706006ca2e92b7032e010418941bf86f606fa0cbc383018a4e54b5a401b8036))))) (q (q (q (ReplayFast.packedGroup 6 0xd8a05dc7af10120aa4053c54506f2114a041c4bf097600b40a682310942086404180fd0f2a4a546b882a90b7e153c3a7858e810712fc25d85b9019e12fc0a6804b005a08c425d84a12c021ebc3cb810100f2020c30382170df2115a041c4bf046205340259601252a201410c80cf11f600b41be92ef0d4606042df815903620eca01ac14d009608c4250849f09b612ccb0085790f5211fc93080cf010657f42548367017900b625f84bb005a00d405387270026001c118851101960bfc77740a7805a12fc11884bb006a02ec1578007014d02ee01684bb097e08c428880cb006a198c0ea82431dee3bfc351876b1df63be439d848c814f13a4053845310fa173a053d7ad10121e5c053887d0b71029e05d85ba80bb199c4304035806a00b425f82310976032c288808700ba1a8c08b833880bb00b425d80cb097e017411840878ebe3bfa01ac02d097e08c425d80350ebe032c02ec5111dfd00d601684bb097e004c2508163046214440de859d0c02253c118402d897e01c425f814d005900beb0986a32d1500b617d84bf0976025424b80cf014e004c0af82e9016204d4a73886726ee5fdc09f866303aa12fc118802d0d463a048c79189220617ec017402d8e4e1284b45939300ba00d487e91791dee415c8c3802d103a18cc8b2842f09fd00d601a85fd0bf6462a01ac02f21fe3f6c773861f006a0024ba9938b010d00be312842d005d01766518158805f0174043802f005a3b4209ac4bf0269057e25f8013012a0bec331820b016204d443340a7892e12fc04a82fb09760614331968306fe0bfcbfe94e7093628a410580230c3a070c0af80a704f61a8c251427b839209ec3aa895d0ce1125e25f823105f612ec24b96832bfa0ce2251c00722a1125e25f801305f657f405842fb897e05a208bc2fb0376045a236c4c9095a11b424f448d8c3e17ec346887b2ea511d6276987086c30d84240444d889a3e820cfc19f15a21434284907288cb119423a850d0a2a3e6a23ad6031e9d11a6049808f135911967cf8fb10a163d5222bc0cb04323562226cf990a163d42224cf15067e3c7a223ce9b05ba3a9221fcebf07163a6a21aca8516422c3c58d834f2ed9107e06c8ac8877b0ef420f8fa3062a3e7220fc2b9067e3e621decfa11f360cc47d443af875e3e4c7cd830b1f510ebe1d78f9107163e721d7c2dd067e3e52162ceb91d7e0cfc75242a7854e3c3c1858f16854f0cfc1c58f0a85473c3478f838b1e3904de3b2813684cb338434788b4842355145bd41f7843e086406241e98afa1334a9482a30ac9077658b86f7169d04d60b1831702b205340b180130162164c09a82b481631c9c003814d02b2164c1d982b506ce5e14058859b2fba1d04319978f01f1040e2d992b10b1903c63ea88468117022c1b4819b1ce9022e73c822b22a9017e02f8e79068e458202fc31506d239da02dc879046100ce2128e5720660a9c8558033041a016c15e82c121321bec246405b884a395c15390ab006642d40f490b3059a40cc02d805f010e1e243c6927526164fcc1e490990a0a142ca0790ae80bf109472b82a7215600cc85a90b3059a40cc02d80030092141428590af216e17ec0d6940f213101263d383c880670a9c85584251cae40cc02d90b300be42f4a2981f7058a42bc04583c9086210d441f8847215a42c493a879f0f2200cc6818dd30272576c84c8fcd020603dc07a80751dc63d640248210811742cc2128e572066017c85e81f7215e0a9c85582c506d208ac85890ad297652a47718f5901e24be484c820305c607744ff405f884a395c859805f03aa0ebc2128e57054e42ac02f81dd2132075431a90b3011635d420f8431086a1beca5290ad21620b6c019844d2176183c35d886b04ca507426c83bd08be119477193bd0285107e212848d1cad017e2128e57091a40cc02f841f084a395c02d90b3086210d48568033089a021c85d878d0c1e4c2c224847c883f42cc2128e57075f0d1c11590af27be42b202fc2a7084a395c8598203087e3f3402f8421083d017e2128e570cc2017c21a848c80bf109472b903300b642cc02f90af086242b4019844d010e42ec3c6930b075e112426c8446887f109415397708843109472b90b3011635d41b48347045642c485790ad08ea11bc9f583fc854f109472b90b3054e0b3485a836908410a9e09f8fcd084a395c017843f215e42cc1538431086a42b485884e3077a118c85b42a7884a395c09f8fcd005e10fc857903300b642d4153945308ae11a404342a7884a395c09f8fcd005e10fc857903300b642cc1e4883f108e1e7c3c88db9054e021a22bc1d508ad0a9e15e81d5054d123602f90ae88d30b94437839c887f109402f8e56884b40cc2448425086642bc21f90b50c46125c23490b12166120e24192fc884b42b424b84892166128c8578425090611a485890b325fa40ca212c48908d242b42518443215e42c4318909903f210942468f588947122421c90b5216604f42f58fcc877b0ebc96283bc892f11a42828489092e42bc21c84332066350ca294469891210dc85784972166122422090b5086e42bc31190330792019c2344497a8f242ca244d0b3091242bc19f90b5062a108621090b08923168498e4489a87618dc32290b5213240cc85b85fb035a05048554457a5aa54ba02fd0b3068e017c85944498d76) (q (ReplayFast.packedGroup 6 0x36640aec00905ea02d425e815d02fe2f0c5da8bcd06d607b45518baa82ff03642ce80b5001212f4250836f02fe31d4aa2849d12a105fe99e87bb0f021edc41480d90b3a02d400485a3097a1d7401684a108a208a424c86810ea60c6c5fd8451053e15e407d831308d5057600482f5016a12f41a7815d17865db45da415d801202d425e836f2d9a31ca08bc0b50012168c25e875d022e1a043a9831b14d20574aa2817f1e6229643db8579069e4a54109815082ff28bc08b86810012168c3ae8753063612f4534815d267a1edc94a821319790576004875d094205745098451034a2fec518415d9982288208bca2f0012128425e822914d102d60b38009801200b4081823102aa1284a138071022e0364075817f0b063dd4698928b08de17842ce8675082e26542648145060e06fc7bb400982aa05740168103094204cc22f817f0e3208c406c84d9069e15ec945809d1ae217842a3859d016a02bc1b7933d15fe1edc0049295112e06bc5a1881b0c120f0c302872c82ff08c406c802d0206128400981ef0a4e173c2ce836f02fd05c646a859080ff01fc0cd838b22e101fe8aa82b922b1012e0258163005d012e0b183b302b2012c03f800704620d9c1eb407f8462001c45d8803114620140a683ad056a05c42748923016e0cf4215831708fa0e0c03f840e82e31afc349404b829a0d9c38d8231000e012c45d9675100620140b89295112e16fcbc2859b1c2e0614ab644298d6606021f4c3411af50f3e1f080aa875b058c1b1c159075a053402583cf000e0d8c1c686df1006201445192950ede16221e7c3ad076605640b4814d0462012c1b383cf000e0e344029295128e163c35f83e90a8658842a343e9af2a16121e7c3670e3616fc2bd989903625c8440188050b36228c0b89295112e552c3a181858d6606121d6c3ad020600b41f48727079e1d7c0a686330dca0f94209c6970d59040e11883e90e4e040c1afc09d0c66274a081c3e90e4e040c613835f0b090fa600985bf026e00ba081c10300262cc40174103829a1c9c08185a71cc61b9431983cf07cb08c4075823d1f01040e0178102879f058c1d6c14d005e004c081c57b0e4e001c31981591b7a040a1c0c5df21950226a52851e80a70224029437fa61a0f521bcc57f28650d361a6841303360c548eb434da43e47a41679208845b08b45c5427d84fa478a19cd15f22da0b748c142fb9d8e08ac8fc42e185f60b82186c2c1211d0bee22383470456476a170ceb91a2a0c4c90742c5a6e24c2424242af8c5e10a2154c2a923ba3a441a391d085530aa4115831323f50aa674e82dd1d4d0a4e9f5951a84fb3ab4115922284f7066c1bb8eb484f327749cb82178bb2043c00c9304839738341638e1c8387172405541bd868635ea0ccceb5066a48220c8d36300b106260c491e9059a47ba0c4c38f045648ba054c0a90ac905ee1bb836923d1043e2ed83d108b902f605e854b0afa022c0b440bd81da02f48f6922706ee3ae205ec0bd23ca0da474d40bd833608ac758408b91de50e201ac14d0afa17142bf82f90da200d4041c08b22ae45bc1bb8e7a806b0bdc0a6402f846200bc0038159026602f41c180830b7100be00381592e220564118814d000e06f401780350942043c2749295046205340ac833d2c9216240f785be821f151c0c480db2f5a2f44402868104fa14ba01ac1590462053400380350a8e062405b80db0f325eb201ac00702b20e540ac82311006201440492610f2e5c24274823102b202dc19e80fd0fc6175a017c1bd029a05a4afe94e72ffa00d44268231000e00bc38386ff02f623a407c810f2222051473b807f08f9043e17f82412fee0644a8f8f48805f3b3c575802f021e0bfc8a191470662450201ac84d070200d40e18aeb021e0bfc514830d05c1043eb458f471b220b8c0878141065a066405541c38e0e05ec4748460837b072c0b441a58af253ea0bec3190b920b140be8347069a48d20d0c6f1030b189c3418181a4f25744b24891882ff02dc4a8417d9d4a484c166920e82bf61641a388b0826b0fa41f2830b0716458a099c02d0981045e28880cb02c616d205ec5b9010e025411882a90f5e20ac2bc80b90cc600b435a83b70155021e0438007046200b40a6804b017a16e408b853308a2580405c85790f5e11fc3cb882b019e0364080846b22863bcc2ab8079076e0c246ab94392b2d045e04380bd0b72001c01680838106450a05ec231094e16e2043c087002604dc2df4087846201c404e80cb0a22021c77e94ff00e208c404e80bb852600ca043c0710e4e027431981a108da05fc019402d806a12fc038802d046212ec043813702f9021e01a84bf00e208c425d802d029a058c28880cb094202ec77e8633034200cc0d282791ab6021c1d940bb897612fc11885110196053401a802d094253fc01981a504f23b2c07e8d5b01d61e5494a80bb0ebe1a5c6ca95fe81770eb41e74035897e12ec2dc84bf006a0564041c14d04620ba4025895e806b12fc25d85b9097e08c405c84bf005a08c425d8035014e020c24f87130991029e28787130a9d020e25f814d097608c401a813301960bc47774035897e00b425d84a1006a020c0a68231014e153c29985950af211fa053c14d009608c405d879701fa033c11e80bd014e201494a82a901b6114a053c0a7071a5d6438240bdabfa) (ReplayFast.packedGroup 6 0x235c9f581c7031a1a8406480250cd228ba041c00f006a04c4199814305fe016c05e97a1097a355c11d946305c2020c97c8725082102f6007805b015302a405e8d15071e48d205ec2cd045647ca054c43f1d71020e17d923e80b76514c4e946302fa4be42f38723247e3b1c1669242806b016c04180a90b421e8c0b5843b0b961c24a81857f006a4c1405e800f3082086c05540a982fe020e02d933f026225d41ba82fd02ce01c404184cd04620e8ca2b83f525f222342a4855509f213f41d489dd027a4c8c02f82df0449020e04182fd06ea053409b863328ae39fc8ba92f9066a45a2041c2fd1412053411881370c660d7c8b4831522e9016e041805b0a46037c18c869f0e1204c44ba84cd2a5215242aa84f909fa01443088251005207244c1827f0189020e02d852301be0c6434f807d026225d40f6813f03de09040b9820f02fe168447385c70ab619bc18f80a900aa1b4c041420f82ce058c3b2814d0c660f920f7c05b0a46037c18c8709039619920f6c05b0a46037c18c814305fe512c0e5c611010506ee1b4831503363a3a09ac7230ec60d8a06fc05b026225d40a080df0122023409a8165322a239c0c2813d09aa06ec01141c5870628fa0e0c4e5260d06ee3b181af037604cc9009223067e48a20ddc1bb03820cc491983831af907068d4900b241a0a3408d41bb85720c540999210835f1a7c13f824082b746ac12d9198826b037c118804b0282016c0988975026a03ac11e8f791eee0c547bd413582e606ec34f8179040a186409a40df81be056c0388231029a51a414a803282b705fc06fc14100b604c40b2991511ce061406f806d012e1b4c0ad40df8d6e037c0adc40302971d8c099cd7d02962b0a06fd29b04b60214023815b0f5a0ef404b8be731ae0ec409986eb01be27f49588a0682670df43c7405b80b60504504405ba5f2016c17182fd026605fe02581688267016c09980ab0b4214844d9875d02fe17641ef83d9009a2f9a0bfc9b325f20aec982800f07be176c35582710d3904ce97c805b05c60bfc9ef808280b74be4384851b0a320aec982813300b5043e97d83dd021e4e5a02dc1a5015601f402d847b1aad016e383808b00b6059c05586ed10f256d40d782e905f205fc3d68d9e835f56d4c3481c513f505fe1cf89ea826714640458709260a0aec28d92f90266016e02d816900e2635a099c5c700fa04c4099800f313a020a0aec36903363a62099c4fd1b7604fc1288611326611ec0704131826201f409985a10b9205fc4d9815d2a521c043849503260a003c0d787632f0d06be055820f034b06940d78e13059a34020d7c3690572342a0d2c1cb1a0905fe09881330ec604c409985c90b42059403e86e530ba09cc17c882f034a04f4a1d817f11ce148c19083570556156c26992dd1a2611d42ed834d11b6032c0d7929b077a10540e0890503da03cc11690b083db0a9c79441c18196492c15382a3062a3c620d7d629271d069637282f9026204cc2e48143277202ac0d2893282b7011c1814133809605a40a6815b05fa0dd409887650266282497c8143043a04540d741338266148a0adc1310dca1d941b141318262012c0ad82fd02d1056e0ad813106c6053409b86e482b704c4025815b25f2148ca94854902664b641aa816882b704c435b82e302b654a42a492d9026754a42a48701099a05349c89787026613ea0adc2e30e0264cc35b81311412050c08a812909ea06bc38f815b27d506be36497873002082472a8716826316840d781310afa1e8c9e195290e021c2497c93050032003c0df814302521adca9686e30bb664cc03e93eb097a11720dfc4cd0b424f0c2be82f9135204fc1368400826306bc0df82f905fe530cacc93b50382148c09882d283831b942c0959929864be40e08d9125b1070698280190b021c7c2d092d9064207049f541bf835e16840a193b9037e0b4c05592f90b8a0b8c384930500326104156977f06520cac9f5815b25ba176c0e0d62508b9069697c87cb05c661040d28d12837f16840df92f90f960b8cc2092db1a2506fe30785230a3e1c04689854b01d106be17b81411412148cc8a8701035e06fc6ea80e8837f06bc0a08a090a461c04c8a82f701d2185409a41af8b420504504851f0abe15742ad85230e02645417b85cb027a344c23a86e504e65c5c25e83570196492c1538f32834b0d64a96418585f204f46a282b70636650c22a417f85f209cc0ae833328de1724ca182e30346611a0aec5a105f204a4a948a09066502a617c827301523184194832b02ba05fc09481f082ff54b4c23822f027a1724041415d85f21f6a054c7012a5a0be413980a9005a5f2c331809502520cdc18c802130e20aca054c27504e627640e0802302920b6c380952d0b420be403e803527c202a411184cd0a320904c23822f026704f41694117940a0b4450341038476288205ad545249501ee0b3802f89420024118813331fe00bc03880d900f500be03883cd0a4e036405b8d5a801300246e0814d005e004c393802d020604cc2c182310d2e0554250816900e21d7c9978d530aa602d418f89a925e902d66e0801311f6033c03dd28b09d100be0048dc102661a5c0aa802f0ebe17b418f826b00f5002605a815d01f200b40a2811701b20024460815501d63dda0aec009022e12f42ce815d02fe2fa45ee417f822e))) (q (ReplayFast.packedGroup 6 0x84105427d9caa28320b5c70102d501ee13e807b1d6e0ddc8f542ad82fa61fa155c39b2d590a9e06580a124b50a7e0be84ec852b0a5418a819b22a50a568b082dd22a90a168b1916f059e455a098c13123ba474c19891e6826304c48fd830b243904c6167836d240d001e0988006821f043c0034005800a001a00fc01f000d05360a6800680ab0154003405b80b6001a139c4b9000d02d605a800684e30de4003426fa5b6001a136d463000d09ae17a800684cf645400342658876001a108c211000d0986132800684bb106c003405780ae001a12bc8e7000d09062008006847b10140034233a8b6001a118c491000d08be130800683e307c4003422d863a001a114d459000d089667e8006844708cc003422184ce001a10ec371000d086e10d80068347068c00342158e06001a0b5c16b000d084e1c98006841f32ec00341fd9a2a001a0f7c9b3000d07b62f7800683d7370400341e99b66001a0f1c7a3000d074e6a38006839335b400341c79b76001a0e1c5c1000d06feca08006835349b40034197b226001a0c2d625000d05feaa2800682fb168400341738afa001a0b8c763000d05a63ae800682cf168c00341658ed2001a0b1c167000d057e0b2800682b312f400341578b96001a0aac5c9000d054e2e380068277171400341378b86001a089c581000d04262bf80068153001c2e480a881cb18dc12b40db800e15f463140bb8bb20f7a058c1eb14b5029e9869752813b0d249b8408782fa001a038c0070b4207a2019c0331b1a075c0f18e6480bf166c1a183912ada217cbc288170cfa200c37a86f10dee1a0c30187eb106e137c084404b80be39ec19a9162805f39e48b782cd00be63f48b8401b8f5a1cbc0554013840e4b9418c40078462004c00d804b013a001c053802f00e25a0c04340a7814e1542043c087273e02ea038c01300e2006c1c180251762109c8b04013814e1544009804b01621804b4987b7252a054a058c007005e006c3af8412814f058c003401b800e058c2a8815501d603647c280a70026055407580d9000e1d7c1d0842b0b3a006c058973301ca3dca053c09d000e0dd4053875f074210ac2ce97330f7a22b408980b1068a24241d940b18096065a053c15501d62d8a038c137000d012e0388006803705c42b54007813a05640b4804b0026001c1ca8805252a054c0539607015a5fdc1b189470b7204ec058884d003617dc767401b82d2012c00980a7000e0e54402929502a60d8c4a385b9016216ac09d83832c0e02b411d952901f2006c0a2842b2282458c06d81fd19460b348b240a782b205a40258013014e001c1b18395100a4a5444b89472c0e2d0c93c85b9015a045436496e70f5a60c20a9d64909d1029e00380a702d2012c39c8012814f0d8c14280a729f200ca098c581128903be0ab80ee821f13544734089944258d45344005805a110c28c85c70b4215940028130803f0094044876302ce0bd408780250b42148426a82e30a460594a52837d003e13c43728143086604cc0a9415d961a2d349588b3e82a7464c8c3917f22ba18847fa414d8b42009432e866307361a7c0a685232b0a0b8c29094a509a621ac6a0414d8d3e00941cd86630cba1d8c0b287011a2600a413f814d11ce156c26a866f2cca194c1968327063e08840a1877d308208520a6c69f04fe00b4331876307e210c41fd80e70286171c09085bd0e5e1b5411d8879144235f41374055804a00b43b180550d5504c62e3802d0ec6110c19b861b27d604f412e86e48113024c36981c280ab0b8c38487010d6e64cc17a8025005a022402a827308aa5c5c195869d0cd6171c09e93eb063102262d084cd0afa56bc34e405585c664cc372808905ea00940b3802d12020152044c70905ea168428c869d0b8e56ba02ac0250ed6043c04482e30e1264cc09885a1057a6454473854b0ab6157426a80550286194c0a583b10e4602f20a5c65d0d3e09fc12a40898b42529404499150a46152c2ad855d2ebe01540a141318ed61684066810f004a6004098804f809e0582098c7ad2f420594012833701d636ec282813d029607347d98f971f5e0b247a2410f804a198c04a820b004a1dac0168663012a070c18c802180420832086d18322be08ac74040e387020e141a840df96ce054c5ca40bd884a461c7fa82f32299022e91491e30716488a03dc15d04f900d6c2c890517150096012804b02d200d403d8550804b00942e48034804b009409884cd006a02f4260940d0252642c23b83d307a2022c0b4813d027e0dd401780710746515c28b81a907ea4be4210815f11a102f601a8131136664541b88dbb0e124be40df93053266006402d846f00fa124202dcdbb24da0dc42d0807d021d009699f813100b605942d08167004a05040c2813d1412148c37696250179032691f9219067e490a05ec0790816518c041923f24320b748fc4083958638a46be80831a3a038a041c0d901f6043202dc04b029a05a409b86332329009601a802500b6020c0be82e10da6627202dc02502ca00d409882f905fe02f406480a902fa651402d9435260a179ca3198370e121c8c95481cd1f690326988852305c21844a2540bd85ae5402041d2f903a64c12012c03502ca04c40078083027e61044218d550b8a0094054817d328a4be446b402580fa03ac139989d05c24be417199330d6e) (q (ReplayFast.packedGroup 6 0xe2c0cd8025056a1204858803f2029045e1fd80c8807f066c2718289022e3bac01f9126822f075c08b8b33162602e41608ede81cb03241fd809d0716066c09e81410a0a083c095409d813a032421c8141027a141413b409d827a032404e8fed00fe1034072843922b103961f7806f0a0a0f24420883f0f364c4c93a879f269a0394868906f020a4fcc88a829d03e60af48fa93ef051a1394000811e81cb17ec28283c9108a21bc41f879f073a0f540ef861f21ea01bc282829d057a0394af5904e81cb3dd47a3915a813b032421b840d012610e41f7806f027a01fc0af850501ca05242ff83c91082211496b886f0fea052c04e8195077e4d3c56090b103e63f820cac5050792211443787f5108221d40008003007206547e08fe100920af414e41958bfe118c1ea85d10cf6089c76880c5818a032c0518228813b14141e4884125ae17fc80b8fe71fb23f1c928829d03e63b5c15e902d013a13847a183bf00c2000c024414b83ca0e720a4c50500fe10e4049843701ca04f480a902708c6052c7eb81492965052e09e850500fe10e4049843701ca405481381952052118c7e2840d00de185c0a5419582920eea0a5d0270c0a0fbc2828d511fca0b0403283c9108220fc96b879f27b60ee2072c4e3059200f41da884125ae1e6c1df85f90c1a1814848814b21d5032606480e5005a110a0a5d40b0502069a095d1cb20060b248d340e5821e032432982570abe156c2a5852302fa18d4220814b02ad032609e82b500fe05040af8163004a032412b854b02fa148c07281570c6a031c33280090c1e2b74c28992081cb148c31a817d01c903260648155023b047415c8194823b047418a819b23a904760d291de8193095c2a5817d02ae04ac08e838b242502860088019012d0246095811d2022484c2f5920e80ff01fc04a8025011a02440be81e902b2063405083df0bb24c1406340a180fe02540be88db05ae147a045cadd01b228f203fc07f02aa0254012808d012205f4045865f0cb61a84982810f018e008c13f8abe811701fc0aa808b02fe02d4050408b811601fc0aa813d012a024410d82b502be1b9409980c92a06491c91f91f92486188481740c98dca03220cec55b05ad022e03f813d012a02440a0808a823b0c2c16e92348117086c15a815504de022c08e412ba3b607f419f91f2823b41b492580a1837e1aa2045c1ff056e344c123407f827a0254048821b056a009404681d50282057c0b180a10352022c08e827500e2008c04c807f23ba46d4809907f020a2b546238b03025e650c14c90b0823b0ad408e91b520261b6c095411d856a31cc36d919b1ffa138c65c408b827a0254048821b056a02840d480250282058c0d1808b18e6066c15c811d188e32e4664889b18390476038906d0196492c788408b812a02840d1813d0122086c15a81a9004a02340a0815f02c6022c0388bc70261022e372813301164704811908b03fe07e4872913105120b045fb40a1827a0254048821b056a05040b18a690142068c08e8905019641b43728d7d23d6118c91c411d834629a415a819b023a1b946be91f5038e401a08ec07120da032c0ce40a1827a0ad404a8163014240148ee8a6f023a28fc038807e838f29bc20a811d20da28fa0cec19b057247bc2338f10831b058c02d40a183520254168845f010a02840658a1f033a02fca7582a2814302540128a4b031a08ec050927e831b07ec0ff818d147a071c175841914a9071e8db838b2369028605082a7047228f41a9835b14aa24c453841a9812a117c04281d5070e06a40ff90b122aa0b440e3822726a21f1c985916f0a0a14d20e3c09508be0e1c0658cf08353025404686ab08be02141c381a9286a06520d4c09508be02141c386ab011a48748ef82dd286a47f20d2c2dd23f90656098833f071647420c9c19324d60f3a0c9c1950cbe08220a4d2c5079101c6038863700b605249af989c8293069403886370292199401281931d0a539410c92e4832706940388637029219942f4817d0352064c0e380cb018a236c17041c780e218dc0d281a309020aec43c8a69082a492c1bd8f2083530c1421141a587f601c20a4c1cb028204f4b25407180e2049e0be82650a4618d4072c169018d01c602d82f9029a099202dc1e3034605a402d807101ca06a4133817d0c6e10c401297c12785039602d81a300e218440f1869f02d2057c266817d027e04f409481272786099c32094a7086217a401282bb01ca052443c824f08f606940e382d3185d071e10981cd0d1634da0d2caab070634d20a4c9f50246084c53d41239c0229f2038c17d056a071c0948d9b2785016e02d82b5027a02aa02dc05b099a095c0f181690346048c1058070824705f49e186412f820be49c8407180b613dc0a1405b899a095c0f181690346057c0be81c70352074c10e8115027e04f49e1864100b609cc012807d034a4be415d802108f6036c72a8a0d046a614458682d30c96084c591405b835204f4266825700e205d41f881a500b501c60d484cd04ae05f49e18641024604f409f821d03a6071c0d181730032052498283cb05aa01c49f5845b014600a406688790042036c14e827c85c304240a492a085bf05f41fd851e85af05f4a81852085a731641758c8c856b1334119408b81160ffc15c836d23d50ace0e683ae8417099c49781ee8043) (ReplayFast.packedGroup 6 0xae21988d920ea264480540058006011c03f8141027a14141f180690c62099c12d800520ca42140ef802b074e208c843886f0bf65d4a015c3e304ce530493b8283056e2c32002c00307c6099c12d863100d206ac023807f027a057c2828005058200ac1d380252222530401c887f0136075c870403996a21f3479f402b858206ac4108825274e1f5409c81b7020a2d42002c1412289000e0a0802b016e00140aa8039010600f4001830b211e0b046ce91bc800700f40a0802b000600e404180a3000a023c1608d691ace00fc83a408f807a050401580030072020c05180051b9a372c01f91a8807b020c01c800502aa02dc0158141027a141421b810f0ca6026401e9075058246a201ec16f00d218c41d3881f061a3ffc832803d020a1dc2041c00502aa000c0159132807f04ec01f4039800a0554001802b226600140aa802b0072423a01fc19d27d500e60b7800502aa000c05b802b027a01fc0a0815f0a0a019401f8025204a041401c81390f4a1f4c041929b011e034c06e89f0811f3e2c9f98fa8810701e40ac86a12536098cc758a27154203ec5dc403f80ca05bc00280b70056050409e8505086e11040878653013200e47ff900b203a18c41d393c927e500e601e8e1a800b000c05b802b028204f40af8505007e0284002921f2246404c83f8b03013a18140328ae9120a0322002c0a1012600fc00180b7005604f40af81630a0a001406280392042422491b80650c0a118c064403982c6057c09e802b016e000c01f80a10126001406281410c5600e47e19065210e00f430284630916123c1dc90751ea620441fd80eb24ea421412181df036500e60b1815f027a00ac05b8003007e02840498005018a00e4032862b02de117c4828463061e49fc80f8fab013200f408282490ee21f3c0dc40398a0a058c0af813d005602dc001803f0142024c00280c50c56023c03f8141091e00e408488db058a0b7c041403980ca00e41878f3f1f5618140644039807217e430686050bfe3eac871922f01d65e84a4b94e8807301940648ed51e7e00e407583b904864a8a064c03d020a4fdc1dc40c59fc644b4897803d0c0a118c1dc881510ee20d49f883c1044e0314240810b1dd90016050803f000602dc015813d00f200147f1912d225e00f430284630cce0ee440a8877106a4fc433c83c1091e4932002c03f0056050400291bf05824222002c1410056000c05182bd01421034047803f016e04f415a815f091e032498480e704fe00141fd8126800b561c0be86a702a6001412a40c98a4a0fec04140a3b12e0b04161908c814300fc00180b7005604f403f814102be141494d809d06da0b3c050848f24620fec90540a19f520fec7cd409da2464884809907f16063e84032862b020a09249d48138807f00fc00180b7005604f40a0815f014249a404e808281430fec34f8264813b00ac0be80cf0142010493f80c5021208a446d89670ac6561404e851e814312044828a6922de03cc77a40839eda3e2c79f8fa11f563ea401e84630c4a077c4e0403f80fe028400180b70056050401f869f20aa45148bc90fb0bfe06b201fc265006b10e43584003805604f415a807f0282057c0b1807900da337c0128de1081a194c0018f47113218fc06481170872097434881eb0d62007c3768701005200142b080a308b22414534916f006a07cc01f8083299e2e2c0858ef4807f3cb401f8fae806b08ec01a4117804a099434f8442819301fc66f802d0049000e09e807f19be378401286530132103415e80b7005605042828003204246fc844803d020a045c21b85232416190c03380c8822f141491092370c0a118c1dc88110f3e04e403381172415000e03f8cdf0006009421b811788721aaa085c23f1c461272001c07f19be04f46f080250ca6103415e80b700560504282852304ae1bb432184c320aa000c8d48fff00ce18a402ec10500174eec1d340038132000c033916280070af4064900b0c520e9c40f882125ae4c4c9d381390016000c08581171faa1834a5983bf08be15c408c84eb10721ae402e901e82333f54364828b056e062c11380cb049a3b5208bcd970886055481240c9807a041409c87a1274e1e6c3b8882111fe17540b683a721ae07cc90640b78056455a057c86f07a90276020806f027a14645db807f012e18f40be815727d656bc3a380a320b61a743168469064a097a04dc1df10fd00fe25080f309022eca015c07f028204f40af85050192027401286fb007e02bc7fc9061220a00ac1659503234900ae0329581218205b4082806f012e0104780802b27de1e843d287710fa6026c7c3977729be090c05b91a2815f00fc064806f00fe027404b80410056009437d9581027a057c2828117015e427481a8ee502de019408282c102721e843d287710fa6026c7ae977729be090c86980b78c5606e2057c16302be04f403f82b5013a009406495810df601bc04b8041007e045c01581410512614409584e502922c345068b170232246c05782c11db602dc05c8afb139a2cda057c16d20863ba409780af016e1db43e08182829307940eb9113222e18dc9da41179f7a3f447ee81d705822c5a072d261056100fe064806f00fe027404b8041004a1becac0813d0716039408b803f02aa40ac04e813d00fe009407282b502c6138c095cc7d023f2cfc1778c4c807f)))) (q (q (ReplayFast.packedGroup 6 0x12e00e80271d463aac18a8198804f00740138155242a0d1c91d402782aa3b1200ec01d004e09ec755822b243d009e0aa801d1d8a08ac91d401d803a4614013805d003a012c6da98fd0f96003cc4e823108de0632013c05d02b201fc013405d803a012c0138db500b247bc02e807f82f6478202ec6a523ed01664b0817d00b2086c008800f260a08042ec83d909da0852025ce2b1bda18442f44027803a3a5c75d86110c6e009c9af83dc804f042431b86111a1e36d4c7e87cb057605f40078e4d07be08c42378eab02ae1a7c702401d9b6a192400e8e971a1e3ad415c8eab004e3b0c9dc8e5100de042402e92f9231a39b4025850502fa06d4701898d1ca501be30a89e507ba0044007896104020a7a013ceb505723aac6878db5004e4634c98805d00d31904a8d8059260a003c10d405d821211bc14940279d6a0ae475586491b6a1acc013810925f239b4025850502fa06d4701805d1ca5012e04f850d1ca5009e68786491b6a4c5c72f88dd09b24be470180271ca225840be8058803b0074025405984f24bea00ec2c7059a192490f805907fa26bc1fe912d2a3625840409087231a11dc7d5801d03223caa02cc2cd058e487c7108db502fa06d487181e700b205cc266856508de085c653405991ba4be489682a11e5614147108db5021211bc9f5918d210e0b2c00e87d10fa64e9c1728db900b2407c7d5805101760aea025c649031101160228f1c805f012c0174067977e2dc44c98c5a80cb05cc08494ca80bb1acc1574049a5f250ec10340459e2e0cc4794403f81da0f6404283db0bb24d7c18c403d87060dec534403b823a04c2015c2950509002e15481bb0552002c74982cf1d3d00a60b180f880170aa419a837723a500161be896908aa04b2001c02902f20112000c13d00fe000c01c82670a46095c087855d0abe134c002800b000200ac21e8653007a00fc86b911b11b2402c66f975f05b600ec15e821f121a600c906403f80fe000c01c8267005610f40878653007a0004005800504ae134c2af855d04b6148c0a0813d0a0a00fc66f975f05b60af410f9803056e01247e981c121b50126024900d24220a24034404985e6079402e900e807f44747ef909f269a4c541e4403da90653240608270805700040058005000601fc01c826704b6011c09e8025298249dc66f909f223e411488d911d1fbe07946ee400180160014001807f0072099c12d8047028204f40af8505000200f40159111298249dc15b803f067e3dbc851913905121394045403fa08e44ac7b690a1020a05b401d8289269a07943e489fd01a22a02015c505027a000c03f803904ce096c002800b000200f40158523087a099401f912d208e44ac2fd80670c460e9c41180ae807f00fc8929049090617342e98629226e4e2489c83c9051a1394441403f8c460f2441f884526aa21bc1d38067209617ec1ea403d9fc63ee47f2806708f20cfa015c0010016001403f80030072095c269854b04ce096c0878523028204f40b18505057a009435b8709087a194c1328099007a51bcc03803f00563f947e58fe903ca04d201ec6192906532406080e080571adc15e946f300e012431182f3005640c2000c00b00fe000c01c825709a6157c2ae852304ce096c0878047028204f42828dc500da337cbaf82db012e008c15e821f0132600c15b803f00ca188c1e4883f26aa0e9c000806700de0bcc81e85fd007901be7db890d1f910196282804920523f5c145825d02350126032903b00ce0122032c28900ca424c034c4e5184500fe01f9085203a4384032c067020a019201fc03f1faa408c0f2805d85162c3201fc623005640e4845803b121900ae033805c80170014001807f0072099c12d8141027a1414015803f22163ffc83291a9237a337c08280670c460af4005403f80fe000c01c810f0056194c04c800504ae157c133825b0a460edc0a0813d0a0a00fc0ad910d2002419c6e28cdf020a019c86382bd00cb4fbc0b6803b1bdd00fe03f80030072043c0158653000a095c269855f0aba148c1338141027a00fc8838ffb1b8a337cbaf82db2186087cc0182b7235e13941478c22807f00ac0a08505209a019c23c402b800a000c03f803904ce096c0a0802519be442c883833f2219001603f80030072099c12d8141000a00ac01f8065062a0cfc10791ca80cb00ac00285050c6201a4238403f805618c403480050a0a11c40158005000601fc01c826704b6011c0a0813d02be1414012833f2222530493b82b7007e3f1481d90930512075c584403f856e06ac160803f03ae038c5938fd6807f0b0443f89ff150603647a0402b800a000c03f803904ce096c0238141027a057c282802b007e009488894c124ee0adc032806f201a436490881d71bb901be16081df275e27fc54180d91e7901967df9077206e41ec0ef992c807f00ac002800300fe00e4133825b027a141401f907720f218940ef85fb014e0f2201fc26704b6141403282c1007e4034024c105009100fe9f980f1079100ae002807f000600e42918267008e0edc0a0813d0a0a3fec831815b0c4a00ac8d685fb007a46bc30a825d25b900f6272837f076900aea609277218646bc0ed8ddc800b01fc0018039028204f4002802b235100e6023806f0866025a015c04702fa1414015809701fe01bc12d927720ea402c90393b12419) (q (ReplayFast.packedGroup 6 0xadc01fc41d05160712019c023008200ccc4e802b803200aa019c023008200cc6ab927f289e025c09e82330442133c0d74033804600040f48033027a0092019c019000205cc029809e804b020c4ce402380020064017401d80ee05d200cc001000b511cc7e86aa800305f4002802500320074084815903d206140af8165000201f402d94c1007e01540268473018262741ef8c99010e1764011807300ea012401981e11caa0c24b1b81cc80ab00fc00c8005003a05640be818502ca016c86a403f8032001400e815902fa06140b2805b000207a401f8be700aa003c0be82e680ab00940be83df118e148201fc04d31ae62741ef9499010d007600c8005004a00fc00e805502ca055402d4055800a009400c803f003a057c0f1806913ea032c92581bf0012019c02f401da62e021407689e529960f6c1ec801d001e176402a826d082a23dcbfb8d7d03a2358c5064055810a00740b88297082900fe002801900aa01640aa803e80b3001403e8019159a0164133405580aa01a4925806080d305cc2668019000a4c5c012817d054a01ac10a85d90a3e4f0c38a930500d2355c190823680d705f42668173054a078c98b93b90c2a219411b8321064607c2030c05503c612840af80cb037e017c030884f00ce07ac00481cd15da387c56a406780320014266802502fa07bc38a806680c3006400293b9099a00940be897300c2019ca188d2f00dd019e9dc8241002205ccbe085e30c8218d422e84ed1a52348c19f8d2c80c3006412293911821017e2668019000a089412886a880ab001400c83d90bb20f6c0079305000a00640768085010d00660028055000202a400c40558002001400c86a50219006600c800503460154000816302be01c4372813300f5015600080aa80330ad40948173099a13e4002802502fa00649e18d9b0d7618d4122870c803305cc26684f9000a00940be82670032000438f824500fe15940c7958480330ad40948173099a13e42f28005004a05f4a1d930500fe02ac00c93c302b21c549c988c327d5014651a8a4514020bb451b401f959603ec63a4005805a058c02d80010556007c12e805f000a0154156805080bf058c0af80051591015663e8c8d191e013e1a780d90ae61c641b997a924be5b343db86870d064a5444b83e70e521b2c0c04005805a068c0af8005003e01540f5804f05d22bb4577834306ce385c2cd868307221a1cab6890b100a5e14b3a9295112e10a202ac001000a007c01682e902be068c02a805f02d2018455483e915e1018655381bd15dd017e075802d00d6159c1ca8805252a0e647d38e4f01ee62a202ac005003e013e1748998803f058c52b801f000a057c4fa81eb05d2013a028c169005a1ac4356865d0a39013e1ca874d1005007e0b1802d000a016c174815f0346007c17c8a631f4a27d41b98d7d006f5e1453c401f800a00b40d1816305d2057c02789f4800b057c01681a302fa058c00286590cc6016c00f845f03d206140a6803713ea00cc028804f94ae241c52688e114de29e453d83110ae60d0c2cf8e1700be124c47a403782be00cc0008037009e614417882ef18b22ffc711970907d62dc2027c17d049e0a6c9b883f1018d00de5648107191e107c4c58c8d187602cca5f925f175e1ea40d04033941a2c7c545893d01ca200a00fc02d02c60014331815f0346013c00f8b370066283404584348067198c016816901261ab200fc02d000a198c000801f088a0fc4027824b006605a44434033805a00143318001003e11141f8804f049600dc02a88870d3e00cc13197a129224ddca4b4055805a00143318001003e11141f8804f049600dc32c865d02be058c1c488870d3e00ccb4797a1292209d41ab80230c3a57ec49b404f805a000400f844507e2058c002805b0cc6196432e814d00d605ac2a68003039e221c0028663005a000432c816300b605340b5865d00d61534001815f01d609ac83889fa806f00b4000801f088a0fc40b1800500b6198c32c865d02be068c0be8011306e058402786d5024a1b9402a80cd029a01ac2a68003039e00cc3918fb521e2425c79a922b1d8e47e4030803680ab198c016824b006628343918235086a6144586811f06ca0b4c2ba96da80a3295c1778a4c803f001432e802d02c6016c00dc6d307c100160008143005a000418c83f12d5a02ac0af816300a2016c002855b04421354269851902d2007c011801b078e2f9c060800326e24b9408381cd030e019a00dc02d01565324106824b1caa121c59b8b4f15162c5c1d58a0c800b000401680ab00a20c641f896ad034605f40b1805b000a04241e382d505c2008c090814708f60384010801b049639540ae400582fa1484000802d0156058c02d805106320fc4b56815f29920f842ed95cd013209ac00280550d021a744cf8bf9011e00b43588153000202ac0b1805b29920c640d18d4d1f064fac82d823b10f2105202ac02d0d550016135800500aa25e204cc001005a02ac0b1805b2992057c463820d02d207ac4a686a71caa024e340808f963e2a2c59b8a0d068235da045c9072e41020e26786bb044901fe03f80831c3a08ac6f44083859a0e3c6f2407f9a1634141c58cfa80d705f40ab404ba86601ac43c4027822605c46ea401d803a009c0258335068e487a00ec01d004e012c8ff83690331017611d88b11441) (ReplayFast.packedGroup 6 0x2f04a0381d905f2005c5864015ae120082009c0ad039202d2008c01d0006003c0b880150022057c006800502fe0024089800100462ba40658e0704d2113c07486bb083a119406c80128047000c007801500f20044006800502be00b40e484090042036425380ef199500862538ad4803b000c0078171002a04f4008800d02fe00b411095ab0196492c1f640158022000c007817f005a111400a83c5249600340bf80cb07d90056007817104de05fc00a81c927ea050a00dc365179d0066b108b3e802b000c008802d0632111432e801a80272a2c1788ab08023003c004800b000600340028341005a001c0af8001045e00449ef84951caa2a2c5a783652d9a5ea459b87b704d20f1494a8b0d2f2a2cfa008c003005a003c0bf800d000a000400880ab2b2e0cbcc6b88788023000c016800f02e200d2005c17f02e2044c137982c8013000c016800f000e05fc0b880950cc60024055822f001608249cc8269109e064a005c003005a003c0038009045e198c04a80ab02fe002cae0400f8682003c00696850009003e0af800d000a2bbc2cb836712162bb4007857b036255ac1138c932db6200cb9086f30dde180c45187fd0e85003e5768c81153100360008028800b000c0168005012a198c055800f001a059c0b481ed299207ac0018663012a00b41118012801b003453d400f801a07a453d400d82c6165c008800514ae0d3c39d80030cc600b404a80ab0012000401082e905fe010cab640058022283400a83430032003c5348577003a1dfc44b87290d924a5400280890e320d9c1f393a5149a00340a88a2f015a0df410c949704764c046be946d147e0a1c14840198032007453d81eb172100760af89f48033057c4fa801902d229ea00cc003005a08843db800f14d2006400e8a7302e6096200ec16703da29ba00cc5990f7e131449a401582c6295a007c16314ae07a453d815f13ea004400793a5149a235451782bf002a2882008c00514f1003e0028a79000626940b18a5703d200146be8a0d28da298c1b38036800b0004001816302e205fc0af8a57000a0724703826931ae248cacc92e9001228344fa8a6f1b5228fa004c003005a0442002c00302c600b452b817f1442000453480cb000a576405f80092732003c00c844b281e081c0084019812a004651f82d91419003e0018a6902fe032c0028a21017e002421883ec80135764001802d02e208840e1811302c600040cb8233117a04f4acb80ab088a198ca21807505c6014418040058006058c016800714ae162c0e18a69016a29ec5378cbd0e361eca001c0010052003c001800502b2002498b94bb000263f40a2805c801f000c002815900125134008815f001e039ca5d944f000263f40a280d51eed00260028001000663f43528338800b00040018159000a4edc4b080a8800b00040148087000600240aa8004801300240af80870002000c0ac8047262e0f7430a872b00f204f40a08d6b00ae0adc20e828b147e2ac407d8c1c8013057c00481eb01d60aca004c0030012057c04381590002011c98b83dd0c2a04f40a082b700a634cc2449557057a02f41478ab0800b04f4048400380020014001400bb2b6520a001c00300020504017400382c6002c0158003000263f49db80208007000c000805301f1000e015801d0632011c00c81e900021cac1ef80190016007418c808d000607a4000870f0d120d7200cc02b003a0c6402380190016000c1ee97f724950076001800b0cb600ac01394c1262e260c0e481e902be07d4011800104e21cfc0c2869f014a581495b80eb10f2007407c84cf004a5034bf786c913ea048c058857b175e1d2a013c0230032002c001820307e608ec01380b902be2e2c084804a804f0fcc08140238056000407c944f04b607a409e802500a50066015800b0006008c01381ff27fa0062013c04508920c5415c8f188047008c0138f15068e38f2013c369062a38ea011cf1d1e2e0cd471f40198056002c00080f90006080c102944f04b607a409e8409004a00644b18f1680330c54203400b8016000c00c848100790066005803d0046002c001815f004e00cc00c804722220ef404b806d07622d741b081cc8067009c011800101f257b40294027804600040174023801600041fe93df0072006472a94c10f5a04a40a1401987062832005c00101f2002c01189610002546c0f493df000600e400083fd07f20fdc040800f0bb2050c1ef812909de036c54680191d5e2832011c00b000203e401193dd0c6a067a011c00101f2002c01181e902be0c64023813d2222025c0cf844d00da1cac1ef80830e1618ec13181cc804700040118319008e04f41ee819f047a1cac0b4822080471b4ca26400b82be000407c82530076002c09e819f0c6a199430780272c9613fc09984028033082472a82e303b9000e011804100020064019803b00ca057c0248ae9013e04f40a080031aae0f7498b823d012e177430a80632e9a0884820941b033e00fc02b400380660064011803b00ca057c0248ae9077a010423983d10006635c0e681f70d621aac4b396fb026e05e419484cf08f5000e01d83d102ee025c09e83bd02be01340e680030d6204dc35e404d877a089426781cd00071a54001404980020064019803b00ca027c011804124ee0f7ca6594c10bba17640f4870b027a05040cf80571ad6))) (q (ReplayFast.packedGroup 4 0xd040184007801a16640048003000205a401681c303d607a40b18005179a31d406b80072e65002600081eb03d2058c00680050016003c8358bcb2c0e0dbc004400f868600340058599000600040b3816903da07ac0f48005001e32e45ee96e32e66030c5c587b724c20ba494a880316865e5408a8c1d06ae3ce459b89b9188e0e94130400f86ca0034b668004801700040f581e902be0034002800b15aa5c8c553400b82be058c56440078f6e1eec94a88290f0215e40068005017216640af800302c600b4003801f094e114435a8079072e1262003c00d000a580419d811325b10006000815f0006058c0068005005a2b246478373000e32341a7857b0012053c6778151022a31cc0569797009e31f2004c16302be2b2400680050f52498420f9676800f000c0b1800d000a057c564802d000e084420f834b2cee5b343db8c73252a376cb108c7c8003057c0018163001a00140168001001e05c40bf83410012006c009801105d2050409f838d100a202494a87d70016032cc6b93711c0e08b41348e152b32501c18480df25d211946c880190632067c07a8e188017000c0068005001e00241a0815f0036004c00882e9071a20243cb880324c204fc0a0800b005a001c00081c9002a040407e8f1d2162102476f80cf0a1a08bc7578eeb0e1e) (q (ReplayFast.packedGroup 1 0xc0b1800d000a00b400081e903d6070c004800715522b5cb918aca800f001c1b280090002000c01681c303d607a400680050682002cb668bde8017) (ReplayFast.packedGroup 0 0x2be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37985 : (runProg 6 (evenMask 217) (s37985,get4 s37985 0) p37985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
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
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h60 h64 h72 h75 h76 h80 h88 h103 h108 h118 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,Z7242,(R u1 Z3 1)⟩,⟨Z1035,(R Z4788 u72 72),Z7773,Z1035⟩,⟨Z1818,Z5598,Z1818,Z1818⟩,⟨(R u49 Z2526 49),Z6580,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3833,(R Z7375 u75 75),(R Z162 u12 12)⟩,⟨Z1307,Z5195,Z1307,Z1307⟩,⟨(R Z1973 u118 118),Z5737,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2787,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4210,(R (R Z7576 u24 24) u88 88),(R (R Z379 u16 16) u24 24)⟩,⟨Z1450,Z5335,Z1450,Z1450⟩,⟨Z2187,Z5998,Z2187,Z2187⟩,⟨Z3041,Z6982,Z3041,Z3041⟩⟩,⟨⟨Z898,Z4520,(R (R (R Z7671 u24 24) u88 88) u108 108),Z898⟩,⟨(R u93 Z1592 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2358 109),Z6392,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3335,(R (R Z7115 u24 24) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R Z7274 u108 108),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4810 u60 60) u72 72) u124 124),(R Z7799 u108 108),(R u93 Z1083 93)⟩,⟨Z1834,Z5633,Z1834,Z1834⟩,⟨(R u49 Z2577 49),(R (R Z6636 u108 108) u118 118),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3879,(R Z7494 u108 108),(R u65 Z226 65)⟩,⟨Z1344,Z5223,Z1344,Z1344⟩,⟨Z2030,Z5773,Z2030,Z2030⟩,⟨(R u120 Z2872 120),Z6850,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4270,(R Z7604 u64 64),(R u76 Z488 76)⟩,⟨(R u93 Z1487 93),Z5371,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2238 u75 75) u108 108),Z6064,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7011 u118 118),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z930,(R (R Z4578 u60 60) u124 124),(R Z7692 u118 118),Z930⟩,⟨(R u80 Z1651 80),Z5501,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u109 Z2409 109),(R (R Z6454 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3424,(R Z7145 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3726,(R (R (R Z7320 u24 24) u75 75) u88 88),(R u65 Z62 65)⟩,⟨(R (R Z1147 u88 88) u118 118),(R Z4836 u72 72),(R (R Z7832 u64 64) u108 108),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1863,(R (R Z5669 u60 60) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2615 113),(R Z6730 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z283,(R Z3996 u72 72),Z7512,Z283⟩,⟨Z1368,Z5259,Z1368,Z1368⟩,⟨(R (R Z2078 u72 72) u103 103),Z5806,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2933 113),(R Z6874 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4336,(R (R Z7634 u24 24) u88 88),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5401,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2300 45),(R (R Z6186 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3234 u64 64),Z7047,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z970,Z4666,(R Z7715 u108 108),Z970⟩,⟨Z1736,Z5531,Z1736,Z1736⟩,⟨(R u80 Z2470 80),(R (R Z6488 u24 24) u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3488,(R Z7180 u75 75),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3767,(R Z7343 u75 75),(R u1 Z99 1)⟩,⟨(R Z1196 u88 88),(R (R (R Z4865 u60 60) u72 72) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1930,Z5710,Z1930,Z1930⟩,⟨Z2670,Z6803,Z2670,Z2670⟩⟩,⟨⟨Z340,(R (R (R Z4037 u60 60) u72 72) u124 124),(R Z7546 u108 108),Z340⟩,⟨(R Z1409 u75 75),(R (R Z5300 u60 60) u124 124),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2150,(R (R Z5860 u60 60) u124 124),Z2150,Z2150⟩,⟨(R Z2993 u124 124),(R (R Z6925 u75 75) u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z776 u75 75),(R (R Z4410 u60 60) u124 124),(R (R Z7652 u24 24) u88 88),(R Z776 u75 75)⟩,⟨(R u29 Z1554 29),Z5436,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),(R Z6252 u75 75),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3300,(R Z7088 u108 108),Z3300,Z3300⟩⟩,⟨⟨Z999,(R (R Z4724 u60 60) u124 124),(R Z7743 u118 118),Z999⟩,⟨Z1763,Z5567,Z1763,Z1763⟩,⟨(R u113 Z2510 113),Z6538,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3536,Z7219,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3617,(R Z7256 u64 64),(R u1 Z11 1)⟩,⟨Z1039,(R Z4793 u72 72),(R (R Z7777 u108 108) u118 118),Z1039⟩,⟨Z1822,(R (R Z5605 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2530 49),(R Z6598 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3850,(R (R Z7379 u75 75) u108 108),(R Z166 u12 12)⟩,⟨Z1321,Z5203,Z1321,Z1321⟩,⟨(R u39 Z1980 39),Z5745,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2805,(R Z6834 u118 118),Z2805,Z2805⟩⟩,⟨⟨(R u1 Z415 1),Z4236,Z7580,(R u1 Z415 1)⟩,⟨(R Z1461 u124 124),Z5345,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2197,(R Z6004 u108 108),Z2197,Z2197⟩,⟨Z3045,(R Z6991 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z907,Z4535,(R (R (R Z7677 u24 24) u64 64) u88 88),Z907⟩,⟨Z1604,Z5476,Z1604,Z1604⟩,⟨(R Z2381 u78 78),(R (R Z6404 u24 24) u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3351,Z7120,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,Z7280,(R u65 Z34 65)⟩,⟨Z1102,(R Z4815 u72 72),Z7805,Z1102⟩,⟨Z1838,(R (R Z5644 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u49 Z2587 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3883,(R Z7500 u64 64),(R u65 Z239 65)⟩,⟨Z1350,Z5233,Z1350,Z1350⟩,⟨(R u39 Z2035 39),Z5778,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 (R (R Z2888 u88 88) u118 118) 120),Z6857,(R u120 (R (R Z2888 u88 88) u118 118) 120),(R u120 (R (R Z2888 u88 88) u118 118) 120)⟩⟩,⟨⟨(R u76 Z501 76),Z4288,(R Z7611 u64 64),(R u76 Z501 76)⟩,⟨(R u93 Z1491 93),Z5376,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2243,(R Z6074 u108 108),Z2243,Z2243⟩,⟨(R Z3181 u64 64),(R Z7016 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z934,Z4588,(R Z7698 u108 108),Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5508,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),(R (R Z6462 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3451,(R Z7152 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R Z7326 u75 75),(R u65 Z66 65)⟩,⟨Z1167,(R Z4840 u72 72),Z1167,Z1167⟩,⟨(R Z1868 u108 108),Z5679,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2628,Z6737,Z2628,Z2628⟩⟩,⟨⟨(R Z296 u72 72),(R Z4007 u72 72),(R Z7517 u118 118),(R Z296 u72 72)⟩,⟨Z1376,(R (R Z5265 u60 60) u124 124),Z1376,Z1376⟩,⟨(R u45 Z2096 45),(R (R Z5814 u60 60) u124 124),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2946,(R Z6883 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4352,(R (R (R Z7638 u24 24) u88 88) u118 118),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),Z5410,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2313 109),Z6200,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3245,(R Z7055 u75 75),Z3245,Z3245⟩⟩,⟨⟨Z981,(R (R Z4683 u60 60) u124 124),Z7720,Z981⟩,⟨Z1751,Z5537,Z1751,Z1751⟩,⟨(R u80 Z2481 80),Z6500,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3495,(R Z7185 u75 75),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R Z7350 u75 75),(R u1 Z104 1)⟩,⟨Z1200,(R (R (R Z4873 u60 60) u72 72) u124 124),Z1200,Z1200⟩,⟨Z1943,Z5715,Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R Z6811 u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4042 u72 72),(R (R Z7551 u64 64) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1413,Z5305,Z1413,Z1413⟩,⟨Z2157,Z5868,Z2157,Z2157⟩,⟨Z2997,Z6961,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4450,(R (R Z7657 u24 24) u88 88),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 Z1564 29),Z5441,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2330 45),(R (R Z6268 u75 75) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u120 Z3310 120),(R (R Z7095 u24 24) u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z1009,Z4732,(R (R Z7749 u108 108) u118 118),Z1009⟩,⟨(R u39 Z1782 39),Z5576,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2514 113),Z6546,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3543,Z7224,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7264 u64 64),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),(R Z4798 u72 72),Z7784,(R u29 Z1044 29)⟩,⟨Z1826,Z5611,Z1826,Z1826⟩,⟨(R u113 Z2551 113),(R Z6604 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3866,(R (R Z7383 u75 75) u118 118),(R u76 Z181 76)⟩,⟨Z1328,Z5213,Z1328,Z1328⟩,⟨(R u39 Z1989 39),Z5752,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2817 120),Z6840,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z452 65),Z4248,(R Z7587 u64 64),(R u65 Z452 65)⟩,⟨(R u29 Z1474 29),Z5353,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2204,Z6016,Z2204,Z2204⟩,⟨(R Z3049 u124 124),Z6995,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z922,(R (R Z4544 u60 60) u124 124),(R (R (R Z7684 u24 24) u64 64) u88 88),Z922⟩,⟨(R (R Z1629 u16 16) u64 64),Z5488,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2385 45),Z6416,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3359,Z7128,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R Z7307 u75 75),(R u1 Z38 1)⟩,⟨(R Z1119 u24 24),(R Z4824 u72 72),(R Z7819 u108 108),(R Z1119 u24 24)⟩,⟨Z1847,(R (R Z5651 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2591 49),(R Z6680 u118 118),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3922,(R (R Z7504 u24 24) u88 88),(R u14 Z255 14)⟩,⟨Z1354,(R (R Z5244 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2043,(R (R Z5786 u60 60) u124 124),Z2043,Z2043⟩,⟨(R u120 (R (R Z2892 u88 88) u118 118) 120),(R Z6862 u64 64),(R u120 (R (R Z2892 u88 88) u118 118) 120),(R u120 (R (R Z2892 u88 88) u118 118) 120)⟩⟩,⟨⟨Z530,Z4310,(R Z7615 u108 108),Z530⟩,⟨(R u93 Z1495 93),Z5381,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2263 u60 60),(R (R Z6122 u24 24) u88 88),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3205 u118 118),(R (R Z7021 u64 64) u108 108),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z954,(R (R Z4612 u60 60) u124 124),Z7703,Z954⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5519,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2446,(R (R Z6470 u24 24) u88 88),Z2446,Z2446⟩,⟨Z3456,(R Z7156 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R (R (R Z7334 u24 24) u75 75) u88 88),(R u65 Z70 65)⟩,⟨(R Z1173 u24 24),(R Z4849 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5695 u60 60) u124 124),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2651 u56 56),(R Z6759 u118 118),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z302,(R Z4014 u72 72),(R Z7526 u118 118),Z302⟩,⟨Z1383,Z5279,Z1383,Z1383⟩,⟨(R u109 Z2116 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2970 u60 60),(R (R Z6905 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4364,(R (R (R Z7642 u24 24) u64 64) u88 88),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),Z5425,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2317 109),(R Z6216 u118 118),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3260,(R Z7060 u75 75),Z3260,Z3260⟩⟩,⟨⟨Z986,(R (R Z4699 u60 60) u124 124),Z7733,Z986⟩,⟨Z1755,Z5546,Z1755,Z1755⟩,⟨(R u49 Z2495 49),Z6512,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3503,Z7205,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R (R Z7361 u64 64) u75 75),(R u65 Z126 65)⟩,⟨Z1278,(R Z4887 u72 72),Z1278,Z1278⟩,⟨Z1954,Z5720,Z1954,Z1954⟩,⟨Z2742,(R Z6817 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z354,(R Z4048 u72 72),(R Z7565 u64 64),Z354⟩,⟨Z1424,Z5312,Z1424,Z1424⟩,⟨Z2179,Z5980,Z2179,Z2179⟩,⟨Z3012,(R (R Z6973 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4467,(R (R Z7661 u24 24) u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2334 45),(R Z6288 u75 75),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3319,Z7105,Z3319,Z3319⟩⟩,⟨⟨Z1017,(R Z4772 u72 72),Z7756,Z1017⟩,⟨Z1800,(R (R Z5584 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2518 113),Z6560,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3572,(R (R Z7230 u24 24) u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,Z7269,(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),(R Z4802 u72 72),(R Z7795 u64 64),(R u93 Z1070 93)⟩,⟨Z1830,Z5616,Z1830,Z1830⟩,⟨(R u113 Z2558 113),Z6620,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z3875,(R (R Z7489 u24 24) u88 88),Z194⟩,⟨Z1337,(R (R Z5219 u60 60) u124 124),Z1337,Z1337⟩,⟨(R u39 Z1999 39),Z5760,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2828,Z6845,Z2828,Z2828⟩⟩,⟨⟨(R u14 Z466 14),Z4258,(R Z7596 u64 64),(R u14 Z466 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5363,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2229,(R (R Z6054 u24 24) u88 88),Z2229,Z2229⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7003,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z926,Z4550,Z7688,Z926⟩,⟨(R u80 Z1638 80),Z5494,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2395 45),Z6436,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3397,Z7137,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R (R Z7313 u75 75) u108 108),(R u1 Z42 1)⟩,⟨(R (R Z1143 u88 88) u118 118),(R Z4828 u72 72),(R (R Z7824 u108 108) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1854,Z5658,Z1854,Z1854⟩,⟨(R u113 Z2605 113),Z6720,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u14 Z262 14),(R Z3991 u72 72),(R (R Z7508 u24 24) u88 88),(R u14 Z262 14)⟩,⟨Z1358,Z5253,Z1358,Z1358⟩,⟨Z2067,(R (R Z5799 u60 60) u124 124),Z2067,Z2067⟩,⟨Z2916,(R (R Z6868 u64 64) u108 108),Z2916,Z2916⟩⟩,⟨⟨(R Z536 u12 12),Z4322,Z7620,(R Z536 u12 12)⟩,⟨(R u93 Z1499 93),Z5388,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6166 u64 64),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3209 u118 118),Z7039,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z962,Z4656,(R Z7707 u118 118),Z962⟩,⟨Z1723,Z5523,Z1723,Z1723⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6478 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3463,(R Z7175 u75 75),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R (R (R (R Z7338 u24 24) u75 75) u88 88) u118 118),(R u1 Z89 1)⟩,⟨Z1191,(R Z4857 u72 72),Z1191,Z1191⟩,⟨(R u109 Z1906 109),(R (R Z5705 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2660 120),Z6795,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4023 u72 72),Z7533,(R u39 Z309 39)⟩,⟨Z1401,Z5284,Z1401,Z1401⟩,⟨Z2136,(R (R Z5851 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2989,(R (R (R Z6920 u24 24) u75 75) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4378,(R (R Z7646 u24 24) u88 88),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1533 93),Z5430,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2321 109),(R Z6240 u75 75),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3293,(R (R Z7083 u24 24) u88 88),Z3293,Z3293⟩⟩,⟨⟨Z992,Z4706,Z7738,Z992⟩,⟨Z1759,Z5553,Z1759,Z1759⟩,⟨(R u113 Z2506 113),Z6527,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3525,(R Z7210 u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3817,(R (R Z7365 u75 75) u118 118),Z141⟩,⟨(R u93 Z1292 93),(R (R (R Z4901 u60 60) u72 72) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1965,Z5732,Z1965,Z1965⟩,⟨(R Z2755 u56 56),(R (R Z6821 u24 24) u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4198,(R (R Z7570 u24 24) u88 88),(R (R Z374 u16 16) u24 24)⟩,⟨(R u76 Z1442 76),Z5322,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2183 u108 108),Z5988,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3021 u60 60),(R (R (R Z6977 u24 24) u88 88) u118 118),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4502 u60 60) u124 124),(R (R (R Z7667 u24 24) u88 88) u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),Z5459,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6360,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3325,(R (R Z7110 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1025,(R Z4783 u72 72),(R Z7767 u64 64),Z1025⟩,⟨(R Z1813 u103 103),Z5591,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2522,Z6572,Z2522,Z2522⟩,⟨Z3589,Z7238,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z7247 u64 64),(R u1 Z5 1)⟩,⟨(R Z1036 u88 88),(R Z4789 u72 72),Z7774,(R Z1036 u88 88)⟩,⟨Z1819,Z5599,Z1819,Z1819⟩,⟨(R u49 Z2527 49),Z6588,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3843,(R (R Z7376 u64 64) u75 75),(R Z163 u12 12)⟩,⟨Z1309,Z5196,Z1309,Z1309⟩,⟨(R Z1974 u118 118),(R (R Z5740 u60 60) u124 124),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u39 Z2801 39),Z6831,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z406,Z4216,(R (R (R Z7577 u24 24) u64 64) u88 88),Z406⟩,⟨(R u76 Z1451 76),(R (R Z5337 u60 60) u124 124),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R Z2188 u108 108),Z6000,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3042,Z6984,Z3042,Z3042⟩⟩,⟨⟨Z904,Z4527,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),Z904⟩,⟨(R u93 Z1593 93),Z5471,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2360 109),Z6396,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3337,(R (R Z7116 u24 24) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7275 u108 108),(R u65 Z29 65)⟩,⟨(R u93 Z1088 93),(R Z4811 u72 72),(R Z7800 u108 108),(R u93 Z1088 93)⟩,⟨Z1835,(R (R Z5635 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u49 Z2578 49),(R Z6640 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,Z7495,(R u65 Z227 65)⟩,⟨Z1346,Z5229,Z1346,Z1346⟩,⟨(R u39 Z2031 39),Z5774,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2874 120),(R Z6851 u118 118),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4275,(R Z7605 u108 108),(R u76 Z489 76)⟩,⟨(R u93 Z1488 93),Z5372,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2239 u75 75) u108 108),Z6066,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7013,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z931,(R (R Z4579 u60 60) u124 124),Z7693,Z931⟩,⟨(R Z1654 u88 88),Z5502,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2411 109),(R (R Z6456 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3427,Z7146,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3729,(R Z7322 u75 75),(R u65 Z63 65)⟩,⟨Z1148,(R Z4837 u72 72),(R Z7841 u64 64),Z1148⟩,⟨(R Z1865 u108 108),Z5674,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2616 113),Z6734,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z292,(R Z3999 u72 72),Z7513,Z292⟩,⟨Z1369,Z5261,Z1369,Z1369⟩,⟨Z2083,(R (R Z5808 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u113 Z2934 113),(R Z6875 u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z4342,(R (R Z7635 u24 24) u88 88),(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,⟨(R u29 Z1504 29),Z5403,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2304 45),(R (R Z6188 u24 24) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3235 u64 64),(R Z7048 u118 118),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z971,Z4671,(R Z7716 u108 108),Z971⟩,⟨Z1737,Z5533,Z1737,Z1737⟩,⟨(R u80 Z2471 80),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3489,(R (R Z7181 u75 75) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3769,(R Z7344 u75 75),(R u1 Z100 1)⟩,⟨(R Z1197 u88 88),(R Z4866 u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1936,Z5711,Z1936,Z1936⟩,⟨(R u120 Z2673 120),(R Z6805 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z343,(R (R (R Z4038 u60 60) u72 72) u124 124),(R (R Z7547 u108 108) u118 118),Z343⟩,⟨(R Z1410 u75 75),Z5301,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2151,(R (R Z5861 u60 60) u124 124),Z2151,Z2151⟩,⟨(R Z2994 u124 124),(R (R Z6947 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4412 u60 60) u124 124),(R (R (R Z7653 u24 24) u88 88) u108 108),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1555 29),Z5437,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2326 109),(R Z6256 u75 75),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u120 Z3304 120),Z7089,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z1003,(R (R Z4726 u60 60) u124 124),Z7745,Z1003⟩,⟨Z1765,(R (R Z5569 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2511 113),Z6540,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3538,(R Z7220 u108 108),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R Z7258 u108 108),(R u1 Z15 1)⟩,⟨(R Z1040 u88 88),(R Z4794 u72 72),(R Z7778 u108 108),(R Z1040 u88 88)⟩,⟨Z1823,Z5606,Z1823,Z1823⟩,⟨(R u49 Z2531 49),(R Z6600 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3854,(R (R Z7380 u75 75) u108 108),(R Z167 u12 12)⟩,⟨Z1322,(R (R Z5205 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u39 Z1983 39),Z5746,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u39 Z2807 39),Z6837,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4241 u60 60) u124 124),(R Z7581 u108 108),(R u1 Z420 1)⟩,⟨(R u29 Z1468 29),Z5347,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2198,Z6006,Z2198,Z2198⟩,⟨(R Z3046 u124 124),Z6992,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z908,(R (R Z4541 u60 60) u124 124),(R (R (R Z7679 u24 24) u88 88) u118 118),Z908⟩,⟨Z1606,(R (R Z5478 u60 60) u124 124),Z1606,Z1606⟩,⟨Z2382,Z6406,Z2382,Z2382⟩,⟨Z3352,(R Z7121 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3675,(R Z7282 u64 64),Z35⟩,⟨Z1105,(R Z4817 u72 72),(R Z7816 u64 64),Z1105⟩,⟨Z1839,Z5645,Z1839,Z1839⟩,⟨(R u49 Z2588 49),(R Z6656 u118 118),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z3884,(R (R Z7501 u24 24) u88 88),Z244⟩,⟨Z1351,Z5234,Z1351,Z1351⟩,⟨(R u39 Z2037 39),(R (R Z5780 u60 60) u124 124),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 (R (R Z2889 u88 88) u118 118) 120),(R Z6858 u118 118),(R u120 (R (R Z2889 u88 88) u118 118) 120),(R u120 (R (R Z2889 u88 88) u118 118) 120)⟩⟩,⟨⟨Z505,Z4292,(R Z7612 u108 108),Z505⟩,⟨(R u93 Z1492 93),Z5377,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2244,(R Z6076 u108 108),Z2244,Z2244⟩,⟨(R Z3182 u64 64),(R (R Z7017 u108 108) u118 118),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z936,Z4596,Z7699,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5510,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2424 109),(R (R Z6464 u24 24) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3452,(R (R Z7153 u108 108) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R (R Z7327 u75 75) u118 118),(R u65 Z67 65)⟩,⟨(R Z1169 u24 24),(R Z4842 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1869 u108 108),Z5688,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2644,Z6742,Z2644,Z2644⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4008 u72 72),Z7519,(R (R Z297 u72 72) u78 78)⟩,⟨Z1380,Z5266,Z1380,Z1380⟩,⟨Z2107,(R (R Z5815 u60 60) u124 124),Z2107,Z2107⟩,⟨Z2952,(R (R Z6889 u24 24) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4358 u60 60) u124 124),(R (R Z7639 u24 24) u88 88),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5411,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2314 109),Z6204,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3246,(R (R (R Z7056 u24 24) u75 75) u88 88),Z3246,Z3246⟩⟩,⟨⟨Z983,(R (R Z4684 u60 60) u124 124),(R Z7722 u64 64),Z983⟩,⟨Z1752,(R (R Z5539 u60 60) u124 124),Z1752,Z1752⟩,⟨(R Z2482 u108 108),(R Z6506 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3496,Z7202,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R Z7351 u75 75),(R u65 Z115 65)⟩,⟨Z1254,(R Z4874 u72 72),Z1254,Z1254⟩,⟨Z1946,Z5716,Z1946,Z1946⟩,⟨(R u113 Z2719 113),Z6812,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4043 u72 72),(R Z7552 u118 118),(R (R Z350 u72 72) u103 103)⟩,⟨Z1414,Z5306,Z1414,Z1414⟩,⟨Z2159,(R (R Z5872 u60 60) u124 124),Z2159,Z2159⟩,⟨(R Z2998 u124 124),Z6963,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z830,Z4452,(R (R Z7658 u24 24) u88 88),Z830⟩,⟨(R u29 Z1565 29),Z5442,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2331 45),(R Z6272 u75 75),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3313 u124 124),Z7096,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4768 u72 72),(R Z7751 u108 108),(R Z1010 u24 24)⟩,⟨(R u39 Z1783 39),(R (R Z5578 u60 60) u124 124),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2515 113),Z6548,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3559,(R (R Z7227 u24 24) u88 88),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7265 u108 108),(R u65 Z21 65)⟩,⟨(R u29 Z1050 29),(R Z4799 u72 72),(R Z7786 u64 64),(R u29 Z1050 29)⟩,⟨Z1827,Z5612,Z1827,Z1827⟩,⟨(R u113 Z2552 113),Z6606,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3868,(R Z7385 u75 75),(R u76 Z182 76)⟩,⟨Z1329,Z5215,Z1329,Z1329⟩,⟨(R u39 Z1993 39),Z5754,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 Z2818 120),(R Z6841 u108 108),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z455 u75 75),Z4252,Z7591,(R Z455 u75 75)⟩,⟨(R u29 Z1476 29),Z5356,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2205,Z6020,Z2205,Z2205⟩,⟨(R Z3050 u124 124),(R Z7000 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z923,Z4546,(R (R Z7685 u24 24) u88 88),Z923⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5489,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2386 45),(R Z6424 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3392,(R Z7130 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R (R (R Z7308 u24 24) u75 75) u88 88),(R u1 Z39 1)⟩,⟨Z1127,(R Z4825 u72 72),(R Z7820 u108 108),Z1127⟩,⟨Z1848,Z5652,Z1848,Z1848⟩,⟨(R u113 Z2602 113),Z6692,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z3963 u60 60) u124 124),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u14 Z256 14)⟩,⟨Z1355,Z5245,Z1355,Z1355⟩,⟨Z2045,(R (R Z5787 u60 60) u124 124),Z2045,Z2045⟩,⟨(R u49 Z2895 49),(R Z6863 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z531,Z4314,(R (R Z7617 u64 64) u108 108),Z531⟩,⟨(R u93 Z1496 93),Z5383,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2264 u12 12),(R (R Z6124 u24 24) u88 88),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3206 u118 118),(R Z7026 u64 64),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z958,Z4614,(R Z7704 u64 64),Z958⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5520,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2456 u64 64),(R (R Z6472 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3458,Z7160,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R (R (R Z7335 u24 24) u75 75) u88 88),(R u65 Z71 65)⟩,⟨Z1186,(R Z4850 u72 72),Z1186,Z1186⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z5699 u60 60) u124 124),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2652 u60 60),(R (R Z6774 u75 75) u118 118),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u39 Z304 39),(R Z4015 u72 72),Z7527,(R u39 Z304 39)⟩,⟨Z1388,Z5280,Z1388,Z1388⟩,⟨(R u109 Z2121 109),Z5845,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2978,Z6909,Z2978,Z2978⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4366,(R (R Z7643 u24 24) u88 88),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1528 93),Z5426,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2318 109),Z6220,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3261,(R (R Z7061 u75 75) u108 108),Z3261,Z3261⟩⟩,⟨⟨Z988,(R (R Z4700 u60 60) u124 124),(R Z7734 u108 108),Z988⟩,⟨Z1756,(R (R Z5548 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2496 49),(R Z6516 u118 118),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3505,Z7206,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R Z7362 u75 75),(R u65 Z127 65)⟩,⟨(R u93 Z1281 93),(R Z4888 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1957,(R (R Z5722 u60 60) u124 124),Z1957,Z1957⟩,⟨Z2743,(R (R Z6818 u24 24) u88 88),Z2743,Z2743⟩⟩,⟨⟨Z357,Z4192,(R (R Z7567 u24 24) u88 88),Z357⟩,⟨(R (R Z1437 u12 12) u60 60),Z5316,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2180,(R (R Z5982 u24 24) u88 88),Z2180,Z2180⟩,⟨Z3016,(R (R Z6974 u24 24) u88 88),Z3016,Z3016⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4492,(R (R (R Z7662 u24 24) u88 88) u118 118),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1569 29),Z5455,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2335 45),Z6352,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3320,(R (R Z7107 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z1018,(R Z4775 u72 72),(R Z7758 u64 64),Z1018⟩,⟨Z1801,(R (R Z5585 u60 60) u124 124),Z1801,Z1801⟩,⟨(R u113 Z2519 113),(R Z6566 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3575,(R (R (R Z7231 u24 24) u88 88) u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R Z7271 u64 64),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),(R Z4803 u72 72),(R Z7796 u64 64),(R u93 Z1076 93)⟩,⟨Z1831,Z5620,Z1831,Z1831⟩,⟨(R Z2574 u118 118),Z6624,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,Z7490,(R u1 Z195 1)⟩,⟨Z1341,Z5220,Z1341,Z1341⟩,⟨(R u39 Z2001 39),Z5769,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2831,(R Z6847 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u14 Z476 14),Z4260,(R Z7598 u108 108),(R u14 Z476 14)⟩,⟨(R u93 Z1484 93),Z5364,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2232,(R (R Z6055 u24 24) u88 88),Z2232,Z2232⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7007,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z927,Z4551,Z7689,Z927⟩,⟨(R u80 Z1642 80),(R (R Z5496 u60 60) u124 124),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6444,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3413,(R Z7138 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R Z7314 u75 75),(R u1 Z43 1)⟩,⟨(R (R Z1144 u88 88) u118 118),(R Z4829 u72 72),(R (R (R Z7826 u64 64) u108 108) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1856,(R (R Z5660 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z6722,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z263,(R Z3992 u72 72),(R (R Z7509 u24 24) u88 88),Z263⟩,⟨Z1359,(R (R Z5255 u60 60) u124 124),Z1359,Z1359⟩,⟨(R u120 Z2068 120),Z5800,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2921 113),(R Z6869 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z537 u12 12),Z4326,(R Z7622 u64 64),(R Z537 u12 12)⟩,⟨Z1500,Z5397,Z1500,Z1500⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6168 u64 64),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3211,(R (R Z7041 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z967,(R (R Z4662 u60 60) u124 124),(R Z7711 u64 64),Z967⟩,⟨Z1733,Z5526,Z1733,Z1733⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6480 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3464,(R (R (R Z7176 u24 24) u75 75) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R (R (R Z7339 u24 24) u75 75) u88 88),(R u1 Z90 1)⟩,⟨Z1192,(R Z4858 u72 72),Z1192,Z1192⟩,⟨(R u109 Z1917 109),(R (R Z5706 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2661 120),(R Z6799 u108 108),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4024 u72 72),Z7536,(R u39 Z310 39)⟩,⟨Z1404,Z5293,Z1404,Z1404⟩,⟨Z2140,Z5852,Z2140,Z2140⟩,⟨Z2990,(R Z6922 u75 75),Z2990,Z2990⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4384,(R (R Z7648 u24 24) u88 88),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1535 93),Z5432,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2322 109),(R Z6244 u75 75),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3294,Z7084,Z3294,Z3294⟩⟩,⟨⟨Z993,Z4708,(R Z7740 u64 64),Z993⟩,⟨Z1760,Z5554,Z1760,Z1760⟩,⟨(R u113 Z2507 113),Z6528,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3527,(R (R Z7215 u24 24) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z147,Z3818,(R Z7367 u75 75),Z147⟩,⟨(R u93 Z1293 93),(R (R (R Z4902 u60 60) u72 72) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1968,Z5733,Z1968,Z1968⟩,⟨(R Z2757 u56 56),(R (R (R Z6822 u24 24) u88 88) u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z375 u16 16),Z4200,(R (R (R Z7571 u24 24) u88 88) u108 108),(R Z375 u16 16)⟩,⟨Z1444,(R (R Z5324 u60 60) u124 124),Z1444,Z1444⟩,⟨(R Z2184 u108 108),Z5990,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3023 u60 60),(R (R Z6978 u24 24) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4504 u60 60) u124 124),(R (R (R (R Z7668 u24 24) u88 88) u108 108) u118 118),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6366,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3327,(R (R (R Z7111 u24 24) u88 88) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z1029,(R Z4785 u72 72),(R Z7769 u108 108),Z1029⟩,⟨(R Z1814 u103 103),Z5592,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2523 49),(R Z6574 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3591,Z7239,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,Z7249,(R u1 Z7 1)⟩,⟨(R Z1037 u88 88),(R Z4790 u72 72),(R Z7775 u64 64),(R Z1037 u88 88)⟩,⟨Z1820,Z5602,Z1820,Z1820⟩,⟨(R u49 Z2528 49),Z6592,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z164,Z3845,(R (R Z7377 u75 75) u108 108),Z164⟩,⟨Z1315,Z5197,Z1315,Z1315⟩,⟨(R Z1975 u118 118),Z5742,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2802,(R Z6832 u108 108),Z2802,Z2802⟩⟩,⟨⟨(R u1 Z408 1),Z4220,Z7578,(R u1 Z408 1)⟩,⟨(R u76 Z1453 76),Z5339,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2189,(R Z6002 u108 108),Z2189,Z2189⟩,⟨Z3043,(R Z6987 u118 118),Z3043,Z3043⟩⟩,⟨⟨Z905,Z4531,(R (R (R Z7673 u24 24) u88 88) u118 118),Z905⟩,⟨(R u93 Z1594 93),Z5474,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2361 109),(R (R Z6402 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3339,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R (R Z7277 u64 64) u108 108),(R u65 Z30 65)⟩,⟨Z1091,(R Z4812 u72 72),(R Z7801 u108 108),Z1091⟩,⟨Z1836,(R (R Z5640 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u49 Z2579 49),(R Z6648 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R Z7496 u118 118),(R u65 Z232 65)⟩,⟨Z1347,Z5230,Z1347,Z1347⟩,⟨(R u39 Z2032 39),(R (R Z5776 u60 60) u124 124),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2883 120),(R Z6855 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u76 Z499 76),Z4276,Z7606,(R u76 Z499 76)⟩,⟨(R u93 Z1489 93),Z5373,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2240 u75 75) u108 108),Z6070,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7014,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z932,(R (R Z4580 u60 60) u124 124),Z7695,Z932⟩,⟨Z1659,(R (R Z5506 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u109 Z2412 109),(R (R Z6458 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3428,Z7150,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3730,(R Z7323 u75 75),(R u65 Z64 65)⟩,⟨Z1161,(R Z4838 u72 72),(R Z7842 u64 64),Z1161⟩,⟨(R Z1866 u108 108),Z5675,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2617 113),Z6735,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4000 u72 72),(R Z7515 u108 108),(R (R Z294 u72 72) u78 78)⟩,⟨Z1370,Z5262,Z1370,Z1370⟩,⟨(R u45 Z2084 45),Z5809,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),(R (R Z6877 u64 64) u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4343,(R (R (R Z7636 u24 24) u88 88) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5405 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2306 45),Z6192,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3237,Z7050,Z3237,Z3237⟩⟩,⟨⟨Z979,Z4672,(R (R Z7717 u64 64) u108 108),Z979⟩,⟨Z1749,Z5535,Z1749,Z1749⟩,⟨(R u80 Z2476 80),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3491,(R Z7182 u75 75),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R (R Z7346 u75 75) u108 108),(R u1 Z102 1)⟩,⟨(R Z1198 u88 88),(R Z4867 u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1937,Z5712,Z1937,Z1937⟩,⟨(R Z2678 u124 124),(R (R Z6806 u24 24) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4039 u60 60) u72 72) u124 124),(R Z7549 u108 108),(R Z347 u72 72)⟩,⟨(R Z1411 u75 75),Z5302,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2152,(R (R Z5866 u60 60) u124 124),Z2152,Z2152⟩,⟨(R Z2995 u124 124),Z6949,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4416,(R (R Z7654 u24 24) u88 88),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1556 29),Z5438,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2328 109),(R Z6260 u75 75),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u120 Z3305 120),Z7091,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z1004,(R (R Z4727 u60 60) u124 124),(R Z7747 u64 64),Z1004⟩,⟨(R u39 Z1770 39),Z5571,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2512 113),(R Z6542 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3540,Z7221,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,Z7259,(R u1 Z18 1)⟩,⟨(R Z1041 u88 88),(R (R (R Z4796 u60 60) u72 72) u124 124),(R Z7779 u108 108),(R Z1041 u88 88)⟩,⟨Z1824,Z5607,Z1824,Z1824⟩,⟨(R u49 Z2532 49),(R Z6602 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3857,(R (R Z7381 u75 75) u108 108),(R u76 Z175 76)⟩,⟨Z1323,Z5207,Z1323,Z1323⟩,⟨(R u39 Z1984 39),(R (R Z5750 u60 60) u124 124),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2809 u56 56),(R Z6838 u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4242 u60 60) u124 124),Z7582,(R u65 Z440 65)⟩,⟨(R u29 Z1470 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2199,Z6008,Z2199,Z2199⟩,⟨(R Z3047 u124 124),Z6993,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z920,(R (R Z4542 u60 60) u124 124),(R (R (R Z7680 u24 24) u88 88) u118 118),Z920⟩,⟨(R (R Z1627 u16 16) u24 24),Z5479,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2383 45),Z6408,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3355,Z7126,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R Z7284 u118 118),(R u1 Z36 1)⟩,⟨Z1114,(R Z4819 u72 72),(R Z7817 u64 64),Z1114⟩,⟨Z1840,Z5646,Z1840,Z1840⟩,⟨(R u49 Z2589 49),Z6660,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z3885,(R (R Z7502 u24 24) u88 88),Z247⟩,⟨Z1352,Z5235,Z1352,Z1352⟩,⟨(R u39 Z2039 39),Z5781,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 (R (R Z2890 u88 88) u118 118) 120),Z6860,(R u120 (R (R Z2890 u88 88) u118 118) 120),(R u120 (R (R Z2890 u88 88) u118 118) 120)⟩⟩,⟨⟨(R Z510 u78 78),Z4294,(R (R Z7613 u108 108) u118 118),(R Z510 u78 78)⟩,⟨(R u93 Z1493 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2247,Z6078,Z2247,Z2247⟩,⟨Z3183,(R Z7019 u108 108),Z3183,Z3183⟩⟩,⟨⟨Z941,(R (R Z4610 u60 60) u124 124),(R Z7700 u118 118),Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5516,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,(R (R (R Z6466 u24 24) u88 88) u108 108),Z2435,Z2435⟩,⟨Z3454,(R Z7154 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R (R (R Z7332 u24 24) u75 75) u88 88),(R u65 Z68 65)⟩,⟨(R Z1171 u24 24),(R (R (R Z4846 u60 60) u72 72) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1870 u108 108),(R (R Z5690 u60 60) u124 124),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6743 u118 118),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4010 u72 72),Z7520,(R (R Z299 u72 72) u78 78)⟩,⟨Z1381,Z5267,Z1381,Z1381⟩,⟨(R u109 Z2110 109),Z5816,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2963,Z6890,Z2963,Z2963⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4360 u60 60) u124 124),(R (R Z7640 u24 24) u88 88),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5415 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2315 109),(R Z6208 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3258,(R Z7057 u75 75),Z3258,Z3258⟩⟩,⟨⟨Z984,Z4692,(R Z7731 u64 64),Z984⟩,⟨Z1753,Z5540,Z1753,Z1753⟩,⟨(R u49 Z2490 49),(R Z6508 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3498,(R (R Z7203 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3797,(R (R Z7352 u64 64) u75 75),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),(R Z4875 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1948,Z5718,Z1948,Z1948⟩,⟨(R u113 Z2720 113),(R Z6813 u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4044 u72 72),Z7554,(R (R Z351 u72 72) u103 103)⟩,⟨Z1415,(R (R Z5310 u60 60) u124 124),Z1415,Z1415⟩,⟨Z2170,Z5964,Z2170,Z2170⟩,⟨Z2999,(R Z6964 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4457 u60 60) u124 124),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),Z5445,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2332 45),(R Z6284 u75 75),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3317,(R Z7100 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4769 u72 72),(R (R Z7753 u64 64) u108 108),(R Z1011 u24 24)⟩,⟨Z1789,Z5579,Z1789,Z1789⟩,⟨(R u113 Z2516 113),(R Z6552 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,(R (R Z7228 u24 24) u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,Z7266,(R u65 Z22 65)⟩,⟨(R u29 Z1057 29),(R Z4800 u72 72),(R (R Z7790 u64 64) u118 118),(R u29 Z1057 29)⟩,⟨Z1828,(R (R Z5614 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2556 113),Z6608,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3873,(R Z7395 u75 75),(R u76 Z187 76)⟩,⟨Z1330,Z5216,Z1330,Z1330⟩,⟨(R u39 Z1996 39),(R (R Z5758 u60 60) u124 124),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2820 120),Z6842,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z459,Z4254,(R Z7592 u118 118),Z459⟩,⟨(R u29 Z1477 29),Z5358,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2209,Z6024,Z2209,Z2209⟩,⟨Z3051,Z7001,Z3051,Z3051⟩⟩,⟨⟨Z924,Z4547,(R (R (R Z7686 u24 24) u64 64) u88 88),Z924⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5491 u60 60) u124 124),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6426,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3393,Z7131,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R Z7310 u75 75),(R u1 Z40 1)⟩,⟨Z1138,(R Z4826 u72 72),(R (R Z7822 u64 64) u108 108),Z1138⟩,⟨Z1850,Z5654,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z6696,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u14 Z258 14),(R Z3984 u72 72),(R (R Z7506 u24 24) u88 88),(R u14 Z258 14)⟩,⟨Z1356,Z5246,Z1356,Z1356⟩,⟨Z2048,Z5788,Z2048,Z2048⟩,⟨(R u49 Z2902 49),(R (R Z6864 u108 108) u118 118),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z534 u12 12),Z4316,(R Z7618 u118 118),(R Z534 u12 12)⟩,⟨(R u93 Z1497 93),Z5385,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6138,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3207,(R Z7035 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z959,Z4619,(R Z7705 u108 108),Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5521,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2457 u16 16),(R (R (R Z6474 u24 24) u88 88) u118 118),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3460,(R Z7171 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z87,Z3759,(R (R (R (R Z7336 u24 24) u75 75) u88 88) u108 108),Z87⟩,⟨Z1187,(R Z4852 u72 72),Z1187,Z1187⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5700,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6793,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z305,(R Z4016 u72 72),(R Z7530 u64 64),Z305⟩,⟨Z1390,(R (R Z5282 u60 60) u124 124),Z1390,Z1390⟩,⟨(R u109 Z2122 109),Z5846,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2979,(R Z6910 u108 108),Z2979,Z2979⟩⟩,⟨⟨Z724,Z4368,(R (R Z7644 u24 24) u88 88),Z724⟩,⟨(R u93 Z1530 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2319 109),Z6224,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,(R Z7066 u75 75),Z3263,Z3263⟩⟩,⟨⟨Z989,Z4702,Z7735,Z989⟩,⟨Z1757,Z5550,Z1757,Z1757⟩,⟨(R u49 Z2498 49),Z6520,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3506,(R Z7208 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R (R Z7363 u75 75) u108 108),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1961,Z5723,Z1961,Z1961⟩,⟨Z2751,(R (R Z6819 u24 24) u88 88),Z2751,Z2751⟩⟩,⟨⟨Z360,Z4194,(R (R Z7568 u24 24) u88 88),Z360⟩,⟨Z1440,Z5317,Z1440,Z1440⟩,⟨Z2181,(R (R Z5984 u24 24) u88 88),Z2181,Z2181⟩,⟨Z3017,(R (R (R Z6975 u24 24) u88 88) u108 108),Z3017,Z3017⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4494,(R (R Z7664 u24 24) u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z5457,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6354 u24 24) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3323,(R (R Z7108 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z1019,(R (R (R Z4781 u60 60) u72 72) u124 124),(R Z7760 u118 118),Z1019⟩,⟨Z1811,Z5588,Z1811,Z1811⟩,⟨(R u113 Z2520 113),(R Z6568 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3581,(R (R Z7235 u24 24) u88 88),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R Z7272 u108 108),(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),(R Z4804 u72 72),(R Z7797 u108 108),(R u93 Z1077 93)⟩,⟨Z1832,(R (R Z5622 u60 60) u124 124),Z1832,Z1832⟩,⟨Z2575,(R Z6630 u108 108),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z200 1),Z3877,Z7491,(R u1 Z200 1)⟩,⟨Z1342,Z5221,Z1342,Z1342⟩,⟨(R u39 Z2002 39),(R (R Z5771 u60 60) u124 124),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2839 u103 103),Z6848,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u14 Z478 14),Z4262,Z7599,(R u14 Z478 14)⟩,⟨(R u93 Z1485 93),Z5368,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2236 u108 108),(R (R Z6056 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7009 u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z928,Z4556,(R Z7690 u108 108),Z928⟩,⟨(R u80 Z1644 80),Z5498,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6450 u24 24) u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3417,Z7139,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R Z7317 u75 75),(R u1 Z44 1)⟩,⟨(R (R Z1145 u88 88) u118 118),(R Z4831 u72 72),(R Z7830 u108 108),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1857,Z5662,Z1857,Z1857⟩,⟨(R u113 Z2613 113),Z6723,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u14 Z265 14),(R Z3994 u72 72),(R (R Z7510 u24 24) u88 88),(R u14 Z265 14)⟩,⟨Z1360,Z5256,Z1360,Z1360⟩,⟨(R u120 Z2070 120),Z5801,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2927 113),Z6871,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4332,(R Z7632 u64 64),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1501 29),Z5398,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2297 45),Z6180,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3232 u64 64),Z7044,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z968,(R (R Z4663 u60 60) u124 124),(R Z7712 u108 108),Z968⟩,⟨Z1734,Z5527,Z1734,Z1734⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6484 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3465,(R Z7178 u75 75),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R (R (R Z7341 u24 24) u75 75) u88 88),(R u1 Z91 1)⟩,⟨Z1193,(R Z4859 u72 72),Z1193,Z1193⟩,⟨(R Z1920 u103 103),Z5707,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2666 120),Z6800,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4030 u72 72),Z7537,(R u39 Z315 39)⟩,⟨(R Z1407 u75 75),(R (R Z5295 u60 60) u124 124),(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2145,(R (R Z5854 u60 60) u124 124),Z2145,Z2145⟩,⟨Z2991,(R Z6923 u75 75),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z758 80),Z4402,(R (R Z7649 u24 24) u88 88),(R u80 Z758 80)⟩,⟨(R Z1552 u78 78),Z5433,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2323 109),(R (R (R Z6246 u24 24) u75 75) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u120 Z3298 120),Z7085,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z997,(R (R Z4722 u60 60) u124 124),(R Z7741 u108 108),Z997⟩,⟨Z1761,(R (R Z5556 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u113 Z2508 113),Z6534,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3528,Z7217,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z148,Z3823,(R (R Z7369 u64 64) u75 75),Z148⟩,⟨(R u93 Z1299 93),(R Z4903 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z1971 u118 118),(R (R Z5735 u60 60) u124 124),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2758 u56 56),(R (R Z6823 u24 24) u88 88),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4206,(R (R Z7572 u24 24) u88 88),(R (R Z377 u16 16) u24 24)⟩,⟨(R u76 Z1445 76),Z5325,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R Z2185 u108 108),Z5992,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3037,(R (R Z6979 u24 24) u88 88),Z3037,Z3037⟩⟩,⟨⟨Z883,Z4516,(R (R (R Z7669 u24 24) u88 88) u108 108),Z883⟩,⟨(R u93 Z1590 93),Z5462,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2356 109),Z6368,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3328,(R (R Z7112 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z1030,(R Z4786 u72 72),Z7770,Z1030⟩,⟨Z1815,Z5593,Z1815,Z1815⟩,⟨(R u49 Z2524 49),(R Z6576 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3595,Z7240,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3616,Z7254,(R u1 Z9 1)⟩,⟨(R Z1038 u88 88),(R Z4792 u72 72),(R Z7776 u108 108),(R Z1038 u88 88)⟩,⟨Z1821,Z5603,Z1821,Z1821⟩,⟨(R u49 Z2529 49),Z6596,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3847,(R (R (R Z7378 u75 75) u108 108) u118 118),(R Z165 u12 12)⟩,⟨Z1317,Z5202,Z1317,Z1317⟩,⟨(R Z1976 u118 118),(R (R Z5744 u60 60) u124 124),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u39 Z2804 39),Z6833,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u1 Z414 1),Z4234,Z7579,(R u1 Z414 1)⟩,⟨(R u76 Z1456 76),Z5342,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2192,(R Z6003 u108 108),Z2192,Z2192⟩,⟨Z3044,Z6990,Z3044,Z3044⟩⟩,⟨⟨Z906,Z4534,(R (R Z7675 u24 24) u88 88),Z906⟩,⟨(R u93 Z1595 93),Z5475,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2363 109),(R (R Z6403 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3341,Z7118,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R Z7278 u118 118),(R u65 Z32 65)⟩,⟨Z1095,(R Z4814 u72 72),(R (R Z7802 u64 64) u108 108),Z1095⟩,⟨Z1837,Z5642,Z1837,Z1837⟩,⟨(R u49 Z2586 49),(R (R Z6650 u64 64) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3882,Z7498,(R u65 Z233 65)⟩,⟨Z1348,(R (R Z5232 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u39 Z2034 39),Z5777,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 (R Z2887 u118 118) 120),(R Z6856 u108 108),(R u120 (R Z2887 u118 118) 120),(R u120 (R Z2887 u118 118) 120)⟩⟩,⟨⟨(R u76 Z500 76),Z4278,(R Z7607 u118 118),(R u76 Z500 76)⟩,⟨(R u93 Z1490 93),Z5375,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2241 u75 75),Z6072,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3158,(R Z7015 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z933,Z4584,(R Z7696 u64 64),Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5507 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2420 109),(R (R Z6460 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3430,(R Z7151 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3732,(R (R Z7325 u75 75) u108 108),(R u65 Z65 65)⟩,⟨Z1164,(R Z4839 u72 72),(R Z7852 u64 64),Z1164⟩,⟨Z1867,(R (R Z5677 u60 60) u124 124),Z1867,Z1867⟩,⟨Z2626,(R (R Z6736 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4006 u72 72),Z7516,(R (R Z295 u72 72) u78 78)⟩,⟨Z1374,Z5263,Z1374,Z1374⟩,⟨(R u45 Z2095 45),Z5810,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2942,(R Z6882 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4350,(R (R Z7637 u24 24) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5409 u60 60) u124 124),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6196,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3242,(R Z7054 u75 75),Z3242,Z3242⟩⟩,⟨⟨Z980,(R (R Z4682 u60 60) u124 124),(R Z7718 u118 118),Z980⟩,⟨Z1750,Z5536,Z1750,Z1750⟩,⟨(R u80 Z2477 80),Z6496,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3493,(R (R Z7183 u75 75) u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R Z7347 u75 75),(R u1 Z103 1)⟩,⟨(R Z1199 u88 88),(R Z4871 u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1940,(R (R Z5714 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u49 Z2682 49),Z6807,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4040 u60 60) u72 72) u124 124),(R Z7550 u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1412 u75 75),(R (R Z5304 u60 60) u124 124),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2156,(R (R Z5867 u60 60) u124 124),Z2156,Z2156⟩,⟨(R Z2996 u124 124),(R (R Z6959 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4432,(R (R (R Z7655 u24 24) u88 88) u118 118),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1557 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2329,(R (R Z6266 u75 75) u108 108),Z2329,Z2329⟩,⟨Z3306,Z7093,Z3306,Z3306⟩⟩,⟨⟨Z1005,(R (R Z4728 u60 60) u124 124),(R Z7748 u108 108),Z1005⟩,⟨(R u39 Z1772 39),(R (R Z5574 u60 60) u124 124),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2513 113),(R Z6544 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3542,(R Z7222 u118 118),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7262,(R u65 Z19 65)⟩,⟨Z1042,(R Z4797 u72 72),(R (R Z7781 u64 64) u108 108),Z1042⟩,⟨Z1825,Z5610,Z1825,Z1825⟩,⟨(R u113 Z2550 113),(R Z6603 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3861,(R (R (R Z7382 u64 64) u75 75) u108 108),(R u76 Z176 76)⟩,⟨Z1327,Z5209,Z1327,Z1327⟩,⟨(R u39 Z1987 39),(R (R Z5751 u60 60) u124 124),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2815 120),Z6839,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4243 u60 60) u124 124),Z7585,(R u65 Z441 65)⟩,⟨(R u29 Z1472 29),Z5352,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2203,(R Z6012 u118 118),Z2203,Z2203⟩,⟨(R Z3048 u124 124),(R Z6994 u108 108),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z921,(R (R Z4543 u60 60) u124 124),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u118 118),Z921⟩,⟨(R (R Z1628 u24 24) u64 64),Z5480,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6412,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3357,(R Z7127 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3682,(R Z7291 u64 64),(R u1 Z37 1)⟩,⟨(R Z1116 u24 24),(R (R (R Z4823 u60 60) u72 72) u124 124),(R (R Z7818 u108 108) u118 118),(R Z1116 u24 24)⟩,⟨Z1845,(R (R Z5650 u60 60) u124 124),Z1845,Z1845⟩,⟨(R u49 Z2590 49),Z6664,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3886,(R (R Z7503 u24 24) u88 88),(R u14 Z249 14)⟩,⟨Z1353,Z5242,Z1353,Z1353⟩,⟨Z2041,Z5782,Z2041,Z2041⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6861,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z529,(R (R Z4302 u60 60) u124 124),(R Z7614 u108 108),Z529⟩,⟨(R u93 Z1494 93),Z5380,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2253,(R Z6098 u64 64),Z2253,Z2253⟩,⟨Z3197,(R Z7020 u108 108),Z3197,Z3197⟩⟩,⟨⟨Z953,(R (R Z4611 u60 60) u124 124),Z7702,Z953⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5518 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2440,(R (R (R Z6468 u24 24) u88 88) u108 108),Z2440,Z2440⟩,⟨Z3455,(R Z7155 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,(R (R (R Z7333 u24 24) u75 75) u88 88),(R u65 Z69 65)⟩,⟨(R Z1172 u24 24),(R Z4848 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1871,Z5691,Z1871,Z1871⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6747 u64 64),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z300,(R Z4012 u72 72),(R Z7521 u64 64),Z300⟩,⟨Z1382,(R (R Z5274 u60 60) u124 124),Z1382,Z1382⟩,⟨(R u109 Z2115 109),Z5841,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,(R Z6900 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4362,(R (R Z7641 u24 24) u88 88),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5416 u60 60) u124 124),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2316 109),Z6212,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3259,(R Z7059 u75 75),Z3259,Z3259⟩⟩,⟨⟨Z985,(R (R Z4698 u60 60) u124 124),(R Z7732 u64 64),Z985⟩,⟨Z1754,Z5545,Z1754,Z1754⟩,⟨(R u49 Z2491 49),Z6510,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3500,Z7204,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R (R Z7357 u75 75) u118 118),(R u65 Z118 65)⟩,⟨(R u29 Z1267 29),(R (R (R Z4886 u60 60) u72 72) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1951,Z5719,Z1951,Z1951⟩,⟨(R Z2731 u118 118),Z6815,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4047 u72 72),(R Z7556 u64 64),(R Z352 u103 103)⟩,⟨Z1418,(R (R Z5311 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2171,Z5978,Z2171,Z2171⟩,⟨Z3011,(R (R Z6971 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4458 u60 60) u124 124),(R (R (R Z7660 u24 24) u88 88) u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),Z5449,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6286 u75 75),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3318,Z7101,Z3318,Z3318⟩⟩,⟨⟨(R Z1014 u24 24),(R Z4771 u72 72),(R Z7754 u118 118),(R Z1014 u24 24)⟩,⟨Z1799,Z5580,Z1799,Z1799⟩,⟨(R u113 Z2517 113),Z6556,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3566,(R (R Z7229 u24 24) u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7267 u118 118),(R u65 Z23 65)⟩,⟨Z1065,(R Z4801 u72 72),Z7794,Z1065⟩,⟨Z1829,Z5615,Z1829,Z1829⟩,⟨(R u113 Z2557 113),Z6616,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3874,(R (R Z7396 u64 64) u75 75),(R Z190 u72 72)⟩,⟨Z1335,Z5217,Z1335,Z1335⟩,⟨(R u39 Z1998 39),Z5759,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2822 120),(R Z6843 u118 118),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u14 Z465 14),Z4256,Z7594,(R u14 Z465 14)⟩,⟨(R u29 Z1481 29),(R (R Z5360 u60 60) u124 124),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2210,(R Z6028 u64 64),Z2210,Z2210⟩,⟨Z3105,(R Z7002 u108 108),Z3105,Z3105⟩⟩,⟨⟨Z925,Z4548,(R (R (R Z7687 u24 24) u64 64) u88 88),Z925⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5493,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2394 45),(R Z6432 u118 118),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3395,Z7134,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3704,(R Z7311 u75 75),(R u1 Z41 1)⟩,⟨(R Z1142 u88 88),(R Z4827 u72 72),(R (R Z7823 u108 108) u118 118),(R Z1142 u88 88)⟩,⟨Z1851,Z5656,Z1851,Z1851⟩,⟨(R u113 Z2604 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u14 Z261 14),(R Z3990 u72 72),(R (R (R Z7507 u24 24) u88 88) u118 118),(R u14 Z261 14)⟩,⟨Z1357,Z5252,Z1357,Z1357⟩,⟨(R Z2056 u56 56),Z5797,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u49 Z2908 49),(R Z6866 u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z535 u12 12),Z4318,Z7619,(R Z535 u12 12)⟩,⟨(R u93 Z1498 93),(R (R Z5387 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6154,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3208 u118 118),(R Z7036 u64 64),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z960,Z4620,Z7706,Z960⟩,⟨Z1712,Z5522,Z1712,Z1712⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6476 u24 24) u88 88) u118 118),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3462,(R Z7174 u75 75),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3761,(R (R (R Z7337 u24 24) u75 75) u88 88),Z88⟩,⟨Z1190,(R (R (R Z4856 u60 60) u72 72) u124 124),Z1190,Z1190⟩,⟨(R u109 Z1905 109),Z5701,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6794 u24 24) u88 88),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z308,(R Z4022 u72 72),(R Z7532 u108 108),Z308⟩,⟨Z1395,Z5283,Z1395,Z1395⟩,⟨(R u109 Z2128 109),(R (R Z5850 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2982,(R Z6912 u118 118),Z2982,Z2982⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4374,(R (R (R Z7645 u24 24) u88 88) u108 108),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),Z5429,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2320 109),Z6228,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u120 Z3292 120),Z7082,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z991,Z4704,(R Z7736 u118 118),Z991⟩,⟨Z1758,Z5552,Z1758,Z1758⟩,⟨(R u49 Z2505 49),Z6524,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3512,Z7209,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3813,(R Z7364 u75 75),(R Z139 u75 75)⟩,⟨(R u93 Z1287 93),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1963,Z5724,Z1963,Z1963⟩,⟨Z2754,(R (R Z6820 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z366,Z4196,(R (R Z7569 u24 24) u88 88),Z366⟩,⟨Z1441,Z5318,Z1441,Z1441⟩,⟨Z2182,Z5986,Z2182,Z2182⟩,⟨Z3018,(R (R Z6976 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4496,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5458,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2337 45),(R (R Z6356 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3324,(R (R Z7109 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z1023,(R Z4782 u72 72),(R (R Z7762 u64 64) u118 118),Z1023⟩,⟨(R Z1812 u103 103),Z5589,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2521 113),Z6570,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3582,(R (R (R Z7237 u24 24) u64 64) u88 88),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R (R Z7273 u108 108) u118 118),(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),(R Z4806 u72 72),(R (R Z7798 u108 108) u118 118),(R u93 Z1082 93)⟩,⟨Z1833,Z5624,Z1833,Z1833⟩,⟨(R u49 Z2576 49),(R Z6632 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3878,Z7492,(R u65 Z221 65)⟩,⟨Z1343,Z5222,Z1343,Z1343⟩,⟨(R u39 Z2003 39),Z5772,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2871 120),(R Z6849 u108 108),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4266,Z7602,(R Z483 u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z5370 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2237 u75 75) u108 108),Z6062,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7010,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z929,Z4564,Z7691,Z929⟩,⟨(R u80 Z1648 80),(R (R Z5500 u60 60) u124 124),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u45 Z2398 45),(R (R Z6452 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3422,Z7143,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3725,(R Z7318 u75 75),(R u1 Z45 1)⟩,⟨(R Z1146 u118 118),(R (R (R Z4835 u60 60) u72 72) u124 124),(R (R Z7831 u64 64) u108 108),(R Z1146 u118 118)⟩,⟨Z1860,Z5667,Z1860,Z1860⟩,⟨(R u113 Z2614 113),(R Z6724 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u14 Z267 14),(R Z3995 u72 72),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u14 Z267 14)⟩,⟨Z1362,Z5257,Z1362,Z1362⟩,⟨(R u120 Z2073 120),(R (R Z5804 u60 60) u124 124),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2928 113),(R Z6873 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4334,(R (R Z7633 u24 24) u88 88),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1502 29),(R (R Z5400 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2299 45),Z6184,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3233 u64 64),(R Z7046 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z969,(R (R Z4664 u60 60) u124 124),(R Z7714 u108 108),Z969⟩,⟨Z1735,(R (R Z5529 u60 60) u124 124),Z1735,Z1735⟩,⟨Z2469,(R (R Z6486 u24 24) u88 88),Z2469,Z2469⟩,⟨Z3467,(R Z7179 u75 75),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88),(R u1 Z92 1)⟩,⟨(R Z1195 u88 88),(R Z4861 u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1924,Z5708,Z1924,Z1924⟩,⟨(R u120 Z2667 120),(R Z6801 u118 118),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4032 u72 72),(R Z7538 u64 64),(R u39 Z320 39)⟩,⟨Z1408,Z5296,Z1408,Z1408⟩,⟨Z2146,Z5855,Z2146,Z2146⟩,⟨Z2992,(R Z6924 u75 75),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z759 80),Z4404,(R (R (R Z7651 u24 24) u64 64) u88 88),(R u80 Z759 80)⟩,⟨Z1553,Z5434,Z1553,Z1553⟩,⟨(R u109 Z2324 109),(R (R (R Z6248 u24 24) u75 75) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u120 Z3299 120),Z7086,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z998,(R (R Z4723 u60 60) u124 124),Z7742,Z998⟩,⟨Z1762,Z5557,Z1762,Z1762⟩,⟨(R u113 Z2509 113),Z6536,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3531,Z7218,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z160,Z3830,(R (R Z7370 u75 75) u108 108),Z160⟩,⟨Z1304,Z5194,Z1304,Z1304⟩,⟨Z1972,Z5736,Z1972,Z1972⟩,⟨(R Z2760 u56 56),(R (R Z6826 u24 24) u88 88),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4208,(R (R Z7574 u24 24) u88 88),(R (R Z378 u16 16) u24 24)⟩,⟨(R u76 Z1447 76),Z5330,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R Z2186 u108 108),Z5996,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3038,(R (R (R Z6981 u24 24) u64 64) u88 88),Z3038,Z3038⟩⟩,⟨⟨Z894,Z4519,(R (R (R Z7670 u24 24) u88 88) u108 108),Z894⟩,⟨(R u93 Z1591 93),Z5466,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2357 109),Z6388,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3331,(R (R (R Z7113 u24 24) u88 88) u118 118),Z3331,Z3331⟩⟩,⟨⟨Z1031,(R Z4787 u72 72),(R Z7771 u118 118),Z1031⟩,⟨(R Z1817 u103 103),(R (R Z5595 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2525 49),Z6578,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3596,(R Z7241 u108 108),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37985 ok37985)
