import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s34771 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 936845489449074708) (lf 57349)) (node (lf 30239724216359) (lf 6346391609265000529936) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581241) (lf 1135007169977434152) (lf 1581241) (lf 1581241)) (node (lf 1925351) (lf 96768030367780) (lf 1925351) (lf 1925351))) (node (node (lf 40133315338245) (lf 3539279) (lf 96768029671460) (lf 40133315338245)) (node (lf 8707709976289488437388) (lf 1008885489422041104) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772246155) (lf 95665565597742) (lf 15772246155) (lf 15772246155)) (node (lf 15638233288) (lf 1044936279022436408) (lf 15638233288) (lf 15638233288))) (node (node (lf 9346855575561) (lf 900809545336029200) (lf 127555160834118) (lf 9346855575561)) (node (lf 134702859460773) (lf 123157382692916) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709085524113) (lf 1144037459111051360) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880275) (lf 6789140484234552836104) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282224791) (lf 109955995164712) (lf 12282224791) (lf 12282224791)) (node (lf 1548459) (lf 918821190502776862) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 747682759824424974) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 9076861010750892507148) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335435) (lf 3162407) (lf 6789140491931134230550) (lf 1335435)) (node (lf 57727112241189) (lf 819734300642836496) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 112158239719464) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 1098968479434702884) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 3514795) (lf 1062939679261245476) (lf 9597722763)) (node (lf 96218744414351) (lf 10604118046) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510062301381) (lf 9298077846437966217268) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930605) (lf 1071964473856475204) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114910844559503) (lf 12080144436) (lf 7674728341350577111096) (lf 114910844559503)) (node (lf 93696104730989123407855638) (lf 112163071557696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704818709) (lf 96767426232328) (lf 5704818709) (lf 5704818709)) (node (lf 139104664576213) (lf 1071953477465128968) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1220745) (lf 819754099167117364) (lf 1220745) (lf 1220745)) (node (lf 4362575917) (lf 819742001116659742) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 1098963530759962638) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529118) (lf 9002749776382260445198) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 1044931880640380950) (lf 10000343173)) (node (lf 15772000427) (lf 7822230214356251344912) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 139646433427496) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1062940781927301158) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743109) (lf 3457393) (lf 1098975077242667046) (lf 95117487743109)) (node (lf 864788446912544912) (lf 16912449576) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436399631) (lf 1008906379606097974) (lf 5436399631) (lf 5436399631)) (node (lf 1135037413527748780) (lf 1130531063778312272) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161191059) (lf 14228676692) (lf 9076897063737167347768) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 116561923440716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986667543) (lf 1098963530357309448) (lf 7986667543) (lf 7986667543)) (node (lf 69827109511255) (lf 9076734907762302648328) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10671546511) (lf 963880277192015907) (lf 10671546511) (lf 10671546511)) (node (lf 8523358271) (lf 9298167906335885885470) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 1130531059751780372) (lf 6510338079) (lf 6510338079)) (node (lf 139654889996480) (lf 8781478919489890746382) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 1107967979624644630) (lf 2617368583)) (node (lf 97318390292621) (lf 7527172381168909221904) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416009) (lf 7379517380278345973806) (lf 5436416009) (lf 5436416009)) (node (lf 1108016365787996326) (lf 127555161251944) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 2080497675) (lf 3441021) (lf 9076734924254977064998) (lf 2080497675)) (node (lf 31339638464533) (lf 105564793733166) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436416017) (lf 918844282663174216) (lf 5436416017) (lf 5436416017)) (node (lf 139654017630382) (lf 1099008061853302892) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14295670933) (lf 16912449603) (lf 1108015258624950342) (lf 14295670933)) (node (lf 106115288719541) (lf 138552827412566) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510256201) (lf 137998105100300) (lf 6510256201) (lf 6510256201)) (node (lf 1144050111280234678) (lf 8560027917512914272268) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1466531) (lf 9664004112) (lf 1466531) (lf 1466531)) (node (lf 9371810785588483047582) (lf 900815587817930792) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321425) (lf 1130504671606538262) (lf 15101321425) (lf 15101321425)) (node (lf 3547567) (lf 6051207677487115059220) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3326231) (lf 828743699994705940) (lf 548871)) (node (lf 88859811120682653817520134) (lf 7084261372214724771856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614467) (lf 1144019866924613672) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 882795697320525860) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605864921497911300) (lf 3277145) (lf 1071953479344177188) (lf 79791760605864921497911300)) (node (lf 61026049777679) (lf 1143993478646005776) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 7822239241346715402292) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 1071957876786708536) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023080250851340) (lf 10940039198) (lf 1044949474571255888) (lf 1225023080250851340)) (node (lf 9002857885867424759956) (lf 139650057355316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 139646433427568) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 9002749773083725561864) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 117653515862051) (lf 14429905047) (lf 14429905047)) (node (lf 1564843) (lf 86869471985694) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 882790748645785614) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 6051207674188580175886) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1089541) (lf 3326247) (lf 8707601875600417259542) (lf 1089541)) (node (lf 31338833158153) (lf 79172353720336) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111478853765) (lf 1008922871206674472) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 96768164585510) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 3309923) (lf 8560226089090658467876) (lf 13624270987)) (node (lf 131404458745999) (lf 11543085096) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510062301325) (lf 9298167918430513791028) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127639757) (lf 1130538759554515012) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11879456909) (lf 13087719478) (lf 1062950674377523256) (lf 11879456909)) (node (lf 101717107859607) (lf 12885819456) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 882790748243132424) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 7674674271766769500168) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101165137297544) (lf 98966986227764) (lf 101165137297544) (lf 101165137297544)) (node (lf 8389107757) (lf 864777997927317534) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 1130493676355878932) (lf 8389369933) (lf 8389369933)) (node (lf 17114783983) (lf 7674593210272011567118) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 11074117765) (lf 3211577) (lf 828744799506333718) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 7379517363785671557136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416071) (lf 7895990184446622285868) (lf 5436416071) (lf 5436416071)) (node (lf 7986864231) (lf 1098969578946330662) (lf 7986864231) (lf 7986864231))) (node (node (lf 774698310208405636) (lf 3277173) (lf 8560118003799113007142) (lf 774698310208405636)) (node (lf 3691421747) (lf 100067101294636) (lf 3691421747) (lf 3691421747)) (node (lf 7449665551) (lf 7896107289032050409536) (lf 7449665551) (lf 7449665551)) (node (lf 8523751535) (lf 1130537660848177232) (lf 8523751535) (lf 8523751535))) (node (node (lf 7748434236364146507923) (lf 14362894422) (lf 1107993268392083524) (lf 7748434236364146507923)) (node (lf 1515577) (lf 13691191372) (lf 1515577) (lf 1515577)) (node (lf 135804653068439) (lf 698139315498287116) (lf 135804653068439) (lf 135804653068439)) (node (lf 69826975260727) (lf 792711609138135052) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1581215) (lf 1144026468625399884) (lf 1581215) (lf 1581215)) (node (lf 4228243487) (lf 1134993975838441502) (lf 4228243487) (lf 4228243487)) (node (lf 1040479) (lf 1130534358286712852) (lf 1040479) (lf 1040479)) (node (lf 3187075) (lf 936826793187917838) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 9076843001849941131286) (lf 4765048839)) (node (lf 97318390243469) (lf 900799097828081680) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 9371765740242601426990) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 130853696135278) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 81604190059559036492267526) (lf 3359103) (lf 882806693846089784) (lf 81604190059559036492267526)) (node (lf 93089501971846011145191444) (lf 117659421818926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750395977) (lf 963880279473832008) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 1108015258960576620) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30238650327059) (lf 17047249022) (lf 9003056057440805912656) (lf 30238650327059)) (node (lf 105565532897460) (lf 138553498501216) (lf 105565532897460) (lf 105565532897460)) (node (lf 12691900407449786155080) (lf 1130531059214909452) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 66528440393833) (lf 1062946278478807052) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88255274378863047984037892) (lf 100065222246416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 1144009971319816232) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843409) (lf 137998776188950) (lf 1843409) (lf 1843409)) (node (lf 3260681) (lf 675621312663830548) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 1044916484390305812) (lf 1204357)) (node (lf 127005338427527) (lf 8264852992934283558928) (lf 127005338427527) (lf 127005338427527)) (node (lf 1728707) (lf 109958679560232) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 936838892849070116) (lf 1990819) (lf 1990819))) (node (node (lf 9731907719) (lf 3473755) (lf 828752496087728164) (lf 9731907719)) (node (lf 11142328850567594819598) (lf 98966650126366) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827885064449117683724) (lf 7822284277342989189172) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023324234301610) (lf 107762541969476) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956877) (lf 1597480) (lf 1107999869354557520) (lf 9731956877)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 698134917183275016) (lf 14295916691) (lf 14295916691)) (node (lf 68727597867061) (lf 8560036922513145774088) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118209782210711) (lf 10939727912) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466523) (lf 8264925058224903012382) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 936833944174329870) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675216444) (lf 6125057700878335901710) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630585349) (lf 3522861) (lf 747680006213517334) (lf 4630585349)) (node (lf 10920940896786378440740) (lf 774698308798349328) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 125908377182341) (lf 117655797940264) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 882796796832153638) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740152582155) (lf 3260777) (lf 9076734923155465437220) (lf 24740152582155)) (node (lf 8781505959783715651726) (lf 12885426216) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886822541) (lf 1144013269855305780) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 138004279394374) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14026940553) (lf 13423108168) (lf 8707800052675719594040) (lf 14026940553)) (node (lf 135801968418983) (lf 112163608428616) (lf 135801968418983) (lf 135801968418983)) (node (lf 990909030104334484) (lf 936833943771676680) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1135041812513980596) (lf 7674728314962298044424) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1269907) (lf 1008906383028650038) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 7896161313535881281566) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 828747553519894548) (lf 14832804045) (lf 14832804045)) (node (lf 17114718399) (lf 96766553276430) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 9002839852772854530070) (lf 13221798021)) (node (lf 33538124849165) (lf 8264961079325340647440) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899528713) (lf 810742498980167724) (lf 4899528713) (lf 4899528713)) (node (lf 7986798631) (lf 101166881923128) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828891447050372) (lf 3309943) (lf 1044926379994955814) (lf 918828891447050372)) (node (lf 12148170899) (lf 116559775957036) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879407054862) (lf 954868682172563520) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 8523735087) (lf 1071984265065775208) (lf 8523735087) (lf 8523735087))) (node (node (lf 1243039680132456466) (lf 15033983072) (lf 9076861041537218084932) (lf 1243039680132456466)) (node (lf 35737953558569) (lf 123159530176596) (lf 35737953558569) (lf 35737953558569)) (node (lf 135254360342678) (lf 1130493675819008012) (lf 135254360342678) (lf 135254360342678)) (node (lf 140204310421687) (lf 6051207673089068548108) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1843393) (lf 116559172272212) (lf 1843393) (lf 1843393)) (node (lf 12953575599) (lf 819749693805658152) (lf 12953575599) (lf 12953575599)) (node (lf 17114603743) (lf 1130538756333289492) (lf 17114603743) (lf 17114603743)) (node (lf 3285391) (lf 1107963581578133518) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134610055) (lf 3260743) (lf 6789149506826970382372) (lf 10134610055)) (node (lf 130304007577741) (lf 954842293356625936) (lf 130304007577741) (lf 130304007577741)) (node (lf 114362699776136) (lf 900815591039369262) (lf 114362699776136) (lf 114362699776136)) (node (lf 108807456308923179341512744) (lf 135251742646390) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 96217938911367) (lf 3506559) (lf 1062950678941237304) (lf 96217938911367)) (node (lf 99517816152213) (lf 138550143057966) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843418129) (lf 9298113888429124780108) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792662171728) (lf 1130538762373087342) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10256632915856606773254) (lf 864780749256523806) (lf 9076897076931306881104) (lf 10256632915856606773254)) (node (lf 499739) (lf 17046683760) (lf 499739) (lf 499739)) (node (lf 1549304248956256328) (lf 1098963530625744908) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 8121147449) (lf 8707691942095406694412) (lf 8121147449) (lf 8121147449))) (node (node (lf 125906229502117) (lf 116557896908816) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691389105) (lf 954862082686615592) (lf 106115691389105) (lf 106115691389105)) (node (lf 827427) (lf 1062934734277804054) (lf 827427) (lf 827427)) (node (lf 3195149) (lf 738671707447132180) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 9003056024455457079316) (lf 1204359)) (node (lf 1035927981061849222) (lf 9371657637358869921808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943860034904130) (lf 954875276826345512) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 1062939682415673380) (lf 7852597349) (lf 7852597349))) (node (node (lf 900799099506311300) (lf 3375457) (lf 882795691616272420) (lf 900799099506311300)) (node (lf 131403519221927) (lf 112160789856286) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323595) (lf 7822320306140008218676) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722712109) (lf 1044942876092203076) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 97316511015049) (lf 11678277678) (lf 1108015262517346412) (lf 97316511015049)) (node (lf 65424767508503) (lf 12214796342) (lf 65424767508503) (lf 65424767508503)) (node (lf 8929188018558074372242) (lf 698140414741495816) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582389332) (lf 96766150623240) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12416376981) (lf 918828892922937388) (lf 12416376981) (lf 12416376981)) (node (lf 2056347) (lf 810734802398773278) (lf 2056347) (lf 2056347)) (node (lf 1663131) (lf 1062934733740933134) (lf 1663131) (lf 1663131)) (node (lf 16980484317) (lf 738668408912248846) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 2483200005) (lf 3506479) (lf 9076545764274534137878) (lf 2483200005)) (node (lf 3154485291) (lf 9371729694952907980816) (lf 3154485291) (lf 3154485291)) (node (lf 8412670170696942895236) (lf 8053981224) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 936839992360697894) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017446539126980612) (lf 3162479) (lf 96768163889190) (lf 81000834017446539126980612)) (node (lf 97318524526737) (lf 14362001448) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854109071898132620) (lf 900819989085880374) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930598572) (lf 138004682096710) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1204243) (lf 13690830915) (lf 9076843020541638803512) (lf 1204243)) (node (lf 135802505322647) (lf 13422690376) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098999269653250196) (lf 1062934733338279944) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1135041811574325428) (lf 1071931485487415304) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10551960965571011592206) (lf 105560633008192) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 963857189729648670) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 85222083837972) (lf 1826911) (lf 1826911)) (node (lf 17114603713) (lf 1107982274886811662) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 936831191234428950) (lf 1543577607)) (node (lf 11068532857727317475340) (lf 9371765723749927010320) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7047028805) (lf 94566053969964) (lf 7047028805) (lf 7047028805)) (node (lf 15638257831) (lf 11812429894) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 3219847) (lf 1107976775717666854) (lf 25840603766799)) (node (lf 16308920467) (lf 11543707692) (lf 16308920467) (lf 16308920467)) (node (lf 7583965261) (lf 105561170247744) (lf 7583965261) (lf 7583965261)) (node (lf 139654017663206) (lf 1108013062084804712) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14295408787) (lf 1335416) (lf 1107999865461932102) (lf 14295408787)) (node (lf 66524816023605) (lf 139652204838996) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120885333) (lf 828747552983023628) (lf 8120885333) (lf 8120885333)) (node (lf 140204310192311) (lf 792723703766220812) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 319523) (lf 1144037461594194016) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 94566053412904) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 1130494776001740822) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 9003056021156922195982) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3457357) (lf 8560036937906308562980) (lf 1122313)) (node (lf 8707709976289488486564) (lf 8265105194513416765456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476249731208) (lf 963865985285799982) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638249700) (lf 101165472202808) (lf 15638249700) (lf 15638249700))) (node (node (lf 783713206245908618) (lf 13087408144) (lf 107763951255620) (lf 783713206245908618)) (node (lf 101716973625493) (lf 109963242962996) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192721) (lf 1008922872817385556) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986913395) (lf 8781289765007005958152) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671546515) (lf 89620801781790) (lf 9076897092324469669996) (lf 10671546515)) (node (lf 417835) (lf 783713199668396062) (lf 417835) (lf 417835)) (node (lf 761883) (lf 698139315632504846) (lf 761883) (lf 761883)) (node (lf 8121032761) (lf 1044912086343794700) (lf 8121032761) (lf 8121032761))) (node (node (lf 1026915284114751620) (lf 9664659472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953559217) (lf 954863182198259752) (lf 12953559217) (lf 12953559217)) (node (lf 1925349) (lf 1107970730551590934) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 747678906701889556) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 155653) (lf 3162391) (lf 1044931880506163220) (lf 155653)) (node (lf 30239724199943) (lf 6420178585559972954128) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581233) (lf 1144014369366392872) (lf 1581233) (lf 1581233)) (node (lf 1990887) (lf 138000521789476) (lf 1990887) (lf 1990887))) (node (node (lf 40134926016521) (lf 3424597) (lf 936845490522816548) (lf 40134926016521)) (node (lf 1433647) (lf 79172891181072) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 1135002771931463726) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1925227) (lf 1130531062167699512) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898509) (lf 900827137522073616) (lf 129754184122438) (lf 44531361898509)) (node (lf 134702322458773) (lf 12080513076) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008921229187940496) (lf 1135030259722158176) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880243) (lf 7231862342004387381256) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429708439) (lf 112155286634531) (lf 14429708439) (lf 14429708439)) (node (lf 1548443) (lf 954849988058611742) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 96767426281486) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 6051198666989325418510) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597579) (lf 3211559) (lf 738672806958759958) (lf 1597579)) (node (lf 31338833174537) (lf 864770297587630096) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840344261) (lf 1135019264605519912) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 1130537657895387172) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3539297) (lf 1071946878650204196) (lf 11476770955)) (node (lf 131403384971407) (lf 10604183582) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 8265096207105371308084) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 1130534361507938372) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731940489) (lf 13087703092) (lf 8707746009480191049784) (lf 9731940489)) (node (lf 101717107957927) (lf 116561118134336) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852433429) (lf 138000521560072) (lf 7852433429) (lf 7852433429)) (node (lf 139104664576181) (lf 1098975075229401096) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1515669) (lf 954870335466537012) (lf 1515669) (lf 1515669)) (node (lf 8389140541) (lf 819742001653530654) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 1107970730014720014) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902529086) (lf 9076536752677232869390) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 1062946279149895702) (lf 11074084997)) (node (lf 11745452171) (lf 810727105817378832) (lf 11745452171) (lf 11745452171)) (node (lf 4899528773) (lf 7379481350381815316524) (lf 4899528773) (lf 4899528773)) (node (lf 7986815079) (lf 1130533259983028262) (lf 7986815079) (lf 7986815079))) (node (node (lf 112709673787525) (lf 3482023) (lf 7231952430489609371686) (lf 112709673787525)) (node (lf 105564995960976) (lf 17046683688) (lf 105564995960976) (lf 105564995960976)) (node (lf 7449747471) (lf 1008906380142968886) (lf 7449747471) (lf 7449747471)) (node (lf 1957999) (lf 1062963871671484496) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 14362001443) (lf 936856480001867844) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 117661435084876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 47834326425623) (lf 1130537656016338952) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511223) (lf 8781695088973470040072) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12819095695) (lf 963880284506996808) (lf 12819095695) (lf 12819095695)) (node (lf 4228309039) (lf 86869472575518) (lf 4228309039) (lf 4228309039)) (node (lf 778327) (lf 1062934734143586324) (lf 778327) (lf 778327)) (node (lf 17047486656) (lf 9002839848374808018958) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 8560226081394077073430) (lf 4764852231)) (node (lf 95119232770189) (lf 7822320286348798918672) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874249) (lf 7896026214343152943150) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 138004279984232) (lf 1908841) (lf 1908841))) (node (node (lf 3154239499) (lf 3473789) (lf 8781695105466144456742) (lf 3154239499)) (node (lf 64325255864357) (lf 109962840309806) (lf 64325255864357) (lf 64325255864357)) (node (lf 7584096337) (lf 9298077857433082495048) (lf 7584096337) (lf 7584096337)) (node (lf 1144045712696983726) (lf 1130537662727225452) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136283269) (lf 16913031292) (lf 1108019656671526982) (lf 117110136283269)) (node (lf 12416639157) (lf 139652339056726) (lf 12416639157) (lf 12416639157)) (node (lf 8120967253) (lf 936833944040112140) (lf 8120967253) (lf 8120967253)) (node (lf 1112522164304265398) (lf 792724803277864972) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1351717) (lf 94567664025616) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 954858784151683112) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 882790749182656534) (lf 1843423) (lf 1843423)) (node (lf 3383707) (lf 6124994653782087483412) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 8560117993903508357140) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 7379409277394614468624) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 918844280247222312) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1130511269615927332) (lf 1925315) (lf 1925315))) (node (node (lf 9740205152082650513412) (lf 3293529) (lf 1098975077108449316) (lf 9740205152082650513412)) (node (lf 11142112669538808283150) (lf 10603528222) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162573) (lf 8264961099116549947444) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 1130534360702631992) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023080250851336) (lf 10603749406) (lf 1062963873080770640) (lf 1225023080250851336)) (node (lf 9002839869819446395028) (lf 105565330604086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 11812429947) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867123) (lf 792724803009429512) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 100615985488019) (lf 10939662376) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564827) (lf 1144001175226744862) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 1130511268139532302) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 792716007318929422) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 3457321) (lf 9002749780780306956310) (lf 872488965)) (node (lf 57728185999397) (lf 79172890591248) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907571875973) (lf 116555749425192) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 138000521805862) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624500363) (lf 3342691) (lf 8707800041680603316260) (lf 13624500363)) (node (lf 7010555477762724118670) (lf 11677319208) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 98964100481076) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 114359611818054) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14026940557) (lf 12886237248) (lf 1098979471933358136) (lf 14026940557)) (node (lf 135802102669479) (lf 12885884992) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 1130511267736879112) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 8560117987306438590472) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269787) (lf 1135006073083625524) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 9371810767442782191646) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 747682760227078164) (lf 15101305045) (lf 15101305045)) (node (lf 17114783967) (lf 8560036925811680657422) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 7674674279463350894614) (lf 13221601413)) (node (lf 1417261) (lf 7527091316375616405520) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 7084360466799689891884) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 1130538757541249062) (lf 7449927751) (lf 7449927751))) (node (node (lf 918813498284261508) (lf 3309941) (lf 9002839861568947552294) (lf 918813498284261508)) (node (lf 3691405331) (lf 105564659515436) (lf 3691405331) (lf 3691405331)) (node (lf 12322920488879407054918) (lf 900825486644019264) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 69826572574767) (lf 1130538760359821392) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1220629) (lf 15033172003) (lf 8560226106682844512324) (lf 1220629)) (node (lf 35737953558581) (lf 138552156323916) (lf 35737953558581) (lf 35737953558581)) (node (lf 135254830145746) (lf 1130484879725854732) (lf 135254830145746) (lf 135254830145746)) (node (lf 69826975031351) (lf 9076437672385918910476) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1843359) (lf 963886874261880867) (lf 1843359) (lf 1843359)) (node (lf 8523341871) (lf 1144001175227400222) (lf 8523341871) (lf 8523341871)) (node (lf 778271) (lf 1098963531162615828) (lf 778271) (lf 778271)) (node (lf 3195139) (lf 1044913185855422478) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9076861016248450646038) (lf 9597689991)) (node (lf 130304007577765) (lf 900799098364952592) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 9371810776238875213870) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 138004682637422) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 96216999387275) (lf 3383707) (lf 101166881488952) (lf 96216999387275)) (node (lf 93091568025198314593337380) (lf 123156980039726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843418185) (lf 109959216758856) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695761) (lf 1130538762238869612) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830836371475) (lf 89620801191966) (lf 9076843033735778336848) (lf 47830836371475)) (node (lf 516157) (lf 139653010145376) (lf 516157) (lf 516157)) (node (lf 1549291054145634376) (lf 1062934733606715404) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 8121147509) (lf 1071953477733564428) (lf 8121147509) (lf 8121147509))) (node (node (lf 88255274414891845003001860) (lf 105562780467216) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028284) (lf 819754091852234792) (lf 175926223028284) (lf 175926223028284)) (node (lf 843877) (lf 1130517865746268182) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 8559964871516177481748) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 1098959680724058132) (lf 1335429)) (node (lf 819750800901554310) (lf 711647913478176784) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1613893) (lf 109959216431144) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1130517866685792292) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490004103) (lf 3490139) (lf 7674674287159932289060) (lf 13490004103)) (node (lf 97318524510375) (lf 100066161770526) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947084) (lf 8265006135112823734324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 138001863196740) (lf 1941613) (lf 1941613))) (node (node (lf 97316511015053) (lf 11544059948) (lf 1099005864239333480) (lf 97316511015053)) (node (lf 34638441930775) (lf 117659958689846) (lf 34638441930775) (lf 34638441930775)) (node (lf 16309215443) (lf 1130480481410842632) (lf 16309215443) (lf 16309215443)) (node (lf 66528306044981) (lf 9002758780282980319240) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 7896026205551422750854) (lf 138549404860456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056371) (lf 783713204097630238) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 1130517865209397262) (lf 2056403) (lf 2056403)) (node (lf 14020088513050138345532) (lf 792723703900438542) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 7674593214670058078230) (lf 1409392645)) (node (lf 10920940896786378440712) (lf 7379481334988652527632) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8412670172896167502018) (lf 123152819290152) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 1130511269750145062) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740152582149) (lf 3309929) (lf 9003056033251550101540) (lf 24740152582149)) (node (lf 8781505959783715618958) (lf 13422362664) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132676) (lf 7379562420672666271798) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 129752774836294) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114910844559497) (lf 13422362691) (lf 9002947957855609290808) (lf 114910844559497)) (node (lf 135801968418967) (lf 116561655005256) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364884) (lf 1130517864806744072) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135041812513849524) (lf 8560172030501967134728) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1269899) (lf 100066497855542) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 954849989938020382) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 1130504671472320532) (lf 16980353237) (lf 16980353237)) (node (lf 9408965512754617893054) (lf 936845489046421518) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 9076626829067826954262) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 819734304535265296) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 9297969755648862617644) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 138001058758712) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891648401540) (lf 3424633) (lf 1062940778772873254) (lf 918828891648401540)) (node (lf 16308936883) (lf 117659287601196) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879407022094) (lf 9298113881832055013440) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 110621361578709332567834670) (lf 1130534363923857512) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10182981059645083369476) (lf 1335408) (lf 1044949469739221062) (lf 10182981059645083369476)) (node (lf 66524816023607) (lf 14227996756) (lf 66524816023607) (lf 66524816023607)) (node (lf 135254830145686) (lf 1130494775330652172) (lf 135254830145686) (lf 135254830145686)) (node (lf 135805995245751) (lf 675616914617319436) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15101075601) (lf 117658683899990) (lf 15101075601) (lf 15101075601)) (node (lf 17114341567) (lf 918828887084204072) (lf 17114341567) (lf 17114341567)) (node (lf 17114587351) (lf 738675561106538518) (lf 17114587351) (lf 17114587351)) (node (lf 3293443) (lf 8560226076996030562318) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 7231871364596804927524) (lf 11208351879)) (node (lf 130304812884133) (lf 954842293893496848) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249731208) (lf 918829989548884014) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 108807751456828358694338600) (lf 138005219508342) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 6420178585566483398790) (lf 3539327) (lf 1071957878195994680) (lf 6420178585566483398790)) (node (lf 134702322573477) (lf 139649654702126) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192777) (lf 963882478497087564) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662138960) (lf 792710509358055432) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10256777031044682629126) (lf 963877533244899358) (lf 9076861061328427384936) (lf 10256777031044682629126)) (node (lf 516139) (lf 16912449656) (lf 516139) (lf 516139)) (node (lf 778333) (lf 1130537656284774412) (lf 778333) (lf 778333)) (node (lf 8121131113) (lf 882782497476739084) (lf 8121131113) (lf 8121131113))) (node (node (lf 125906229436549) (lf 117657408552976) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575601) (lf 1008905279020367912) (lf 12953575601) (lf 12953575601)) (node (lf 843811) (lf 1071941933532561430) (lf 843811) (lf 843811)) (node (lf 3244301) (lf 7674584206371291693076) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 9076861015148939018260) (lf 1335431)) (node (lf 8486322024707295297670) (lf 774698303698042896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926090784102505085681668) (lf 963882476215304232) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 1130533259848810532) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3408225) (lf 7674728330355460833316) (lf 1138699)) (node (lf 105015240155279) (lf 116558836432926) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082829) (lf 7896107282434980642868) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792478765) (lf 1130531062973005892) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 114908697059465) (lf 11677491246) (lf 1099009162774216814) (lf 114908697059465)) (node (lf 65424633159703) (lf 138550679928886) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 738675560167014408) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582258228) (lf 936845488643768328) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1237129) (lf 918841537910636588) (lf 1237129) (lf 1237129)) (node (lf 9224227824150015983770) (lf 7084369466302363254814) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9224371956932425629850) (lf 1130533258372415502) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980484285) (lf 7674584203072756809742) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 4630683653) (lf 3522863) (lf 828759098526203926) (lf 4630683653)) (node (lf 7181033515) (lf 6715425569931664982032) (lf 7181033515) (lf 7181033515)) (node (lf 8412670172895966150788) (lf 138546787516456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 1130517866820010022) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 3285391) (lf 936845490657034278) (lf 95117487743115)) (node (lf 106114751766673) (lf 15033172008) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854107422429315212) (lf 963870383332311094) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1067481769849749676) (lf 138005084799046) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1543675923) (lf 13691805772) (lf 9003074058645175894072) (lf 1543675923)) (node (lf 135801968320663) (lf 13422755912) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 1130533257969762312) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1107960283043250184) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399830) (lf 918844280247222307) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592311) (lf 9371909846634584522782) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 137998641971220) (lf 6510338135) (lf 6510338135)) (node (lf 16980385985) (lf 828740401459822606) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 1044917583901933590) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 7379562399781945344016) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 4899512329) (lf 7084360467899201519662) (lf 4899512329) (lf 4899512329)) (node (lf 16577847527) (lf 16845766726) (lf 16577847527) (lf 16577847527))) (node (node (lf 2080514063) (lf 3375485) (lf 8560226090190170095654) (lf 2080514063)) (node (lf 8929043885775664726162) (lf 138550008840236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448785) (lf 1135012667536113728) (lf 5436448785) (lf 5436448785)) (node (lf 1144045712696983726) (lf 1130538761970434152) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136283283) (lf 983107) (lf 1071984262045827142) (lf 117110136283283)) (node (lf 66524279119913) (lf 123159664394326) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510272585) (lf 1130504670935449612) (lf 6510272585) (lf 6510272585)) (node (lf 135805189939383) (lf 6789140486433576091660) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351843) (lf 8053981251) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 1135001672419213352) (lf 12819226783) (lf 12819226783)) (node (lf 6510338129) (lf 96767426347030) (lf 6510338129) (lf 6510338129)) (node (lf 3449251) (lf 9076861011850404134926) (lf 3449251) (lf 3449251)))) (node (node (node (lf 22541129293831) (lf 3539277) (lf 9002758795676143108132) (lf 22541129293831)) (node (lf 8707655931444491223180) (lf 963849492611383312) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 630859) (lf 9298122879135705120814) (lf 630859) (lf 630859)) (node (lf 128108541542600) (lf 138001057890360) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 783713206245908614) (lf 878288798419763216) (lf 936856486444400708) (lf 783713206245908614)) (node (lf 134702591025317) (lf 112162266251316) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 9298167936022699835476) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577896691) (lf 9076437670186895654920) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 94568939094056) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558540946620442) (lf 819741997224230942) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778315) (lf 738668406630473742) (lf 778315) (lf 778315)) (node (lf 13872496543863466164280) (lf 1107962482066505740) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1026919682161262724) (lf 138548129792016) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1581245) (lf 1008906378532012072) (lf 1581245) (lf 1581245)) (node (lf 1990885) (lf 1130538756467507222) (lf 1990885) (lf 1990885)) (node (lf 3522833) (lf 8560036929110215540756) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155655) (lf 3211543) (lf 1062946279015677972) (lf 155655)) (node (lf 56628540203047) (lf 6641539514444890226704) (lf 56628540203047) (lf 56628540203047)) (node (lf 565315) (lf 105560632983592) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 828752501791981604) (lf 1892547) (lf 1892547))) (node (node (lf 9740061023700435124228) (lf 3178841) (lf 1044931881579905060) (lf 9740061023700435124228)) (node (lf 25841409253391) (lf 1143993478645940240) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 1144009971320422446) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1062950677531951160) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898505) (lf 918841536031588368) (lf 130853695766598) (lf 44531361898505)) (node (lf 6936804533563976614036) (lf 12080578612) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734800) (lf 1144037459111116896) (lf 123159329734800) (lf 123159329734800)) (node (lf 16309182643) (lf 7674584199774221926408) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159239) (lf 112161125400616) (lf 12282159239) (lf 12282159239)) (node (lf 2056381) (lf 1008893184392364062) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 138000521609230) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 666610814874189838) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597587) (lf 3260711) (lf 7674584207470803320854) (lf 1597587)) (node (lf 57728185999399) (lf 900799095143464976) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713432342661) (lf 1144026463994478632) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 1107975678689460260) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3162467) (lf 1098968476817080356) (lf 13624254603)) (node (lf 105015105872015) (lf 138549069316126) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724033677) (lf 954862085102796852) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 1098986071620747332) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97316510998665) (lf 12215148598) (lf 936849882932101176) (lf 97316510998665)) (node (lf 101717107957911) (lf 117660629778496) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 828747552714588168) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 1107982274484158472) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12416360585) (lf 1008905283517022260) (lf 12416360585) (lf 12416360585)) (node (lf 4094074925) (lf 9371765731446508404766) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 698140415546802196) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902398014) (lf 792724803412082702) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 1071953478404653078) (lf 13221568645)) (node (lf 15772016811) (lf 9297969740255699828752) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 7527055302971760164908) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 1071947981182058534) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552868493) (lf 3539313) (lf 828753595599355942) (lf 112711552868493)) (node (lf 105564995944592) (lf 95669054717996) (lf 105564995944592) (lf 105564995944592)) (node (lf 7449698375) (lf 9298167919530025418806) (lf 7449698375) (lf 7449698375)) (node (lf 7584211051) (lf 1130533262801600592) (lf 7584211051) (lf 7584211051))) (node (node (lf 14161207443) (lf 14362632278) (lf 1044942872669372484) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 123158993305676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 1107970729612066824) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440279095) (lf 9076861008551869251592) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 8191210140077751713934) (lf 954875276826345507) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 1134993975838375966) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 1130533258775068692) (lf 8523604055) (lf 8523604055)) (node (lf 16913268928) (lf 9076626824669780443150) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 9076734915458884042774) (lf 2617434119)) (node (lf 130303739125925) (lf 7896107262643771342864) (lf 130303739125925) (lf 130303739125925)) (node (lf 7047028745) (lf 8264961095818015064110) (lf 7047028745) (lf 7047028745)) (node (lf 66528037642313) (lf 129754184507500) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2080497671) (lf 3506557) (lf 9003056034351061729318) (lf 2080497671)) (node (lf 64325255864341) (lf 112161863598126) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223377) (lf 7896161336625625464904) (lf 6510223377) (lf 6510223377)) (node (lf 62129856946281) (lf 1108015258624950299) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087049461892) (lf 17046986878) (lf 8707908152260916215888) (lf 954862087049461892)) (node (lf 12953526455) (lf 15033303136) (lf 12953526455) (lf 12953526455)) (node (lf 8120868937) (lf 1130517865075179532) (lf 8120868937) (lf 8120868937)) (node (lf 1144050110474928310) (lf 828759097855115276) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 29140078370853) (lf 95667175669776) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 95665028186152) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305041) (lf 1130511268676403222) (lf 15101305041) (lf 15101305041)) (node (lf 3178761) (lf 792716007721582612) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 9002839851673342902292) (lf 1106053)) (node (lf 100617059360903) (lf 7822131135164449013776) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 954873077803057192) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 90170355925028) (lf 1925283) (lf 1925283))) (node (node (lf 9740205152083120300038) (lf 3342681) (lf 1107982276363206692) (lf 9740205152083120300038)) (node (lf 11142328842320922066958) (lf 94568603549726) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928551661581) (lf 7379562419573154644020) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1130537659237564472) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023080250834952) (lf 13087522846) (lf 1071971072335528016) (lf 1225023080250834952)) (node (lf 9002857884217955877012) (lf 109963377180726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 129752774959212) (lf 14430150867) (lf 14430150867)) (node (lf 66528306159669) (lf 6789149491433807593480) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 118208171532435) (lf 7516741672) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056383) (lf 9371720695450234617886) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 85221681184782) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675347548) (lf 675618014128947214) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 9076536757075279380502) (lf 1409359877)) (node (lf 57727112224777) (lf 1143993478645350416) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377247941) (lf 116556286296104) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 828753601303609382) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 8781587017975575740452) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 12080021544) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 1135006070466281524) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 138002668585030) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114910844559501) (lf 12885450816) (lf 1107986671322316856) (lf 114910844559501)) (node (lf 135802102669463) (lf 138551351017536) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 85221278531592) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 9002839845076273135624) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 253979) (lf 963870386754863158) (lf 253979) (lf 253979)) (node (lf 12953559213) (lf 7896107270340352737310) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 96767426330644) (lf 15101305037) (lf 15101305037)) (node (lf 17114783935) (lf 8781397854696597929998) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 8560117995003019984918) (lf 11074183301)) (node (lf 59926403964965) (lf 7822239221555506102288) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453641) (lf 7527082324569524437036) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 101166881374235) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 882796791127900198) (lf 7527046280383705464964)) (node (lf 7717969971) (lf 109962706092076) (lf 7717969971) (lf 7717969971)) (node (lf 12322848423588385046542) (lf 7822338327135587500096) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7584210991) (lf 1062977065811017832) (lf 7584210991) (lf 7584210991))) (node (node (lf 1243022085866012676) (lf 15033720928) (lf 8707800059272789360708) (lf 1243022085866012676)) (node (lf 31339772813353) (lf 139651667968076) (lf 31339772813353) (lf 31339772813353)) (node (lf 122060220809366) (lf 698140415009931276) (lf 122060220809366) (lf 122060220809366)) (node (lf 113038991888536552793096246) (lf 6051198665889813790732) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1581201) (lf 963886879429279828) (lf 1581201) (lf 1581201)) (node (lf 8523341855) (lf 9372080983420424912926) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 1130537656821645332) (lf 8523603999) (lf 8523603999)) (node (lf 3219847) (lf 1062927584633339918) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 9076897045045469675542) (lf 10134560903)) (node (lf 103915728511117) (lf 918813496337596432) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035209) (lf 7527172397661583638574) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820872) (lf 134152231018612) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 96216999387271) (lf 3441023) (lf 936849889374634040) (lf 96216999387271)) (node (lf 93091568025198314593337364) (lf 11677859886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 1135017065582559304) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 1099009161364930670) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 47832446984211) (lf 783715955963707422) (lf 9076861048134287851600) (lf 47832446984211)) (node (lf 499763) (lf 983152) (lf 499763) (lf 499763)) (node (lf 1549304248285167688) (lf 1130533258238197772) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 8121147497) (lf 7231952416195958210572) (lf 8121147497) (lf 8121147497))) (node (node (lf 88255274414894044026257412) (lf 109960827043856) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028280) (lf 864790088797028392) (lf 175926223028280) (lf 175926223028280)) (node (lf 942181) (lf 1044920335768289302) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 9002686729286012026900) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 9002947938064399990804) (lf 1597573)) (node (lf 1035927981531652258) (lf 711647914015047696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 55531042086981) (lf 1135017065582231592) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 1044925283906158628) (lf 1876069) (lf 1876069))) (node (node (lf 13490004101) (lf 3539291) (lf 8560118002699601379364) (lf 13490004101)) (node (lf 105015240155303) (lf 105563719991326) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114897932) (lf 864790092555223092) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930667) (lf 936856485035114564) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 114908697059469) (lf 11543273516) (lf 1108013063494090856) (lf 114908697059469)) (node (lf 31339772698647) (lf 123157516910646) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 698136016694919176) (lf 14430134419) (lf 14430134419)) (node (lf 66528305913909) (lf 828759097586679816) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237141) (lf 138551552344104) (lf 1237141) (lf 1237141)) (node (lf 1400987) (lf 783713204634501150) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 1044920335231418382) (lf 1728667) (lf 1728667)) (node (lf 16980549869) (lf 6789140487533087719438) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 2483134469) (lf 3408175) (lf 8560036930209727168534) (lf 2483134469)) (node (lf 10920940896786378424328) (lf 783705507516235792) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7822338331541218279556) (lf 123153356161064) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 91269867552806) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217707533) (lf 3342697) (lf 9076861023945032040484) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 13690830888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 8265006136212335362102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127393965) (lf 138004547862598) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14027202705) (lf 13423370312) (lf 9076734934150581715000) (lf 14027202705)) (node (lf 105015642742935) (lf 117661166649416) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 1044920334828765192) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1103514964915290292) (lf 936823494653034504) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1302559) (lf 1008911880586788928) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 954849990474891294) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 882790749048438804) (lf 16980353229) (lf 16980353229)) (node (lf 17114833121) (lf 1044931880103510030) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1105927) (lf 3408193) (lf 882787995034877974) (lf 1105927)) (node (lf 11068316684945203691532) (lf 819734305072136208) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5436416069) (lf 7822338316140471222316) (lf 5436416069) (lf 5436416069)) (node (lf 16040927463) (lf 107763951951940) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3449251) (lf 1071947978161831974) (lf 1171471)) (node (lf 12282388627) (lf 123156845821996) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 963875881427320896) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 1099005862830047336) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1243039680132456452) (lf 917571) (lf 1062963868517138502) (lf 1243039680132456452)) (node (lf 66524279136297) (lf 14228062292) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553951382) (lf 96767426265100) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310323415) (lf 9076473701182937939980) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 123158188507280) (lf 123158389456992) (lf 123158188507280) (lf 123158188507280)) (node (lf 12819292335) (lf 963864884028997672) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 1130493676490096662) (lf 14967038111) (lf 14967038111)) (node (lf 3318163) (lf 8781587005880947834894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 747687702794911780) (lf 11208417415)) (node (lf 130303739076749) (lf 9298113855443775946768) (lf 130303739076749) (lf 130303739076749)) (node (lf 127556839309448) (lf 954858786567913518) (lf 127556839309448) (lf 127556839309448)) (node (lf 108807751488355205487591464) (lf 882806692436803640) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 711647915559436422) (lf 10939924496) (lf 1098979475960266808) (lf 711647915559436422)) (node (lf 134702322573461) (lf 100067638165556) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750363153) (lf 1008918474234003532) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792527921232) (lf 9076428662987640897544) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10256777044238822162438) (lf 1008895937332641822) (lf 9076897090125446414440) (lf 10256777044238822162438)) (node (lf 516123) (lf 17046683768) (lf 516123) (lf 516123)) (node (lf 761931) (lf 1107970729880502284) (lf 761931) (lf 761931)) (node (lf 66528306077753) (lf 7674728317161321299980) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 810742502000967812) (lf 123154966773776) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1581247) (lf 98964099989544) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 1098963531296833558) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162383) (lf 8560027921910960783380) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 6125057705276382412822) (lf 1597575)) (node (lf 31338833174565) (lf 783705503087001616) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 1008918473160097832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 1071946881670430756) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3473761) (lf 936838887815823396) (lf 1006739467)) (node (lf 131404458762415) (lf 117658348077086) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886871749) (lf 900818889574252596) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722662957) (lf 1062957274601717828) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11879456911) (lf 13087653934) (lf 1108016362028974190) (lf 11879456911)) (node (lf 93694038668630720082395158) (lf 139650191573046) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5704933397) (lf 1130493675550572552) (lf 5704933397) (lf 5704933397)) (node (lf 112434528969722038816768052) (lf 1044931879700856840) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1515671) (lf 864786796906020910) (lf 1515671) (lf 1515671)) (node (lf 1548349) (lf 7896026205547059920926) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1071941932995690510) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 8560027918612425900046) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630814725) (lf 3375413) (lf 96767090147350) (lf 4630814725)) (node (lf 11745468587) (lf 7084360451406527102992) (lf 11745468587) (lf 11745468587)) (node (lf 5839069255) (lf 139646433361960) (lf 5839069255) (lf 5839069255)) (node (lf 9003074085041038983332) (lf 1044926383417786406) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112709673787531) (lf 3375473) (lf 1044931881714122790) (lf 112709673787531)) (node (lf 105564995961004) (lf 917544) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898083468) (lf 963870383869182006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930401964) (lf 138005219033158) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5570224147) (lf 14228414548) (lf 9076861034940148318264) (lf 5570224147)) (node (lf 7010591510958326464662) (lf 138551887888456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986667591) (lf 1071941932593037320) (lf 7986667591) (lf 7986667591)) (node (lf 69827109511283) (lf 8560226073697495678984) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10551960982613777399822) (lf 918844288233209928) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592303) (lf 1008893185466564638) (lf 4362592303) (lf 4362592303)) (node (lf 794719) (lf 1130517865612050452) (lf 794719) (lf 794719)) (node (lf 17047716064) (lf 7674674275065304383502) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 1062931982679851030) (lf 4764803079)) (node (lf 11068532865973856010252) (lf 864770301345923088) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259970569) (lf 8264952088618760306734) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 114361021718608) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154255887) (lf 3391869) (lf 8781587019075087368230) (lf 3154255887)) (node (lf 1482805) (lf 139649520484396) (lf 1482805) (lf 1482805)) (node (lf 6510223433) (lf 1144019866925072448) (lf 6510223433) (lf 6510223433)) (node (lf 131407344877742) (lf 1071986464089030764) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12147925125) (lf 1597560) (lf 1099005860212703302) (lf 12147925125)) (node (lf 66524816023593) (lf 14362214486) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120967255) (lf 882790748511567884) (lf 8120967255) (lf 8120967255)) (node (lf 1144050111280365782) (lf 738667309400621068) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1368227) (lf 138549404860528) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 1144008871808172072) (lf 17114325167) (lf 17114325167)) (node (lf 6510321745) (lf 138000521674774) (lf 6510321745) (lf 6510321745)) (node (lf 3482023) (lf 9076870019049658892302) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40133315338247) (lf 3359055) (lf 828759099465728036) (lf 40133315338247)) (node (lf 8707709976289488486540) (lf 963849493148254224) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772262603) (lf 1008901982096457774) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 936849887965347896) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 783713206178758790) (lf 89619861667856) (lf 1044942877501489220) (lf 783713206178758790)) (node (lf 134702591025301) (lf 116560312827956) (lf 134702591025301) (lf 134702591025301)) (node (lf 114912724066449) (lf 1144030862041284692) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662547) (lf 6125057697579801018376) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642899) (lf 98966985670696) (lf 14429642899) (lf 14429642899)) (node (lf 1564861) (lf 864777994169024542) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 738675560569667598) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056315) (lf 8560226075896518934540) (lf 2056315) (lf 2056315))) (node (node (lf 8412526040113556504708) (lf 139647641436176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953526449) (lf 100063074762792) (lf 12953526449) (lf 12953526449)) (node (lf 1876163) (lf 747687708499165220) (lf 1876163) (lf 1876163)) (node (lf 3178773) (lf 828759098391986196) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 286727) (lf 3277079) (lf 1098975076034707476) (lf 286727)) (node (lf 88859811084653856798556166) (lf 6715326490739862650896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581699) (lf 105561169854504) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 1130504672546062372) (lf 1892515) (lf 1892515))) (node (node (lf 9740205138888510980100) (lf 3211609) (lf 1062946280089419812) (lf 9740205138888510980100)) (node (lf 34637770711055) (lf 1134986279257047056) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162629) (lf 7379517383576880857140) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1130533261190987832) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 963877532305375248) (lf 135251742343238) (lf 44531361882121)) (node (lf 9002857885867424759972) (lf 138550545711156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329702032) (lf 9372081019704308629600) (lf 123159329702032) (lf 123159329702032)) (node (lf 9224480056519836713138) (lf 8560027915313891016712) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642887) (lf 112163272884264) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 86868935114782) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 828747553117241358) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 8559955861018387841038) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 8560027923010472411158) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 1008885487810969616) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 963886874261880872) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 1130538757407031332) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3195235) (lf 1107975676206039076) (lf 11476787339)) (node (lf 131403384938639) (lf 139648580960286) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960662733) (lf 1008905280631341108) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016382146554406048989228) (lf 1107993270875504708) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 114908697043081) (lf 12214362166) (lf 1044936275599605816) (lf 114908697043081)) (node (lf 105015777091751) (lf 123158187999296) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726246480931749908) (lf 1130504670667014152) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664461525) (lf 7231952413996934955016) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1515657) (lf 98966986162228) (lf 1515657) (lf 1515657)) (node (lf 8389107765) (lf 864777997390446622) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 738675560972320788) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544365527102) (lf 747675608167006222) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10000375941) (lf 3178809) (lf 1107982275423682582) (lf 10000375941)) (node (lf 15771984011) (lf 7084369458605781860368) (lf 15771984011) (lf 15771984011)) (node (lf 40136939708425) (lf 7822203208151649861676) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 1130534359494672422) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835717) (lf 3195253) (lf 7674674288259443916838) (lf 112711552835717)) (node (lf 1466419) (lf 98967589650476) (lf 1466419) (lf 1466419)) (node (lf 7449862215) (lf 9371954895824997842998) (lf 7449862215) (lf 7449862215)) (node (lf 7584211047) (lf 1130534362313244752) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161436819) (lf 14362001475) (lf 1062957271447289924) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 13691125836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 698136016963354636) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440148023) (lf 6051171644292049518604) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1302673) (lf 112163273179212) (lf 1302673) (lf 1302673)) (node (lf 8523341879) (lf 1144001175227334686) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 1071941933398343700) (lf 6376054815) (lf 6376054815)) (node (lf 3162371) (lf 882783596988366862) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3260741) (lf 9003056025554968707094) (lf 4764917767)) (node (lf 103915728511141) (lf 8265042144118633463824) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035269) (lf 819750797746552878) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 138004548419692) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3154370575) (lf 3539325) (lf 9076861025044543668262) (lf 3154370575)) (node (lf 64324987297813) (lf 116559910174766) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965201) (lf 954873080219074632) (lf 7583965201) (lf 7583965201)) (node (lf 62129856946257) (lf 1108015261108060268) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 17046683715) (lf 8781695128555888640080) (lf 1237015)) (node (lf 12953526453) (lf 15033368672) (lf 12953526453) (lf 12953526453)) (node (lf 8120967241) (lf 1044920335097200652) (lf 8120967241) (lf 8120967241)) (node (lf 9372058511608756486326) (lf 936845488912203788) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 55528894341157) (lf 98965710602256) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187619047702584) (lf 95665565057064) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843421) (lf 85222218055702) (lf 1843421) (lf 1843421)) (node (lf 3211529) (lf 6789077440436839301140) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 7674728321559367811092) (lf 1138821)) (node (lf 127005875364007) (lf 7895918111459421437968) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 963880277192015912) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 137999715713060) (lf 1990851) (lf 1990851))) (node (node (lf 9740205152083120300036) (lf 3359067) (lf 7231952429390097743908) (lf 9740205152083120300036)) (node (lf 11142328850567594852366) (lf 95668115193886) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947140) (lf 7527136372163099492404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 1130538758749208632) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 1335336) (lf 1098992670099800144) (lf 79724190736521)) (node (lf 9002857885867424645268) (lf 112162400469046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309199059) (lf 138004682096667) (lf 16309199059) (lf 16309199059)) (node (lf 68727597867093) (lf 7231871349203642138632) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118208171532423) (lf 13087146024) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466539) (lf 7379481342685233922078) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 137998239318030) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675347516) (lf 9076473702282449567758) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 6789149499130388987926) (lf 2483101701)) (node (lf 57728185999369) (lf 7822194185559232315408) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747289221) (lf 1135023662652096552) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 1130504672680280102) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3211625) (lf 9002947946860493013028) (lf 1155085)) (node (lf 8781442908838841073806) (lf 12214255656) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793800333) (lf 1135006070466347060) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 127553751547974) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11879456905) (lf 13087801408) (lf 8560226100085774745656) (lf 11879456905)) (node (lf 100617327796375) (lf 139650862661696) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 137997836664840) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135041812513980628) (lf 882780298453483528) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1302683) (lf 963877534855512118) (lf 1302683) (lf 1302683)) (node (lf 16980123837) (lf 900806794946347038) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 138000521658388) (lf 16980386013) (lf 16980386013)) (node (lf 17114718431) (lf 828759097989333006) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 13221666949) (lf 3522875) (lf 8707691947592964833302) (lf 13221666949)) (node (lf 59926403964941) (lf 7896026197850478526480) (lf 59926403964941) (lf 59926403964941)) (node (lf 7047028807) (lf 810742498443296812) (lf 7047028807) (lf 7047028807)) (node (lf 7986798663) (lf 101166882185272) (lf 7986798663) (lf 7986798663))) (node (node (lf 918828891648401546) (lf 3277175) (lf 936839987327451174) (lf 918828891648401546)) (node (lf 12282405043) (lf 112161729380396) (lf 12282405043) (lf 12282405043)) (node (lf 12322920481182422974478) (lf 918839884616663104) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 69826438324271) (lf 1130533264412213352) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1243039678052057092) (lf 15033172035) (lf 9002947964452679057476) (lf 1243039678052057092)) (node (lf 66524279136309) (lf 117661971955796) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108007568553951382) (lf 738675560435449868) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310421719) (lf 792714907673067532) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1843345) (lf 963886881576763476) (lf 1843345) (lf 1843345)) (node (lf 12953575607) (lf 810742494416699432) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 1107970730417373204) (lf 15101321431) (lf 15101321431)) (node (lf 3260675) (lf 1071934784022298638) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 792724804888477732) (lf 11208302727)) (node (lf 130304812916909) (lf 918813496874467344) (lf 130304812916909) (lf 130304812916909)) (node (lf 127557309112516) (lf 7896107279136445759534) (lf 127557309112516) (lf 127557309112516)) (node (lf 108807751488355205487820840) (lf 138005085290612) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 96217938911371) (lf 3473791) (lf 1044936280431722552) (lf 96217938911371)) (node (lf 101716973740197) (lf 11677925422) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395921) (lf 1144024264971583560) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657386792662171752) (lf 1108016360619688046) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 47832447049751) (lf 878297595452440606) (lf 9076870055333542608976) (lf 47832447049751)) (node (lf 499755) (lf 16912449648) (lf 499755) (lf 499755)) (node (lf 1549304248956272712) (lf 1130534357749841932) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 66528440295481) (lf 7674674273965792755724) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 99517413499013) (lf 112159850332176) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223011896) (lf 900818886352863272) (lf 175926223011896) (lf 175926223011896)) (node (lf 827459) (lf 1130531059885998102) (lf 827459) (lf 827459)) (node (lf 3178765) (lf 792723704303091732) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 9076734914359372414996) (lf 1138823)) (node (lf 1035923583015338118) (lf 9297870661063897497616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734412128261) (lf 1144024264971190312) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315726437) (lf 1130531060825522212) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490069641) (lf 3318163) (lf 9002839860469435924516) (lf 13490069641)) (node (lf 97318524477583) (lf 109961766567966) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082885) (lf 9298023803242437673012) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722712141) (lf 1130517868833275972) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9731956873) (lf 13087637548) (lf 1099008063262589036) (lf 9731956873)) (node (lf 65424767508519) (lf 12214730806) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309182611) (lf 698139315229851656) (lf 16309182611) (lf 16309182611)) (node (lf 68727329169461) (lf 882802293115224072) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659209) (lf 810742501865848876) (lf 10134659209) (lf 10134659209)) (node (lf 2056363) (lf 7084360459103108497438) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 1130531059349127182) (lf 2056395) (lf 2056395)) (node (lf 16980549821) (lf 7231862345302922264590) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 4630618117) (lf 3457327) (lf 8707610882799672016918) (lf 4630618117)) (node (lf 1400875) (lf 783705508053106704) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 1144037459110920232) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 137999849930790) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887652990688889487364) (lf 3244397) (lf 828759099599945766) (lf 9887652990688889487364)) (node (lf 106114751783085) (lf 14227767336) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707800064226900869260) (lf 9371810780636921724982) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930598604) (lf 130852286480454) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7674638247921714299016) (lf 13691543628) (lf 9003056044246666379320) (lf 7674638247921714299016)) (node (lf 135802505322663) (lf 123158724870216) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 1130531058946473992) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 1044909887320539144) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551816850382935736334) (lf 105564055928896) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1135012671898681516) (lf 9371900839435329765406) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1135030266232471756) (lf 1130511268542185492) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17114833089) (lf 1071953477867782158) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 9076680872263355498518) (lf 1006706695)) (node (lf 11068532865973856059428) (lf 9297978747454954586128) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729796874309) (lf 954857686519414828) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 138001864065092) (lf 16577798375) (lf 16577798375))) (node (node (lf 17043571204107) (lf 3187075) (lf 1098969576328708134) (lf 17043571204107)) (node (lf 16308953267) (lf 11543642156) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 1008911877701107776) (lf 6510223437) (lf 6510223437)) (node (lf 140203773452463) (lf 1130537662458789992) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12147925139) (lf 1597552) (lf 1071971067906097222) (lf 12147925139)) (node (lf 35737953542185) (lf 138552693194836) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510272597) (lf 138000521592844) (lf 6510272597) (lf 6510272597)) (node (lf 140204310323383) (lf 6125057699778824273932) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 303139) (lf 123158389522528) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 94565516541992) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 747682760361295894) (lf 17114587295) (lf 17114587295)) (node (lf 3326211) (lf 9076734911060837531662) (lf 3326211) (lf 3326211)))) (node (node (node (lf 747680011046158471) (lf 3391821) (lf 7674593222366639472676) (lf 747680011046158471)) (node (lf 6936768500368374268044) (lf 9371900831738748370960) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 127557309112456) (lf 8265105211006091182126) (lf 127557309112456) (lf 127557309112456)) (node (lf 128108541542600) (lf 1130511270958104632) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 783705509597364358) (lf 9664225296) (lf 1107986675215024184) (lf 783705509597364358)) (node (lf 103916265447589) (lf 105565196386356) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843385361) (lf 1008918474770874444) (lf 62127843385361) (lf 62127843385361)) (node (lf 1990771) (lf 792711608869699592) (lf 1990771) (lf 1990771))) (node (node (lf 84023517546408279781031942) (lf 1008913529518686238) (lf 9076870070726705397868) (lf 84023517546408279781031942)) (node (lf 1007679) (lf 139654889193596) (lf 1007679) (lf 1007679)) (node (lf 1007709) (lf 1130538755796418572) (lf 1007709) (lf 1007709)) (node (lf 8121131065) (lf 936825693676290060) (lf 8121131065) (lf 8121131065))) (node (node (lf 1026919682631049378) (lf 9664593936) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115557171377) (lf 900819985864507432) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892581) (lf 1130537656955863062) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 6789149498030877360148) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 792723704437309462) (lf 1204363)) (node (lf 22542605918217) (lf 810727101253877776) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 112157702848552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 1130534359360454692) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033271307) (lf 3490145) (lf 1044925280483328036) (lf 5033271307)) (node (lf 131403519221903) (lf 123155906297886) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 918833287546896436) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 1130533261996294212) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14026940559) (lf 12080930868) (lf 882806686732550200) (lf 14026940559)) (node (lf 93696104730989123407855654) (lf 109964048269376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852433477) (lf 747682759421771784) (lf 7852433477) (lf 7852433477)) (node (lf 112434676557187076642734132) (lf 1062946278210371592) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12416376969) (lf 1008901984982138926) (lf 12416376969) (lf 12416376969)) (node (lf 4362575925) (lf 8264961087021922041886) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 1130534357884059662) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 8781388847497343172622) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9463472261) (lf 3391797) (lf 936845489583292438) (lf 9463472261)) (node (lf 11611234443) (lf 7379508356586416799760) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 138546787581992) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1130531060959739942) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835723) (lf 3408241) (lf 1062946280223637542) (lf 112711552835723)) (node (lf 97318457409680) (lf 983080) (lf 97318457409680) (lf 97318457409680)) (node (lf 7449747527) (lf 9371909859828724056118) (lf 7449747527) (lf 7449747527)) (node (lf 9298226494919463764140) (lf 1044949473161969744) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013707411) (lf 14227767363) (lf 9076870042139403075640) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 139651399532616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839052823) (lf 1130534357481406472) (lf 5839052823) (lf 5839052823)) (node (lf 66528440377399) (lf 8781587002582412951560) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 86441664369572064459407374) (lf 954873077803057187) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 1008893186003435550) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 1044920335634071572) (lf 8523620447) (lf 8523620447)) (node (lf 17047716032) (lf 8560117990604973473806) (lf 17047716032) (lf 17047716032)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 1098960780235685910) (lf 1543626759)) (node (lf 97318390292645) (lf 9371810759746200797200) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047094345) (lf 7084369475098456277038) (lf 7047094345) (lf 7047094345)) (node (lf 16577781927) (lf 138002669371472) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 3416479) (lf 9002947947960004640806) (lf 25840603750411)) (node (lf 29140480991253) (lf 98967723868206) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965257) (lf 7896125307828606435400) (lf 7583965257) (lf 7583965257)) (node (lf 139654017663150) (lf 1130534364192292972) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 14295408773) (lf 16912769148) (lf 1108013059601662022) (lf 14295408773)) (node (lf 11511308765289750364200) (lf 14362280022) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8120885321) (lf 1130511268005314572) (lf 8120885321) (lf 8120885321)) (node (lf 1144050111280365750) (lf 7674584201973245181964) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1400995) (lf 86871082516496) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 864786790262095912) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 828747553654112278) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3514795) (lf 9076897040647423164430) (lf 3514795) (lf 3514795)))) (node (node (node (lf 22541129293829) (lf 3457359) (lf 882802294994272292) (lf 22541129293829)) (node (lf 8707709974640019669132) (lf 1008885488885170192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 9298167915131978907694) (lf 13758980235) (lf 13758980235)) (node (lf 15638249672) (lf 1130517868027969592) (lf 15638249672) (lf 15638249672))) (node (node (lf 1187857) (lf 878297594512916496) (lf 114361021104198) (lf 1187857)) (node (lf 103915996881045) (lf 117659824472116) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556881) (lf 123153356292192) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662515) (lf 792723703497785352) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546503) (lf 100059182333987) (lf 10671546503) (lf 10671546503)) (node (lf 1548467) (lf 900806791724859422) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 738668412469018638) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 9076734909961325903884) (lf 1024123) (lf 1024123))) (node (node (lf 1368103) (lf 711647908646338576) (lf 1368103) (lf 1368103)) (node (lf 12953526449) (lf 100063611633704) (lf 12953526449) (lf 12953526449)) (node (lf 1876131) (lf 1130494776941264932) (lf 1876131) (lf 1876131)) (node (lf 3195157) (lf 96766955929620) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p34771 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6248758779234a4402928c29701f5493e05382a101e54936250807b03122ffa925c01f01e949163158678a42b0b5c1cd50d38806434a86ac2cf067d434e07f81c1246943361d183ea914b099c0fc4889911244bc3b6913491131de43b8916a909348fc42447d18fa222242b640098c4e0024000852105c2107c90a835e8fbb2d2405a8ad88f670e848c446498f0a1eca250c31100b2016c02e805700aa12847c6903d0a9240c2250c311020e016c02e805700aa12847e490ff219e152614b9242894303fc02d805d00ae22947d3881f00b6017445290b90fba12848664503881a076c02880268943016c02e80571f4e0a7c86a828303820c4403d807d01fe015407a819d003e43140c984a10bc2152486c87712492434c32490d108ce141a250c31100aa016c02e80571f4e070407f80f5003e064c0ce90c5001e48c414f90d50506103471b8e3500f601f428190d10ef212842a3850d21b2192492290d28943166c2f284a10a09140e20684670c5a140c21c91f58a1a166a180c2f306020e6a452c31100aa077410987dd00ba015c4528fc71f620a0c02b805d053247d47e7524780f601f402e805700a2013c7cc80071f0947d60ee831100f601f402e805700aa06540ce8f851f7608642fb86010cbe19647e88fcb0ee219247e684a30d7609ac7cc800785c2001a452c297054e0a0c8fa4007800e000432087790c3a22928fac05d0fba43e488281c103ba0c4403d807d01fe015407a9231001e007c0c991a500ba06748758e5b1cb20c4402a91010ef2491c8fa85e10a92441c32491032493128c28251f5a3ea166a923c40d0a8e143488386492206491631984a3087547d60ee8581244e152a281c5e50942140a002c005000247d26cec8d90ffd232e1d581d48fab1f5446548b99b3e36742cd48a58ce607ac3e4d23f115d1b4e31d8051086d19263248009000e185c37286850ce622b43e488a5117217d43a486d2a443225c43447dd8fba0c4402c805b00ba0154910903124870774109522181fe06540ce881f244147d60a991f50ad94906443923f91b22062910c07b00fa016c02e805700aa3e9c7c28fbb03ba086c290865d0cb23f3c9108fcaa47b14ec2b6481f838203e23ecc7d9103d48ee03d807d00ba015c02a81dd05320a5c7e78f851f76148491091a51f9502b60d980aca47314849105237852a0a4c1cd52218012000430d86410ef248e23eed221246e1f7407f81cb0a0948de083805b00ba015c91b8fc9052e433a91cc67323e6107a0a7c8d90ffe053a91bc05d21fd48d62f481d4916322c4919c8bb11111f762f487dca46302a407a522f85ca3292910c311245e01ec03e8ab30826016402d805d00f201549189221206148c6209805b00ba015c03c8055038248847d3522f88260c44083807b00fa03fc057805b00ae01e402a87dd1566233427d847f01ea48847d447dd8fba48b607f81d4a443077410c865908e9202e910880aa4571b0c1585219a40a2042901d2031015469632c821890ff077410c478d8efe1e323eec1c92432041c03d87dc8fc7469443f47dd83a2015c02e805915162aec0d681b70b82202c40887e30fba226443f84cd0aea177a90cc07b24320eec55852298f0a086c32e865f0f65489e32f8218a44b077410d522383962a5243ec87d244323ac44c521f82b2057c013521d8c121cc290dc5b10a6148660e483c51515485e90085dea42b218c46c8848919b16b427d84b48fe723343f9521391d621f2908c867100322ec40048b7919a22da907c6fb0e5d48362d684b4a41747dc2b551f5a3ea1ffa904c8d910c5481e45b88cd10c948163ee887e905b237c41652038fc622642ef520191ba226a8ffc869112e20728fec5b5097547ee1d691d2a3f315b48fbc86323eb236444351f390c6236445751f1835e06cc07a51ef8e220e9c3c851ed8cce47ae0f29084a3d31a1c35c51e791d21bc28f2c65b0db1478e11e82ac8d03195c33b467f8cfe17dc34051e18c06182436c51df8bee17e436c51dd8cb61d7a8edc6f311d323a447588bca3b3058c217853891831f7446047a18f02172436487a0a3af0e3c15a51d583be07841cd51d3847a09f28c4c7810d9246228e8c47f0b35473e3c183b50d6a1e728e6c6670de5472e0358099001e03d28e4c07101e946ce1dd91b2a38f1f743fb8108a38b46d41f347f990b604243efc7df0ff1470e42a883f91be20fa481c40f0822166a480c9031202009a8e0c0c703de09fa8cdd19b0de946fe16791b8a37b0e8c59e51bb81b6172c8cb51b9847a0ec41cd51b78efe0d6438883e70f1e46d646e8854a3670b2419051b18c6e10e28c2c8d710411b868c283ec8dbf1b7c30086e0a35f036c8c840f981f2005c07d51ad90a60f9a8d5c8f310bb0f9c3f0c7e110b920ee3f0883aa3531e042e487a6a34f1f2445285f4a347468c3d351a5918623ba8d1c8ef106f230c41b51a187ba0f443df483391d620ca8cfc50d0a6546763788793233722fc46ec8df11b9466603580f4a3231e048c85197835a0efc1f581bd232b214c8c9c8eb101546462e581ad0d920f343d381bd231f23c4409c8a11025463647588e8a3170ec413c5189878217243d3918787d6461647488eb10a5460e27183ef8b7a177a1f6c3ef06d60fb28c0c1ad0b820efc0dd517f8d9a1bca8bec47d096545ee34883950b35) (ReplayFast.packedGroup 6 0x209c21f92bf0a7e409295fc05500ea01c483b8f9b03b24afa98dc7e501154c6684e802d1fe6068c322840700aa424c3bc92c3115a235c436843f0a7e4c5e0ca9024a6134c24856531384da09841cd441d883a4c4c849819d213a191420e93132126426c782845d006201548129315880a068c7f9853f0a4210fc20f920910dd4c4e84d8f050ef24274117845d00624b9a20ed09b083a00ec97d441da13642740358f9b00de41dc0369025219e42ac02a841d258308940d390928d2f225c413441d83b24b040ec8445080a19c437290ad2612208c41488d910a2229c4318875083a10fc97486970a7642c42fa865b0f521bdc3ae530983b208249788207062242c4141865b0f524c24950531184e2033424284b1213600c420e530f801a005c30b90ab0c3609c484d84b101994c3630b8672a617196c3b393098c121b8a983c4c921594c1601681951fe54c0e35c93018c121cba3f4c4050c46147c20f4553836a1fa4045808d01b64bbc07f926b1f3515462a885890aa54bfe286854ea5fb1bec31b8612a5f706847f952f98a42107a97bd2e925eb4bac0ba51b1881a46c2979c04725354bc618d92dca5df00bc0158f5ea5db101c21f817325d70c3c43852e98c9e151421f52e7a5860174972c8b301160d1644b87ea86870d0c1c38344a5c700fc0878764a5c318ac33e525983ae496296fc72f05a61b0296ec1d925ad4b6e0ec8317044a082493a8674a5b30764111820724f6022a96bc64700ca082296ac6fb0ec54b4e0ec813b062a08240ba92d1904a0c3e45d880686170c3c1bf830aa59f06b43c085bf079a1e948c781baa59b060c965c5d50a9d4b26316867698974b2464b83a918954b261d1839f0742314a39cc1db009207d2399c0db01ba2de2360c7390bf61cca35ec6c10bf21af2963c4fb0b5a12f2962c77f0b5202d492386a504b6238c417c8c3105d334e388871519a520c642f8830a587191433952c1915a235c410c821257f037410352bd84720a3a95dc63b03f94ae605080c8a56f1bec39852b587aa0cf27ecc611004d3efe7ec8fbea2d34aac8b492b4a563139c9584fbf9f7e1dcc7e152b5a55644ba7ecc7790eee3f62959c63309621b028b4c77722d14ac606e86cd1fa9468e147878123454abe42888b4a55b18cc8f450cf8c8a191c86741e983ae00d412981e8a5571de43b99132a5531bec95052a7814203ca3b2c0a101991d863b086030ec94a96885910d0dca442210dc65f043512561e88494a54703dc11f80a104fd235620685ab0b5a10ea427c8f306f6217c427484591aa2112950c65b0f521d7a94fc279050208fc065529d8ebe1d7419d854ca537028406552998366032a94bc50f0e0d4a5643788c791b2231a935c0a101e92ff69359108914b22945fe529383be08fc0135291a4e20232947c76b1a814a3618b8208a517006c3095289853a1ec436d52878ee61de48a05285853e04641615283880e01a421f48c991762322940c2cf073549fe1c1839504ed49f60ee865d0c2549ee8c287e4a4f349e4522870f148149e6388871514e92066044881924ef23643f35275a30a22b2939c08924e321b446b87e4a4970064925526f88c6112c697526d847a0aaa470ce8d05c23732441c8e111aa220a8cec77f233949ae88787692221234e32a86788fb71f6c469526987461e3a933c5a30f194996202841ca4c7235c43652618b0e166425a525f83ae07a23c7c77f0f1d1bf63c386fca4bb101430d84570839496e36e823d07351bf637e859aa4b30b8430e803903d5495e30d84590ce5211e1af882111ae211a92ac23d014e03ca069c1830baa0712067c0cf001e034a929c5b1084212d2928c1ad0792039c0de50cd877a4332924c7270e42184a923c3a90d4a1e4a91dc3a30b4616ec91cc5df222b0fac869c89f1142216a24ac23d056e0ac2248c4910aea12527e7c5a90d3e46727e6c1db008618e417d81fa9f8f1f9c3e6c00b0f9a1f2a7ddc68d09053ec62ef87a71f4f463444c4bfda1de1dc488a48a58ef21db487b452b87ba1922294c62f0cf5128691987e887f318740f4433583ba0ca410c4007800e016402e805b206240f402b8f8d052e03fc197c40305850a960ee8216852b0c0c0b24007820e03fc02d805d00ae01540038fc921fe433c0e09250800f016c02e8057000e3e9c86990b880fb14a4295859a801317640ea400780ba015c02a81dd054a3ec40038fcf0532197410b4007800e017402b82a500120ca419d8fbb0ee23f42004c007054a077402e805700aa06747dd8771244e3f42003c05d00ae0a947d881dd00aa00249268fcb042e084c2fb8329066a0cbc7dd805d00ae363c6c6807b00fa06547c29239114a001c7e3839b1f32491c12f81f88013017402b82a51b1e36347d881dd09420a545fe8329065e3eec91b83f900ba015c6c78d8d00f601f407f81951f0a22947e582c5237e099c7cc800905c2494c7e348a580f601f402e80572472001c7e38f99248e18ec4524bfd80ba015c1528fb1094201ec03e80ff00ba015c0ca819d24763f1c5fb84671f9617a49248bfd0dca3f32152c0ff00aa070492882a4a49b077432c8216854b017492682a4a49f146c21c42a59cb6396402a80ff0382493c40f80f5054a007c0c9832f073603fc1fd9234a4a7119c5f7524d80aa03fc0e09251249a077402e8055033a)) (q (ReplayFast.packedGroup 6 0x1dc465e4a3fa126384404c8a2514d62924020835b06ba28fc52d82cf07560c12708c12f210521a61c782aa8673424c84e8407007e4cac83b80690ca6420c092809908d6426c98b9025032e3fcc01d8521083e21a4430889711ae209c436843f258214ec858865706724d2c3b143398ca601a40ec8e131c220c4419c833304164c4c14182bea62f01a42038315262d4a9e9538f9aa6574c54468d09d0cb2077410c831111a2426c2038067262f14fc41092faa62b066c81248d18cb211ac96448218076148409d841f02ea218409cc8d7100501ee854807b027117c618a82088aa71034025933680ff17bc2f685eb0a8a4ba418c887311a21d3203dc55326c641dc1119093213a420c1fe807f00ba01ec2f785eb033a409429f843f10e222ec403931506224cb22a9d09d2106154c849932b00ba01ec2f885ef0bd603fc04587e70fda1fac3f288d910a2225c46b87cb10ea209c21f934520ee208410482071f360a0c9aa809b001605b49ba455380f618549b98003005a3fcc99090770aa64c5a9b9c07b0be217ac9b9934520ed4dde960869725194dce02e80ff01164b643f587e50506225c46b8827104208247cd831526e603ea946c1d925194dd640f9024a6e70704812537190c6148446c88870ae14dbe34286a6a62b101c1b482dd034606747f990250a7e04ec21f886f11b21ffc0a646f78a7e10fa03dc6f726c601fc03d909d20ee194c20382232126068c0ce8ff3204a04ec29f9315087e426c438862d1176201c0ba831b26db4d44858536b827605d237bc6f721394da614b924ca6cb181430380268def017437b90b126c641dc9b39025260a4d929aac1d90fd6225c4139354a6cb1bdc02e936501154d9e203831b25d24c7c34bc69710e54d9685887ed10a221d49ac536380f24d8632c86790cfe18b4238535f838249aa37bc65726861bda9adc86311b21f9c0455337896210da37bc6f721394afe257849f0b351bde95f907700b642ac37b805b266e424c0d1808b005a3fca99bc05b0116000c2a993052049154e329805b062a14fc0ba92ed100e22ec2a946f78fd61bdc44b8311266d4cae016932aa6ab081c9a3c28301ed4afe84e81dd0cae085c95f9082866b011c0654139a15204e49ad8335268e41dc841822321264274858805b0c2a17c42f586790caa42b4960887310da225c46b88270fca4d54858805b06364094043802d26bb06647f9535b8c2a4d429a3c659268d4d6602e92c0a6af1e543df529186620cdc1cd4335866a185433c43358cae4a4209cd0a902720cd49a990b10c5201e484e805d0c9e4d0c30286590caa41dc85682232126420c33f8471258221cc436889711ae209c3f2935707fa0da40438029005a4bbc7f984b102c210ea9abc1d906224d56105828305123e6c1fe811d0585229e46c88a70be9234644b88d0a6a718a49a8c6570cf11f563ea8868a68f077410b9083052e3e6c02b93210c5a18ac84d90af00621fa4984d277010d0cd684e90ab268e424c19a90772612180c2fb86550cae42b434290b10ca6076402e8407258221bc43688d911ae229c3f285f5010e1be4018802d215e426c7f993498a5a0bf439a530980ba4d4c19a90770ca64d2402e9351080e1fb4428887526964c2421f5349862201749a49025065a4d4e85892c110da235c3f29351810e00c484d934f8c5a19e29a4c05d080e14fc9a4843ea69b028408980f6a69717ec33c433580ba101c0ee8659066a08648128311065642c49748545269321b443888d711761f944038087000605d29a3d09d044641dc841934583ba196495f8216a68718a433c534183b2016c946c65125194cfe1888218811f1a1c35d408d811a0004047533d8656086299dc4050062107a99cc6870db94cde413931ea66b195436e5301a6021ada999c6fb26631e54397532f8f521b7a996c17502764cae0d18ff2a4ef49dc431532980621fa209cc13921514afe95f9327852e4c96856932389923e6a990c6590cf14c7e0ec865304114c7632c83348def195c37b530b880e07643298209087e0c44984c53b0ec51bde32981d9080e1f9c3f687eb11b2214444b88a710ea209c21f82070a760a0c37b8762a523427402e90b125224b0209cd09d261241dc32981d900ba101c04687e70fda1fac46c8851112e1f2c43a8827087e082429d853f062240949859083213a01742038129023a3d7c9778f9b013a002c09c81c703251bde30486f70dba17d434290aca61741dc02e84070ca602343f6885110ea10fc29f902503b21fac44b8827040e0824188853b258242c4141881f1f36132485687a926154c2684e805d011a1fb44288875258242c432c81dd2612409419d8218a613101c29f843f0c9642b495f9082a583101c327853d087d4afe14c924ca19f013c0d4441d80aa1074782806d00de01ac84e902520ee433c7cd844f25824afa410c1d910414afe0ec84070a7e10fc4398897104e081c1449308883b107485580ff00f24afc11782270106424c841907707fa4c7484e8645080e01d4812866300aa006c006801d1c2611dc29f843f10e6225c459866d0eda1dcc85890af0df6197c19586372542085497e8437052611f4348531d8dca0b0c14c90aca57f119495f53198346424a96ec647062a1de496e927526194afe98c909d0c8a101c02a808b0fda1fac428889710ea) (ReplayFast.packedGroup 6 0x1ec033909c850301bc0ee8297042d09ee13d8381050146fe0da80f4a1631b9433650af80ca07649b592d125ad1fae22c87eaa15700ec3f5509b8c8632f497845538c66154a849c3d5237d420e037886c9053214441445f1844a17c203dc41d034201ea83bc47f09713fce08c80f490c7003c07b48078cb64c4203dc07b034e107203dcff300f642743229093100e41dc112909b2105201e84e807b2126113c7f98645080e10740ee806f2136409409d853f10c610fc85888710cbe22ec403933f26d5426e0cd841ca107409429f92d29f371a1c3094f5f8076495c8f987ea9e0b08943b7928d197b49d43394863880e32f2404c7cd10dd1076782841d00ba427221cc80902e9107603d8f05087208bc849819d083917ce0ee832b0cbe085220ed025083a3fcc03d8f05087208bc98c421983ba086410b8323246d107603d8f05213a10e4113907703ba08bc8499083213601cc7cd841d21620cac32f821505324c1a20ec07b1e0a10e4113907700e63e6c0068453080e4ba42a2886f0be623640808863083a3d7a84dcf05027601ec84e8453080e10e4113907703ba08bc849908310da42c4974854510e222ec403817506220864109865d264d21b60ee933c88733c1403d84650871209e08e80f28fd7101430d92f88873209c3f5853b1e0a01ec331909d08ee101c322805d087e21cc436889711ae22cc3f2936d26c642bc7f990ab2586495c30a909b081a013c21c50aba6c63fcc03d876d21624d8484d8c6f8062022a413c827212522d60da81d4904f3c1403d87790fd614ec331909d08ee101c322805d087e4c94439886d2136225c46b88b30fca19cc986808b0c2a42ac2a992ee8fd731bc41381990fd642c47828ff3116a4272856c795254d22d602e92c124e24d8a3f5c82718de4d7463787eb1e0a4274016807b00ba4b9c9b18619116a42bc9b99076904f409403d8663213a11dc29f8c0e8fd731bc782807b0cc61db43b990b1215e1bec9b9907703b2191c02d9379204a0cb495090ad08ee06647f993630fd6225c41382070d9a30429bcc07b0eda42c43b990af26e641dc02d937926c6022c7f9803126c2426a9bcc07b26e641dc32387ed10a221d484e86f7880e1bda9b9c65f06564b52992c03125ca495a982c6fd0b36051428c52a784e24aca927c1410b3531be782909300f61de4331909d08ee01746379025249e42c49139077260a22d60ec807b0c8a1fb43f58851112e22d4413930d0cea081c855828326e5493e02e807b0c8a1de4960853d10e621b44e1889711ae22cc3f288850ce6495c045856d0c2a426c014924ea44f01d40ee833b244d31be782909d00ba01ec331847721060ce429f9077254e31bc14b82992649107e202841ea6ef076410445f183b2191c2f852a7850601ec32284071e0a017421f886d11ae1f9443788d910c6023404580ff0052000c97792ed083a06d406c92a6a6eb0ecc1cd53738d9a42b432d9338a6231ea43ae530f8202022210dc07503ba0cec10d441d81fe420c782807b002e4c3c988841ca66718c4999536d8c321dcc9615363805a022a982d30501154d8637d93498c6e4d2299ec65f26794d5634387a90db14d16344859aa55f1fb49578670a66f4abc3f6532d80ca4b4a995c5b10a6510e629684389f6316fc7d850a98caa19ea03dd09d26564cb4782806b1f3642a403d8655260d01ee84e807b088242a422192c921354cb684e845100f54cae84e807b088211442218f0521360114841812f01314c5631185250e39211e1118317108e4a323fac8d70fe9212e00f80fc8f9723ac425837a829b0ff4162407b80f642a43e581a702994bee09d92f78a4200ec0a94e13825209fa524c5230ad90536854814d00f5200e1d8830c8fff1bec3ae414d8f9606749b090770f9601548128f05213a194c203853f087e21c445d880710de23643ff81a31fe600b409d81750622420c1fe836905ba05322f9c02d027617cc04347cba13a292403790770ca6424c0369025062a101c02a8e12867314fc19c45f38fca235c40187ed10a221d43f388d90f96101c21f81730be603840054a49a13a0154524807500e205fc0c3818520ee424c78282231f364c8c85886570ec61bec8578777032a42bc32990931fe60c2c01682e51732039c96c51a58c121b72524cf052126427402a90250a7e292419cc407067132f62a2831925ed29269b090768cfb0ecc18243398446194c19c807f862a4c7a03dc07b1e0a42a403f81a70336424c84e867d204a32f429f806708d6426c2038a4925f532f618883152349292698b88210c2a32f233ed315212603fc04c80411fe6011484d801300ce101c29f867d20ee0c5452493168cfb196410c867d0622185441051a5a0ee14e60ee91a48a6b14d42c08538a64701a49bb5317827614840ba856d10132024428888c9c2714fc21f88711176201c0ba813b25f501fe854807b1e0a069c03f4e11881a10e219cc697087d01fe849909d06721854990907700d232f4841867911a6195c85690b1062e14f403f90251c2229f40c48a549c2304649914cbd8ee24db219cc3392629296e2fc86dc94931ddc3b890af216228fe315935091a316442c5854a86730ce47af9093213a101c0b3806711a241dc3298315147e11ac84d853f006e10fc43788d910c61fa4857862b0cf2195c85883430aa2))) (q (q (ReplayFast.packedGroup 6 0x37e243925c80c7027c220820908d6037c7c88f991f2e018c329819b1f1214fc21f8871246623f27aec5210ad923f60d0856d0a423e0a06fc07b11fa17c406f48878a42106a2f8c4c100f5098629f936a81bf04bc04f820908d6426422085f10336408c03081a7034242447f883150076148409d931701be0c4c2b885d908061f0c16282c307ba1ea413082b48be3027c104846b2132110403d8f5d00c207640cd81a1204642847f8451d87b20e6a104c09f088208247c88f9d1f321474031819b1f1214fc21f8875105217c44435275a46621c27add2c10a7a49d2104c07b041223f626090748413069c03d82090982427a2edc6330875082628e809f08de1034220807b012e066c0d084c1214642447f8931f2046089431b8315265a3d6c10483130d0e176c32d86fb11fa184a93ac871246615ba443c1a71f2904e603285f081bf101403081d9110e221490487cd0272461420f81710bd6037c10550a18076027424490a0a15b4dc442f50a1880a04ec29087c710c2106a816c5ab0a613d8637d8806841301841048f5b0c32130485690a49eb701841048617098242827a6c5ad09653d1e0ad81489aff00dc97e4c998c46107a40ac0450c5a10da28ec6470ca6427a04fc815013e00fc0cd851d1f123e6429f80670342048c0d38f83264a3e547c883150ca64dac975843e8a3b147403d88150342069c2608c989af700ec3f44c9980f6326485490a2993342447f8862d0c56426429a830b1932429228ec51d00de027c01f81230131337e29e902c8a3b069c40a809f0336068428e8f891f063e547ce8f91264e3e624dfc53f2659147603d851d0982424228ec51d0982427c7f89075044a26fa4e0c871061e4daa4dfc77921564c14953481580f649d496247ff8cae1ffa2f7c2d50291177696e907c813f027c0cd807b258a17bc7a38f971f1212247cc853f19be06847c185210bba33922f7c07b013e4b140cd81a10a3a017c03d84c121323d747f88405006e0274244813b0a42106c43087c7137626fc2eec5b10a62164425a45db82063d647ae8f4d0afb01bc96d451d8982408a189c53f0a82429a04fc19b0bde3d1c93a807b013e3e743168f9921524ba204fcf891af635fc0228f99080e019c29f8645138210fc4378871061e48cc7ad85db0bba06840d38f831f2a04ec019936b0ef205cc3e683130ada027c0de851d102a15f27adc56f0ad61dcc28d92ec8bdf17bc03d90a31eaf19549644f51886e10d431b85328bdf069c0d09275008a066c03d84c12046427c7ae90911fe2017c04e8779027600cc2f7907500de026409790809e9b3d447b08f571e9a3d6c993c225062a14fc857532580de02622f7c1d9062a17c41128209104617bc3e6531fa046427c8489075214a017c18a82250ef2186410450a38986130485153198a5a46c28ecc76f23b149d603d927508923e6293ad2750c5a42a498c807aa63b175c0e253198892130c851531188fe02b2986ce0d1c1e166a985c30f001549d693a807aa60f4c0c30d803b115e482420f53058aa64282981c61b0ce11a5e34b92d6a5fb122492e4c998a420b9464c52f98c6610da978d1e1100d4bb670886371f414ba626084bf1f3d4b9e4148206a5bb4214112906ea5b70a6496cc65d05494b1622a844921314a76400800aa4eb117c224909ea48f01a4985522992064c12911c65f253947be03392eca3b3191c96d51b380b64b628bdc45325cd3f3e3bf8fce9e0b191c782484780b6211a19cc069067142ae11292dc9ebf0ea496248eb83ba48a246fc78922f52366206927491af01cc7af48cf889e4db2461c40d25f922ee03493669157101c974407f80d201fa1fcc1d707f122a63bf924691430744911489f8b6247620dbc1ad036d06f60d681bc83db075c0f641eb83ae07aa20cc4050831106e202841a912f0d2c8d941bf835a06fa0ddc1ad037506e60d681b884170764105443f880e10fa103c1d9040d1e8e3c087a28f4b1e043d248958efe47ba3c8c77f0f211e4e3bf87928f4f1e043d3485f88b242aa40ac85f10291fee42f87fa8f9f22843e748519142227a3ebc8510fad1fb642887ec8fa7225c3e9488b912e222a439c89710e521e646188789057230c41547f791861fda1bdc8df06f521de46f8876909b23ac426484191d62102449c8bb119d1fc646c87f08f8f235c3e345f5915617d2448c8a90be915f644a857c911f22442be484d911e15f23e7c8930af90dee426837a80171f3c00547c78f8e002a3e9c7d300151f5e3eb800aa5df1e543189302a5af01a498f52bb88a24d6294bc1db257518863c3929683d318840f440d3835e034a7ddc40f1f7549462e59250a4b308ac92c45298cb214a20a4c1b102911c1e3c387068493077c124421583ba0852241c40f090507f60ed81fc83f7076c0fd41f783b607da0fcc1db03f110d620684348877103421d46918f121a4216dc1e105b51466208851883eb076c0fa41c5835e07123cec7830f3910de20684368867103421952d380ea4c72968c07326d11b4e20686d2a39f16d48e752a7a0ea42643238cbc80c7018c0348f90a4eb129421b509d871e0e2419f4217804e181410b441d854e1b7a109c50d0a9501ee20e819b00f503ee0ee80fb0302084a812c179004d3d7e08c8098822f045c40f4cbd88b23d7a104c64703b232f4104407ba04a) (ReplayFast.packedGroup 6 0x46fe144808924f6081a1f8c21922c10c968df808a843312fc8bb4171a2ee05dc7a28eeb1dce0fc40068029270245cc9be81711f02012c024804722a242d480d821f0452189c8739119227a196496882191fb60fdc1368057064a45b40828087237f1f9c90492f0864b04b41624171a2324e048b98029001a003c0bb8f4526da439c10f864d044642d489e805122a245840b88325097e45b2192d36d21ce18bc8b0864d02ee3d1402d84c9010e3f6c3f387e5024248248c287e922f20bec07b81f705060adc105831106d105c60bb8f45043e42d4026901b0c5e088c89e805b001a00440078eeb1dce03fc0808fdb07fa0b0c1628283053608f40f78267073619e430182db06220c94105906b104a04ec18791bf02e14e0e0ce906aa703003400781771e8a089c873911922c212fc264916d1fb60a5c09080f687e30fc48bb537f88a645829bed16102ee11447a2537b80ea4b8a1f8d16102ee3d147758ee7097e45b42648fdb07e245cc113822f045a439c89e9119216a01cc14b9243054a0c8c19385f726f307ec0fc82f704be0e6a1f8c1771e8a3bac773911902424b44873821f044642d489e862f03f607e4133825f05de0e6c14d83f105854bb60bb8f450882113422392eca6e345dc9b6d2d10a914da61349304a6cf49c4043536180760b840f5535d80ca0c549bb53598c7207ea9a3c03d088a07ac3e492c2a67f0b3c1ea8340a67b15fc2a753278762474a98fc161233d4c5e0be8148a617010c03792e2a60b18bc0fc52fd807a189c97882e110d61f640f552f18a42107a0bbc17722314bb68b6915125d718b446c52e98a7e112421f52e38cb218bc96ec87f054a07ec84981f8a5b318ec0fd4989871209f20bbc98921ce15f48bb81770a9315247ed52c988da19ea962c04508d20262953c63b03f105d609d930b02e93e5e13481f89313066c83591610342406c4c481771fb6018432986f70a7e21c4187936b062a3e5a94ec6f70a7e1f463e88870901304ec04e8033080e202437b528587f23e8e89e824b02993e7e02181f4931326247ced173089e45824c4c9891f3345442219160937f00ec202813b253a4bea4c4c44102ee3f6c31690a922ee15262649160850311248b041779f3e01ac08c8177050245440c59173008a02648b08f9d0882066c83580670a7e1bdc438830f26d60c440d3913d044a152487342819f2e05dc08c806b1dd63b9c4c490b5008626fc8b9822521ce0a0414b85f7248607e40fd82cf04ce097c1cd83d701f126fe02189bf08824b44236862f21ce45848b681f90ca609a47c084891f323e7e0d0901a9f33221c9538860937f05dc08c806b0132010c85a81a7227a2626115821d22e64b44873481b9002206a0bbc11900d6068480d817722e6062c8a8803b1312010c85a8627034e44f417081eb1036200497d928493130464035809908823e620c5c04508d602620bbcf9703363e740d0901b0ef232f48a8806b0232011404c9161080e11040c58f81006641ac2a8813b0dee019c29f89bf10de21c44c490e70f9a0c3c14b809b02ed3e667cc917325a2439c8b089bf8ca6069c0cd81a1227a41ac4df901a9f3b18fc323828121cd3e668b086451f45062e9648f9f22da3e74050803f023201ac04c844125b242d430e8f9922a210348b086450ce222b49318f830dee439c83581dd052e062c9214f99a5b242d4035803f0232026422092c91f3e45b47ce8f99258a439c31f8280a5b301ac01f8119013211049648f9f22da028413480cd03f217dc211828122a23e6487352c9814200fc08c92c9216a09a40644f9f814204640358f9f259242d413480f503920b12964c22b1f2d3e7e08c806b007e3e7c04c52c5807a187433888af241248fc932925f090a092c9714f9f814204640358f9f22ee1904220846922c245447d1cfa3254f498c37b9285833641aa7d1c61b10c222b442f92c320361de40d2913c9f3f0a7c07b4f9d80d61ba48bb9119053e4d327ccc6471f3a3e649814f9d915e22b4904918510be406c0d28197227a04e48354f998dd245dc88c840325093e5e0d3913c9f2b191c113820690871f9c3f2923f230a07ac92f820726ee0e9416f823907860dec4218320897b016c1139362896f12dc2c184bc9f131ea497848878076221a7c1c65300d246149a3820699bf29f4540855714e5224e15392d8904314fc66f418b804e062c0794177a48603cc18881b502ed17c628b8703029117ae457920909b64972031c5f100c63e6204fc40303a9018e2f88063013e11042f58f9f0c96066c7c480670a7e1bdc438830f00de06840d38f831f2a4dac188831910fe197c7d145eb880e01bc220865d10fe0c440d0819b1f063e24033853f26d60c3c43886f70bd619144108f9d08d63e5a37bc0670ded1d3637c87e90e9a224c43350218a7e40828f7c53f0336407a84cc2cf060917c62f89098a14f197c15250a385ae188284cd099210142861228612a133018c037807b25b6428a80ec68f01460922189c31320453e468f9866c80c73e440318f929f43477c4694f918be2018c84042098caa4d0a031c0630412069c7ca87790eee1dc47ce8fa1147e3e8a47ec53f20390826104806300f6130447e81a72121035e329840700c2076409d803b0f9a035c8f748fd8eee1dc48528a3f214d0826031807b0982069c84f87792121)) (q (ReplayFast.packedGroup 6 0x45cc1138647050e4c648bc861908ca1dcc1f893370ce50a1e08a90e702ee3d1412891730c8e3f6c113844107e21f948c2805726ee0b7c143913c87cf180c8d242df822a439c0428315032a41aa143c1a3010909467ed828708ce0942143c62d215203ea142c02d08b64bc2042cfdb010a446409a82518d1e45b2042c08508064462071c85307d5021680d81771e8a038c89e811521ce088c0168fdb00ae02148b9825108ca022a128c11521ce02148b99119203605dc7a280e3227a00b47ed80570fce1f943f8923f230a49647ca90b505060b0412582691f02027408080b6810b09448b69119203605dc7a280e3227a04548738223005a3f6c04287e5230a0b0c1418284810b05dc7a28057010a022c080844125d63e02142c11521ce05dc7a282231fb6015c103865322c109463478fda81c705dc7a2901b022a439c7ed805701c645cc88c8465097a1f948c28f9505060ffc161901b01c645cc88c811521ce05dc7a28465097a00b43f392090fd6454463783ff01c645cc88c81291f0204548738fdb02ee3d1402b8465097a1f948c28f95050e0a1401687e724121fac8a883451166191c1138ee51dd219cc3b991790c6e09449c690b484a3027432387e7247e0d240ec83f903d6210c12882df02761f2c3e6885307ce24b2637c6150c3a186485a938d22f1296e31d936081c7045487381771e8a296c85a821f005a3f6c02b80e326fa022a071c0fb0fca46143f3811521ce05dc7a28a5b216a087c32a8349005a07647ed80571dca3ba48b084070ca61304103916d0506038c36e87cd0bf204ec9b488430c4e454252dc0fb0c5e234a40fc3450111206e02693808dff1bfc16d468f898245822a4c63b00a24b7208ac11522310fde0bb808d1e890c9e31d8051087502960528fba82e31914229802f0c3a4a1208ac17102290c8e347824882e303ec14c865d14b603ec14c865d054a003410a81771e8a3bac773817122e608bc116913d216a0c9c191937882e3234c07d411581f60a6432e811522e6234c52d80fa822b3f6c0bb8f45022a4dfc0bb8f4500ae0fc47c0817104db42d4133c02f011505c60bb8f4504d201240fc863b18de454208ac0fb053219747758ee7022a42d41528215001a1b7c36e83d90bf21a3c0fc81fb04ce4a0208ac61d022a44f48b08345116605dc7a284530ef24b0a08ac7e7247e05dc7a2802f07f2092c07d82990cba3bac7738215064e0c8c36e82bd0d1e0fdc1cd40fba2ee152440f826d22e645dc0b88f9d01f642d430e8641103619c4374916d022a3e0488c867302ee3d14015812127221f9c91f83f90ef23e8a40fc1771e8a01748b0481b9f3a04547c0817102ee3d144598345272605dc7a28171022a3e047ce934c8ceb0a5c40d43f18056015c98740fba72a0d144598f9d22ee09b48b9864102e24e2c8a8863b00a203ec33886750c321de49c340fba6be41ac0bb8f4522ee05c407d90e700b63e7408a8f8107e23f6c9ca87e5230a446413691731f2a0a0c374916d0242207a07dd177271e03ec2a4538fa72a0d144598f9d22ee09b48b9864102e24e3a07dd35f20d601d4136917322ee1ba488c916d052e048407d432f823a0cba9cacf9d022a3e040b881771e8a4e449c9c00701194e467ce81771e8a04547c0802b02e2022a9c7c6710cea4c0c30a86190ef245448bc913d271b01449c2538b8fce48247ce81771e8a04547c0802b04da45cc30d92f10fd2406c8bc9389809a0c0c9ac5387a27a45e49c2c2fb03f54d860288e10a6bf3e748bb826d22e619048b0936d02e23e740bb8f45022a3e0402c802b01154d3601592e4a55f00ac32081070dd24a1695780889f3b09b47ce411584da45cc0bb8f4508ca04520a9c15303d5142e14b934c898f04449af4115822a458210cc2891f2904568bb8219099212fc7ed811522d9086610c8029009601240239151216a406c0b881771e8a0174263834526c5131e13691732232186c0b8881d26c24a1210cd177043213247ed44c58c36142a10cc1771e8a086401790b5257209a488c4219814213148a8821922da129406544c582ee3d1402e817126b609b48b9861b02ee3d1402e80af22ee19040b88ee51dd2022c3f29263087e131426384bf0a1509b613691188b4b18b423385a4911f013c98c45a580962362285c41f24ca1694285849310f2223a9c1c11125714e06317937185f207ea8dfc2e326e102160bb80851e891936313926487e319340158101237d09b613683f0a6e318940f5531b8fda022a136d37d02ee3d141368f8100564e040b8917722c2192c9b880ff02023f6c96890e72636461493182070dee0a0c40f906aa6e345dc32581771e8a09b47c0802b270205c404487e5099246147ed92d10242439c51486cd040d4da6233867aa6bb058418452ed88fa1a42424c2cf0681206e09082be84db05dc7a2826d005200bc9b490b484db4e040b881771e8a4dc4873826d0fca2124045426da2ee193440d913d07e204b49c08171230a4d74103906b05060a2415f8fdb04d209b403892a290934bb48b0435f90920d7a9c0c1771e8a016c02b90e725a23f6a40dc1a320364e0c0bb8f45005a4e020a9c81b02a54e060bb8f4500b205c48bb867f22c21104325808b26db49c437b52eb88b6454402592eaa5db05dc7a292ed088e012c8a851b3850646ca1f8c3f122d9) (q (ReplayFast.packedGroup 6 0x48241a29401095e348284dc76d2135501611082271c02010c69054038c861db43395401808a010472a885f1b594ffe30d861d1caa014470053fd83de09da9fdc051009e380492c8dac9fb306c40d9860f1fb14fd62518436933326649b2934309794fce02e822901154d9e111808aa6cb06c40d99364933312f46aa8395071600a44cc8e5527e6348422d93430caa196432b8e29055a3964738805b27ea4d9c95d53f99b06132473453f78992360a9f9c4bd133239540208dad1aaa161c2ca85210a624fcc72e926109122d029f9c6290b1e1654236867b0cae3964738854b088614f46724999897a0e541c18051008a013c13b8e011a4236b44cc93f2a7eb06cc0d780ff020203cc6c153f3808a348401493f527e6196432b8e291cb239c429e8ee4a7eb18a421284671cba396425f808f1cd14fce3148676933308a410f8e4f1c5221b4969865910fe39c46ed831100b215049b5830f10e24aec72c44bd872a0e0c13e89991cca35549f98e55008a348425e84511cb112f60228d2100a2380412980290b1e165425e822d0452087c7308e4f1c5221b49698e710a9e376c2a08ad2897b12f40f453f39aaa39944cc85990b0e1654209848d09764fcc1298e01009a36b4298852116814fce2c38599082612ec6aa8e65091a0e0c1ca827d159d4fc602e8107010d4bde16e92f6a7db4fb402880451a354fb669480431c114fae0d981af01f926661c1839504fa16640d88587036639946aa93eb1c02094c4cc84b9097610349f68026a7df039c6c153ed83ba38a430385ff12f608849b48e609333380412981b103662664245848d1cba3954206802703ba17fc714843708d2348410f897aa7d7355473285990362161c0d981db0a06009c25d8e55091a24ea93dd27b0111266e1df83e8933306c40d989991336009a08dc11b23e11f4629e87d125814fa617d81f6a7cf15842b18a6aa7cb10442a653e38c6618c429753e187d2063e4228856831b06340c78026a7bf143429853dd86060aca9edc40d081e12ca9ecc7230e52184a8d1c23901ba468a9ebc6030bee1cd28d1c3cb0da2468a80dc3c72035162e3fd88a284bb16442c5854e84b309741b78258a7ab452c79e844722a51f3e3bf87ce837f0f340df42b38c7207f2157c2b307120aba3e7c7cf0f254efe3ac93be990f4f5464e8353190d4f561ac834b19714f4e9d28026a7a31a8c9e7c4d927554f36368828ea79743d47d1907ca793197c10a53c78b4622527afc2391ebd4f1628a8148a3db07941ad866723da0ffc84a53c380e6490a9e0c6cb27794efe0c48340a77b0f342e687a6a2f313b48bc53bb8c6a07e241dc28f107613429dcc5a90f25213e3c087430592213c3d253b78e0214620dfd18f037d48ae06a922a907320e414753b58c6a07da41cc81310714ece1bc82eaa76320cc14753af83ee18e431a879ca03716fc80d48a98b5222a29d6c47b09254eae1e086c9275317248bc53a78ba219229d2c20d25691f4e3e98890a6eb17149ba53a387821e929bcc5c926f14e861d387170f2102ee06080baa73f08f415c83dd05614e762e583cd26f14e6e36587a6817702ec01353998b1612e29cbc66721dd4e563198e108f9f1f3c4725393a38a1e429c8d1b50f254e3e2c884b8891f11ec247538d83fe0c7a9c5c3c50b8e05bc3a381bf06424e1e422880ea703197410a50b58e861e9485a877aa6ff14440a4537d843e42f29bcc6c90f4d4dd63a087a4a6c3172c07381bea6bf09dc9a6c63503f54d2633386f4a66f466c3c653198f2a09e2987c8c10de54bae286854ca50b080418f527786aa43ba938c47b09a147e60398026a3cf1b2c8bc4fcf89e23f3a8d2c0c504f945e68f387a6a2ef48642685173879a1e948c781bc8fc71f8c265516d8da21e9a8b0c7a70fc613428a8c38f04f144f6286852ea233169c3878790a1cf1a945b750b58fb623b2835c74b0f49406e3a187a49fb70b243e54fbb8cb2085241dc83b11013e8e31c81f69f3b09dc12086b69f3318c43988f818c121ada7a2c04d03e93bae31781f697cb039c5f24ee98fee2042772c05b08a2194c0459271087d3266290803b23f2107a637c62f1493010c0fc4893a37e0b8c1af484b807a46fc8ff87e8906b194c10346fd8e6a1cbc16793748d1f01c442581928b4b187401787e70fca48fc8c283f903d63e541d2823901f512f640e8345095f4e4c04540fb8c8e016c7ca937705920f0c257408581f6021425e829f223112f6042832f223112be1bd8835051d0fde31588d2860300c49ad87e885bf00b49b192770fd50a1e3b98a488503149464c426d8ee645ea128c00f014e0c040fd417780e6224a08ac6470ef2495a042c1771e8a0214128811521ce068c0ca913d20d60ce48b042519f3202140278251010a045487381771e8a087c1118227216a44f49c0917284a30a1c7c08fdb02ee3d1412891730b4a45b4082828105bd094612882871f0205dc7a28fdb00ae119416f80ff020a44648b684a5019e09a413642df87ee094608a90e702ee3d147ed80570fca461412891730c8e12bc9bb8c6f05be44f2257c34511661f948c282871f020214027811521ce05dc7a28fdb00ae03ec773864708ca3e549bb867305060b7c3b9913d22f218dc29693490876180c30484af093e1b6c3d786fc850f0214027811521ce3f6c0bb8f4504a2) (ReplayFast.packedGroup 6 0x14fc37b8bad14ca21d406c92e6822b035c74e82df00aa169476181151a7201ac037806d026236647208eb31be250e40d081d90ca635ac4048dc2822b045433f8ecc822b035c74e82df001a161c2ca822d045e3864742863b03f64e14a188e1081af399425e82df0b4a3b0c2c78595026a045469c806b00de01b46cc8e411d6637c42a686530a7e1bdc532886f01ae14a60d08dc2822b12f420982df0b1e161c2ca81151c8201d47598df10a523a140d1854d1b8614c429f852119c914a608a8e41120208bc1148ecd0a523862480c1151c8212f416f80751be23acc2c785950a7e15346074115806212f416f805512023a1411193670fce1f941a29209230a498c4598eb326524a3408a8ee11dce3b3432b86fb248d24062d28ec3026a4c6a25ec4431d650b7e33f8ecd12623a7422c82df1ad612f48f88d99120250cc69c4901920224c474e85870b2a01042988dc30a422cca480c4bd23e224c474e867f1d9a366448084451d65240625e82df1ad606c40d989010202026469c49318cfe3b340d881b3081a50ec0138eb3089e24c2a1dc2df1ad612f433f8ecd008a34e48f88d9908ca50ce08089ec897b12f416fc5a51d8604ac16f531b87fa48d216fceb30cfe3b342d28ec328723a7430d81b31cca50ec16f84852636032412582691c3200f4326886b0fb2497c11694331a714c6ea1d85a51d8650e474e861b005200fc02492651a723864435805d045a4c6a16fd43b0b4a3b0ca1c8e9d0366032c01f8049008e34e470c8dc300ba08b416f5439809650e2a1dc5a51d86114c2228d391d3a00fca1cc4a5253150de1ca83830366032c067804904f150d68f88d98897b12f42d281351d850afe15a82bea867049c957c03f0131209e32586530c9e3b747208ee7053217ca2d2ceb30b4a13046cc48198c4e00f440c925e8b4b39942d28d6b022606bc4138ff3853e03e2413ceb3097e3b72347c5990b0e06cc06780c9009612ca046c22f0119169605794331b3250d42d288271c8116967f98d3903fe1694347942b0c5e3acc25f88d31db916967f98d390056041ca198d0d03563864a1b8ecd08c608b430e94391c82016c95785a5011150e6a198d99015e209e0d981af00e612f414b882681fb0a5c07e5437a866366405794371c824b440398998a86f3864a1a8ff31a72087c34754359fe6118469c468f9fe634e402d802b020e50cc6cc80890fca461493181af1d66194c96b92e9087e081c1888df10a760a0c3474ff3a866366405781b3035e01ac7f984bca8671304759543185f214caa17c441010d50b62e681bca85739041138ecca8534a9c70c54278c2e089c33840fd836606bc03980fca84b397425f8e58a84739842298e589d6f130c2608eb6a84338741168ed09ac750846b18101020634c26b1cd11020a358aa10cd151a8e041c6c84d8d8b32163c2c385951b2222e425f8d8ca83f06bc0ea53ef9c52089c73051ada32646b250ed3ef143950762278d2ca46b06bc91a4ee58a7e3b92996c02d0346352297bc65326590ce64cc83950b1e0e2c2ca8d550672360c0808d2100da01bc6ed82ab1cb2153429f81a718c738a46ed838b072206bc727833d062a2e765ce80d918c50ce6006858f0b2a01ac03980711a4239647148ddb020e397419c854d08a214fc59a43398056110432986f70a7e0ce44378ee51c9e3674113821f034639847008dad0c5e119c0fd813b25ee3952a0dd41d08b2506aa0ece91089e3a62a0dc4431d5d4fd6319804508d24fd2a0cc58f0b0e16540d0819b034e14c46d8854d1bbe39d473c8521282f14fc4e753358d0e4cd2a0ac1b1036610340228026a7d70e541c593eaa8273a846e38e8905024fa47764dc79c3a3a2440d8dc6a82306240d453eb855a4faa90ed21d0d71503e27e91f0a81b114422d8e90a80f00bc0158d4ea7bb01349ee527380ba49cc95d54058caa1b6284dc633213505c602e8170a803196c9aa509b8946023a257c02b095d3e6e02e843e93871a1c93e4999897a35544cc8e611386393c3bc909b1a4200ac1178465095e1f9c1a29209247e22cc7cd840d1caa39649fdc64524ad3e6e3bc93fb1caa186c3f4811524ae500c7368e290c7e190473886310df607747cd8e68a7f706c40d9850327f63804013861d03ba19cc3238e28a1372664730909b133239844e18e4f097a5004a028779036206cc013840d1caa396430d81a1033636b46ed853f193150160228043008239547008dad04564bf2a00c459280e50327aec40d08e9270ea0089991cc212f47ae940d033a376c0d881b3034e5014013840d1cb211d429f89c2a80b426c7305401933239847ae819d0362163c0d993e5004e426e0ed81dd1c0238a4110890e9ebb26647308d55097a426c714886d1ce250146ed8f5d089e39627aec5410eda50047ae81a71a413d769ff81b1036608b47008503009a39546d6828523ee3d72a00d3ff2802500aa02c1b10b1e16540d783298652152c0c9509ba7fe00a41a48d0b1aaa06ac323909b280a376c0cf81991a4236b4232805b095e0b7c1a28e5511660144a0188431c015036220845908be502e72a8e5d281318cc9fa509ba136119422c8d21280f011472a509ba80a191c9ff8d55072a0e0c2c38595213639c4a0086730ee639b431886fb0f2a4ccc398816305f614c413b842f0d79500601488af1166))))) (q (q (q (ReplayFast.packedGroup 6 0x12f431487d1264a026403587ff1b0238d485484c91c891ffe2d2858f0b2a15340d3839107160cf41ca8315043a1ffc1558e591b0614fc6318a4e8fff18a40ba90a91c1a35f42648e1c8b4b375c10e8ddb02ea374a25ec5a5097a4c9403787eb825e048c4cc44bd9c5a12f43e8c12f0c4b048c04889988b4b36c46ef81b10b1e161c2ca81b308d614c473a854d1cf214a6290853f139e27340498026897b377c03281d91b62163c2ca809900d6361c2a68e790a7e194c25e93f50aa639f46ac8449101112f66d885870b2a14c473a852108863392192c0950cfd09b60d3826d00860c9425e8e811c2a087471e44bd897a08ac1128dfc897b38141108e2c864b010c0228325097a377c6d8800d007e26642be8e890c82011473a80290fd6116443092630dee39e225ec04300f208ac6e98da727da186c3bc8459193214fc706432587060e441828dbf1d0238541708e991b7e161c2ca85310a422bf2136c1a703620e0c2c383910b2a06cc1368dbf1d0239840ba83051c2a08741708e3d03ba01bca0a80271d3214c429089a284db069c13683251c520894727432583ba01bca0a89990246067c16fc46f013109b60d381b1036605d4136822b044238b40ee806f282a5064013426d8b3206c42c785870b2a06cc6e98da71c0a08946fe81dd00de505401385311c124f9429094172619067e255929882eb010c01a41159cba3adc6c140418cb61b7201ac26b277500ce2d28ec30066110401a8e9d022a386401e862702ea34e42368ecd1d661914020822b1d0a067c6f886f710de482497881a51b85010601985a51d8605d469c8eb308da3b3432280351d3a045470c862708820104430920924c622bc37b92c31be21de40cf8e84808300cc2d28ec302ea34e4759846d1d9a00d474e81151c32189c01e84410362107c978851b1b8601040b281a505ba3a143bc934682eb3acc01a8e9d022a3864313803d006611042c7859502ea37c42a6853f04da4fcc7428e65104e3e6c4379209050a068c6e1426d806601e401a84751d663a7422087e70fca4824931932925761bdc7708ee70c961ffc3d48edc82eb00cc03c803508ea05d408a8e19043e08a472092d31d0905d6759805d006a3a7408a8e190c4e00f40198441032a0c946e141538ac62a8a08aceb3022a010c69c805d001a01246b58029006611040a9808701fe0404a1a4153822a00cc021803508ea18bc69c81750fc9045613693890066110408a8ecd0b4a3b0c759846d1a7201741368dc3006a3a74290862f03f60bec7428153052b1dc43e8426d8b4a3b0c01981151d9a11b469c8eb3006a3a7431784411dc24ca44308175a4c64aec0a9d3511dcd04560ed80351d3a00cc0d8858f0b0e16540d981151a723acc0a98ee10a5e147c0ba8093032e009c6f893e5282d05d601981151a72054c01a8e9d1d66191430d81db088206c41c183910366370c01d92f110c2498c37b8df100da009c2fe81fb033e0c220a9c033022a34e47598645006a3a7430d84411f9a3a143bc93891b8632f464c82250a7a14fc7208ee7244e37c208ac03500f2198c23a803281af18e49c240358b4a3b0c01a8d6b025650e201ac5a51d8600cc75984691a7201742338ecd0c8a11040d8858f0b0e16540d980351c32140c028863b01ae370c08a942b045e01cc03a8e851b3237c42a693850a7e202477085330a46272a08ac5a51d8600cc2348d39006a38640d981b10a0600ac759805d08ce3b343228441035e022c3f2918524c61bdc6f8807100ea36647208101040e039c49889de81af00d470c80510b4a3b0c01984691a7200ac759805d08ce3b3422081b101ae022c1a288b3119e3b84296829481af18ec02885a51d8600cc2348d3908ce3b3411781fb05f23a1201ac5a51d8600cc2348d39005600d46e1804f0b4a3b0c01984691a7200ac2338ecd045a187475980d704da3b8206bc0351b861694761803308d234e42338ecd045a187475981b10a5a059417e8e850ef245ea01ac5a51d8600cc2348d3908ce3b34116861d1d66017432284411a1a06ac9b1917b0fca1dcc3bc876d24c63b847428ee71f361bdc29d884326e63902019c2df022a00cc6cc806b0069020631282e702a500ce08a82df006637c403680359a721144759403381ae3a7416f800d0b4a3b0c0ba80331a7200bc0158e191ad618ec46c403382ea035c74e82df001a16947618395070600cc09381331ad609f401a9428806705d425e811501ae3a742d28ec301fe0204a1c8d391ad600cc29441758b4a3b0c4808d3902ea04c425ec4bd1d66059c720858f07160e442ca81a70a9a3a1419e853f062a293a0bac2df120234e47598407097a39040ec80d71d3a01542d28ec301fe50e46b5809d034e06847428dc30a7e0c540ba4901897a059c16f80d500f201da25ec11501ae3a7416f85a51d8601bc7598d3908a63b34316865926d104562d28ec312020b7c50580731b3212f469c811501ae3a742d28ec3287235ac0808a24941712f469c811501ae3a7416f85a51d8639045058d99023e01c4a1c8eb31be235ac0158ee49417390425e8d39022a06bc06b8e9d05be01542d28ec31d66194c49894391ad604041f88a0b0fca039c8c28206926316947618901826a399225ec115035e0b7c02a85a51d86163c2ca806b00de01b40988d991c823acc6f8854d0ca6) (ReplayFast.packedGroup 6 0x5d604483f12659017e90b8792809f00cc027805f02ea4fbc14281f7133201cc31a800d04da07ec17d801d0722165472c8d83099239a4343865d24fa4d5438342859cc208b4700417582ea3482136ce61045e393a02fd35326860e2c32c858f0caa192402f862903ee266400681fb02ea348413682fb1036165498285870a6619fc20087c30f7e473c19385e908e109b671482231c9d07de024826c80bf05d407e8e291c02087c690404f8066017c02741698f2a05361ff87be80bf4d4c02f80fd02d205340fb8827050a087c25f8e34850b16642c785870b2a12fc98641f781fa05a40ba88d90716163c9a9814d0d8619240fb4169a6a6053436180fd02d107de2f483ff0f8505a6314826b006a00340438049072a0e2c9a186010d76498433f84fd281e0afa0a6c20901fa017c3148e4513463bbc10f8223006a09ac0438e891b8e00a40fb8ea127d20b7422d8eed28261be43b587d481fb18a4990405f8c524c840ba805f1a32347c314858f07160e442ca93510a9e0d1c6a2831b0a8232ec1048d3d0c921b2465f405f82ea017c0cc88d9009a00d202fc0fd00bd048629182e7194903f60ba867f041234b42338d3d097e34c2043c0510069017e0ba85870b2a14c4694805f0c5219e4301933080bf017c0ba8d170a4200ec2028d1f03b218a46a086230fd2218443388c926a23514328928f0df24c5438c91a705ce1e2c34187ff1a35017e0ba84431a59013e0198175036206bc294804f03c618d401a826b009a4fa4006802900a207dc16e805f010e4fb469a8d171a82186c22c92f10a421dcc43388012466232497d93151a321be46a2832d247a064a043c08701fa06746f640fd844e06746eb4087810e36fc76a8e990c460a12043c22708ca36ac72481691c61017e019804f0c6a09ac0fb82dd0a524fa401a8051009a14d4014800d0092078c0ba858f0b2a048407e886d0a9e017c0a680871b2a35e46d08d8908ca05a60b49328829b37b46f18da51bf205346fa4087810e150476c8ea71b9e186c142c28502d3484497d4087928605a46e780871ae905a602b8535035e0a1c6df8dcb1b6a352423286430eda4ca428f874d080a02744358bb102d21f5a143c0871ace35c46ae814d88ca1db499486f90fa9021e02b8101013a26fc74c8ea508ca0a1c250808680bf163c2ca854f00524fb468b8d111a3234546a2840525f6148409d809d00be15043fe89cb0f8d013e29481750fd6013c69a8d1b03ae053419280fd026a34b468a84c11a610c960ba81211a3203f468a805f064a05d40908d190b1e165443692db1a8a153c69e854107fa48d453d86e91a6105360ba80ff029a345403984bc829b03fc0ba832904e20532194c0d501fe4c6c6b14325801a0c94696941d1a22191440481a31a2d013e29481750fd60484480804f06523abc03989310992241ca1043298a5205d43f581211202013c70a802f00b221b476c83290a5a1f9404384511d5d14b693192bb1d5d0ca629481750fd60484480804f01fe12f44988101020a359c75f82710956033a090c1b10b1e16540d78075244e0ca2027c22d02ea1fac027800d25b6508470684bf099201ec6be81210979013e02c822d02ea1fac29485a5009e369c016840d08ca07742cc81b10b1e161c2ca81b3004e4c34039864512621bdc43a87ed010e03fc08083251a9d013e319840d08ca07742cc81b10b1e161c2ca81b3009e009c98680750c8a374c29f86f710e248cc29693950876128c23b452d8a3614b42b687731c41169611687eb1c1216940d18da68b4b08b42cc858f0b0e165442f886124c61694712886d0be601cc14c930d12621324a1045a5a5763832294c1750cea169429488428b4b34942d28d348ceb05d43e88635006a09ac0268049001a00a402881f725b626b433a88871a2a34f42648d2c910f26bc02b8a0b1ace3a646df845b0202021c3f6886b110e12144e786bc9417015c232822f1b62356473a885f02024c224e7c38307221e5418449ad8fa2003496d80fd13591f463e88d351a3e089469249ad935a282c4e78e7d045e3afa505ce89045e3b424e7c4c3135f36541178d86935b34c468a84c31a79236646c8d1b1a3e0874692432583660c924d1ce45043e3872413c07b043e38e23f5c8270fd634d24b9c759068d1f563ea9314926336541168d7c920f197414c9338920337b41168dd28fff09ac35c47d18fa21ffa46cc8d90452088c6fe48d99c5a087c70248439d0208b47024529845e14a2413c8271c7a087c70a4827844e08b46fe47ff9d02089c71647eb9a3e088468d47d1845e088c71e45a5845608bc68d45299a6a08a470a44bd836606bc14b80f2864b09c4064426d8c6a09d40fc4175833606841368325034e06c42c78595036612f43e8846d08d6153429481dd00de009c2d281750fd61ffa0bac5950b0e14c40d38da51bc614846ed8383072205d22d2c5950b0e14c40d38383072236e474885211cb205d60ba85a5060a0b844d147ff8b2a161c29881b3036201bc0ee8027035e14fc4e7890712e61ffc2be92d101b636323ffcdad0a4239522d2c17525a2018a294c58f0b2a15340d3838b07220cf42d28529062a0874413853f01261ffa413c5990b1e161c2ca8e5902ea4c323ffc1b1036626b44d780268a5316542c38531036206cc6d58e350a5238c23e8c1a7064a)) (q (ReplayFast.packedGroup 6 0x42841cd4d3d858e0e3c18f81ff056934e606d8b9e9a4b01249824c65877a319268fc67508e9346e039887e98cb0eec6324d19833a0c9268bc2d30735345606c81bc9a2331f406c8bbe9a1b17ec2fb87629723037406d8b909a17012c21d47018e02184a672c06b064932fe78f90bf197701bc92142358fee20ac0868235015e078c13f4c99814e0922631c0db175b172c0de4a6585de0e6a512c5d707be192250ec6d70c25282e3a8861293ff1b0c37949cf816a04224e5c24125d926fe1dd91c4935f171c0de49ad877e06f24d1c4e70de125fe06d919692871b5497649318fc20faa483c3d707352406120869091b301247cb48c982de171c0dd48bb8d3e13c48cd88869157164425948878d3e4ee2436c42102c214d231ec4230c79210e2108534906b0e3c13f482784f609fc11e82c284a306cc128481d8796479a40cc3c721691e063c08fb0850b111414248178c8e509a40ac45127e5202631393469003116485647ff87964e6a0cfc641033d1ff61ec93be8feb17248d147f18b9a45ca3ecc06725d105c611681708433016c10c45a58b9a16922b6c3c70ad9142e039850a8c9b00f432647d580d220d208dc06b02351e9631c93e88e9b169c9d0471988b64ca237fc62f03f51a0e1d191b686371db494342f58c6a0c6a09fc2f5027d19d602892a68ca311ac40a464380a24a5a312d39d1f4e460a311c5a109da177a2f9d3b304a917163f090cc8b4b0f343d2456d8b8a41aa2a4c3a107c914b62e69193231a06ec18c87a48a530d441f644c5837a3ba408544bd8b821e042ef8fb111321b0c8c9849501aa06f2256d0d30bbd12860c083d706790ff615682b1014247e21f8c3b122a20c1a194c3a322310c961ef931c8637012413a81fc857f1274256859a850b00c430d8645011645ec3f387e52412498c20f85591f350a0608892f28387070c1ee80f8827f04fc37f41ab80b63e520cfc617216105ae32f887e826f01bc32f8548822b06c40d9816a81a318c498040338bb21f02014c02900663482046c08d1d561154748408d8886112474a40338c4a0a04019808d088203444cc9299035612c40cf40d181260236019858f0b2a04544cc833900da15340468e611cb2376c068853f14c90346a0d93f508be3972046c115133200cc04680d0822b0a0401981370aa60afc9b2806b050a506c32a8114850b0a1401942bf8066154c15f8281006606aca0d819e857f0a0494c803303660324359867a850b06ac0cf4281801a00fc4cc41ab836609d4064419f9c02395401e82be826f049c0cf40fd807a189c92f40d19cb239a403593f6811f0074945408d8c5242a2014c08d0052013c0198e5901fa034472e8137063639a40d58999050a023a0d5c033005218a40d58137011a396407e804f0aa6395415f80ff05010afe02780330366032c0648485049609d47008627057d0c6e0689424826f00ac09b8d54857f49948ff925e811f39c404781051b0601cc0388e291176376a047c05d01121f9426092631b0601c404741ab81a23974019808d1cb203f40148079009e11c40d583391aaa00ac25f92731cd239c4142c65526a906ae019808d1cb203f40148629009e04dc258929901fe0a12068c033011a396407e805d005218a402781b30356395406880311cb20ce4142d27326a239c2140c03124e61a0473841ab88ce502207ec441088e1134a05408d9cb200344cc8013002a00cc014862901fa023473493eb27ed05d6088926a811b1a1c32a861300824d5404640418d6e031c35c40298066010401484410aa60a12014c0291cc105ae0ed8049004d0346255819f01a203fc125827510323802014c041009e00cc0d98e5900ba00a409b80890fce482491f816b02ea0344025804727fe39546d6841f0502146c9778e6c82eb121425584b11cba497472a416b809e00cc125827507f2380209bc1b3026d00a602e8033036603fc0b580290062032c2588e5482d703fc0278033036605ac065819f019212142588e5d049609d472a925d1c0221ac3ec83f882d703fc3228d0b015e013c0d5804b00924ffc72a8e0102d6033c12583f9102e20749319221087e499423d85c309b613120b5c04b1caa19140278033095639742f584e7260504de0148031005e395470084b104ea0342020c999008201cc7148041026e2664038804f1cb23b946ed408f9bb622ac738404180823962046c3910b2a1e543834041811e266402a8339009e3984229804100ea023401580890fce1f943f892631b06266403a80330c6a006c006801d06720e442ca809d099205ac6f986870cba49f436c81fb03f2092c05c84850d6e4f643d4870682d7191437b408d8c8a114c0278d471a9a4db40ba808d1ab10106020813780563552020cd8308a60ce4027838b072a0aac01984c91cd21a1c02092731ce103a630d9264811f26641ca838b2846396404782830556083403a8e61080e0ce44cc8055009e501c04487e50fea498c322843f026e35f46a78dd3013a03a40b5816f12fe1f1a09bc3391332015402780890fca498c322843f080e1fd43f381d71b0635546ed809d0f9a05ac074408f811e4fe472c408f80f204dca03927f1332015419c804f00661a1c84d94231cc23954044861b0fce482493286dd090a17dc04742878eb2155209bc339009e06bc09b8a1d13fd0a16730845d1ca9) (ReplayFast.packedGroup 6 0xb3c72783b100ea06540bd82a5060a2aec302865903de4a4c9b2839b0633348c729822f1cc508560ff82152792490c9e1865900ea25dc18c4bfb8e8e43da18ccbfb0e663e2c6e583191f7125de5c889769c9f32ec03782cf1d1138a677b8ef302063c6a6f9c72f060d25de77b8dcb04a308bc7da420195d6080474e81c901fe0b3c19e819b067e0ec40c28195031205ec18283091ec22aec1288e53216e43cc1448e4e84a307c407f8ec304a23b347148fa51be603644bb4ecd84463bdc1448f2084a309440794ec39c56088c69142019d3a08045754eb791a619e4688c6570c91080658a81c901fe344455d820101f23e92688c73301b234445cf8eb384020d5485b4eaf839203e2755c8b70d4d3a9e0f8862b060d3a9633286f29d4314642cd4e9d88063a1274cc5c7079a15b40b78e309d2b0f247244e9185e20e6a744c2a50cbe066c1a04e8584062c9a740c0ff2126374c0d980290672009c34980c7286d393e7278e811f5d37ce1d8839b1be605749494e81873601c492a4e7983de09e402082769c8b08f415591e301aa1b0c722942c9ceb19641564e6d83e20fc2734c06f214d399615882ab0cba3966037887e9cab1104339420387c6080a724c6cb1a2a39168c793bc859b0f741664e39a792490c03a85509b8f0e8c3c84dab8eb219226acc1670375353e39d85a49a7b0e8456a420384061e7c3e14d0786de0f92632c161061520d632d87668fa70ec441a830486f31b5c29542cd8dae1b546aa42a180e201ac0d442358b221532102c0f91f5d080e6fa8d07040608145b48b6b06c60b3c1d980ff03aa086e1ea81af030212841cd82a1064908161018df51a0e392407f87c303aa0f641b182cf076603fc0d7818109420e6c19280a71b8d080e6fa8d070406086c3e283b3069203fc3e183ed10b2215c46087db040a2d945b38ad51576075433383490bae139c9a486f30d261a8c3618b450a5616d439d879d0e121dea102c34907da2164429884123261f0c07f8b67162a0eec0ea8b651576199c1ee8dd3047a23043fb83b3069203fc0d785d723720b1c177820509ce14149a486f300f61a4c36182350a56087c39d831e843737d468382030436369c3e287c307ba03fca0f83ed10aa216441687f716ca2d9c1bc87d303aa16d44a883b307ba475455d82cd0cce0e6c877824518ca1e743578d7498cb4f641fb865714491f4e07f82c486f32b5407f80cf168a13c435180b51ee2096408481d50f2a078c06a8d4f06150b361d983dd071e0b4c1658d470daa184c9ec86af0f390b2e1ee86d7055a095632f8a2484670f742eb89030c26360c36b82b4843737d468382030f860f746e987c501fe2d9c58a83bb06a60fb4a0f885310b2215c8dc919310821f6c55d88c10fee25344a88b6501fe199c1028b4509e21bcc36181d507ba289439d8d3d0ef6360c3848dce840b08f41d891cf05e635646d542039bea341c1198c650f86080c1a48e4510a62c545758abb18ca03fc0ea88330402067419280d506f1080e3e283b30f8603fc1608c6516ca252c4a78b67162a2bac56a8353074208e47228e4d1ca2393c429885503aa20cc3e5882d0bae0f7c16382cb059a086c1cd90b71cca081410181e304aa095c05880b30d321a743e9428b8e56210a10dd38104362892119cb6b01fe39641618349076231943e283ed10a6216441987f710562d945b38b1515d62aec1008667046608c40f18e6903aa25441458b4509e238e4084428b8d6a09e413d8237018e0a2c06a8e549cd302bc0808277046e0a2a72cc0ff16ce2c541a98e589ab30f7c4a689510d6a09fc05780bf018e009c6ac80d509ce0422732c3df046e0e3c1828d4f01aa1b341474e5995d62c545b282c31cb22aea72ec795061539661008667216e3eec8774e5587be356419281792525341e3c287831a0d39266fa8b689c8b152456a437985220de4720c6c30e76289271ec5c922d938e606a8d189c6b064c0d44d9d877e318a0aac3a3237505460c38550800736740aa800302a138c68c781ba9c5b16042c884ba9c4b05841688dec9c43066c19281d49c3b07846b1485d8782217270cd3bd245650b270ac48d224138362bf93989a2b173468a47df8fbe042a42ec8db11ce14b6296885c9c130e8c6d24e0582fe40926fec06b013137d63c587c49be70ec41cd830503de4a4a6f8d1c7102137b60bc937e9bc7059c97f4ddf87ca376e8ca81ba86f32104419820106a20de26ebc3c90379374e0d882d12371360e0788d829b9f07bc0ae830a9b973ebc9e190b69b8f01cc07b4da79b8e369c61a4dc786ba0d446614379a50a0de41454dc395760d745b34dbf8e121e426dcc42127bd36d605784b89b631cbc1844dada40e1a9a6d5cc63153d369e1a98bfa9b4b464c0714da1861619d429a4d99a32a06f26cac68704f123ae1d8838f05e209da10dc21b11d601cc1924d8d8cba362603a82a49b0f0e3c1c083951a81360e07780269b03055c0134d7d88ee128e25184749af30b4c3834d75860e0c2402681f89ae3139c9a44d6b8f26359e49888e69ac70b440134d5da61e21626acc5d702fe07126a7c5d71a9d35561d891b923aa0b4c3094d4f832a07126a6c5b1084222ac2974839a4a20f2441c4d498b522d12505c75714151f7e3ef885a9a8f0ab468d82b0849311f423f82489a8b090c15a4d41a3aa))) (q (q (ReplayFast.packedGroup 6 0x4a3e0548482a51b007c00c80f6a48f10842834cfb8e2a33ea7edc3c31fb548f63ac92fe996b1c1428a82da99270ed435a916d239d1c6e3a1871a991732d46499247191532d665a9247247932d666b834f19690bae16482ea9e1b0f04786528b8a2e1c1a943c01f0022032a92fc39f24bd4a1623e9248a3370b241a5919aa4ff11ec26d84d0a4ef00fc065527385aa0d0292fc3c124bb0d641f4484f8e86213a92ac747112d491e1a58353194d48f61ac8cc28ff31fe41f6523583020c92427c3c7069e0b240d685cd0b4a1fc442788ed01aa08dc422938d055536ae34987090f391c4e37d875e8e1b0f646d545f58e1a1c4c2fa41e38e12078a915c00d01ed15261de8548a43b46245b540a78546029a908d0f521e218c490e5207841a0aaa8fcd1df03f547d616a839a852708f48e9827900921bfa148c2932139078e0f182ea851b0a441b9828ca14310b485051f18c5619e43018730a3cf18bc13d51c7a7c2225a70cc3cd1c3123261e288c8a36f05e416d51a380a24b62190c16f0b8e0c849c381baa3370f948e182eaa2e718ac398516d84fa09e47dec04926b139e6010801301951c7e024804706091c6e73c88528bdb1c7c2f6871a9e533dbc79481011f793a161e09378943b1b5450e411b82363a126bac3b31aea1e7276ac309009a0c1a066c017001a033208dc11b0f6e3b528b0c023002a0322890c5cd079a06ea76acb6b03923b5454f50f787661cac2d9879ca17f068484d50b5807e4c92858c3cd285942b62178163243542862d884bb0b2214da84dcd1100860c12835c4410c99409630186788237046c7424d458c0a196c6a280268237100c08d4fc789861e9a7dac3bb07c93ec6317862b0615046e742836702353e5e2e580db09ce2efa7cac2ad055e090c8cc4f8b8c1218043b14f498a1a3c86210921a9e3f18c435c4f118cbe1d8a786d1ab0f4d3bf60ef81dd05593bde2e986489ddf43c483e82531ec93bb615882ad00e649aa774c22d1e2934461828e8903f12e46035926a905f477c0fc42578c6a1ae208dce8516d2046c16783ab0f7a2d9c3c282570e121c3c184816116a1095e68883a902360b3c5c883d107562d94350894d12a200a43c7839b11c608dc121882f04ae078c182815d032a055c9e94ee78d92139c9d44ee18a1a16c4210852e8237046c5b44edd81b6139c6f88ecc8237046c58a8b671a222d943508b6515760d5433390f121de18a433c8ed98c021ae276ad1af16c93b46714807505553b361e28c629a2f1e1c68b4e2985620aac32e887e864716c48fa40a7814e0c8a128ce2904a204040828f669d871c2c8d34ea78a2a166a74ec3a107d53a2618286390611241e16789069d0308e471849cf89b6273a6bac3070c6a35d2124c249073539e68c685a497233a140e48b6515d6046c56a8239153e2e447184e4987820faa722c3cb01ba4f32718c6cd107135c632f875e9a433f1c0454d1182362b52682c22b2179326664c839a9a033c3477e822b1e2133fe2c985850a6133062eb8902986f195468847d18fa242149be8f1c8fa31f44113822d20dd30ce2e49160977f0f142624bbd84220ad25cfc06b00de0aaa4ebc185274927561c782f304f1046e08d8e848fa33bfc1108f0a82370d9c08d42018c0a182c36c411b84021edc0e4811b186630da08dc2011ae208f415b83b107a239e43c18dd301fe2e7c167909300520ce4349943704f2076c0f8811b1a42083474089d713aa199c730411b82361f425cfc2011ae208f415b83b107a239e40e487b70f0603fc7188b9f05a62efc5de865d10fe005c00e8e4513864c9c13c80cb05e6473a5dec2b7177a125406a8e4919fe34043f88743198133fe67f8d049c933924660835519ff464467f4e79876207bc98c8dce977f08f432c8bbf1a8d2e7e11e91e3173e2efc5de8ce51a0a34069cb8d00977f0ec4469820903e209e25cfce4919ca2efc1aa8b9e9c9334141aa8cc69c63374c11e83b101fe0e6c01483390d2650dc13c80c703b607c471887d11a4209b23e8d1e311a61f42718c11b00de4d9443f411b80521a4c2c381b3047a0aac08d806b27b6009a6e5c65d0db535c60e482010f6e2a7c5758b6b079239245b24d218cb23482101c65726961d7a0b5c55100de05aa100c203164e0fd41004d39a44e28922dcc3cd0b9a38c49de42019d0a0d9c1008dcb0b72083415b81dd0f7a1e144a88e808b73080415b8abb1b9608f407f87bd0f0a16e443f8d47003a01bc72282cd11a609b22dcc20107620adc3de87851ba607246e581dd047a181436b865f0cb239e424a83fd0a5603548e985b90d262ef469c81bd078a2c5269cc81111822d946b88b66977b2ef45cf8bbf0cce49da619cb85235e30ca660cb9f198234e48c84e798c0217dc1d88e789b970d9c6e54e4f888a3cd26e5c201056e072407f820123c608f41558dcb0f7a1e1436a86d7047a0aac035801d23c603fc55d8e4511a61f446aa4e45801a005c1d881f104f209dc35980ca9b971ef411e83b10f0a03d48f8926b004609dc0f882cc99cb0f347224977859e0cf2100c2010f89220e0368ce484030d9c1008e848f1b1d8c3d592ea842b220c3c6420184023a740e4821484a33bdc7a481071f6508567278215059e25dc1a08abb0cbe0a9403982511a4319e41d88ea684a32e4477b82511f5d09b61368d2092ef) (ReplayFast.packedGroup 6 0x503e2e0805e9e0f0f5478353e381b613949b953df86a63ed27dec2fb1f794e461718bf18a462fc29aec47d09714d56188918525ad4d161348674a59f09a469252838ca64a0a60ec4f309d63072965c2830fa907b601e81eca11f43d428f90e89e5b425c28f908e9e4f3c9c28f8f2c9f4f17042ef8fa70b49160e2c885830a5d13d62e792ea89d313d453484e914d913d627a84ef19c14a162d8852e94c313cc27c8a6097b71a8c5ed519f8b56467a6acd3e30d6e1e249a24d45859e0d8c9ae48f187461a849c88e9c8f4327e43d09284907b0fb41ae89e0902715744fc47a1a83251142cf89f113f24f7c28687a10e761d0c4f4881313be06449654813a7be27dc3d0873b273a35642a847a193ee1e84478881311de48142cf89f127be1434a0c89f9281e27dc2ce83af26ea4d54a24878311ea23e42b985750bb2141c36484d108423c8406a852f0e4207240af815913be20f4967925102ce27942a8854d07a2163c6a086570cbe35140498474a7bf27e42ae89f2a6ab27e49aa859f13e2503c210859d0aba27cc9ef81a108e14d562b389eca59b4d540f2807aa50b167c4f894190f0623d447c940f0b3a17643e181d5035e175c2b3855d13da27cc210850d259a14bc2cd87552509512e2869384a893138c4fb51ab873e0d648d554478d524bb29bac6af0e4e1e7292ec3cd26e945de1cf925c916b039c8bb483d8b3e27c4286940f09c6159c4f68f2128320a2c2ce84210a5e1c244f3814b058e22d441e88bd288e27ac1ac9314a88f1edc4fe86c9239a278245ad18d116a4e74a22c7b713f922d62ec88b49ab323c440983cd0b7e3562a21c0e71c61111e223845d08a643e2145c16105150a1602e8284902b00bc40a50b5824a42d26f6c1591bd9250e12289429a93168c6a44e3d879638f2945c2d925153bf61ca80290d260e0c13e40fb844e03ea25ec3cd09790ff677e83fc8be70e942f947cf87461f3a02fc5a300bd317e1e38c5e9cdb18ac7364c6987820ef41dd8c68a8830ea43c8543f8b46258a10bc1dd042d50f60a98a9aa62f055c98b543b9e36087c85d54358b422ad2a19c6370875375e06c8dd6a85b005c00680c89e573cac2ef4d0b8962342a123c2470d21111e87e84472201309e6138c0d0aae303a613c5610ab6309a222cf1d1e2e111478c542b8b22160c299542987661e72a13c5bf2745509602d91d8a84716fc1e09238a843434c1f6540983b65022a0ec7d114ca398c69182271c55506e1e08780a833168c4fd54178b462cf2a0ac38f059e351aa09c01105a2056c6885151819607bc8a8871e9e8f14447a3540f8b4227ba9dcc2d32771241e0d78906a8170ec40f78dcf13a20c12a04c1df04f1501e1d18e48a7ff059c2a853f98d2600a298bc515262d4fde598856716914fce571856715dd4fbe5598567157d4fb65d183eca7d73c6c11190baa7d318ac3178306a7cf465474e4bb987422b625d8c5a10b3e2d024eac7431625274e4e9855d0ac62ec24e9cbb50aae2ee24e8c3b113a927364e8855d0ac627324e8c9d10aae274a9ecc3b327b21e728bdc5b509653a86168839305a63a8266ac77522f506e62e0920303713326664856719a9030e06180269e8f0b447a353e58c6a292298bc2d1262d4f8659293db8aba2caa9e9caa3279b157454e53c3877e0faa9dfd227055d4eee2d185a116954ee63928620860719d429883030a5d4ed6289874f0a9d4ece2d1859f16ad385670a91309b03011c6c053a987b219229b3c6330865342e3198d0a97474d9c5d18b8906a62dea90bc5c1242d4e861d083a315b541c602180989e57202c0dd4d99877e3662783ca0b0c913c060218dfc94cb0bdc532451d8f0a0b3c28e4d019e0e3cac7808221045a3402795cf07045e08946804f019e02089c8384f079e0e3cac10e82291a013cae864821f1e553c1e84a907904463c1a9cdc1c103514e6631b872ea72f0e3c1c0830c87e30ec40f8862b04f20fc41c781a3061942f69cb90b7217a08bc7855397a72e3c741128f14a72f089c11190eea71b069c185538785a2055c0a45385830615329bec07100e625da6b1d1d51ac60e6a531d3e714e6159c5314df383b607846f94d678746359c6e34df38c2217fc6f951c586520e8c8e253738b820efc9b6c5df26d3202c0de4ba386ba0d445d151ada35a06f29b3cb7d17520d545cd536586121bec6d8ce891b611f7e3ef83eca6c715742b38c0e9c3346348c9823d05720f5470c5359803200340b251ab878246ac9ba53558cea4ed439c84b69abb35741f65353830a08341a152978746465a67dc6390e61328e6518cfb1951328e3888ca281e74a5c079861283fb18d40fe4333873e465a0a1c3330285471e1dd91c6a457003c915534b834e1f429a3c00f001a03d2380c9030e02166a66bc35706b6335a079c08f004603ca99cc2db07354cc623a8506a00f0b8c17090068287050c996c70305b50c861e28320a65306b454f531d873e462268ac3cb1a294c6e90c927ea633175497f4ca38e1e328a98ac39f05d91a0e3508682a61f0e7c1f5530987461e4a663c3c5079a331a980c239074a0dea97dc80d107e0bb2979c8dd110d063e16483bb1f6a063c18f52f18a7e43aa974c3b50735471e1a591c6a48f16c425d924709714b9e31b8734a5b318d435b52d38c6e1bf2953c0bf04fd4a5e010801b01e5)) (q (ReplayFast.packedGroup 6 0x37e34a8e9b0c5e037a35fc7890f0618d413586be8e7b010c035811905bd1a56a188e97006a12fc2608ea31b1605dc7198225044e39dc0d38d2a80771adc74f4035a86200d441287890f0600ec74f86350d7e09ac72b403ba86200d474b805500763a6c3758c1128f200ee01a9431104a1e243c3878303b618bc01d8ea90cae184c4ca89870d3e263a20bc4bf1d4500ee3179431006a3a5c3c4878703b600ec61c86e71d461954a368612807750c401a862f1d2e209401d848b1abe037e46c8e5680771cec2c687850b26152c60d4035a862209420380550f121e1c3c1878503b600d401d84170c3e037c317881f090e308c4c38983184a499430988610c7e195432b8c21183e1b9c34a8ef10e7a469a40fc0df0c5e105c01a814b2862209440f8cff0f0e1e0c397481f829616143c185930a6e3b242928cd5103e30ba06fc417006a00ec0a59431104a01542c287830b26303431c85371db6191406f8ec90a4a30bc60c869f260d037e06f91f31b913b6e7608ed7090e149460c4c0d882e187c01a803b2862209420380550f121e1c3c1878503b6303476084871846261c4c18c2524ca307c34a861310c21b9c31f91851da6469c93e865b1c7e3b6c3a492d6981b105ca188825181a121c3758c1e981b191420b861f006a00eca188825080e01543c487870f061e140ed8d7311b230346b286e5091a17ac7638c23130e260c612886124121a5430988af234e196c9fd873d1d9535cea188e5e981b187c3228671115e482406f85eb1ac9105ea1888250f121e0c20b92d91d89105e9378035029633fca18882500aa3b8c6b98525181a11bc20a84169dc7122455a4c1b984a1d0460d4c3188061efa01ac5850b2630c49c4852f0069372632286eb260535ce77181f71ae5344e3178f8299ab308c60c870f184100d601a8c312862209420a8ec527123b243c1851f185e306440fc69f185517ae01b946a882b1e243c192d8806b30c48f28487091200d420a44178c5e105c6b64035809a18bc01a81f7082f236473340359ada00d46ab44158912121c9c480551b9251e46068415082e068466a8d5b1ae635a4689877500ba4fec45985eb103d33569c481f71d0e3b3c7718cd51a7551e6a18846e9b934e24a1880550f064dc417c86351b923b8a8f2d431104a3064a188825130e015460587890f0e16342c981db08de18bc30986571842152c2ac8c1a986350c441280551b7a47946058cff18623064238851f1f9a37328f2c487091237140fb8d4a986336cca188c309b9311bca3c4c318b1a164c6e4854b1ba214f43b88c309b9336f43c48785097e47946e4547b8c724e2417d8cff0e6d49be31c926e800b14f4002829486571e1c3c2865f06561d7aa3ccc15181a1c5c5f747c18f061e1420085e90f8151de3c487851b970a646e55371809a4dc2a3ac4030f81516632c833ea683088c9a054318f061e14a2c4127872e0e14093526f8f0e1e0c9c48cff0e5d3e0e3c487830d6d2e762cb858504ae4b3c25d48258b2e161425a81f70965015602a84410cfd015641280551a6e1144758482580aa0c5e232820b889e34ba099d26f1a66114c75640558086015437f91a30416518c7584127824e04cc13e420b80aa468c02186ff0886518c74d405588820154105947104c33a34369420b80aa396c2248e5e80ab01541058eb128f2396a105d47500da37a40378e3700d6363c048858d071a0e4c10581c50692089418a833d1442036c5bd4055889e0152105c4410b0a164ca31946714b63f34a184055a8ea0244035806d00de0154a3b94791c7e37bc18b82831f06194c18a820b104a0c3c0d082611b810c5e6f78e3f1b2e0e342c681c50f121e141c9859328f61b6c161865b06ce0d1c76d85551d06151418b8b9d149d51ee6cb84c91da551e6a3a809100de01ac2208397071a18bc85482b50a0e07441615477a8ea01aca3b8e630caa39ac2648d84a8ef51d400e87890f0e076ca2d86130c5e110c74d54758086110404c8131088219fca398ead089e3b02a39c45f08923ac2a38d47108aa110c75654719d26112474b525783f618d413e4f83834e3a0a746c5970b0a021c9a284b88d4f1a1437286a697ff0c5c5ff4ddd8062037a67dc7791d19321e3748e6a86771e1c3c2865f06761d9a467c7870f06321a3b4c77324ad12be75d87691d79086610c87870f06396c4678c871cdd0866a2d88ad24c60864735865b1cb64aec7394219843236142578cb31cbd12be4598345115a191c02d8cfb01fe37742578d569bbb498c0508e5b0dee3e0c0388ddc99f70224015802d1aae36bc2528280996712fc72d4c8d8fca498c941853b0ec1321e17d8cfa8ecb321c6598c8d069e332a0dfc5cd037d1a5e34b92828227012413481130ec94d6e9ad933aa8df00ac0168d4aa8db1e14100546b891a499212bc7890f0609ac12b466f8c2e1b943374e4b8e963a3c72583151bf551a6a348d2b08a23a4aa34c44308b634baa33c44f1cf551963b687791d1d518e22784591d2551860cb8dbaa8bf38ec0348eaca8bb39ac3748e5ea8b71e243c381db081a18ec30954598bd21ef2a2bc6450c8e38daa2aceb527ea3ab2838c06f20e1514e276869f00bd51463238672a89f1b2c3c0544d89f20364a0c5449877e170491c4e8181ce3a02a22c3a90d42017a166c785059950662e085a326d9) (q (ReplayFast.packedGroup 6 0x1d82089c225264502e66b48d531aee50946ad409d80f21a4c26a803528b602e40668113013a1954092ccb31cd5044e3738e630caa39aa074c771108d03363c18785186102e603c869309aa198c375809d88ee00d431d80550b2e16142c986d314b6098460884b906323ef49b8932a811f4dc4299403b80f20e5c1cc838d283a0c6201ac03b09aa209401a809d011e3ad204ec0351d2602e4758861b0076135404e807908e6101441280550f121e0c3c284871bba338c4dd8c0b10c248241178227115e396c73d8e37025a372c75d8eb90d0a1904761819e8173027401a8e93006201e401d84d5104a01543c4878703b618bc05c8eb50c3e121c9328865116e033412580e91d7219543098471137903a6373936e819b00d4749803b01723ad4243809d0062015430f926510c2461431784050f121e1c0ed8eeb260a005430986570cb2044c75e8e371d764d0417d8e7a817300ec26a88251a25027601a8e5b013a00d46978c6f04963a4c317803b09aa209402a87890f0a076c35f88d91d6a358430f84870bd6219445b80b90dce105205cc7890f0e4dbc75c8655138e184a04ec03b09aa00d46978eb10086095c05c8d61013a04bc16f409d806a03a475a804300d602746c740b984ae010c01d84d5104a049413480cd05bd027601d80351d26121c3c280371afe040c04e88650fe602e4261824b105e3ae212bc0351cb5049e2618d8e81d300d401d84d5104a023e35f8e5a807700d401d82570d2603a40478eb10c5e34bc2368c6f2152049c2928eb8811f03a412b803500aa3a4c75884050c3e18bc047881b025a36ec75d8d7b10c219e4089c63f0caa195c32c8eb91d7a38dc34286f903b2469a047c035071a0e4c73d808f0cae196475e8e37067e1dc41118bfe811f00d473d862f04ae1e243c381db0c26023c72d862f006a3a4c5ce88d9130e12346b0408f83b61e1c3c4862f0c26005498280250046023c01a8e930446396c71b8b9d25a2236410b8d8f1ac20ae42468101120903a601a8e9301d200ec0898257006a01546978eb91cb651dc71b945705f21f0473d42f985f21de48558cbd28c237a217cc22505f1044e074803502263ae217cce5b28ee38da089c03104ae185c01a80550f121e1472d94771c6e515c113805b022639ec7828ebd0cb646cc36d4113806a015409681131d7506963b98cfa81d303a401d412d8f0e1e0ca3d40e9834a190412b86e50c2e00d402a8e931cb634bc074812d241222bc40b866d1c6e0cac46784ae825b01542f58d6104d23ef439c8ebb05f235ec6dd40e980621904372861700aa39ec1179303115e48242f580e91ac212140968269019d069612b86e50c2e00d402a85850b263a4c72d81a51cf61de40cf88af2412231c2f5885f1ac236ec13493890e720c0c75d82dd0a3e17b420c86a518ad069612b803500aa3f340d28ebb24121dcc457819e8a4b010c3618055072e16341c690711bfa026471b8d8f056a01b41448a33038a036c5c74417834236ea0d2c0351d2601547e68ebb1af606946dd4257806a3ad412b8e5a882b501475c41138fd247cc3b440df8eda39ca01dcead006b50c441280df0d4e1a5401a8d65009207e472f87850226364c26491df1d8d00d6a188825006a00ec06f84151d82105c76486a70d2a3b1430d8645080e01543c487850bd6482445785251e8a0be473f82250eea38ec72f819f1b963b1a292c61b0bd648244579221091a3b242c287830b2636f429b852518aa2714678869b11221a84385866c8d4f1afc72f4695849600eca1880df082a3b0430d80551d8a1a9c76386850dca1a546b2848d1b5a17aa34ac0df28621a52353c0df28621a9c34a8d648d4f037ca1884151d8200d43c48397070a1e14057827d1b9638ec11382251a66069c73f44178c3601543c487850c72397c35f88d91d8a359424685eb10ca22dc39e824b0d4e3b1c6e58e3b044e089420b473d8c7207e43d280431cfe08bc69944179a663f3473f4415a86220943178f830c5e037c01d943100aa1e243c381db1d8a105430986570cb23b2ca2f84171aca349434ac2691cbd105e30f85eb10c2498c960441581be50c476284151d8e1a1401d861f0c5e209402a8785002a4c14125841711b2359424685eb139221943648eaa882f037c6b944158f1219543c286d881bf1e243c28417280a105c01d80df090e1224a1888250f0a10547678d6d0d2a477c46c46958d2a207a06fc41701be398c3c2873d053e1b7a39ec4c11b2d037ea18882500aa037c20b886b28ee50c44128415006a1bac72182271a761cf42608d9a90d750c44128415082e01541cb83850f0a207c34a80af04fa21ac021882e90d7399c23986eb19c1207e3c48397071a1e1436c86df0cba0aaa34ac1771aae38ac02480352862089c691806b021e0b7a20bc4bf286200ec41284171da639ac31784151dbe121c30f805511b235bc01b85eb10c2219443592630fe61fb434a93f11a7d1a5631788d91ade165c2c685850b2631bc12586951172040c04e80b88d2b18bc02a92d11c8e01a496093511de1105e01d84bf2862209420a8edf090e015433186eb01bf11bc670403ba86220943c487830d2a3a6c317803b0d2a3a6ca188e970f121e1406f86e7280a3a8a06fd4311d2e105c34a8e9b0c5e50c474b88250f121e1c0ed86550c26037c6af848b138d) (ReplayFast.packedGroup 6 0x4c4100898309aa02342ce892f126a16f42ef889b11ba1bb427e88c712ad1bb62ce898309aa1a6c4a881310402257449785bd0bbe226c46e85050b6225041948962826308044c1869b11f2260c09884d50d36254404686c312ae24d427e8f5d103624ec3319183113a230437686930d46245c1da86f891f3075428285b50fe508064c184d50d362544046860b0c0a0074011898f12ae24d427e88f90dba08044ca87f3121a03d406d89bb0f6e258a4ddc5bd0f0a1b0c30285fd003a005430785a3288a50648c181b9122e0dac1e28899075a0adc11e8445281e24a49098693050e134c13c8807129215146d192dc932b1a6c4a885bd09aa12a425385b512c6511435389168df3260c3058605026a04ac37c498f839a1a6c2828982930f000c1cb8385056e09e24c1c8cf0cf5241615b8444919f18142fe840d0cf211ba463c963127622e61d18886916f245ca228962908f168c4234893a5e62152448c957125e252449d83a30b76514a435c59f128113a627484ed14c1114e2298f3090cb21e444e48478746512241cc3bd07d50a1e2e98411050d20be26b85de850f062414347f3835e1fca412d1931191207e10f807a9037168449d481780064b723f9c78519811fa611c80e710711e4e26c93ac8eeb46d44cd476987660c2239ec70f0e391ce6164834f0e8e0c8238ec3a327251c2e2d985308df3474c36e46db86ae0fb2369c69b12a11afe35f84c9097e3ea235fd0dd09823eb234dc69b0c0a17f433c46a7856e47ea34dc40d0cf617a42374685826a04ac4cc467b811a24d2335c5cf0a9911161e8926c811b1114220801d002a19ac04684410c0a17f433d8684811b110430285fd0886116422a808d0cf6454a046c08d088a110434ac1310a0d1a162068685228a117c8a14685889e11248a540f7854e03da335c1310131111622086050bfa1034222867b0c7f1144232845b228917962e9859a88c7110c2278f32888b17f43028441088a110c22c867b1e6d11162068f170882111423181350a0d118e2069469088a179422184511a52118a30fc4591e6d1796222840d28d2179469684628bcb11142069469281a118a2f0c5c1078a3caa231c40f08221782046c40d0bca118c2f4808c8bcb10342f494708bc317942f0859a888b1114206861e88bb1174727461f8bda3cbc2248f308bdb11542218f34888b116c222452587925132257c0db2161118e2f185e71205111e2ea9384888b103423084512285107e6bf84571f211066343868b0561022602b810508c6022220ac61d0ce11016223844487331cac6a2432b87521a842d18792860718c43ca92b6852b01148d8405580aa2e1c3328b8884c308ac87542578eea224a0cfc6d3018a19d202ac6690cd62f0a01dd109045643b201ac46b1ead00ae01e841e800700d401594310006146c01d4003a86200ac1818e7f006a516c02a80031d82195c32c819e800750c401583031cfe00d4a2d805500063b1c32e865b033f3ab4a2f82951d95000e01594311cbe00aca188261271236f412b803523460b7402a80871d8a067c00188ae84c300aca188055006a516c8d18257070a0c0c1c983090cc618fc756929d1bd6397c0cb847704c10c0e0159431006a468c31d85850b260bec9b885330075095e0159431006a516c8d183031cfe0bec76487730ed6095a181c7710ef2095e76586571d81044e08d8a26813b1e0c3c287bc811f1bdc6f0403b864e3a3472f402b811e00d4a2d803b0cbe095c015403b8226027401a803b011e00ac02a858d0b2651942a58ce9084233cc26d809714f9086671582251ca5023e04e802b006a18ec2c285931f9a023a089c02b022614fc29e819b1bf5044e75e8541033637a204ec0350c76027426a83271d1a1e24206878724fa39ac01a84d5064e3a3465940b99cb614f4739409d89aa00d41938e8d024a00d431d945b0cb613541938e8d0076015404e82191b5e4dc405c409d806a00aca2d865b09aa0c9c746803b23460b7402a81130139086601a802b09aa0c9c746803b00aa148c73781139f9a02e672d8e531c56044c739409d9cde18643b98e5b1c5639cc03486f925824a5438e403b8056027401a803b08d63b3c0438e628077135401a82610cfe398a002c771000900ae01a802b013a3ad40438e5a8057027426a803528b600ac1308087007612fc76f403b8caa11da015c4d5006a516c8d1863b081a1e243c385850b2600ac32c927d08ee296c01d831905f6023a01dc0550076321c608403b897e3b4a015cd230656017405c809d006a516c8d180550f0a399c71581f71aae00ac10c8e63190e00ec04487e5230a4b2c36f42f98bb21ef205cc03528b602e473182198caa12fc73540b98172348c331803528b6198404e91a300aa1e1402e803b04320be4195808900560c0a195c09d020e0c0e73381f71aad0be63f293551919086625f8e468173348c71580352346198c01d805d28b6196c04e80550172399c73981f723b2355c729810724f6086205cc663006a18ec02a802d017207dc0428dc523b24dc474340b9806a18ec02a802b28de4dc405c409d819a027469180cd1cb600d433a8693072e0e14066827d05f213046c242f9806a468c028840d0726164c0ed806b021e028493585031c0a36040a442df898212fc6cf42578b1a0e343c283930b26066c19e812d8a9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113c001864128c63aec707888f045636ec33787c924b1033601780cd062e0b9a197c6a11ccd0b9e017808915660866001821905ce381a10cc003045608946ff41338fc204b61a58fb4819b00bc044838d0726033410c819b067a0fe4099812d065d04ce1c6839303360cf410c812d00060e141c9946502660c1c0b88bf48267164c2c6854f008a154c33180030f120e143c18393111e3c7c18288c728ce0ffc09984a508950ffe3c28bd117ba2f545e7874b02310fe6044838d072600bc066819b067a0864096832f08b2395a096c58d0f0a164c096432f8f0a305c1c68393067a2fdc2c685930a9e392c60742e78456088471742df9d760b8c73d426784ce0b7c626869f189d0b7e35286a1193d099e6508c530d4632b211dc0fb1cfd00be33f802e835707443de41718006394c70182e31cdd05a600181691c0e388c1728da882d3238417182e71b65053631486b88267000c7018d5704a6399a092c6591cb104660018e2705c23742017ce63011204640018e171a6e00bc74182290f063ac402e812501161f9c904923f237e3b5c0998e9b0c4e4cec0f5851b05ba1b02099c0030f0e0e143c18393024f223c31b83050e6104963c1878501f604ca08cc0031c2e022474183850726046476081a103360c146e082e11bde16342c994731d62153429f8c9a82331e0c3c280fb8bd251d205cc05d08a23d6a044c7c100061e1409280890c3a185c0938e0302d2386a044c2df023219fc05c8171024a0cbc0a6841500b60c44001808901f622b44599263068a06ac1338e268357016c00187850ec214ec94182671c1d03ee32387830f0a19c43df83ff28b9022609281190cfe02e40b882df065e053420a8785011222bca288743182d02260d580fb024a046433f80b902e20b7c20a864703b248fc04488a6835704640b8812505be0cbc4c040fb823205c409282df065e05343c28749182d022608c867f017205c409282df065e053420a8785182e191c001877d0e8619cc45688b3230a0d140d586cf04763b1c70f8d0f005e07ac1fc8089074a03ea20ac32f1c76391c20a805d1c6d0cbe0018227045a37fa0a6c67f023202e43c18785065e0534735432f85be04940b880030f061e14226805b065e0534701444d824a0b7c0b881191c76105402c819d1bb110560018dff005e190437492e508290cbe3209377230a22b43c18785082a1ba40a68e5e85bf069c33f8119017234cc69f84bf1a5d049633f81250cfe04640018e171c7e087c55981718cfe113206fd30110a902e60b88e631cbe117c0b88e630006380c71582210f0e396c06f86970a76201c05c40df82e2398c16f87870f0a0c448ee80de85bf398c0018e031c56088460941718f061e140a641278006187430c8e22824b069c69b4119823251dc3718e5f1b0a130472d41198cfe0464092945d1cc5049608c867f024e049475688f91d8d049609282df0dd23ae2093c297065d046633f81191d82049676984bf1d61046633f8125089a000c093807b1d5a3b1c0b8822d1a66046447c41718f0a305c36884c917c20a5c6c941278cfe0494226812710c605c428582de919f000c70f822d1a7d05c600184bf1c3e34fc6b7810702e1218e00185970b1a16143c285931a5e4c3475c822d182e1b442618be1052e363a093c11905be049c75c411980de235c08c829710c504960928e5e889b069c099c1331d8234dc2268eb08897398c72f844b1cb5231e2c285931ea11b8e3c487850cba0a9c371455380060e5c1c282770aa604c2435c7870f0a195c3ae481b97d62fb41a98bf4901f17dc3ae43ef89ca0fba3ffd0cd232a345234dc4f9247119ee00a83d5047a0b3c8498dd303663bf438f802726fa481a305c3d31ded18161c783810609030e00a80bd018517f600a86351385104600a811513310a1e56a86a316c9085e5b5919116c900562fe890d002a1a6c4a8860b1291005634d89510b82005410b84110ba615340b3918123262264143867b119e13542ef8605287e0a2c43542878d36254410b8411002a174c2a681672302203c422854b0e760a1c10b8923112e24a23f9ce3d231e4942369c363267d183e1ae83ec8c1715744ae46058d36206c4a840158d3600543e145fd8da62574208855d088e2522207c7412745085e00a892e840308f415c82b0802b073400a40f3879e103a046c36121a900962df87fe804713e400ec3cb289d0056012801d002a008c04687f3042d023620181c9011a080445b891d12ae1814305860f0bfa023410088b701e61b344638fb6916f0f4415b91e28fe70804046801d004623ec24a440f86c22122206c4030802421478e822921dd08060e88951039a072410085a30f4224344b18957235e1032100c957039207444a8898309aa22dc100840d8f6e25a2100c1d112a2260c26a81cd039222dc8b0840f081a16fc2ef889d118224444ae891726921a4c8fe82008bbb17743f9821d1a0922de48689570b8222da481c253221523fe1e586d101ba30ca47dc1c901e904c61cb813091f313246c948c7918e23fc06d896e918f039c06e88fa912350ec03d47f3a16e088487746f9878e1e02376c11d02222662342c3bf1d3908064ab86a3127504c60018278811b182c30286d90402260c34d8951011a00743c281310dda1fcc0ea8685126a240c27e85d31122258a376c69b12a2) (ReplayFast.packedGroup 6 0x47546e982cd01aa0b1c02f84450d9e13a40898a8114a219cc53c44e98f4213a2367ca5314522a0c53d867386aa4e2a274c4e90aba29540b7858b89c606e2274c5c1149e460c1e29368888b2854507855d1421017e0e8811b09ca0f441d5809d21264c9c11e84a31c5209dc0f780d5035601e40e8811b00be47546e982cd088a2a8a253c10b0b16177a222c3d10756027484991b9264e08f42518e2904ee07bc18c81ab01d6074404c80a905e6011c8b484690a0a14d435a84a71d421ef43d588a480bf17042728bbf00bd0bc655f855d1571017e2e08693162e464402f82f118021edc60142f182161fec4629349163106ae04e83d10756475411e827703de374c84984a31c520b348dc831901d60bcc99386351a2e011c222818d1a36180432f867305e211dc06a81ef0c6a06ac21b86b70bda14d43dd81a902ce1a5c2748bb122d206e45d746978236299a339c60b1c69111604e83d10756475411e827703de374c84984a31c520b348dc831901d64c9c31a88b7050a0bc40d58477264e0f441d588b70d0e1b0c85e823d04ee18d435b87bb0889128e1d5823d07a2345c023828105421052222c44519ca2b0a178c5e90a0a128c2834281892a01cc45b40cda642234c45b4047847a02741d583d1008e23ac77e839a808f02741e88dd3047a011c0d280cd231607c446983d1047a03348c583ab013a0bc41cd8115050203145cf86730bd250e49984673847a03348c583ab07a20274178839b022a161c140859909662e7c0f8804708ee0584708428187a208f4066918b07560274178839b036607348a840cd813a1a4c014909307a208f406685f70d660a04155887f039a032a2f6c63f0bda19be2318f2e881b1034337822b1dd119be77f822f20f911165bf8b8717022e2c5bd8b85183a168437c40cd87a202743498029047a0eac68b80471ba606943438285019a1114088929b03571ad40d5464d807a1954237409d83a20272320c5dd12f5032e00b800d019518760b0919e8c370b3c1b183088b870efc6d28dd6887b170c270843d09a5184e7f2853f1ffd091612294468bfb16841df85eb8d4a107a2c6d19524a11616315920e8aa712bc285c80b07dd11363aa874f0079112e2e08dd6883f0e8c6b54415847a105220bc23d04020ae420ac2ab23a617f413b43ffa3264942139c8b524a10996132827307350ff604a8093004d0fe6686935081ef01cc07b405fa8320dac02f439387464f0a1c6c5cf04250d160258d0b087618dc3ce4015802a3c1a19dc01527b10c6600a8e1c862f00546b142e7802a381216fc01514390b3600a8d82850b0054166423b802a3552105c0151a8107ae00a8d8683d3005450541a5802a0ff208ac0150229063600a89c282d300540c64127802a487a05dc0150175046600a9292819b005493e4089802a492201ec0150c25009e00a8026805f011c9c1402b805e0224066803d0055023e0018e7b0456383a015c02b0112000c3c383850f060e4c09381a50f0a33bc04780cd005e02240018787070a16341c683930b260c1c64e81692446152c67481e9068204620f4c78519de198c03a819706324b6c46786c919d5046665c874b069a3a3a07ed0a70682490a047c0150056069406681dd005e022400187890b2e1e1c2c685850b2600f4047930d0c8a03ec07e81190cbe184c461861502d24b0c45692630dee3e6c6ea81971a3904662c98597000616342c2930d01f6152c60740fd819a023c2c98597000616342c2930d01f60224017803d034a03f439d854b19d103f6066808f0006022401581a503ba1e241c283931c4e197c461830717dd03ee001853b0a7a14fc713833b1ba9023e044802b034a000c1c28393011e223c1828bef002a022406681a50f0e1e240ee802b011e18dc309888f0b26163432f854b01f603f429e8c0e81fb39ec1708dba81f70464747408f811200bc30e80cd007a069404782df02d2191496188ad1166498c1a286f701f606546f040fb85c620546fb81971a85023e0018393070a022418381a517dd00ae0d280cd005e022407d861d007a00ac73b8e930456191496188af115a22cc91f9263068a496437b88151b6e37940cb8d2a805700f430e87830f0a00ac73d8645011e08b47298d270afa3a2c07e866d0dd208ea07ec645115e22b4904926310be1bdc6d981971bc1023e322861d050a4b0c65e8d27115a36cc0cb9263011d00f63c3858d0f0a164c9119464805718743c3858d0f0a164c3bc822b109607a410582851d760b9c01e861d0f0e1e0c904923f0056193407e81eb0a360b7439b86311d6a1a8c3528cec841718743c18d2f1a86202496182dd115e4824015851b0d8107a611581e904150b9e457940324463af2105d2fd082d07a611592fd10961de430e880925860b7445792090056146c0d081e9216a36ba0f4c7870f0637346a587370bd618c46e240fb8006165c2c685850b26381c705930d0ef2191407d807b041634740f48e02841708bc14241e98c36000c85a857d1aa2387c374841e81f7000c3c1878501f6380a0d2c02f28c6022401780cd28ce082c38481a500061194227845f1c1e34bc756822b27ea3ad41738eb90c8219bc457923f03d2358485a8e5a85cf51dc72d420ba8ce1194105844f08be0c5c173945528c50c5e22780150f121e1ca318ebb1d7218dc93e42e78ef2)) (q (ReplayFast.packedGroup 6 0xae4306860725120fcc202812f026a073c0ee81db09560c1c4b6896b12f225d436684e321ba207c79f44dd8b46107a183c9190b960ee41be81e103b6494407391930226214c1a483eb219a0dbc1cf8e31134e27743ca8306895726744db8971136a039c36684e31fa910161f983df06271a4c495895312ca02149d586b509b224da136c35906a626820d5ca25053e0c920b8c4f912a504ae1d189bf0f2102160d58925077625641a9812b02e21d0c4b28085095504ae0d5892512b20d4c4af83bb0c0e18443af8085238a24f2042c12b12be25640d589250746076c04281b504da4f7c4a688550b46237433988950e12319448f4085810a06ac492895906a6257c1d185ff0c2224241898731123e101416486f7129a467c0a582ed107e21549ef4313921202140958959035624944af81db02c20c2c38484dd129a174c1a9895f07760e8c2f585731bbe059c9754171810a04ac0d5892512b20d4c4af83bb03b605c4189816106161c242dc85a30e3916e61c6894c862725644af85ff0c2224f4397867a810b06ac492895906a604ac30386110ec625143a3817103b6078434b8161010a0c120b8c5ff0c221cc448f8405228104ae4af8959035624941d186070c2216e44a287630e8e4f7c42988552326463446e88c90ada24244b2832f010a247c202867302e102161d8812b062602122dcc19d0b7117ae1a9895f07760e8c9ef84ab10aa467c46e8dbe8b73257c0d586cf129a168c2dc85a312b224940f081db09ba1c24387893d02c20c341d889130a1a24941dd932b0bd624da26ec3a309ba19ca367c95f0b9e1b3c2d392eb12791b3e0d5892512b20d4c4af83bb0b721b3c384871c8d9f187439e893c8b7306ac492895912be0e8c48f889509bb239c3f093de8357257c2ff861112b206ac4a281890d9e24241df84dd0e62247c1ac84050dee25342dc871d0b4e24f40d1919e8b73257c4ac86cf121206ac4a2818909ba247c37b894d03ba07843fe92b512ca24643ff85b889bb07740f081db06c625dc1be84dc8def168c371c3a306b21dd444a46cf835625144af81dd03c212840e5864106920d8c4a68965123e168c1e084050e3906ae4ac81ab1212072c2ae894c8357257c4ac81ab06c6247c202890f0692171c1df83a303ba07846ef91ab1336059c4b2885707b21f6c1a3873b0ef6199c4a941ab8b8e14ec4af83a30356059c1df8da503751a5e4928945127a257c30385ff0c222564397876306a61d1c33dc70f228119ce2d18dc6865f06bc197464187ae07740f0819112e516e60e788f4895724f48e2895e85130a2485d432f8f0a0f7c8ea4171924a247c4a689450e7209b2095c60d0bfe1ae200dc3f5080216e400d87830c1a17fc35c812b095611cc1978992825718342ff87830d7218448b986410f0605c40958e668c8305c44cb45b980360e143c181e103b60d9c26ec30502c237ca197c32f131512ae0ee81db1cc6380c1108e2a86270c4c4a944a38f4e1b9c2ef447383ba076c32043fb83ba076c7b18ef3043e3d6200dc1df03c20fec1cd81cd0035111684590c1043e3c8a202c95f0e2225621e3d07d1e2a087c85b401b8026006c01080c913310d7e0ef81e1075a50249fc839a867b1ad41da94088627257c350891285030d2c1f6426d8396242211dc913016a24da0e9c821062506ae30381dd0c22078419e834307b21d720cfc2e106be4962095c9ab0d42269a08ac0db1211044e6cc83ec819b0df419e409d89b249c202fc72b263d011e26e84e314d101060e680411dfa02741e88dd3047a0eac1c8871f034a011c184830507ee04545cf81db0cf64aa4738826d1d12033402f87b905be044c3928ab9155e1d1c2ab8c2c80bf4aa4361858f0b2a06bc02f40cd8b1e16542a5405f95862a2c55785b91d32059c2aa8ab8808302741e88dd3047a46e4849805f015e0334020918b13a207c402481a50d860a1409580c5239e067c0e481ab16e227f45538edd163906ae0d581d30b461e848d78aa483a71be425e8a92835706ac2d18b6e83572dc43c083c7162d067e27184e513ed04ae0e6823d013a424c02f83d10082462c02481aa80830f441d5804700be09d4185823d1a2e18c404e812300820a040e481748083028413a830b0c621e5411e868700820a8418b41238562063415540cd80be011c066812304ea3972091c3d1019a017c04e9093237208f48c589d10092473c0e681aa819b08f411d918b03e2033411d805f033e074c2228123025611da0e9c05f047a462c02483d1013a424c1d581d30bd206ac05f8317173e11da0d5d29b019638a20cfc23d0476462c02f8405033e06aa222c11b13e9101611e823b2316017c02481d1080a04446fe8444880b0f4411e809d212607441558e2900de101459b4445823629fc08984450d2e141c33493d48477017c1e8823d0756345c04e80471ba609d41858631094602fc06384b109561ab418b81a504762e7c0c6865508e617742f68ab28947011c02f8275061618c41e886b7083204440d5c1ab03a2046a0d5c1d113e9017e04e823d07564c9c13b84a30356017a274c6b50f79111608d8a7f09be1a5a0d5c1ef0c6a0f4497188b70d0e195411d405f87a202748dc9327088a06ac0cd855100bd11161e89401116e197ca0a405f87a20eac11e827703de02748dc84a30632424c71480eb03a2) (ReplayFast.packedGroup 6 0x16f420391830d861b2436688991136228c4b3891b242623743f083dd11020354100896112b6158c2ae893f128e16cc39c87b700be249c4968921073e4f7a100c40b08121dfc195884d122a0dd41b88201092a23dc34d892c880f138c20344b58b0612d2203d18310fa101a0b4c1692631101e20384090b7a132a3d3c40708121b243d388ef240a138c26540d387be034a440c407081216f426645c98b92259a431c39f0742248441089148b93138c2e4484b8e12473a423c045272920ee0938027085e14c2410c72b239d1f8e2a085a48b93172420384090fc5207e35582cc8fd3072c3f44347854e0d1a40ec2cf06c61ff23f4c7e9121520561a991c49013136461947e98fd21ed440440138572004a404c96710121fa43dd83cd0812036c40a89b913b6318c8c988530c1e263240ac6c909ce30ca404c1cf11ed1f8e74286c90fc5201e1d1899a8fd325843f483a3039e172c4bf88f68fff1d642a847fb8fc20e4a3f5c09703511fa60e8892c8fa3037406d8b928f930f741bf8381068e1ea415a447381ba0ef427285bd08e648e41f7836f276222620e2c1dd03891da616787688c2318442ba88fe8f831aa401e47818de623a49de47019946329c67c87171a0519362ef85bf0b822f2c2b18bb68c230f2c27286d10f01181e1de92388bff0e84a1145eb8a8214f4824458d847a0ad226ec38723ad128e42d885110a646341e085bf0b46128c26e444d87ba0ae48f1441f833a154220bc1830aa10ff6271884687e71a7c20f433ba6f2139c8ed4313a09214f482940138026105a05dc01301750b9e00985ea85bf004c1fe42cd8026113213fc0130c99030e00980c2802b004c00a423380260cea0f4c0130e01078600982e683bf004c16f41dd80260b320edc01303d105c6009823282d3004c0b441278026049a08ac013118502260098088807b004c01e4027804e004e0b8801303ba243c0ed81150bb905c648781db03ba004c0d381150fa104d636887e88103148c01c8080825f0e7ca1140138806004c4a941298b1a433208ec6a102e1021627186cd01ce11cc9b94013810a04a4009811d025e181c2ff81dd03be07840ed890f0cf21fac680819d04fe0af409a833c84ff1e1430385ff03ba077c30881e107ba082c15a83b30f520d1c1b4417189c6168c8ce41299256259400981292312077c0ed839d02e20c4c13f40e3a4a2510c8c9836f01c504d600983f3026a0af220fc5a9083d1e4686983ee8f1b17043ae477d81b6172c0894085810a24aa009c013080624aa009c01301091dd62d183ee8ebb13e4a22451d876214723a4c3db0679004e00988f4809b19d402685348e7b16d43ce445b80de010c31c881681a31e54068408182760202018c03126b50c0622d8300817706c405d8efc807700ec03d441787aa08f4155820d0f060ed420b80bb036247d220bc3b50f060f5411e8efd242a105a39cc5d30e710bc6a1a859f05e22ada34bc9031ecd0bc61f182f0831f0e7c0c74463873e1a5a132c00304c9103e2df840e88bb1144231445788ae117239cc189247904de00181368e6f000c9bd408d879e023238ec5ab22790e661d983988c4f16d49ba41ed8c4e07b20f5c38903d50e16001930a82630e1409847078d5a272a37cc0031c0508ce0d782328d9f1e343af418f8696063a34bc3bb2335086e3c2821a8cfb0574a05467b87223a82320c38728290fc631483f08c1b0e7c8e344ab8c5239b21cbc00314c907ae1cb81ea85e3128425588532326183417844ab877e2afc25591cf0e5645dc556460d8a1a0efc25085730b3a06ec0b3860d0e4e10b4297460d8bb21f0c250860d24a22aaa306c5d3121e17ac3d492fe8bd7174c2958245089916e616b87068667168455a85b9157217ac25085730c1a473c3958abd155a46bc06d8ac30f6e0ccc558460d8bd612842b9859d15522af402f8aad074a46bc06d8ac3232e1edc55845eb8b3e2ada2dcc55d157d12ae5548685156112862d18ac088e70ef42b9857509a220ec440836f12610f5e1ff889887730b540bd92b486bf0ed435a91a4867b1e0c974432f87ba0e6a136c5a9261105c61d08912822b181c2ff867880431b849e0401b86960b2498a4013822a03fc3c18013076a006c8ea941f08060d7a00dc3f50772006c00983b503be076c2dc83db07ae00840b8826d04fe1a4c4a98965123216fc40e426d8b720f6c00980ff1cf20b0c19e4021822a26c400d89d9023626944da839f06960f94429918d04d9006e3db8013076a0cbc2dc401381fe004c01080c9003509b671e899e8477068c298401b803624ac00d80ff0bd60454a0f823b0f0612ac30691d507661e6c3cb867b094209b416286070bfe076c33c83691dde11ca250c6070bfe07740f081db0c8212844e681a3034e210c16286790fa24d8c4c8467b803604543c180ff283e18348ea839d12a646244b2460d8bd60f6c1ef896512261fd448c45eb8b72006e201801a8b73045491644ab822a253211dc23b01fe0fee20182c484770fec0d081a7095616e411d81dd03b63d647b1821d1ec916e60ed897b130a25f405a8f591e9e0b847b244ab83c2076c33e43fb84760fec487426d84da26cc1a589a8880b4d2c2ee41158f6a072c08a401b83be076c1d7827700350456484895312ca04548c84307889603646f8413586fa077c0ed8e13023a))) (q (q (ReplayFast.packedGroup 6 0x8ac10e90da936344bc11090c693570adc11e83ad26be1a9a40bc2790092205a4d0c0f903922542025c04b085626824d4c5951329269e46b8550934b007447b8aaa88330f4411e83ad0d4e267420c86b693433e7413d401d97162de400e8b86933f100c4a8499d84fa18d413b499b91d2248a4cbc23d01ea49ac007925704ed26562c98cb507350e9e1d38b2c93271c3c595499181ce24ca4c7c9810f8917562ea818303890f5e1eb9182930316cc02f49518bb225440ea87c50f86105c223874f0eaa16044c08913048208ca4c6c3b12381262e2e986ab0d620a14166852a91571604455498582c23d224c1c65708ed26060c184470aa216042c887a90eaa244c348823282b7056c79049718f5225c2396c72d123525f61e083bb17490bee17d882692f72d4c2398ae692f32dcc2b18b5692eb16d411949738e1e359a2b0c9730ac2159c5aa49739666158c59d49718e0e0b324b7cb730ace2cf2266c5bd08f6135c266496d93f2158c4f8496b9646158c595496983be0b9a4b3c5d90f8525963ac834292c706443ff4961a32a45da308cbcb0c222e524afc5a3165925762cf8b2292a317644a881d492b749ac4acc0c71221255e2c8917a92a325444aac50d088d25462ec87c3129e254406949538eca0fb24a8c3b5030617540d785510e9e1d543ac89130a9a160428a879d265a1cd431c832f25464d641b482a0929f17643e24749847a1d224a6c5a127ed2526582856715f1251e024929a924f49e44938a72928b0ef48bb494182fa061c46b8119254d24fe1d189fa927b06c4753493b92261e72488c911017e009a49cc4e309ae29b2197c785047a0cba49bc3bf22ed04ae1a9812a90cb24dc4328a1e926f0d5c1a88a3a926b17dc2fd85f905b6496a499c5c126d914965f18b83185e149461541019efe3d040808fd692634a943e88fb2925f0a140d2468d8d1a4a3a470c8e1176924b64968c9519b61c5c668492d99a6325c3878c90925713b4a2447a794aa158c526452d8782226429688a28e9b292c5268a3b0f4e1d32494c5812679249e54387171485249650685631429248e35986ad0079244648880269243168c2cf8a7488af000c7484453a7aa115c2299142923f0f041e58c5e923b046405641c587b6071248dc42d2509244608c9310920f062436948d7830e235a47dc2d5067923ae9c093c90c15238638b870f1731235e0be8026915f29bc2768a8290f704641cd486586962882418c1c904b11266285825913e61edc5ae8b63039246bc54e44938932141212ccb5d164a27cc249825911ae23ac3648b628c1b13ec210847084b3142c3da82588227036c08944d1841e082a257c0db0b9612bc364931a8927072c12c449190ca124212dc707007909665ad825b0f85079e34e81e704b1096e5ae84930a1627cc592883115a6096c1d084d1153a17044bf44d189f216f45af88fb10a6215442c885b24261fdc46088512306158c2b385750aee15e45a78b3505162bfc2688b1307761832268c5d703020c9406a80f101de134409386c31086091439380148c1b24441d0860d0592063c0b3837b064a0354084810b099a02cc12793491dc920c64f98b250926142c27c88310b3e24545a786b5239e2d7c87b8709115e0fb455c885310b2215c333919311821f6c3bd891111c120c611e83b50f064f8c1f78a9d11461f841f68b5f115e0d4c4838b128927124c5ae425b95a6096c5a14493964a27cc2398ae886e70e848dd400b861e002a12dc3a109f2168405a86a306e6188c2bd849310f61f84418825a86e70e8444d88a3105a1f8412dc25b06e63a7212dc0b50d46096a48cc6cd2579245e0a28518922b16845a149138d621aac01e49118e761db44ff8a248267228c1cf813292134a443818f108a172d8428581d11211243e065926a921b3e648b649099212142a485c6f31c821dea484c9f303962c941d191bb1539142e3e283e30a15240e42883ee91f72d7c1f6835d157122be57f835916bd142e47d8b2516b622bc4f981c90a16240a457c9f303921a6c27285a3153a485c457490396ba1d74569480b87de202c76648ff8b46177c90088a891f72c940e48b5b13e62ba42d1844b153923e65af89d516c5142e2e08a9c8897142c22548f78b82480c22548e1953a0efc47048f589f63532475c8e1231e46a45b148e98f0e4852470cc631539235e1e083bf177508061008d208beb08042fa400b8402002a3ebc2010fad1f1e10087c6914f080445347cd84021f32467c0b508063da2239c6cd08e5231e1de8899114620cc3f08d07051d0ea60ed8a24823b0ea408e48af915e2d7a461c3a728a522d62728610915f225457f48ada31a353a04ec5cb0d9a039c9289219013922061e083a1230e38f243ec4e30d92506a431c4e328891fa61e484e301ce5062339c85311b60fa43bb86728f4f4804417477f877e4f9c92841f583ea3e8c02644a38946501a34dc2b706ce01022e4c66509be45fa0b4c2cd02d1102e1ec87510c9110262898d78880f172c073811286eb1ac43ce42018fd208044a743718a824522100c2010b4625842cf893f0b4224e42ce895b0ace157449989471b720a2c770814b12421c241b8892d10c60d641ba8739124e3ed400dd1c300350dd61b8892d0b9225521b8c2010b4625844aa857303921edc4858967079a1e9a100c95509c6) (ReplayFast.packedGroup 6 0x254400e804b0ba612a41e981c9075a176404f84010262278485e819b25d5012e025805f803a1e844a881c90f3227f43f989de809725440e483f50802176404f801d075a174c3db80f313c2298c1528093033602540258c370a9a1ff433c8595095626ea025c01d12a217640e4809f08020fd42e987b701e6278453182a50336017c1d685dd08de1544025863b12e10a9615290bd060e30dc2118678860f42f461b8679095618ac3178445136a49e45394301808a10ea152c5d9060104c62e9867f186e19e431783070c52109c31582790a6a3b8411f833481e70eb42e988eb0e1a1d6432e8d89054a04c436e80f3001a26e2180c50512720c0240bd32d10f504c609886dc8ffb1d640c483428f3328d4501870b8c4a28e2308c6cd1a1113a6172852319110dd664086d11a1109d64e285508483037406d8b94841b018433c41fb8b7a49c2098c2411b2901de1e788e8803b17644a8801d00ee00640e482b7047a0eb409888b700e649ac353899d09d225c430541318bb2254400e80770d360adc11e8525003a17644a8807700320a9c34d81c907a208f41d685d30f524d1c4d580bf11ae153c2ca899506ca0d0a00cc69b056e08f42928905092a0f4415b83ad00320d9410687fd05ae0b544ac841480330adc1e88495120a197411e80191246144c71481870aa9006615b8495120a1974098869b07a208f41d686a704f2031c05f88d71c5207ec00c85550b2a24d203bc951003a1a6c0e483d1056e08f41d685d900ee18441b2818911d2179413a83f112261ef43ac9353132d09d6308801d12a224141068495075a0adc03b823d07a223a420a8365031217942ec82750db21ef48ef86ab102d09d627285d90a0a00744a88495075a0adc03b823d07a21844474841506ca1a6c3db890d06ea09d4104803b22d22afa1bac4e50c221ce44a887b7003a0adc03b83ad065e0b5434d823d121a1764282849507a223a420a8365031209e41498049234605948b48375035115562e987a90aa918464a8801d0c221a6c0e4890f0e074d1c4d54611803a254424a8611056e01dc34d83d1047a0eb42ec87bd067a478416d9287082918464a8801d056e01dc34d81c9047a0eb43db832f0c220fc4487924b133a3e0416d461192a21edc00e82b700ee0eb419785d30d3608f41e889950bb2125420c87a9014a126c2db814382864bfa2f2c20f138d176e2d0855287e30adc11e83ad128d0ce6153834280ef00a419c801f8d2650da00ec01f003a25442ec83f100bf072407c84030a0a01dc0d0819b0126025402f452599261ef203bc505039203e41fa840108060eb403b87bd239e149420690bd2712504471c45258b6a473c35a8467147e05444688551097605f44ac407780ee12a671c849383121ffa03bc5d30f0a141485e8c370cf21acc3178307092612a4063893d1222250403b449b8f0a1792249c5050926126c13d44a1a7ae19e21f8c9511d5e25440e489cd003a007c2ec85050942174c1f8819b012602542a6851512210fc60e489cd09421edc2ec83f11e921ce40ac815f032a26f448843f18392135429289c886671434385401f9342007a183c62923cd018632b8550803f1394030819b03420074049809512a2100c2ec801f00bf244428a9317278a0e3c64985db0f79007e030819b12a2007404a833307ea100420183ad0bb20c1c93b9299047e007c3de833d0aa21c0c02f85810afe153202fc05f0cae28fc49d401f80c225442ec801d06660c1c93b823f003e025494c819b07ea100c1d687850ba61edc1cd855125d61d643aa932d009611bc1f8867886eb26dc5aa43078336100420183ad060e176c3de85510a9a15fc02f8657147e0dd433c405f807611bc8d1805f064d176e2e9854c860f024c04a85910a2a0c1a292c5630a490cce4a881c9139a128427289c906660182250c4e513490cce2b1819b0392174c3db92eb0a490c1e48e82de80c325442008403003a018427290ed0602272c88484710c5a4c8217cc5d30e1901864a8840304a2100400e84e521da07244e689c90ee21de48848061249a4c84238842301950186030867911a6195c8b7915909923f5a030c62b0c5a018202ac47708e218b4469404b864e012c2ed929e803b2544757801d0bb2141a00ec05512a200740e4899f08024fbc17c867f09ca1b7c01d893100861ad49a687990f2a4be44a6805f22d2184217cc2f900ab174c00e819b25d6158200ec5d90a0e267c12880af12a2100433f84e521da44244e580550392007202ac99f09ca254420090ed0cfe44244e587b709410076183801d06660152250c1c909422af2183cbe1060e2dfa4e6c3331515007600e89c911ee1dbc7d38be8939708bc78d44a1894227243328be116fe1fa460a49c997ce23dc5c449c78eb60d0a4e2c5130ebd01b603692ea9387168c4b749bda5d6154403b85d30cbe1c4c4de41438a1a050c2a549bf8ea600f22dcc5130b7126f68e787bc8c2318444db88f718e916e63a985b89377145408c8994928f1a9c4a38278937317e40fd4301a7d643b2030d10f21f63ecc85d8f1b00c20c02098c787124604c24dbc9b70a3e14840d09014936f453c0d08523201d26d64da89b713720874787851f1e2526e6784851f1e0526de114822320f6147c83949b59e5a26d410f8f26936b432c28f90c293670114a1949b19362)) (q (ReplayFast.packedGroup 6 0xe5422d81a881fb0ecc1df83e510a6464c07e848f0376059c30d86d30e520b1a07ec85323260efc1b180fd02ce08c624781ba81fb0b3c1d983d91a2225dc00680fc827b08c41f1813c8463123c1df8d3d07ca376c1df81571a7a0f944299193175a2164415823316022d9c06a81671576199c0f2823103fe1f22119c3bf1a7a0f9442b87db10b22304429919307c600845b38b5b077e08cc4d742c78f5209140ed42338b6a0ba455d41579d022baa061c321077e3a7411983e30042055c4299193077e123c0de81bb070203540b3837f03464e9406189048467055c1d983bf06f63a741198359089908ce1df82d70b8e214c8c981bb07c6068c15e92f08187056409380c32621055e1df8e9d07c600841df88532326123c0dd8167058e0f642da816102ae0d8c4bb88490cbe1d443d485870a3208cc3d5847d11bd0ba633380411b56243216bce8118ed0b1e1f1802105ae0b1c09ec13d121e329a163c85323260efc69e814b10aa123c0de80d50376059c0d1883f07b213241a09353058e0e3c16a80c32622049c58082ed05d2079461a8715185113262da87570f52161c122879d0112241216bc3e3077e214c8c98d3d10aa123c0dd8167034606f441f837b089a0d641ec814b004213241a08343058e0b5c17482ed03ca1c2439e86a90d5e00f432c82bd114a30d2264c7a9057a43cc26490ea8b0f1aa435781da891f171c5ad444d9d0231f21bdce8118b90c1e357897481cb20fc1bd823701c90a1e1c38123871e0b4c09141f183ca2aea0f1c1c7153d00860108b448083199c9a484c30ddd0086593804100422d941e083f316d10086593804100422d940e3879f153e2aec0f181f1162a3a642948b5b042f214c107c8ad0e9907c600980d5042d00865b281c7153e370c0108aea83c70a1c9e741a5876a08f413c91d307ba1e146e981f1034a1b5c36a82850b0e08ca09eccd706b230d2072c3b503c503861ec90d51092363432440b782ae05740134041964e01040e380ff26522a7c5b28b69129624841df8d490d3e0c1c125847b09b2172c3e788db11c6464c43c81bb037a1e4c247813d01c2039405b404180822c9a088c2b9047a0f741da8013022203b437691d3133a23a448981df041e1132292c6c70d8a17d2020cb6b038e2a7c5b2809d15d60f742e583bf0f062d9c49783b5047a010458a836d06a6149458089a9073e0a041d3885302ce464c0de80d5126315549cf404196ce0efc0208013160203541cf8359235924be0e38a9f16ca13641df828715aa3a7442c88c126922aea490ca9f16ca2da456a83bf1a9223c248ec2cd08110db654f832196b62d9c58a85c706a605bc3a3832106da0e9a487c35d17e524362a0877a920b2d6c5b3855916a120260f780268e0711ec36488088a9316ac2994495892a3bb438140df877a0d2c16480df0a911c6e38d925e91ff0ae48e948fb83b61922475c5e9225d22be1da86b10c561e7243dc23d07aa23ea337c63f0cdd218e388835b21e920be33389fe900f1f8440347fd8486009a0f1c27903c61e7212fc25f0c09050e26b814280831e148498041057202ec07680130f891fbe121870c8f8f13942ff4457a842460a099c5bd0266115a3ccc4ef11fd1d368c993ff22411c361ea92808cbb03ac0768026816f00dc3e380b68b6f0e8c552458b8d0a2b1a292c3b507ba0ae411e8dd30a4a161c0148efd0d2603048c5879d034a07c439181de8a4b0f7415c823d13164c9c8c580c103e224ba263c4ed0d464d22020c36100810476366811c895b1a8c8734289a21a0a247d944ab8b7a115a254c4e5115d115e2d0882e87d310041f441fb89ae07ea023c4e5008d1116272893885ff0bfc22b44198b7a218a0cfc779033d10561df897c881b006424c4041856e01021f8c071098d05c63c2817087d3100c206427f8d0e09fa1d3c3bf1bbd067e115819e84af08ac12b433987462d2a19ac4e316510c1e34f9308848f168457240b78fde02da0a1c3c9132103ce25683e8814b0ef474e404b8902091a00fd3a1074e312a00ec74313d100664a8804b056e08f42ec869b003e0d940c4801d00321494024c5d30e1a1d6419c401d8096254400f83650312179415b869b03920f4411e83ad0bb2007415288e90f7a244c35382791dda01248fc401d803a007c39c896c803f012c4a885d9003e029434d82b7047a1492073c8d70a99029600f895100961a6c0e482b7047a00741d685d90802141449c87bd014a03541f89347121e0cd43ca82770dfe45a2052c3d1056e0eb424a890523be47840c68415286e0c1a00fc951009607241e882b7047a176400f8019268e02940d985951dfa235c2aa8eec814b25440e4924b01aa00743d085d300961a6c1e8823d075a2654197932d0a9e059c4fb858b13bd007e4a8804b056e0eb400f82a5065d007e4a8804b0d361edc00e81c90b7a24e43d085df11362374079801f0ba6029406a924b03724cb46f140a592a2012c34d87b7003a07242de89390f42177c44d88dd01e6007c2e984950f52050a00fc01d12721e844a8804b07a20adc11e83ad0bb216dc07383c51266035424a8419014a0fd400f802887eb265424d433595062a248c88a14860f0f4411e83ad0d4e261c9439338854b00a400f8efc82631fcc4f240f3942a28149e38a1681cf24843a68a5680bf039c51b404b80be) (q (ReplayFast.packedGroup 6 0x7aa3b4c4e309ca28a2396ce290e5a0e3c76a472d8ffa38a20b1c3db035e0e3c48486c4809b058c026830c8d8b0e3c16981df055914e69df8a2489374fa475b444b95822af420c8aa882d314340d785b1093611f40b44255854e095468d44099f4214e4157427584ea15321ffc2b9047a0ec49fe43cb8a1a42b2145c3ff05160b941b68023153a2d747408ad280470db401185a102860ffc011836d05ca073400c83cb0f6e277c5468f5f15490f2e5468aa715420f2c204402387fe0734011411d8fe62dc2011c02306da047422593bb13022ec2225c44b07ae29b208ec3ff0046176408e87bd07fe008c1b6811d0032260441d86c50ac60f5c3b446c587ae2a0c68487f518b104761b682e5023919de2b189f88ce727ec3398b6e823b174c3db878500320d9c2ec80f90d8a14342d88161130a14cc396811d2436011c283860108fa01f433b8d911cfa3afc06c877900bd1b169d9844b0d89047628685d30e5a0b342a5402387fe0db417281cd023a2a642df879f0032008c4c089851056220446340238f9e24940118848823b2a6455387b7023a20ac00c80470b7a22b42ef411d8f6e2a9400c8985023922b644d88dd0ddf1bbc550411d823a2a32440c8ad1102011ca228a12918f2f1450b8023179922b650088b51719220645a8aa690f3100c876411d823a21265e18563176520ee2cf87f316b120ae2d18aa48f9f167c54d47c98b462d823d7c4d7168d1da63f98cfc8ddf2a341958aa48ce713e447b43ff87fe2d741b686ef07fe021459243ff86da1bbc3b487af010a0f245b78b6d07460ffc33947af96520db43d5c7e916591da637787690f321e9e5b6856313022d4a3ccc08506d91da659486ef06da2604382c95d07ad1bbe1728a9d05ca0db43778a9515422a942de84e30b460e8c30346ef85ca2604a1e436d81222b7a145c1cd081904ae1df911481232bbc04881cd02561574206412b85ca0a2c562836d151e17043c589e50f322b942ae850b130a4fca048caef15da0b941458009151e17042d1855d0ace158c38283b115c20efc1d18e09037606f4a29816701aa1bbc0b08f4702560d8c84c87eb035207bc6368091122104ae5728ae90a1a05844c2932b18c21c2409547058b82168c57083bf074623c4a298c491886311c4c28c448da7167c573428b85ca1c1454786d30516320c2ae8c7a8da732042ae8c7885172ba42ae855b0aae31c463a828b073231cc63385a109da1b4a3b3d0d30d091c163828af08e9b06243ad85508e0b2604377c36d15dd1b4e0b785e085cb1b4c17281c915ed1bb638282da8da7071c0e482e50da64f6c12c46d38bb207244c781c912d51b164fd89e3023a27da2faccc90aba156c66545978e8e296229bc9830ecd13262ab855d16a9123e00c93e088b71d0458c444d8e821d2c52a42498b2e0922172c1c705c905a6217842d02d110262df86cb0d4645e2203c55d0ace0d041458b348703138c5a943418aba158c5a7423f847e4c42172c2e515be0d0417289e486830b941a08aef07c60dec4c0836d8ac62b9a1a0c2e515de2bc43ba88a30fc2183c55542e585ca279c172847316050b9e2d18b0685cb0b94173836d0702101c3d085630682260440e80d314e21e9c06a86cd23060d4c46344078f422ee454182e98b7a0ba21c0c38107c615742b18259130228bc4408a76870328c44408a8886db00641a0c3e310260962172c2e5081a15742398b6c85cb0b9c1b68381077a0f8c5dc84e507ca0d0491c898105c90f962d08b4886db0b9c1b683818702158c2398b5287030f8c4c0837b8aba09621b6c3e306822604145825906c3156c59d434197720bac3c8883885d7167c5aa42e785ce27ec3d083e3077a27e44b9855d04b225544f842e7877a0bac20682e70aba2dca190c35d15810bae1de83e327420fac42d88510eea0baa176c95504b10bae5b983ef0aba4eec9d98259130a270a174c4e30c0d0b9e272923a85cb16ec12c42b3a00a0b8417290870566445a16bc3c926c10b562d8883a84bb073412e42c782f649ca12ec0210f890046008800d032508ce14c8d3881c70edc1cd40bb9e7a113c79a40418f060ae4009909301da02ea010c0e3004201041da80c50d6a23fc0e38a9f0fe62baa010c1cd0041038e07181cd164d038e0e380e3046601041da80c50d6a23fc54f8da7080e2baa071c1c700822dac54f8111077e2d940718aea84670f8c01040cd86fe0332118c2d502b24dfa046c361059e4fa433c93210cae02320f1c729285101060e68041164d055e28681f10ba625a43a7854a80832d940208ad481871cec483404183c6010469e921c8083030c1f1802102ae010409ec13d0d521abc4b482cd0e46102209ec5b52852250c4ba87290dae0b9a020cd3d077e0f8c0208c8b07ca214c8c985d3162a2d9c58085cb0376059c09e8b510a1a4bfc3a7896903e31c9c48d413d877e0f9442a883f0e2a07c41754041877e3a7442c88c110aa20fc416885323260be436187590b6a2d9c40e87390312172c5808b51037a0d6438a8abb0cce0794020825d0de617cc34984d51b69030e0da80c306d903f631385b50f061b5436b87a903be022428786210f5e1cf429b8391057d030e06183e3004234f409e80fd06920efc11981671d3a214c8c9823084671da41d99099059e3a241ec897710921d5c3d481db288e) (ReplayFast.packedGroup 6 0x137405e889f01da0c62202c3fb002207349f043fb818605844c083fb077e101420385a311e22db42b38b390bfa3d245a34407877e3a7442d8851080e4eec7a489c2880f460c5b7440587562b6c202918315ad10163fd88a287f7030c00881cd1302257c286816115962cb41fd88e510a207344af85c1066a177a1fdd44111520cac384932b199d0fa627c8b6c86c32c6c1958b16852311142ae83e50bbd030e151804d018650f209ec60f1515030e09e80c305210d065a987b316b10bbe2cf83a109c65122061c3bf05de2d645aa8e9d10a64634207901b0b4a2d3c0618b1085df158c5b687b316e904f62e082ef05220efc1a08b5316aa3a7442d88510c462d0409e840686830e842cf856305a22db409e892b16910a461a0829116450d060e6801085230d0407f8290868325ac2b181cd13f10bde9a48ab085df013417b8a8d06820bdc17789e315ae07341fe8aca86830bdc56d43178cde2a9217bc97908322db42b18b5285df03fc17b42cb96a61d745ab4211882a0faa008c01104220b2c0b090f70e564f949c642cb92da0a4600882110f060ecc14882ef05960044108878307660a4417782d100f2158c3d38f9716210b461a084c916bd0b2e175831685472b442b18ad880d701ac0ba4291859e0d8c1654211852227ec151816104220a441b0850b13d60d9c6d08709009a0b444ef85c10f42510447288510bbe27e42b3816113da3d2449c43618522204a168c29113c50a8e4b6829185ee058416883e905460d9c1488da10e120fec285836112de10144c293ba880b202c58d43618b460d821fdc55d11022dcca2088db07f3209458c43e985a20bdc0b0804d00120d9c6d0870910562a941b0d44112062392168c2d105460a441b043db8aba2b621b0c3610757168c56d436183260f1456442f785de0a8c14893b305ee158c18bc193078a2c6217bc193078a2c42148c36707560a4400842ef809a50f20f1c1e328810b460268a8c8597086c84d429993262c8a148c2cf217d09562ec82590aba337a108c3e30545078e3848da082df16ec0b783a70aba2ee2008c01106ce0a8a0c9c4e501b624ca046c16f074d01d643f865908ed00462ec804d0022075416587831196086c0ca81e30326100c0468075217a018433c85fb0e5218a43af8929285101d603a82110aa209d46b887130afe0b4c6ba408d8022058426484988023176402681d5035201342ec88cb0596078c04684030022061c0c9829108063ec420488d3053102361e88783059e275c30d9099011a3a243918403217a104426841e385961e0c2ec804d1196064c12a816104360bbc17b87690c9a22648c9918d03c6169455f87430ac62fe212ac2cb032606a4026825505a226040b382ef05ee1da432685e11132300c8c9912085ef27343d042ef9706158c5c442d18bb2013446583fb002109562ec88cb213219d40ea808d04a90b2e2ec81930f790a661e8934701ea34440fc82430c8239d41f440758f3e21fa008c0111a220e1c168807484ab117423a8ab284370b3c4eb81f3016d064e02685d905320a8c20182a3009a064c0b0819507ba1764465821b0c16174c22582910936154210dc4c90a15064e0d482a30436176402688cb07ba112c2018255282601d430581870c3e21fc7d890bc80eb00440c98d11054201d443442558546112c2ec804d11960f7412a829187d2347c14842a38bb201340ea421b8bb2013410d82998f6e075210dc5d9009a0b3c4eb88cb0f0a07cc05b8e892132186c004821b0e4a03d420181df07ba1e1420884d1055d086e04682cf13ae1e140f980b7213219d410d847508ba2acc148c5d90a0e011c424887884ab3ec433c93210c061b146d8421b859e0eac74483d526ca36c486a82910c1201dc14c858f002907ce0d987ee83c72e2c6018ecd145901360e3883b009a220c0d381c90bb238840778905016e0ecc10d83b301de220c1ed825521360b1418c86c500861ca41854163858a0b2a026c83b039224141778d19107624140e482ef058a01340c1813d019e15442ea8981027a03c407780b711be1e143a7875503e6014c0b1844708664d9c2c081e282c71d54215863e809b03c407780b71076237c0e4890505de095416283b30f0a0f6c0d785d9009a28941518317072e0e6c3628307019e1414222805300aa22442188c26809b072441d890511be095416283b30f0a34341fc816305ee3894395804d03b90bde12c82c5121a096423a8675080a155c2ae8c2c85df237c474832502f205fc19283b307b60b1439687290e46077c29c420b8aba0d820f9c3db035e0bdc17781f3041524362ad855d0aae339a482c1c9129d23a607780f1016e4e6a46fc2cf03020d8c4eb8325273603bc05b421b859e086a463caaf06a62ac2456c1611b41175698b85d49103168c5b948499396442241dc1c912cd048e3c283dd1ba60ec415c80c502463bf41974123876208f415c80c5017a0ffc13e899d0246009a178c4191549056e288815a81d70bc455840bd848603ac23f80bd0159048e07681228ffb2d844648b1a8c3f182c31f93b90c3d1e7e32f85508cdf1064550463f87ba1ea43a7879e8c171b5c3aa860a860f17dc2fc83068c3f077c305449b8f52190424d445d8cde18fc22e861e8feb16049c7479f83d6351a18bc3db035e03bc07882a3062d0aae15782ab0caa))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc0bc86c30de21bcc127824d0ee617ca0bcc3dd0a560ad439d81ff031d05963b385630b3e460c5b641638682049c3b385c10b3e177c1df868510a6464c8c681bd23063f1c5b8415980222c0c57e82ef158d049e00280f10f9e03de0028aa101ee460a07ed2cd156103de00288a30fc20fb41ac8aa281e3004454840ef96064de458440a782ca06c49274049965e2ca49ce8a94808f0acc878400583920bb42eb80492896071c4188047000a071c22280cf0bb214141608f670aba014e3ee89f8808f17643e28005038e033c17685d70f0a01240d785d90b66141402980a70852011c07780f703ba07045128ded0462144416c859b0906180436740478bae011c1ef8e21064a078423b8243186e02b4a1584810111029e02489550092014c0e380a701e203bc09380fd008a37f207ec1c7106216ec053800527360d2414888a30fc20fb42fa40f78bae1e140d7868d0b36144428781dd0862077a053c005038e11142ec8505019e0bb400880d31c420c944188181033a0f6c794855b0ec9014e0e380050bb20bb428280490b66014c05380ef01e2049c29880f708e1029e20a832480a701240e382ed000a176428284450b66033c00880a701de03c409383330a6a14c441887270e4214440ef81dd144a0c0c340805300860b1403d92a50d2e0fba029c0490a6a4e6c3d28052814f01240e382ed000a176428284450022034c7108325106206040ca85bb0a6a0a4439387211146077c3f08a251a1a103c4a98b1e800b07240248955000a253a023c159032a0712002c00500920bb40e388310022011c1058421014e0c94946922b257203f42c38e2d23fa07c423e81da81fb0f7c3c281af088e1e5c22940a7884216c41ef85d70f0a06bc0c0817f02f23e2c68684050b22066c0f48c3708e9011e17683df0bae0124023832501de03c409384330e4e1c840ef8245011230dc05384211e4211d407bc51105bd029e17685d70092011c19280f101de049c21987270e42077c12280890022001418181c70bb2141c053842f03ba37b41c78162814f255c90d4047800a0bb43c285d7035e01242d881811a1a3e2c0bf8179080a16440f4865f0a1e077c0e381c1058a0aba002c04905da071c00284d5082e011a002c5d9002201240e382ed144a20c41ef8785035e03f416083e7000a0c94204928d2456029c21092b904920dfc16d8627031a112c8fe81a308fe03dc1a1418d8f2a063442181a306850926124839b08a74a143cd8e2c800b17644188a2507ce0f7c3c2851b035e06740ca842b0492210c29a85070c86001403d42498f2e1e5412440fd809203f4176444b9c5a486a223cf8b265a3262219c5b10a6614d4288842f038910ae0c091b684930e6c124901d248d105e21080fd082a0c9491592b924a612dc3ca8582882b066c23840fd944a175c07e815f832a057c0ac81c4881f1a0422944098a0e43fc8888545207d10162d8859b08fe0b5207ec6d70daa03f4044837f0a6a188421681de85db072402481c7080a0bb2203c55d169110160e4801107f610145818b6d23562ca2202c01127b61ecc56391ab15b10fee2ae8b7487f327f44fb89e30f6627aa1f7c55d18b10f6e2ae855b14d5001687690ff222240042ad82e100090ece81f853f21fd060e832853f22b1025e04b842109fa11c2097c6d10d9228d2024c3b307b601241d981c712f627c2024c3b307b6071c09783b305a2004406983ef01aa060c57e8ad116aa012427283ed0ff2215405780b511ba2d049e3841716ae1d3c2b089690d5e108c716844687df00443d08a4114e60d6422b8a70876707244b583b305ca071c33b859f07de0e7c45187e107da20e41ac8aee8767071c097859f0766034c0c183f907f601243c883ec80930d24024839887f700445638361074216f41f7923911460eec3f08af507da0d2402443f98022279c4fb89f923060d64a1043b3838e07242ab8258825f04bc5688b590766072459183c11d3a214c8c694270e76105a1d9c12f07660f6e0e48b22876704bc5a78b5900222bf48d58b54825f07244b581c7039200442cf83b307b6278c56e84e5025d0f6e00881c70b3e07241d983db0b3e1f1c33b43db93fa0fbc45187e10db62b0a1d9caf7158e2c241b085fe87330d2c1ac8b1886c313944f3431794920c2a186c4e30f5d078e3a5845a83270d545fd404d89c61b243c04011809a0b74008828b05ca030e2ae8aa2809b0b74008828b0aba030c026809103c6064c0948b2a832715743bf8cda8187073402682dd00220a2c048855d11020f240c989f8809b0b740088091009a0a2c1cc80c30aba078c9ed80a507f2214a0f1c2dd00220f6c14540c386ce013439588ac809b0b7400884c90515004600880c3009a2a3418b8aa313024f320b7c667151502f65b9855d16c10046061801102c20fec20283bf017a0e641b180ed1d3a214c8c9918102ce1fac0b787c91102157ca0b416f818602f41b1801102c210141df83fb073203b474e8853232646040b387eb10aa23740f1896e81db2b642ae8ad2817b10141df83fb017a03b474e885310aa464c46e87fd06c2168c47888c916b903b620283fb01d902f61fd80c3002207340b085d90f0616cc1d9872b21ee02f43e140ed95b22b24569835302dd02f61ee85350a6619d431985890b2a143c9cb830d03be19247c589090d76) (ReplayFast.packedGroup 6 0x141da823d0026047c57a88c915fe2c1480d8b0907ba4e7c4d48554823f00142d084ed26e6035400980c10b82188c45187e10b4218945618529163900c6002803115f61e6400280c100822d345878e9916862ad410b852880630ed406286b511fe1e62011c1c715422a4408f80750062008c2dd83bd024e20ac55283a328a6359c3038a990e1213cc4e9886d152d049e08f80750b7600140938a990c46228c3f0813d1545049e410943c823f001408f8aa50746049c54c85bd28a5049e09184a3154d047e002823d05720d7c060816510fa2a9a060c78505720f740608dd3034a197434986b1050e00a48dc410d83020b52084c363043503f62e5827281ef17ec48e40c181820ffa011c53b004503c60d8887a812306bc3a4407585ba0a2a039c1470dd9012605f823e80630b74048402f8b4e25ca012c6c906750016017802500222b1c0028adb15b24f1c4728851039a1dd44f14005805e009403989e315ae001454691af0f6e2b72017c073006200bc3c580fd00ea004402489f716062db42ae93c70a16236c39c91931d9a2c5a024c419005d00c607e802f00e600c44fb810d16e100c619588db231a1e3407b402f804a00bc018807313f6012435e80cf169612b4467404980ea00bc018807300222c1c08480fd13f60e945b980bd0e723d247708b1b02961c2408f40318f6e0092017c0fd004a00bc5b78b77039a46bc4fd402f802201d428d80fd02121104039802f006201244fb85db168d0126017807300ea004428d80fd0212110402480318b8227f45ba8b0916e22d34311889b113a20b43fb88c1006100be03980fd005e049c4fb8b6d0aba036c5ae87f10e862c5c0c480f0824f00bc03980fd009346bc3d08624805f01d40128109084201cc2d980fd002227f45ba8b0916e20e9406d8e8115e60fec5b1850d1e923b8411d814b032a1c249ee811f163a179404486a908fa12ec201802f00923e4a08fc34f05924bec766410d8b46154a084c07301fa1704086810916721d744f6410d804a01d4008810915f22acc59c8b3d075e16cc33f8b3b275e47b2084c02500ea0044086867f03ea159c5b68abf08060422086c0111291042633491ea81fb001455080fd000a0bc207ec005154200943db802500ea001455385bf00e6277c27c801115222a8c2d980fd03ea2a2c0f291ed0cce0d6c03d8467279a143429787090e4e20641068189152503f60028aa30ace2a5a03ac2a3000a01d454d80fd0b820b2c01287b700ea03f40028a9b16b246bc5a940fd80ea01cc4f8407581fa04342e0807512f21d74084410d800a50f2084c56316d903f62b180250f6e03f42cf81090aa62dd2084c00502a503f6039867681ef4e744fe407592da01ce0e6802480af01cc03a403189de02d435184c701ee043408481e700ae00c207bc4ed0922188a00dc01b025903c606d87f10e761542012c025000a0022075d165229612347be4025804a03ac0028a9501e203dc5908b2909da16842e081ad01aa11ec3118933037222641bb83c52426213458584cd03f6150c36182f9164903de5948b2101aa2cbc1e6870281e303ac0128011066a047c07e40eb81ee001407880eb01ef170401280d5077e06f48c9885300224c3c2c540eb800a2a34550802501aa03ac07b8a8f014b0ef405288531066246207bc00500222a4407b87cf02fe20aa012c0050bb200940ea40eb95422a9c3d98a8c8093012458440df8b42050a024c1e5158500960128b29004a2b2c02480df004a3a04570404981be17040128127000a2b2c594804901d62c8435184ed0c46227446082f7165503ae5948335288a2cb40ab93e080932ca4597804d00922c82026c5a10c4901265978b290b820cd402486250d9223bc2ba92050996025c58f844f0099037e0b18025804a037c0758aed0efe2b5a075c0df004a03ac0934181836610120bcc5b30a6503ae0758085158903ae2e0868510b6214431180eb1d022b92075c0eb012e3a0457140eb88823a049f940df81d6037c0128ad7168e1d9c255412b96de1bdc5b640ef8aba2db2075c0df024e025c59c856716d9037e012812701be170400880eb159e2b1c095862281d71704342885b10a2188c57d85c10d0a216c428862310aa2164460883f105a214c1d083bf035a0c34a2487b30aee2d342038b430e72174c5a48179161d037e01281270022037c07583ab158e03b6095918281d71a1442a88dd0656025c4b740df824e037c0088ac7263a2b740ab80ec81bf00440938025077e1a14429918d01be03ac077815716be159c04b8b3481df1a14429918d012e4e745ba8567167d03ae342885b10a200442ae855b1676460c27184fd259a03aa06fc0ef02ae2c142ae8afe804b049c0028181154200140088a91151a2a3c0528853231a00945538aa30aba2a7439c80f7152615dc2bc80de830300145508181000a03c60b280f08303049c002818107820eec5538a930e724f4a0c0c00500222a441cf83eb10a621548c688dd0dde4de4553817f82ae4f4a0b2c5a1153103c607b80f082570e7c0954163800a2a520acd193231a1f8c8904127824e25aa07ecacb01fa2bda046c34b0119049e151812702b21d9c0b1816516a61a1442a8853232646040b38859118220fc41683bf035a0e048c180850aee1b4c17582d10ba605e43ff8b1082f30d641cf82c90f96)) (q (ReplayFast.packedGroup 6 0x12c16640c5877e1a0a061c3dd05f21d641a340bd87d6214c8c98d9c8123024418d91370ee245d2048c7090ed60c6c3bb9138811704147d74085a1de43a422c800521de43a47fe885f0a42482a020c8e11791006e3b9877721dd00661cf801a802b001408d40138882022a008c44d010900160028011002a1a6c00c40098f0603c40604005802602f400280910aba00245b989f916ea1dd444c8159008102f64a7800580260012020c1c915450016048855d003200140e48041002a0adc11e89f916da2a8c27c84bd19260f9204bcc510f6632aa048c0050026103200ac015039200660048966802b004c00a8019012222d4547409180122a9a00cc9df002b02445768015235e006200ac0150123006445a80970aba01060048b748033006451a87a100121c2a00cc7f300122a143d083d6802b2bcc004c0410bb21f1405e87850012005400883dd1ba603040208013081a006406180910189030e11e83b107ba06bc68b85d70f0a374c2da86b5060e250c4c681a502e208cc0e2409191461f841f680910a520d4c55f40919632228c3f0860f118d006600a8011017a00240208013081a006404880c51042157412a89d305d64f8a048c0110082004c3c283dd1ba6030420685bb047a024435a91cf060e250c4ba898d0e46077c06180d5177a2442048c0110026103444c88a323261f8404888c927d9024645187e11132464c0088013081a4fb40728d9d01210396072860f27c62952072d3e314410316062855d07c9030e44c88a323261f844d693ec81830ec41b181f302120b3c84c89d710110056009801501e62c12004c013001102462d0855d14dd002600a82e500110056009800501de2db407780c10012039406185d7017a1ad41da8627239e1c8407683e90e120b742398aef0122250c0ef842b144a0054192873b07322c6406a8abf031e118c10f87de81db03bc4fc40c3808203bc59580ed04b20f9406140e581de0104595800501de2db4077840d13f216ec17584f901c9030e06180c481e70104076837a81df004c2ae80968013010400440ed80320012072c5df0187228c3f086db157d0306020894e817b0104009848f0009010600981c9000a010434d87b7008202f400283610032142c2dd82e70bbe227446083d316062c1406e882f155902f60e487b70186001400c840d0b76030420388c3017903162dd855d0952177a061c005081a030c002840d0aba220406285bb102613e42ef8899232623240208005081a0b741e980dd0dae1ea406f855d1631037e1b29353058e256c11e82b7075a1a9c77e899a81bb08f415b8494818b0014060c0ef0819025e206800480831edc0e480050082004c00c850b0aba2bba020c0410b46004c00280190a1616ec04b84e50bbe23dc44c889d154220cc46080dd0d9a129c379828d044e2a2a04bc01313be1fa44fb404195e2004c5b784e3154a0104339408d806623e2042c597151101d62828507124618f2026c17b0bdd00ce0f18b750e8e2c72018c91f18d60f0c65b40238f52152a009c1cd00262ca4018802312be2cb48c1889b11ba22545954023804600c416e8013038e2a54002803315c22ca419a83d700831b342ba80fc80670ed415c823d07ba04441af93e113520cd45858b21078a168449985e101aa059c49840238026071c54a8b29165e008c59780330fe62b82019c005165e0ae411e835f009a2c82018c013038e2a542e08b29000a2bdc1d8896700622c842d084ed0c46226444d919310ee23740198b2d28a61a7c1b5926712661c2406a804100ea23245858d4512d501061d882b9047a4e7c01482850f2602bc4ce403380622c8457b80050182049a018caf7000a048c1b687ab10421c12011c95f0c49004e0118013038e2a840958013038e2a840118005076a00c42d08b47018a1ad447f804080630014018803300832bb41df8b6d12c24942018cb71006204745764031873e0ae411e835f168e12ac44c852d1c322c5a009c023006203b400993bb2766025c4e14013804600c4076801300820214123404181da004c04286d3012e4fca009c0050b4215dc2ce83bf0b8206b41cf82b9047a0d7c5d88013169a04441f28399161e45dc1d382c9011a21540b3891501ca174c97f86b1103d004e00285a10b820ae411e835f073e464436480d51e1a004c1a58b0e80670efc2e0839f057208f4088835f07320c340794031808216840198041004600c40e38a8f0f9e2a8c4a288591182025c2e48a968083008c018839f038e0ba45474033838e2a62018c005057208f40e3803102ca0d7c4154031800a071c0188aa52306226c46e8895154500c611e82b906be2a6443e8aa7022204cc5494023806201045a3802300662dbc2d185c116da135c2ef8abd11460d7440340418062008c0198b6f0b462c0c002804102520db2020c0c507460ec415c823d024623fc77e827716e21a4c00193090e1a217458b4033960600140198b470082037c1b64041800a03040208b71162e3a645ae820f113212aa019c3b1018a1ad447f8b6d0aba01d2018c023006200cc2e086231136237445c88a30fc22b043078b72806700c4011803307fa2c1a019c03100461e641df85c1000a00cc09193bb06720c3491c4031804600c408f8127813a0db208fc023077e170401886231132464c0dd8167231a1684276937301aa) (q (ReplayFast.packedGroup 6 0xe0687e830d22010dee18f90f886f336740dd4377888219b21b6c4410ce107c622081f083cf11040f343618882106a0f1c44103c5078622081e086bf110421f40d98cd20362041c08301b10d2627080d8868f137c06c43418aca036219dc4f701b10cd623080d88667157c06c432b88a2036218fc44f01b10c6e22480d8861b110c06c430788ca0362181c45f01b10ade33280d884bb097415b42c787620b1a018cc69006103de30480f6844f18b4113411f8ba6047a17bc7b5035905a60b49428808f0b7402341e9823a07a2161c45501b10a8e15181f4857b134c2bd84ce84930af412482c285df14fc29e904685cb458c82f85510a8209643dd850a85a340f42a09106856f416c2a0915e825f04bc4fb42158b4e08542934293887a0362120c7f51c1a12e42a7847d137d022e876808b1e2904be09786cd1471017e120805f1429091e030846e8417091c3658610840b0a440f941fb98b62e5c04e8c8e83e717b423c80d8838b13ac06c41b9891638520d6c005046105a616885af0461004600889f2817711dc05d413f849a3db42438f6e827b14346ac41279ba6030205ac9e7016a2bea08ac0b5168103ce2f782de81c73dcc06fc45901b102ee05d80d881bb01cc07140d9967603cc06c8b3d01ba1ed459f40dd81e6074458f80dd11e61f843078ab281bb2ce407981cb152e073c4f68e9515c617340e88b1f01ba49749d18b350e761d0c4838b0c81bb03cc0e88b1f15f2072c54b81cf01ba24da06cc0d9163e074407940d981b2049c59f80df07760efc5868963152d037e08a8ae301be2cea08ac127167e04543c591bd16722cec1f983eb005e2cc442a8b3311ba04f406e8a96827b036407985cf0e722c3428685ad16720f743c281af0b3611fc0b4871d24361c240a5813f24d200643508af923722b3206fc0d9022a27b43c591bd01e60ef4866802f10aa2ccc46e80df152e170c2b98dc70dc61c2430e8af8824f049c06f8a96824f045406e940681bf072c07940d9966a03cc08a80d901bd04560e780f281bf072c54b40dd90a6464c6ce89ec81b3171c1d1897f13d9027e1ee93a680eb46c431b811500fa11f421b403b84961a849084029805200ec0e6821702c500ee01481c901fa0bbc0e687b7013e03bc01d814302c601d4099866700ee3eec8f880d9038a100443140d988023aca01dc0ef00ea04cc104803b00ef1004877407586b606e2014c1c901fa0bbc0e6836505ee1edc014809f026601d403b80ef02c6199c1ad90ee80ef47c4077886302c501d60ac8127035a082c0fd80d906b6081201dc66702c500a607e81cd02b20bdc09987b706ca0f3c0e482ef075a0adc11e820901ba1b5c3d4802901be45b4282813d17fa442c0fd869f03e500a636b823d056e0eb4349802900ee077c49186350c6201d409e803a81bb0f3c06e4209856e0eb414982090c520b9217bc181039207340ac81bb235e04ca178c5b302c90bbe0e6823085d707340ac4217842e1f0a0a7c14f0fcd085e0e48159002a06ec084818101de0bac10b871b05920d3c2d287f1031a23b406c88450286100c18f83d1109e07fc1d28ce50225010602081d10435010610d82ef03960102177ccaf125a0e8c10d81cf2376290a176c0ef073e0632175c10902c61d0c0c042e98dc21692055c0ab07350b9e29f903a85cb4c8445b42db8bf6203a16cc66706b61dea16ad1130dd2446a168c5af000906fe0df939c85970b2c1688bdb18450b46350869f17a50b2e5a38bd70d4a30ea163c71f03de1f4a05ac0b502250aee35787c08573011486742b38ada1b2c8ed42019d4a1bcc3338200854722e40b8429188e219fa094cc3f1712301c0948be685171acc145428d97ca2e1a145c423258d02ee05d846108be112479b423f874608fa05dc0bb08ca11448a9428796fa2f7c3f98c0884f317ac896427387b223ea12ec53d0a7e41a212ad0cb044204aa127c5af115d0936891913109123dc2124c1cf038e0ae40a181bb05760634002812903e9091e3648c84847f224c1c941db86c650420d2d395086a46c439e411382262a340e581a4822706940ed89e302262b743dc823f23762b2a089c1a503a22b2c2e681db13c62b64554835d022508fe0d287b90f6a4e8456541db839e06920dcc1db069a06e211dc5f71db108de4cc8411072a0e0c014869304f21a3a119c58f0b2a06cc073413d89ce136c09e4231802a0562113c46b008a3842107c779041d00863c1942921ee48a2002c0050041086e00287008173001405c4217800a331a107c0051001082e0028c7e83f7001468141f5800a2da20f9c00519ed07c6002856a83cf00142b741e3800a15a20f0c0050ae1076e0028cc2838b001466241c1800a33e20dec00516b506ee0028a9e8373001465341ad800a32a20d2c00515a906360028b26830300145b5417f800a252a0b8c005168905960028b5082c700145b34159800a27d20a9c0051869050e0028aea827b001467a4133800a2d92093c0051781048e09181270442413429f9126825b08ac112907a82574394859821d226d03ee07d853f04563782093d0c50a7e40ba091d0212121043e050810f24ed047e3aa8378823b1e1c3c4803c82372aa405a8ab482230df44c44109800a2c5207ec005157503ce0028b3681e3073c002825c81df001458040ed800a073c01040e58f52) (ReplayFast.packedGroup 6 0xc7c8aa4015849a06e409f40078742044a002c029000e00143e24007800e06040148159002a0bb40c691890265001e00c803b026600a40c68159002a03bc07e835707da215c3ed88591182215446e8007022605c415184f1076a058c9a483670d261c2438a82f10f3900ee099815909ce05640998029031a005407780fd06ae0fb442b87db10b22304003811302c61f144258366800f001c07781ad0075001e099802900ee001c3e1407782c600a40c68005038e07d406281ba800f00a40c680070212006491a80d500ee02940a14077805206340b18359000e04240ac801907da21643fb923501aa1f1416e824b139e05c42da80770322030c3ac837f03564ebc17e80fc80ef0564014818d02c60d640038109003248d406a83ed10b21fdc4e7817102b200a40c6816306b248d406a85d709ce1fe405783ed10b223043e280770a561b0c8e680fc80ef06f42eb81630eae3e242c38559048a05941d4808902be428200cc02903a9001e0b18029031a01dc09981f5035a03bc14088591182214c420921323260d2c164800502b20eec0bf87c301fe0a0c1ee800724aa225c18e81bd0e761d1439f85d30c921b0c1bc89a309ce034c34e86990de603544538667057a208c3ea400780ee00a40fa800503aa059c07f828300ee04cc01481f5000a05643e1818d035a03bc14088570fb6216446087f7069605fc0da832501aa139c4e7810b0ff205c400380b3016200643e687d70402201441185250d8e05cc3a3818f05b2081a00cc1ad01de00a40c6816d027606f400c81570e2a059207fc31100ee00a40fa8005031a06b4077828110a60d2c1d0824b02860b0411c80ff1fb60da472640ff80520634077834b06220da47284077805237d201dc7c500530bac0148403002a03bc07f80770212058c10b834f02661edc0fa87110226100401d407781fa07340e4800502b2058c0998667035a03bc1ad87b7030206ec74a8143080601dc10481131dd60bf20e6c1f5080600a408980fd039a0d9411880ef03ca0bf411786431e8a3e8c38b853502c90d9e333890a845f01747758f9f1f464f2c791822f22250d861c080df06f505e631986b702f20c02191c5b109690bf60f2805c854f0414888407d80fa4e620c1c1830a8214f482c421b8436150429e8f8c84373f4429f8f8e83c73ddc18f8f7c83c307847e9831b1f950786181831f1f9107060e087710ed63f0a0e0cfdf0eee3f12071c31f01c506667ba80df1ef9065e414888c82ef10e40f3405d80ba00de17e8037210211ac8428645038205dc80f81a720fa1de40f3888524c606620bbc2fd006e420423590850c8a07040cb807b0fb221c491981e103cd00de01b908105fa065c23781770c9e192c329908d211241bc841907d0eee0fdc845417785fa065c840907f038201ec0cd901f0fb221c49198176833307040cb807b05fa0d7c26084bf00d23e4c844906f054e045a0bbc1990a4207c201bc1c105fa00dc7ac908102ee078c1b3887083c7065c03d87d9203e13041f88f9282ef065c840807b02ee13047c94037a0fe0bf40e08037032e01ec24481e30a4206620f1c1e323ee0d820cbc2fd08da11a4842908120fe069c83e820f1fde0c8c17e846d210a069c83e877908d241fc8408645041e3fbc0cb901f03ce019c10d4367a466079a191c53f032e407a17ed08105fa0c6c34a807a85fb420418f9085061a41fc3288227063601ec24b86f91c0213fc17e81c109310bf62e7832283c31de40d3907c838347bc840419983423fba02eceff2102017419541538bd202ea05cc6450ee60bf202ec05d017201e44c1819920fe4d3c05d405d833241fc23385e9210a017483e8779045e054a02ec05d0a7e067480f405d8172066483f805d00f2070483e81e108ce4214196c7790659078603d80bb0c5a0d9c438923303ce07c43bb851b03c2422a1b3c35f0c96194c260908920de3e4c3d4841c865b191417ec1e7043749d41af41c18172066483f805d05fa422c19681c1000a086c1b387c4838301740cc907f01720cb417e908b02b2070429181a31fdd07060e08773210a119c03d84e702650cb628d842703e22214931835f0c8a194c842932120dd0bf631b81e10a3607c4442926306be1914325908507ee42220f0c6fb0786483a05cc05d211a14f495d80b910e221d43b8876b24661fb483e908b03e2146c0f082fd083e126217ec0ff000a50bc360802d05fa3fba0f0d08d017214f43b8907d083e073c24c419980f2104c238832d0a020784846853d257602e44388771246641f424c81f10aa214840cc8fee83c301e420984750cae28fc33c908b0a3e1c64433923303c10cb603c841308ea0e3c430886724c648cc95d908d0cae19e4922908b0a3e07860f081f10eee14ec29f907d1a1a0cb480f438f80f2104c23a8719071e422a1e1c1ad0e690e3e3158679147e180c846853d257621c491981f10a364f5c0d6872e82ef192c329908902ee41ba189c2b7068e45fa075c1c501d509e6189853f04f10b961c782e4877b19d47a681f7241904d65ec8be7026a31021d7ca6f14621a9454343ab86760eaa093c3d5024d0eb68aa830d22990eae15b86f4874f001420187c4874b06cc0d882de87370ed448988268733036415b8a2a872b1604335423f93d608fc4fd43938a823d4a13ec3b104f90e3e29f853d20d9)))) (q (q (ReplayFast.packedGroup 6 0x1429584130a8e03440d08316823f1ae4345823b0b2202b4959934308dd04363c280bd0b2200a404e82310cfe4e5405d81cd034207dc18540e7802e248c12a8910819308c404e8029016604243df88d7019225c42a840c98462027401480b3262e235c08487bf0f0a02f42c8850901ba03c434980c9039a104c9ca82df01a306a40a5802f022603441b98299042a2c8a068c373165900be4fc89eb13f600bc4f840bd813a06ac03ac06d00e902ce0ae8dcf06161ae423e81da80eb06ac073406d82e206cc8e84029835602740b88231021203c431887950f7e1e1403692ef0d824b7c39793170762144c1148195030e0c140f78911004e3f640e1802880db04240d5809d0f2a1efc3c286310a1a084c3aa92b7262e26141e5810d0cfe01b403a409d846203c404e80bd01a102760598109164203c408480b313d602cc0848b2901ba04240598219095e02745978ae1023e4d0a10cc0f1021202cc09e823122d22caa09ec13d13de139c5a3413d89b613644fb40bd8f2a3e6435e813d02c20ec41c882a504d60c12059c0dd0d26086405980bd01b6172c6ce880d1022464c46e920510a649fc361826d16de2dcc1f684af06a62ddc17c8b1a817b0efc19c80bc8167086406e819101662d1c8d78b4c8167064410c80dd01662dd42578b6c8167086406e8d9d06e6464c08988530166183c49b8aac81671ac4355879b0f2a08c407889811b9e10ec10281a103360c2410682d322d200f412380b2843303c410c89ef13ee1a4c9e789fc843303c44f789f701ba0efc0c88218827b06ac09e40dd831a03c44ef8253031a2a9c06e818d0212064454a8aa1154a0e8c54c83f31f9e0eec36182f91525037611780dd050618a4144811d82e206ac2a5847113061274212811d0466166a144c1ab03361532141c0dd029908be06e82178cfe05360e8819b01750376129818d021203c4349850d029a0374029822f1536085c1a08ba8842f2a6c10b8a15142e0a060858a06842f2a6c10b83411791085e54d85a72612238c4608aa107562a8a0a6c18d0a1a2a6c129823101e21a4c0688aa70322277c54c8aa115462a942d484f10e1e4aac99b40dd8a2a144c129818d021203c406e8471017612c42128217030e151c46b814d0d6a248c48887bf04ab047c07c414d8b220534117c191154d05363df814d255a1a2c77b81c30159085e06e8471082606342868a9b0a26142411886930352085c0a582bb15462a94387821481bb14342ca85930b22094c118818d021203c40d0819b0aa208bc999846f0c6609540c887ad092625c416681db0d160c2c06e4255978e28645e584e722d1094e0d6818d01e2277c0c68aa107821a4c773424f948629045028a45147a00be1df802e849b0d6455842458a1a073a11cc1a7017508c60ce81a7017608be314820c845306ac9da421987e627ea10bc06108ed04f60d2813c84170b54887420993de27dc4f284d9051101de03b82c4840f456c1958f42837f06fc181831f22ad06fe8ad831b22cd02a660481bf16f900160548004827f04fc002412d825a0012099c1330009080647a8004818b031400241f5849e0012055c0ab0009079627a800483b70ef400241d585ca00120e8c66b0009073e8168004839b483400241cb9e9a00120e4c5490009071e1458004838b23ac00241bd871a00120ddd19f000906e646a8004836b4b1c00241ad914200120d5c5cf000906962d580048333174400241918f6a00120c7c7b9000906360e58004830313ec002417f8bce00120b9c5e3000905c62d6800482db17a4002409f813e00120b2c0050b5a195499a917d0db903b61d880ed05f605a207dc8b11ca9023e0478219244e03ea044c0890009058e091822b043a40d20a9c1530009057e306800482b301741e3821d04523c2a0abcfbb197602ea054c0a90142233209fc5150cd504b60aa81cf13f104ae002849303a21efa059c1c5016627da07fc0ff025a04aa029c0050bd2014a08ac20b06e9014e029867f0175038e1a3834913ed032e291922e814b449c113911e80a700140d381890aa21d6c24980530b720e5427a81cf03a20294037907101320ae401f867f0f7e0e6c06140a5819a029433f87bf0f3a244c061c2c506c102960a187be80a7062400285cf25d6014a03ac1f300ea01f603e8ebf060e34c203ec335060634d2029c1890aa2001403e875b25c21d4c3cb87950bd2074407881890cd602ec2c881a1028604fc8bd87350c72014c06592ae80a7209c0af80e300a604544fb80a513dd01f600285e901e2173c0e5802b03121b040ab81a1027e19ac2a883830762164428993330b0a01f406188ab239607840ac80af02bf033c1a0805301c7038c0cc831b1ef105664f78113075e1a941a08a7482af1b041b180050bd206240d4888f03e616142a84143808a069209fc363059e04fc3a685cf103a06240ed861b21323a240e7907112ee0d0c95a83890ea64ccc01e86df046a1a4209fc5cf03124baa099c7f50cd5042e1dd88148213074400240ff84aa425a07ece850d92476a077c7850bae166a075c2ef05a1034e4588376818b16b483b40c3875a0b0c18d914681670cec26d8b468163094c08940af81b62a6a055c1f3096e4834344814c814b0adc07540898bd207ca01dc3bf007501de0e783a68077001c6ed8210805302ac2cd4019a2ca) (ReplayFast.packedGroup 6 0x7c402e80432099017629d865300d20d7c438923303ce21cc459846903fe089c05c807d13660c04193913b22d203fc30a805c80fb108c06280a1017e19d403e916909823efa03ed20f0e6a1e5c84c82c5255243b47d784c321e5010e04d8227201604ec29187cd226e00e44d9813300864252039c0650ca601a40cd80f1002a0794113813f0342042429d807308d20b7c1af800d10e221d418792331052079c3bb877900fa0c5403f936b043a400c80c8ff513664d14099407d88d207941139067136604cc05f82c5208101ce0328015033603c40f28227008a069c0d0818d0a76014c18f8dfd14b646c418580731fd6409c83382e1043a2fc2039c30b03fe0c54039821d01fe13a47fa4073862a4bdc5108b7b01b63e1a032c015033603c40f28227008a069c0d0818d0a7601cc03280531bfa296c8d8830b00fa022c808909f22ba0874040408b862a08948578a2116f6036c7c2407d9fd2416c811905f044a4e42032c073002a066c0f28227027e068429d846905be0034032905b20ba1de432382250c2e03ec0f34065813611a40ec81e5044e14ec032831500fa404409d936b02ee20143bb87cd22ba00e44d981330086427a03ec7790272065c0f34073833603c400a813f03ca011420981a70342042429d900920920294323807308d20b7c00691252252185c3758079225626cc09980bf058a43aa03cc5230ee6034c0f8407394b646c4848912b0442020202ec6eb06d9011e0d58234805304ec97a835e802b01f400a816d08dd00560cd807d012a07442c885810aa2069c0d0810901e211b400684b3000e083451f86ff002a124c3df81f5058a033c02e8fa10052401c02380b11ec900a606780b516063da47b386e71ed5005603e809508da04240cd855103a2160400386ff0b2a04fc16f8591147e003425980930a26164c0d08245034e0634078816b2542080c03981910f5a005408780cf01464c4c40b8e65073a082402e80291746401c0458aad16060d740fd40299f5e423c0574015834e06840c6810901e200a400a89ef00f21df454c4079821203c409e89b7199900a65d18029058a209c1ce808b00f2024410e813d00f50246126881a81172cac8dd89f880f31ddc09e90de805301e413d8f9501f2082402e8029200e08741338cbe80fb19fc015c16d002f005c181802a802f005c18d82c32289005e03e914a801f003c00b8098810b2a6c06d8a4080fb0c348a9402b863e037c8a140298596046c7b440078056001c3168fb1034e0a42003c02900ea080c03a818d01e200ac98b801b001a06ac2a8854b033a066c0c38007058a4c843df81690f2e1654124825f0cfe0154102807d070e0a6c18282c712220c9a03ec169067a0ad4179926b0fa5001e00680750356152c3df81690f2e16042a88187033606740b3818d01e200ac0149317003601f40034031a1d63c6485c80e9220d001e33f80552642081433a860502b20c141c382ad00620a1c07c80070422214c8c980850e66022c0db8ba2810b27dc51687b3143501f60b487970cfa046413e8027040a02fc1a2407580564c5c00d800d035606449a885510a9606740cd81870a261cbc185867f0356152c23883270a061fd4021c0bf0ce900ee50a8a87025a2972015c0290036057400681ab01e206840ca81d10aa216042c885950a26195c95082750cfe11c431680e503d210ec05b8901285a1fd2014c053031200a40d084710c5a0832014c74d06c63ec433c401b8036143400681bb039e18dc0148429005606f40f286570312235c0728712805714340a640298a1a085a00dc19503c900360d5809d005200342868ee1250a06ec015867f057e068403e400d813a0424078800d03221ad400d83f8803f001c724401b8036027400686af041a03742e580db0036027400686b5032200a4118818d021203c40b3819b030e0624021801f038200ec66c91af19b9007e0cd801f013a003435785470239010e35786b50f0605c40d59231268e08cc2cd85130576196416281f902b200ec0548c04803f19fc00dc09d001a1e6c00d80bb02861ad408480f10185006e05d809d001a1abc35a81910f0600a40d580dd0462063408480f10336025416281f900360aec28980748037154439d94010cbe177400f82af01aa1fc46208c3d0036082a00fc0f9026a3efc8b4801b05aa0a32006c109013a003435980290c6a08c4314863303e60684185801f0f7e03740c680f10a760b1402e8085200e2c0c12780430122006c3d4820a808746ec64a400d813a04243df800d12e2010c05380c711a215440e6819b084a3d5c05d40a7813a06ac0b889710f0a063407888d10a96154449e851301ce235a021c09d02121efc0068971031a03c404f80f9009223444d3800d013a031c08487bf12e23bdc1c4837d013e0734028824904ed0036059809d0d7247a423e868b014e02740b88043001a04243df82f9076e08c40c680f101561eb41fa82c5046d02ae11d809f05824894056404380860bd432180aa815b08ec9a188a50bba04a2053c109035602740b887bf0f0a11f417c868b076e00a411880f1014e02f40fe89a907ba1eb40e182c1134e017411d853b002e02b491292b32686229404285dd200e2fd2059c109035602743df878500520374118818d01e21a4c98b80f7016602f428480c901ce47a4086811f01f2)) (q (ReplayFast.packedGroup 6 0x3c037807d030211bc03184230962011413c865f1cd207ac01e92ed25b600da022c06f021203c40008259045600dc12e807725b6197c12d400f82460204007400b81e204240a98001034e096400580450336048c040c22b044a23f483a404582a6069c078800102120964045810902a6069c078800104b2066c007c00f02c6087429f90d0801f427c29f90268017054c01b800f030211bc2118153021203c40008259034e092403b8297011e018c32f80450456002a022c10901e2000412c819b04b9003e078800f13ee03640848153000209640cd816d068e0172007c0f102a6003c000818d233205b40d380f1002e02040f08063008a040c99289b0815f100c03b40ad84920f74021408f82e200f4491935c80d709ac13481b480cb00f438381f8806f066c0d080bd01e202bc26a80b1016a11bc084800104b2184c07583a5034e02e40358311011e00dc09b8064811f067c173826080cb01ac0d380b9017a0424078800104b202d405784d5016211bc0cd80eb011e177403291a30cea0ee4060406b834e02e405e810901e2000412c80b5015e1354058846f033603ac047818d012a024c1d281a1015a17748d186750c7606e405b842100ca030c0359231249612e49db81730135030e48882af0be20a1441a406581e202f405784d5016202d4237806513ee06340d387d101f23ebc1128fa4817303c405881090336000405c8258817b02bc058831b0606440205ac0b5157a019607880af016205fc03283a51cc20cec1cc4065816202bc0cd810901e2000412c80eb034205cc05c86eb0dd202f429f90452086196c3198687007a07a4032849d060102f60d09103220a18cc343865b1ec207a42c8849d02f102d605a80b106c102d605880af09aa11ba057c1a1034e02c405a816d015d02e6880853f208102d605a80f1021211a40cd80010766096205ac16d0162442418f90fe816303c408480b10cfe11b405a819b076502d60cd846b08da14ec0d080eb016a18a468682db10d6066405b88ab00da03ca05bc0f1027902d69a880ea816711ac33f40b180020962057d0fb221243b41079000815b396432f80ea815704243df93570f2e209a054c23f13bd029e0d38342814b17ec812405f8dbe017c08a8ef91f823f740748fac814707d425091ce813b19fc0cd805481370afc21d4099813214f41c940999eaa14fc7bd40978212024607882588117066c0914085821227aa040c1e306360c0c7bc407f82e212e203ec0f1013101e64328a4714460d3451e40739536285c5048281142901a6034835d06a22952034ca5d06aa291a033c1010206041c77d40658a1e1bec0e44019803206fc372805da2a614fc831404ba0d647fc0f64043858a16341244041808214f429f905680830dc482a403981d6096200ac0e30305003681c853f21b1002e0cd8278800300540cd81e5001611a409f82df001a00a400080390086074428985950b26089c2a881a7034214ec020816b1cd20cdc188824325a60c2c025909f1fe242943bc80ca80970174808915d05c2012a02ec779033e08ac80982e317e901068688ff920ea1de492c924103cd00a633a8327017e0312005c0010072010c00a819b03ca089c02281a100a6296c8d8816b20ea435c81890d11ff208ac04040018072010c00a819b01e207941138045034e06840c6853b000201040058dfd14b646c4185831f1f5641e487282e10a460212005c53b0342066c00a81e5044e010c01c80010082002c0e885130aa20424234800d00ba436c81a80290c964a84871402980521f64438923303ce0d54463405d8ef219140f388851116498c459835f00ce40cc81b86eb0c2e0dda020cfe31ff6019c196831e801700040cd801503a2144c2c081e5027e15440d381a10212014c06689650eb611a416f800d00164264973879d0f7d002e31d8675064e02fc12040018072066c078801503a2144c2ca85930aa20794113813f008a069c0d081090a7604dc037816b1cd20cdc1988099258a009c18887590486003404d92d30616002c3bc864503ce2214931835f0002019c020819f00f640ac81486eb0c3201e2020cfe104ae3fb2005c53b001640647fa877705c601046588c95067a025a005c00b204e42cc033813b0eee05da005c2e10016419c025c7770a463292005c0670276002a014c067005100e60cd8015027e017416f809b008607442ca81e5044e154420981a7034214ec02580a52192402c826813702d604ec03390950622002e9b581d70072002a025c19b002a04fc02e82df0086074428985950b2615440f281a70342012c8629009026e05ac73483372122090c969830b22561dcc090404b8336005402e8469001a04fc16f804303a2144c2ca85930b2216042a881e5034e068429d864500ca05ac188804b13660c0430a80692266414480687d900ce2702034c6450172019c825904f1fce1bac03c404b9cd2090c19b865f035614ec21181e90dfa012c2be903b21ea019c05c40658c8a11a429d902f1fee431c03387d9017221c4865830f136604cc9b580a106224aa435f405d808600540cd81e5044e069c029816b218a0c7c8644043833600540f28227034e0194039804306360c7c0e2404380e60194329806903b2066c078801503a2144c0f28227027e15440d381a1021214ec23482df06be003443788712466) (q (ReplayFast.packedGroup 6 0x2ec02787f50a9627cc02b89270336075202bc19b270d013e0b980f1036200440c8878502e2127415f893d028205140a389f303aa0994401892680970f9c9458dd30d8100e601e80110322060401c804b031a013c25b81c724c21a4c13f83e7050a0102027c0390302013605f804c809705cc0088785009601b401c8181009b0b7c102404b8072060400888ab0d66012a01cc0110846013401c804b80be289402b4039809a012c24e8423002205c401c8056809b05cc078801100961a4c3c2804d057e013c4f0404d88460044030804b0d26109401e81910b2a0a1402681dd0081018607880110f52012c24e817107ce4cd46be804d022e03e42a885190071017e4b893b68097108c025818d00ad009e01389110142031202bc17301e200f41f1801103221c1c139802f80e600440c880f1007a0f8c017405180162782025c04d031a012a026c18100920b7c02a404b81e206047f9804b02ea48c403f404b81e200443d4815100e203ac4f9404181e227ec078892700821e3c47387e1008b03c44ef89f9126e279a020c0f1127d0046020801101e227dc01e80439d0a23cc3f089e724be27e2008c18d008203c401e89f70022010c74288f30fc214a44f0404381e200f44fb89e9007e1ecc00181130f0e049a020c0f113f900fe07889e0807b03c4042401181e2004200bc46f002d00e60d780ee806b04245904033834a14ba018c0f100620f341df8a5e806303c450483c1143100a659484f10d3e2cac9a48667117a22ec8c9836b18c50076078801d13f9004609889de801f081c18f83071e71003607880f880170604003c003014a02ea002c1992751000e078800b001a06040c6800308de08143178c6f074a00141c2801100d6234c1574003801a060400580030c7601448d18675076200a4024800f011e001c05d800101260e9418c8011065e00c40938760806319d48d183b10022000c8dc8037053a48dc33040118212092401b4007801a0604005863b0cea003c047802923460144001846b0cae19640038127059e0d8c19f909d071600c2003c10901e2002c001863b00a219d400684210052003c0c0808f2346001c01a86590cae1954235803300860aac128812f00224472019c10901e200340c0818d001618ec00180510cea1084014800f011e468c003803504b2195c32a846b07c200e404391a101da00f4019810100ce3d2c0828ef4807b01a4008912d226a12fc89f403584b2196432b8655033230dc056838b022203ac48b809a801f00a40068421001619d48d180510c7605c40c0818d000603c4084849f11b2098c01e80370176003c1c5803107c2066403a859b04b24d4428c814501d500c60c0851d06c61b7c03289830cb20d0c0bd81851221003e0068181001618ec46c803d006e02ec8d1805100621b7c0078065059e0d8c4c194588063066475b400f807a00340c08157001618ec46c80f1021200dc05d8675005201248d182dd084201440c680350dbe235c032825913060674018805f001e14f40c985591f720a9c526403d801619d4131863b11b200a48d1800d0302000c0788109024e00f47148b9f1da20ac405d81df006900f6005863b11b200340c08039006e02ea01cc3dd0716002c00191a30cea049c01480510c7600340c080f1021211ac01a873700aa0aba01ac20d04b214dc0754029801a108400586752346014431d8181031a000c0788109249603e4060823d006a02ec02b803d005203d48e4803f259e010415480651306018401c404180aa0ab201fc23d02e212e413e859905360bfc1cb82a0807b00340788181031a03e400580030cea468c92580c1006a015c05d808712461ad432a91a123c500d60788171001a06040c6800b01262e4491884b9010e00da006c00b01e2003478080218cfe054a006c16d001a19fc00b400d82da002c07881090c76468c52d86751042003433f801b02a60964838819b0042077c3d4824901d500860788109015a00da006c1090f7d002e005867f001a002c0108125031a03c4037818b0cb206840848181012a001401a807712462444455804c806b00dc0064021801a008401b4005800a4662010c00d001605b401a80210cae02cc0c6810900ee0924078800104b206840d3803d04e209bc0e6847f2332066c26e821b014e060c13c8099060a040c03c403d831a042403b8249034203c445584b7172202fc33f819b09ba052416f4021831a042403b8021049203c401e89230c5a07d425b8b912342010a01ac10900ee0084125824901e2000412c81a7090a19fc14f8655006a018c36c92450f52066c02081d504f20b8c02540218bf2180423e87070d5a4b2401a81ca801f3c6429e8f24801b003c0af800b02da0814316935100aa00fc102862d26424d440b880f10212092403b809f0f7e1e0c8e780a30156001c093849f04b200840e981730cf6011408480f104b201f4006853f043e3cea03ec10901e2150412c4045821203c412c8249013e1efc03b823d008a086c14d833d1bf214f46f34045821203c412c8183011a13048304021821203c403b8249013e1efc8e780ab017e1ad40b8818d2392010c1c58173004100fe102862d264219e4078810902b2011401f8258808b0674030403f833a03aa007c67f0017002c00780bb094a0222007c19b021203c40008259034e002c01f818d1722) (ReplayFast.packedGroup 6 0x31a04240078a95002e003c0098aa1154a16dc000816f0055000600780171532004c5528001117e231446e87e106522a6c0b68011009205841f683591521000600b800f0012001455080190002060415b80430de61b0c04f8a8b0e9e000a000c00f0002002400283dd154200640098aa500161bcc37a86c30d42027c089823d056a2a2c32f800700061d4472c400b801e005c0b78aa08003003c00b8aa1003200e4019800102de003c0c08aa100262a9437a86930d42044c013809300162a2a000c017001e00240028aa10032004c552803f056e010c33f86930de6000402989430d862a4c04f83bb06a6022416691c5085a2a6a002c00f002e2a8400c800d151e0054189818100424cbc0024015801e004c55285c51189004e0c880098212003c54a800f002e004c01783c100122a84012876f07d9004e007802f0782214c8c69379154100260078109152a00bc0118013002a00bc3d188ef106e005c007801507d60dbc1f68353005e497c00f85b715222a4c0048031151d00561e0802e8027003c014800f10a646343d18aa6800b005c00d818d002600543b687710e8e0014361800f154235740d64005801e001454940158026007408480112222092402a809e8027003c00b801b0ab2063454d8011003a00dc7a08015111207cc8b5819d034610a43b99065202e45c4009822d01ae01ea009c13b005a0164008814f002500560848015033a011a00ac01b031a00dc00e8015006900de00b800f0e822a9a00ac0170212003c008855915361efc0ca8663202e44d47a0802d0eee45c4393932121c2016c11180130fca46148ac92d70faa00541a982b3175500d60848046803b0424022401b831a007404b802f0322003c00d8a9b025604240078a95002e003c01a810b154900d60078a92805f003c553401d803a025a011c6c9001e2a8200ec0170212003c023801d031a06740c4888917422e6c33180fc803b005c3a1818d002e04240078047033a44d41a98a94802b04240078017031a06745d383532269004600b8011003600f2008c017001e06341a08a9a801f00dc0178015002e00bc01b803b056e006400e800f00a20f2436686f3117a22fc8c988332426237416b828f0082059c1b7809703ca063c0c88b2322322cb2007c035007600bc0848191001e010c01185130021010e01e8016801f005c33f8333001e000404b4035807600bc361818f013e06440218011956200bc00880030069010e00b874f007b0ccc04b402f806e00ec00c801d0b960efc017803d009a0644025403b802e013c02b8043007606441904057809e042402b803503222ac4008c10900222cb202bc01700ae025c0c08109006e006455886670016000c0cd80a500b9015e08481810002001c558405182122b82027c04d006e005600a8109165d013600b8037002a00ec1ae8ac2806f005c0848b29006e464c429860f1579012e94b8ac0809310840c08f210a6a22ac384869324d1005e0c6801716da2a8c021801d23222dcc0c88b74808f060c2a88090808b00040cd8183012100a61e08aa6802300a4008404382aa0042020c293002100fe1d58010807b020c008402382e6008a01dc77d002100e60789346806f36740084025804a0042019c0f1249500c67228010805f1314008402b91760042010d2b10021007606d80108033139c008401782122caa00ad1af0023042407889eb01e227e40c680f113ee00444f7801d002a4f44089401581e200741f18017006227dc00889ef07e627ec3c1804301e2277c00c8017024e005200ec0f1002e27f200cc0f1002e277c07889f713fa27949e088f30fc220f200bc01701e20f8c00889ef13ee0bdc054401781e227dc00889ef13ce01141cf885511ba221c0c889fa802b03c44f4835313fa0074174401181e2004400a8051015e00da008c021000203c4008803d07c627cc0c8818d066600ea00ac02f0cfe054c0788011005e0054015818d052a211c52d8017007a06444fb816d033600040d089f30616249c02081d50f5206fc3738018805700bc0154017805e05b433f8238802b00bc33f802f002e06f40a980f113e605b40cd8014802f05b4078802f002219fc00b842d12e227cc05d819b01e227dc1cc80e300b900be0b98011030200bc2108039007e011c3d6846f186e4b543b1850f0065011e01784210302011c01983230a220132023c02f08420604237817301e200440238649038601240c0802f0842015c0c88471014a1cc40ad82de808f0604017842107ee11ba01fc4210302064401f87a9008e012c02780578c5611ba027c1730e62077c1b180e08097180c922846e808f10840c0820121461acc13f403f82e60f6421081810e0e192420582730eae11bc491862b040100e60178181003500be0b980f1008e00443838039038e09cc0c8803d07c60634017403982e600e40d8801103021e1401f8517257e029400b403f800600fa023c0f1007206c4008878502e21ea43d8804b008e27cc0278057028e4c4c075405782e603c401c817100221e140c0804b008e06443d881b1257e005c61b81651ba649144938056809f05cc0d88181009d011e0b9893d02fa011a02bc17301e200443d481b103021e144f981d5009f051495f809d002d012e0b980f100221e140c880390f521ec40258181038e1cbc0478c3708de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34771 : (runProg 6 (evenMask 217) (s34771,get4 s34771 0) p34771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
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
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h64 h76 h78 h80 h84 h99 h103 h108 h120 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34771 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R Z7230 u24 24),(R u1 Z3 1)⟩,⟨Z941,Z4769,Z941,Z941⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5361 u84 84),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2511 113),(R Z6354 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z154,Z3688,(R (R Z7503 u24 24) u99 99),Z154⟩,⟨Z1147,(R Z4895 u124 124),Z1147,Z1147⟩,⟨(R u109 Z1917 109),(R (R Z5581 u120 120) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6510,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z354,Z4010,(R (R Z7654 u24 24) u99 99),Z354⟩,⟨Z1351,(R (R Z5122 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2074,(R Z5865 u120 120),Z2074,Z2074⟩,⟨(R u113 Z2933 113),Z6795,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4275 u84 84),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1486 93),(R Z5199 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z6118,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7029,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,Z7309,(R u65 Z29 65)⟩,⟨Z993,(R Z4787 u84 84),Z993,Z993⟩,⟨Z1749,(R (R Z5387 u84 84) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z6390,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R Z7534 u99 99),(R u65 Z221 65)⟩,⟨Z1186,(R (R (R Z5069 u14 14) u78 78) u120 120),Z1186,Z1186⟩,⟨Z1961,Z5623,Z1961,Z1961⟩,⟨Z2749,Z6554,Z2749,Z2749⟩⟩,⟨⟨Z389,(R (R Z4139 u14 14) u78 78),Z7689,Z389⟩,⟨Z1383,(R (R Z5139 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u44 Z2151 44),(R Z5982 u24 24),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2978,(R Z6825 u24 24),Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4422,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1502 29),(R Z5254 u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z6158,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3232 u64 64),Z7092,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R Z7337 u24 24),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),Z4831,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,(R (R Z5416 u84 84) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z6430,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z285,Z3829,(R Z7575 u24 24),Z285⟩,⟨(R Z1251 u120 120),(R (R (R Z5086 u14 14) u78 78) u84 84),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u39 Z1984 39),(R Z5698 u120 120),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2786 u120 120),Z6608,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4164 u14 14) u78 78),Z7730,(R u65 Z441 65)⟩,⟨Z1409,(R (R Z5158 u14 14) u78 78),Z1409,Z1409⟩,⟨(R u44 Z2199 44),Z6018,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3005,Z6861,Z3005,Z3005⟩⟩,⟨⟨(R u80 Z755 80),Z4565,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1557 29),Z5305,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),Z6212,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z7124,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R Z7368 u99 99),(R u1 Z100 1)⟩,⟨Z1124,Z4859,Z1124,Z1124⟩,⟨(R u44 Z1836 44),Z5522,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2626 u99 99),(R Z6470 u24 24),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u39 Z315 39),Z3876,Z7610,(R u39 Z315 39)⟩,⟨Z1321,(R (R Z5104 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u39 Z2037 39),(R Z5757 u120 120),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6678,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4183 u14 14) u78 78),(R Z7789 u99 99),(R u76 Z501 76)⟩,⟨Z1440,(R (R Z5181 u14 14) u78 78),Z1440,Z1440⟩,⟨(R u44 Z2253 44),(R Z6068 u99 99),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3048 u124 124),Z6953,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,(R Z5330 u84 84),Z1604,Z1604⟩,⟨(R u80 Z2470 80),Z6252,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3339,Z7174,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3430,(R Z7239 u99 99),(R u1 Z11 1)⟩,⟨Z960,Z4773,Z960,Z960⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5372 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z6362,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z164,Z3729,(R Z7508 u24 24),Z164⟩,⟨Z1167,(R Z4902 u124 124),Z1167,Z1167⟩,⟨Z1937,Z5591,Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6518,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4122 u14 14) u78 78),(R Z7661 u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1356,(R (R Z5126 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2083,(R (R Z5870 u120 120) u124 124),Z2083,Z2083⟩,⟨Z2946,Z6803,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z548 76),(R Z4289 u84 84),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1490 93),(R (R Z5205 u84 84) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),Z6130,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7054,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3506,Z7315,Z35⟩,⟨Z1003,(R (R Z4795 u84 84) u120 120),Z1003,Z1003⟩,⟨Z1753,(R Z5398 u84 84),Z1753,Z1753⟩,⟨(R u113 Z2549 113),(R Z6402 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,Z7540,(R u65 Z233 65)⟩,⟨Z1194,(R (R (R Z5073 u14 14) u78 78) u84 84),Z1194,Z1194⟩,⟨Z1965,Z5645,Z1965,Z1965⟩,⟨Z2768,Z6564,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z393 80),(R (R Z4144 u14 14) u78 78),(R Z7700 u99 99),(R u80 Z393 80)⟩,⟨Z1394,(R (R (R Z5144 u14 14) u78 78) u120 120),Z1394,Z1394⟩,⟨Z2170,Z5990,Z2170,Z2170⟩,⟨Z2990,Z6831,Z2990,Z2990⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4458 u124 124),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1509 29),(R Z5265 u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z6180,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3242 128),Z7099,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3582,(R Z7344 u99 99),(R u65 Z67 65)⟩,⟨Z1091,Z4839,Z1091,Z1091⟩,⟨(R u44 Z1823 44),Z5425,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2586 49),Z6438,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3847,Z7582,(R Z294 u78 78)⟩,⟨(R u29 Z1255 29),(R (R Z5090 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1996 39),Z5711,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2795 39),Z6620,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z455,(R (R Z4168 u14 14) u78 78),(R Z7739 u99 99),Z455⟩,⟨Z1413,(R (R (R Z5162 u14 14) u78 78) u124 124),Z1413,Z1413⟩,⟨Z2234,Z6034,Z2234,Z2234⟩,⟨Z3012,(R Z6889 u24 24),Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4620,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1567 29),(R Z5310 u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6220,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3318,(R Z7137 u99 99),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,Z7386,(R u1 Z104 1)⟩,⟨Z1133,(R Z4864 u120 120),Z1133,Z1133⟩,⟨Z1857,Z5531,Z1857,Z1857⟩,⟨Z2647,(R Z6478 u24 24),Z2647,Z2647⟩⟩,⟨⟨Z321,Z3880,(R Z7633 u24 24),Z321⟩,⟨Z1328,(R (R Z5109 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2041,(R Z5776 u124 124),Z2041,Z2041⟩,⟨Z2846,Z6683,Z2846,Z2846⟩⟩,⟨⟨Z524,(R (R Z4188 u14 14) u78 78),Z7805,Z524⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5185 u14 14) u78 78),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u44 Z2263 44),Z6080,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3054,(R Z6977 u24 24),Z3054,Z3054⟩⟩,⟨⟨Z906,(R (R Z4756 u14 14) u78 78),Z906,Z906⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5339 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6260 u99 99),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3355,(R Z7179 u99 99),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R Z7259 u99 99),(R u65 Z21 65)⟩,⟨Z981,Z4779,Z981,Z981⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5378 u84 84) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6370,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3738,(R Z7513 u99 99),(R u76 Z172 76)⟩,⟨(R Z1173 u24 24),(R (R Z5060 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1947,Z5601,Z1947,Z1947⟩,⟨Z2731,(R Z6534 u99 99),Z2731,Z2731⟩⟩,⟨⟨(R u80 Z381 80),(R (R (R Z4128 u14 14) u78 78) u84 84),(R Z7665 u24 24),(R u80 Z381 80)⟩,⟨Z1360,(R (R Z5131 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u109 Z2116 109),Z5954,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2959,Z6812,Z2959,Z2959⟩⟩,⟨⟨Z557,(R (R Z4302 u84 84) u124 124),Z557,Z557⟩,⟨(R u93 Z1494 93),Z5230,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),Z6138,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3181 u64 64),Z7082,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3534,(R Z7323 u99 99),(R u1 Z39 1)⟩,⟨(R Z1011 u24 24),(R Z4810 u124 124),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1758,(R (R Z5405 u84 84) u124 124),Z1758,Z1758⟩,⟨(R u113 Z2553 113),Z6410,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z250,Z3797,Z7544,Z250⟩,⟨Z1198,(R (R (R Z5077 u14 14) u78 78) u84 84),Z1198,Z1198⟩,⟨Z1969,(R Z5651 u124 124),Z1969,Z1969⟩,⟨Z2778,(R Z6580 u99 99),Z2778,Z2778⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4150 u14 14) u78 78),Z7707,(R u80 Z397 80)⟩,⟨Z1401,(R (R Z5148 u14 14) u78 78),Z1401,Z1401⟩,⟨(R Z2184 u108 108),Z5998,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2994 u124 124),Z6840,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4494,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z5292,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),Z6190,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3246 128),(R (R Z7109 u24 24) u99 99),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,Z7350,(R u65 Z71 65)⟩,⟨Z1112,Z4844,Z1112,Z1112⟩,⟨(R u44 Z1827 44),(R Z5440 u124 124),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2590 49),(R Z6451 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3856,(R Z7599 u99 99),(R Z298 u78 78)⟩,⟨(R u93 Z1286 93),(R (R Z5095 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2001 39),(R Z5735 u124 124),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u39 Z2807 39),Z6658,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4172 u14 14) u78 78),Z7761,(R (R Z482 u12 12) u14 14)⟩,⟨Z1418,(R (R Z5173 u14 14) u78 78),Z1418,Z1418⟩,⟨(R (R Z2239 u99 99) u108 108),Z6048,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3038,Z6918,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4662 u124 124),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1581 93),(R Z5315 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2411 109),Z6228,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3324,(R Z7143 u99 99),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3647,Z7490,(R u65 Z125 65)⟩,⟨Z1137,(R Z4885 u120 120),Z1137,Z1137⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5548 u124 124),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2651,(R Z6486 u24 24),Z2651,Z2651⟩⟩,⟨⟨Z343,Z3885,(R Z7638 u24 24),Z343⟩,⟨Z1341,(R (R Z5113 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2046,Z5800,Z2046,Z2046⟩,⟨(R (R Z2864 u24 24) u64 64),Z6696,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z533 u12 12),Z4210,Z7815,(R Z533 u12 12)⟩,⟨(R u29 Z1471 29),(R (R (R Z5189 u14 14) u78 78) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6090,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u44 Z3062 44),Z6987,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z927,(R (R Z4761 u14 14) u78 78),Z927,Z927⟩,⟨Z1637,(R Z5345 u84 84),Z1637,Z1637⟩,⟨(R u49 Z2494 49),Z6274,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3373,(R Z7206 u99 99),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,Z7280,(R u65 Z25 65)⟩,⟨(R Z986 u84 84),Z4783,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1733,(R Z5383 u84 84),Z1733,Z1733⟩,⟨(R u49 Z2524 49),Z6382,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3758,(R Z7522 u99 99),(R Z190 u84 84)⟩,⟨Z1181,(R (R Z5064 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1953,Z5610,Z1953,Z1953⟩,⟨Z2738,Z6546,Z2738,Z2738⟩⟩,⟨⟨Z385,(R (R Z4134 u14 14) u78 78),(R Z7680 u24 24),Z385⟩,⟨Z1370,(R (R (R Z5135 u14 14) u78 78) u124 124),Z1370,Z1370⟩,⟨Z2133,Z5966,Z2133,Z2133⟩,⟨Z2967,(R (R Z6820 u24 24) u99 99),Z2967,Z2967⟩⟩,⟨⟨(R u76 Z594 76),Z4334,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1498 93),(R Z5244 u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),Z6150,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3198 128),(R Z7086 u99 99),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3542,Z7330,(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),Z4825,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1762,(R (R (R Z5412 u84 84) u120 120) u124 124),Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z6418,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z270,Z3818,(R (R Z7569 u24 24) u99 99),Z270⟩,⟨Z1230,(R (R (R Z5082 u14 14) u78 78) u84 84),Z1230,Z1230⟩,⟨Z1974,(R Z5669 u124 124),Z1974,Z1974⟩,⟨(R Z2782 u120 120),(R Z6588 u99 99),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z406,(R (R Z4155 u14 14) u78 78),Z7721,Z406⟩,⟨Z1405,(R (R (R Z5153 u14 14) u78 78) u120 120),Z1405,Z1405⟩,⟨(R Z2188 u108 108),Z6010,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2998 u124 124),(R Z6852 u99 99),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4539 u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1553,(R Z5300 u124 124),Z1553,Z1553⟩,⟨Z2382,(R Z6198 u99 99),Z2382,Z2382⟩,⟨(R u128 Z3300 128),(R Z7116 u24 24),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,(R Z7362 u99 99),(R u1 Z90 1)⟩,⟨(R Z1118 u24 24),Z4848,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 Z1832 44),(R (R Z5503 u120 120) u124 124),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2605 113),(R (R Z6458 u24 24) u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z3868,(R Z7603 u99 99),Z308⟩,⟨(R u93 Z1299 93),(R (R (R Z5099 u14 14) u78 78) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z2033 39),(R (R Z5747 u120 120) u124 124),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6666,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4178 u14 14) u78 78) u124 124),(R Z7774 u99 99),(R u76 Z489 76)⟩,⟨Z1426,(R (R Z5177 u14 14) u78 78),Z1426,Z1426⟩,⟨(R u44 Z2245 44),Z6058,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3044,(R Z6947 u24 24),Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4706,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),(R (R Z5324 u84 84) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2435,Z6244,Z2435,Z2435⟩,⟨Z3328,Z7160,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3675,Z7495,Z141⟩,⟨Z1143,Z4889,Z1143,Z1143⟩,⟨(R Z1870 u108 108),(R Z5573 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6498 u99 99),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z3980 u14 14) u78 78),(R (R Z7643 u24 24) u99 99),(R Z350 u103 103)⟩,⟨Z1347,(R (R Z5117 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2050,(R Z5844 u124 124),Z2050,Z2050⟩,⟨(R u49 Z2895 49),Z6744,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4238 u120 120),Z7846,(R u76 Z539 76)⟩,⟨(R u29 Z1477 29),(R Z5194 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),Z6102,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u44 Z3072 44),(R Z7003 u99 99),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4765 u14 14) u78 78) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u80 Z1646 80),(R Z5356 u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2507 113),Z6286,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3397,(R Z7218 u99 99),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3422,(R Z7232 u24 24),(R u1 Z5 1)⟩,⟨Z953,Z4770,Z953,Z953⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z5362 u84 84),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2512 113),(R Z6356 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z160,Z3710,(R Z7504 u24 24),Z160⟩,⟨Z1148,(R (R Z4898 u120 120) u124 124),Z1148,Z1148⟩,⟨(R Z1920 u103 103),(R Z5584 u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2681,Z6512,Z2681,Z2681⟩⟩,⟨⟨Z357,Z4012,(R (R Z7655 u24 24) u99 99),Z357⟩,⟨Z1353,(R (R (R Z5123 u14 14) u78 78) u120 120),Z1353,Z1353⟩,⟨(R Z2078 u103 103),(R Z5866 u124 124),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u113 Z2934 113),Z6796,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4277 u84 84),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1487 93),(R Z5201 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),(R Z6122 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7039,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,(R Z7311 u99 99),(R u65 Z30 65)⟩,⟨Z997,(R Z4788 u84 84),Z997,Z997⟩,⟨Z1750,(R Z5388 u84 84),Z1750,Z1750⟩,⟨(R u49 Z2530 49),Z6392,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R Z7535 u99 99),(R u65 Z226 65)⟩,⟨Z1190,(R (R (R Z5070 u14 14) u78 78) u124 124),Z1190,Z1190⟩,⟨Z1962,Z5633,Z1962,Z1962⟩,⟨Z2750,Z6556,Z2750,Z2750⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4140 u14 14) u78 78),Z7692,(R u80 Z390 80)⟩,⟨Z1388,(R (R Z5141 u14 14) u78 78),Z1388,Z1388⟩,⟨(R u44 Z2152 44),(R Z5984 u24 24),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2979,(R Z6826 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4444,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1504 29),(R Z5255 u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),Z6162,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3233 u64 64),Z7093,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,(R Z7338 u24 24),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),(R Z4835 u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1820 44),Z5421,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2577 49),Z6432,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z286,Z3830,Z7578,Z286⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R (R Z5087 u14 14) u78 78) u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u39 Z1987 39),(R Z5699 u124 124),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2787,Z6610,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4165 u14 14) u78 78),(R Z7733 u99 99),(R u65 Z446 65)⟩,⟨Z1410,(R (R Z5159 u14 14) u78 78),Z1410,Z1410⟩,⟨Z2204,Z6020,Z2204,Z2204⟩,⟨Z3006,Z6870,Z3006,Z3006⟩⟩,⟨⟨(R u80 Z758 80),Z4568,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1564 29),(R (R Z5307 u120 120) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6214,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u128 (R (R Z3315 u120 120) u124 124) 128),Z7125,(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,Z7371,(R u1 Z101 1)⟩,⟨Z1127,Z4861,Z1127,Z1127⟩,⟨Z1837,Z5526,Z1837,Z1837⟩,⟨Z2628,(R Z6472 u24 24),Z2628,Z2628⟩⟩,⟨⟨(R u39 Z316 39),Z3877,Z7619,(R u39 Z316 39)⟩,⟨Z1322,(R (R Z5105 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u39 Z2038 39),Z5759,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R Z2839 u103 103),Z6680,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z505,(R (R Z4184 u14 14) u78 78),(R Z7794 u99 99),Z505⟩,⟨(R u76 Z1442 76),(R (R Z5182 u14 14) u78 78),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 Z2254 44),Z6070,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3049 u124 124),(R Z6959 u24 24),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z883,(R (R Z4753 u14 14) u78 78),Z883,Z883⟩,⟨Z1606,(R Z5333 u84 84),Z1606,Z1606⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6254,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3341,Z7175,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,Z7242,(R u1 Z18 1)⟩,⟨Z962,Z4774,Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5373 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z6364,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3730,(R Z7509 u24 24),(R Z165 u12 12)⟩,⟨(R Z1169 u24 24),(R (R (R Z5057 u14 14) u78 78) u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1940,Z5593,Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z6520,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4123 u14 14) u78 78),(R Z7662 u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1357,(R (R Z5127 u14 14) u78 78),Z1357,Z1357⟩,⟨(R u45 Z2084 45),(R Z5907 u24 24),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2947,(R Z6806 u24 24),Z2947,Z2947⟩⟩,⟨⟨Z550,(R (R Z4298 u84 84) u120 120),Z550,Z550⟩,⟨(R u93 Z1491 93),(R Z5207 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),Z6132,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,(R Z7056 u24 24),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,Z7317,(R u1 Z36 1)⟩,⟨Z1004,(R (R Z4796 u84 84) u124 124),Z1004,Z1004⟩,⟨Z1754,(R (R Z5399 u84 84) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R Z6404 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,Z7541,(R u65 Z239 65)⟩,⟨Z1195,(R (R (R Z5074 u14 14) u78 78) u84 84),Z1195,Z1195⟩,⟨Z1966,(R (R Z5647 u120 120) u124 124),Z1966,Z1966⟩,⟨Z2769,(R Z6570 u99 99),Z2769,Z2769⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4146 u14 14) u78 78),(R Z7702 u99 99),(R u80 Z394 80)⟩,⟨Z1395,(R (R (R Z5145 u14 14) u78 78) u124 124),Z1395,Z1395⟩,⟨Z2179,Z5992,Z2179,Z2179⟩,⟨Z2991,Z6833,Z2991,Z2991⟩⟩,⟨⟨Z618,Z4462,Z618,Z618⟩,⟨(R u93 Z1527 93),Z5267,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),Z6182,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 Z3243 128),Z7101,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z7345,(R u65 Z68 65)⟩,⟨Z1095,Z4840,Z1095,Z1095⟩,⟨Z1824,Z5432,Z1824,Z1824⟩,⟨(R u49 Z2587 49),Z6444,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3848,Z7585,(R Z295 u78 78)⟩,⟨(R u29 Z1266 29),(R (R Z5091 u14 14) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1998 39),(R Z5714 u124 124),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2796,Z6624,Z2796,Z2796⟩⟩,⟨⟨Z459,(R (R Z4169 u14 14) u78 78),Z7742,Z459⟩,⟨Z1414,(R (R Z5163 u14 14) u78 78),Z1414,Z1414⟩,⟨(R (R Z2236 u99 99) u108 108),Z6036,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3018,Z6899,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4649,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1568 29),(R Z5311 u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6222,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3319,(R Z7139 u99 99),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,Z7390,(R u65 Z115 65)⟩,⟨Z1134,(R Z4865 u124 124),Z1134,Z1134⟩,⟨Z1860,Z5541,Z1860,Z1860⟩,⟨Z2648,(R Z6480 u24 24),Z2648,Z2648⟩⟩,⟨⟨Z329,Z3881,(R (R Z7634 u24 24) u99 99),Z329⟩,⟨Z1329,(R (R Z5110 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2042,(R (R Z5783 u120 120) u124 124),Z2042,Z2042⟩,⟨Z2852,Z6684,Z2852,Z2852⟩⟩,⟨⟨Z525,(R Z4190 u84 84),Z7806,Z525⟩,⟨(R u29 Z1468 29),(R (R Z5186 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6082,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u44 Z3055 44),(R Z6978 u24 24),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z907,(R (R Z4757 u14 14) u78 78),Z907,Z907⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5340 u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2490 49),Z6264,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3357,Z7182,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R Z7262 u99 99),(R u65 Z22 65)⟩,⟨(R Z983 u84 84),(R Z4780 u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1712,(R (R Z5379 u84 84) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6372,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3739,Z7514,(R u76 Z176 76)⟩,⟨Z1175,(R (R Z5061 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1948,Z5603,Z1948,Z1948⟩,⟨Z2734,(R Z6536 u99 99),Z2734,Z2734⟩⟩,⟨⟨Z382,(R (R Z4130 u14 14) u78 78),(R Z7675 u24 24),Z382⟩,⟨Z1366,(R (R Z5132 u14 14) u78 78),Z1366,Z1366⟩,⟨(R u109 Z2121 109),Z5956,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2961,Z6815,Z2961,Z2961⟩⟩,⟨⟨Z564,(R Z4306 u84 84),Z564,Z564⟩,⟨(R u93 Z1495 93),(R Z5231 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),Z6140,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3182 u64 64),(R Z7083 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,Z7324,(R u1 Z40 1)⟩,⟨(R Z1014 u24 24),Z4816,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1759,(R (R Z5408 u84 84) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2554 113),Z6412,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z259,Z3799,Z7554,Z259⟩,⟨Z1199,(R (R (R Z5078 u14 14) u78 78) u84 84),Z1199,Z1199⟩,⟨Z1971,Z5653,Z1971,Z1971⟩,⟨Z2779,(R Z6582 u99 99),Z2779,Z2779⟩⟩,⟨⟨Z398,(R (R Z4151 u14 14) u78 78),Z7709,Z398⟩,⟨Z1402,(R (R Z5150 u14 14) u78 78),Z1402,Z1402⟩,⟨(R Z2185 u108 108),Z6000,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2995 u124 124),Z6842,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4502 u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5294 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),Z6192,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3263,(R Z7110 u24 24),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z87,Z3614,Z7351,Z87⟩,⟨Z1114,(R Z4845 u120 120),Z1114,Z1114⟩,⟨Z1828,Z5441,Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R Z6452 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3860,(R Z7600 u99 99),(R Z299 u78 78)⟩,⟨(R u93 Z1287 93),(R (R Z5096 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2002 39),Z5736,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2809,Z6660,Z2809,Z2809⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4174 u14 14) u78 78) u120 120),(R Z7770 u99 99),(R Z483 u12 12)⟩,⟨Z1420,(R (R (R Z5174 u14 14) u78 78) u120 120),Z1420,Z1420⟩,⟨(R (R Z2240 u99 99) u108 108),Z6052,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3041,(R Z6923 u99 99),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z823 80),(R Z4682 u124 124),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1583 93),(R Z5318 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2420 109),Z6238,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3325,Z7146,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z7491,(R u65 Z126 65)⟩,⟨Z1139,(R Z4886 u124 124),Z1139,Z1139⟩,⟨(R Z1867 u99 99),(R Z5556 u124 124),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2652,(R Z6488 u24 24),Z2652,Z2652⟩⟩,⟨⟨Z347,Z3886,(R Z7639 u24 24),Z347⟩,⟨Z1342,(R (R Z5114 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2047,(R Z5804 u124 124),Z2047,Z2047⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6719 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z534 u12 12),Z4232,Z7835,(R Z534 u12 12)⟩,⟨(R u29 Z1474 29),(R (R (R Z5190 u14 14) u78 78) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),Z6092,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u44 Z3066 44),(R Z6992 u99 99),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z929,(R (R Z4762 u14 14) u78 78),Z929,Z929⟩,⟨(R u128 Z1641 128),(R Z5347 u84 84),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u49 Z2498 49),Z6278,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3375,Z7207,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,Z7285,(R u65 Z26 65)⟩,⟨Z988,(R Z4784 u84 84),Z988,Z988⟩,⟨Z1734,(R Z5384 u84 84),Z1734,Z1734⟩,⟨(R u49 Z2525 49),Z6384,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z194,Z3759,Z7523,Z194⟩,⟨Z1182,(R (R Z5066 u14 14) u78 78),Z1182,Z1182⟩,⟨Z1954,Z5611,Z1954,Z1954⟩,⟨Z2743,Z6548,Z2743,Z2743⟩⟩,⟨⟨Z386,(R (R Z4135 u14 14) u78 78),(R Z7682 u24 24),Z386⟩,⟨Z1380,(R (R Z5136 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2136,Z5974,Z2136,Z2136⟩,⟨Z2969,(R Z6821 u24 24),Z2969,Z2969⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4336,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1499 93),Z5247,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2328 109),Z6152,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3199 128),Z7087,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3543,(R Z7332 u24 24),(R u1 Z44 1)⟩,⟨(R u29 Z1057 29),Z4826,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1763,(R (R Z5413 u84 84) u120 120),Z1763,Z1763⟩,⟨(R u113 Z2558 113),Z6420,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z3823,(R Z7570 u24 24),Z276⟩,⟨Z1241,(R (R (R Z5083 u14 14) u78 78) u84 84),Z1241,Z1241⟩,⟨Z1975,(R Z5694 u120 120),Z1975,Z1975⟩,⟨(R Z2783 u120 120),(R Z6592 u99 99),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4156 u14 14) u78 78),Z7724,(R u1 Z408 1)⟩,⟨Z1406,(R (R (R Z5154 u14 14) u78 78) u124 124),Z1406,Z1406⟩,⟨Z2189,Z6012,Z2189,Z2189⟩,⟨Z2999,(R Z6854 u99 99),Z2999,Z2999⟩⟩,⟨⟨(R Z747 u16 16),Z4553,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1554 29),Z5302,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),(R Z6200 u99 99),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3306 128),(R Z7119 u99 99),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R Z7364 u99 99),(R u1 Z91 1)⟩,⟨(R Z1119 u24 24),Z4849,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z1833 44),Z5510,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2612 113),(R (R Z6460 u24 24) u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3873,Z7606,(R u39 Z309 39)⟩,⟨Z1304,(R (R Z5100 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u39 Z2034 39),(R Z5750 u124 124),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z2835 u120 120),Z6668,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z495,(R (R (R Z4179 u14 14) u78 78) u124 124),(R Z7783 u99 99),Z495⟩,⟨Z1428,(R (R Z5178 u14 14) u78 78),Z1428,Z1428⟩,⟨(R u44 Z2247 44),Z6060,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3045,Z6948,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4711 u120 120) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5325 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u44 Z2440 44),(R Z6246 u24 24),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3333,Z7165,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z147,Z3679,Z7498,Z147⟩,⟨Z1144,(R Z4890 u120 120),Z1144,Z1144⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5575,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6500 u99 99),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z351 u103 103),Z3984,(R Z7644 u24 24),(R Z351 u103 103)⟩,⟨Z1348,(R (R Z5118 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2067,Z5845,Z2067,Z2067⟩,⟨(R u113 Z2921 113),Z6746,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4254 u84 84),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1483 29),(R Z5196 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2303 45),Z6113,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3074 u64 64),(R Z7007 u99 99),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4766 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5358 u84 84),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2508 113),Z6288,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3399,Z7221,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3424,(R Z7233 u24 24),(R u1 Z9 1)⟩,⟨Z954,Z4771,Z954,Z954⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5369 u84 84) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z6358,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3725,(R Z7506 u24 24),(R Z162 u12 12)⟩,⟨Z1160,(R Z4900 u120 120),Z1160,Z1160⟩,⟨Z1924,(R Z5585 u124 124),Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z6514,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z360,Z4016,(R (R Z7656 u24 24) u99 99),Z360⟩,⟨Z1354,(R (R (R Z5124 u14 14) u78 78) u124 124),Z1354,Z1354⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5867 u124 124),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u113 Z2939 113),Z6798,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4278 u84 84),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1488 93),(R Z5203 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),(R Z6124 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7044 u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,Z7312,(R u65 Z32 65)⟩,⟨Z998,(R Z4789 u84 84),Z998,Z998⟩,⟨Z1751,(R Z5389 u84 84),Z1751,Z1751⟩,⟨(R u49 Z2531 49),Z6394,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R Z7536 u99 99),(R u65 Z227 65)⟩,⟨Z1191,(R (R Z5071 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1963,(R Z5635 u124 124),Z1963,Z1963⟩,⟨Z2754,Z6558,Z2754,Z2754⟩⟩,⟨⟨Z391,(R (R Z4142 u14 14) u78 78),(R Z7697 u99 99),Z391⟩,⟨Z1389,(R (R Z5142 u14 14) u78 78),Z1389,Z1389⟩,⟨Z2156,Z5986,Z2156,Z2156⟩,⟨Z2982,(R Z6827 u24 24),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z605 76),Z4450,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1505 29),Z5257,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),Z6170,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3234 u64 64),(R Z7095 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R Z7339 u24 24),(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),Z4836,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z5422,Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6434,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z289,Z3832,(R Z7579 u99 99),Z289⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5088 u14 14) u78 78),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u39 Z1989 39),Z5700,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u39 Z2790 39),Z6612,(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4166 u14 14) u78 78),(R Z7735 u99 99),(R u65 Z447 65)⟩,⟨Z1411,(R (R Z5160 u14 14) u78 78),Z1411,Z1411⟩,⟨Z2209,Z6022,Z2209,Z2209⟩,⟨Z3008,Z6876,Z3008,Z3008⟩⟩,⟨⟨Z776,Z4593,Z776,Z776⟩,⟨(R u29 Z1565 29),(R Z5308 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),Z6216,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 (R (R Z3316 u120 120) u124 124) 128),Z7126,(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,Z7375,(R u1 Z102 1)⟩,⟨Z1128,Z4862,Z1128,Z1128⟩,⟨(R u44 Z1838 44),Z5527,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2645,(R Z6474 u24 24),Z2645,Z2645⟩⟩,⟨⟨(R u39 Z318 39),Z3878,Z7620,(R u39 Z318 39)⟩,⟨Z1323,(R (R Z5106 u14 14) u78 78),Z1323,Z1323⟩,⟨(R u39 Z2039 39),Z5768,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2841,Z6681,Z2841,Z2841⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4186 u14 14) u78 78),Z7803,(R Z510 u78 78)⟩,⟨(R u76 Z1445 76),(R (R (R Z5183 u14 14) u78 78) u120 120),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u44 Z2256 44),Z6072,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R Z3050 u124 124),(R Z6971 u24 24),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z894,(R (R Z4754 u14 14) u78 78),Z894,Z894⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5336 u84 84) u120 120),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u80 Z2476 80),Z6256,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3351,(R Z7176 u24 24),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,Z7245,(R u65 Z19 65)⟩,⟨Z979,Z4777,Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5375 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6366 u99 99),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3732,(R Z7510 u24 24),(R Z166 u12 12)⟩,⟨(R Z1171 u24 24),(R (R Z5058 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1943,Z5598,Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z6524,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4124 u14 14) u78 78),(R Z7663 u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1358,(R (R Z5128 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u109 Z2110 109),Z5935,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2950,Z6807,Z2950,Z2950⟩⟩,⟨⟨Z551,(R (R Z4299 u84 84) u120 120),Z551,Z551⟩,⟨(R u93 Z1492 93),Z5221,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),(R Z6134 u99 99),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3179 u64 64),(R Z7059 u99 99),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,Z7318,(R u1 Z37 1)⟩,⟨Z1005,(R Z4798 u84 84),Z1005,Z1005⟩,⟨Z1755,(R (R Z5400 u84 84) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z6406,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,Z3793,Z7542,Z244⟩,⟨Z1196,(R (R (R Z5075 u14 14) u78 78) u84 84),Z1196,Z1196⟩,⟨Z1967,(R Z5648 u120 120),Z1967,Z1967⟩,⟨Z2770,(R Z6572 u99 99),Z2770,Z2770⟩⟩,⟨⟨Z395,(R (R Z4147 u14 14) u78 78),(R Z7703 u99 99),Z395⟩,⟨Z1396,(R (R Z5146 u14 14) u78 78),Z1396,Z1396⟩,⟨Z2182,(R Z5994 u99 99),Z2182,Z2182⟩,⟨Z2992,Z6836,Z2992,Z2992⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4490,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),Z5271,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),(R Z6186 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3244 128),Z7103,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z7347,(R u65 Z69 65)⟩,⟨Z1102,Z4842,Z1102,Z1102⟩,⟨Z1825,Z5434,Z1825,Z1825⟩,⟨(R u49 Z2588 49),(R Z6449 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z296,Z3854,(R Z7588 u99 99),Z296⟩,⟨(R u29 Z1267 29),(R (R Z5092 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z1999 39),Z5718,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u39 Z2797 39),Z6654,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4170 u14 14) u78 78),Z7743,(R (R Z480 u12 12) u14 14)⟩,⟨Z1415,(R (R Z5164 u14 14) u78 78),Z1415,Z1415⟩,⟨(R (R Z2237 u99 99) u108 108),Z6038,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3023,Z6903,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4650,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1569 29),Z5312,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2398 45),Z6224,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3320,(R Z7140 u99 99),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,Z7395,(R u65 Z116 65)⟩,⟨Z1135,(R Z4872 u120 120),Z1135,Z1135⟩,⟨Z1863,Z5542,Z1863,Z1863⟩,⟨Z2649,(R Z6482 u24 24),Z2649,Z2649⟩⟩,⟨⟨Z332,Z3883,(R Z7635 u24 24),Z332⟩,⟨Z1330,(R (R (R Z5111 u14 14) u78 78) u120 120),Z1330,Z1330⟩,⟨Z2044,(R Z5784 u120 120),Z2044,Z2044⟩,⟨(R Z2861 u64 64),Z6690,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z528,Z4198,Z7810,Z528⟩,⟨(R u29 Z1469 29),(R (R (R (R Z5187 u14 14) u78 78) u120 120) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6084,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u44 Z3060 44),Z6982,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z908,(R (R Z4758 u14 14) u78 78),Z908,Z908⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5341 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2492 49),Z6270,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3359,Z7185,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,Z7269,(R u65 Z23 65)⟩,⟨(R Z984 u84 84),(R Z4781 u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1729,(R Z5380 u84 84),Z1729,Z1729⟩,⟨Z2522,Z6378,Z2522,Z2522⟩⟩,⟨⟨(R u76 Z182 76),Z3741,Z7516,(R u76 Z182 76)⟩,⟨Z1179,(R (R Z5062 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1950,(R Z5605 u124 124),Z1950,Z1950⟩,⟨Z2736,Z6538,Z2736,Z2736⟩⟩,⟨⟨Z383,(R (R Z4131 u14 14) u78 78),(R Z7676 u24 24),Z383⟩,⟨Z1368,(R (R Z5133 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u109 Z2122 109),Z5958,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2962,(R Z6818 u24 24),Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4308 u84 84),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1496 93),(R Z5232 u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),Z6146,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3195 128),Z7084,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3538,Z7326,(R u1 Z41 1)⟩,⟨(R Z1015 u24 24),(R Z4822 u120 120),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1760,(R (R Z5409 u84 84) u124 124),Z1760,Z1760⟩,⟨(R u113 Z2555 113),(R Z6414 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z263,Z3800,Z7559,Z263⟩,⟨Z1200,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1200,Z1200⟩,⟨Z1972,Z5658,Z1972,Z1972⟩,⟨Z2780,(R Z6584 u99 99),Z2780,Z2780⟩⟩,⟨⟨(R u80 Z399 80),(R (R Z4152 u14 14) u78 78),Z7710,(R u80 Z399 80)⟩,⟨Z1403,(R (R Z5151 u14 14) u78 78),Z1403,Z1403⟩,⟨(R Z2186 u108 108),Z6006,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2996 u124 124),(R Z6848 u99 99),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z724,Z4534,Z724,Z724⟩,⟨(R u93 Z1535 93),(R Z5295 u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z6194,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3293 128),(R Z7112 u24 24),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨Z88,Z3615,(R Z7353 u99 99),Z88⟩,⟨(R Z1116 u24 24),(R Z4846 u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z1829 44),Z5474,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2602 113),(R Z6454 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z3861,(R Z7601 u99 99),Z300⟩,⟨(R u93 Z1292 93),(R (R Z5097 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,(R Z5740 u124 124),Z2030,Z2030⟩,⟨Z2828,Z6662,Z2828,Z2828⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R (R Z4175 u14 14) u78 78) u120 120),(R Z7771 u99 99),(R (R Z485 u12 12) u14 14)⟩,⟨Z1422,(R (R (R Z5175 u14 14) u78 78) u124 124),Z1422,Z1422⟩,⟨(R Z2241 u99 99),(R Z6054 u24 24),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3042,Z6930,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R Z4696 u120 120),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1590 93),(R Z5321 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),Z6240,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3326,Z7148,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R Z7492 u99 99),(R u65 Z128 65)⟩,⟨Z1140,Z4887,Z1140,Z1140⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5569 u124 124),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2653,Z6494,Z2653,Z2653⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z3978 u14 14) u78 78),(R Z7640 u24 24),(R Z348 u103 103)⟩,⟨Z1343,(R (R Z5115 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2048,(R Z5807 u120 120),Z2048,Z2048⟩,⟨(R (R Z2866 u24 24) u64 64),Z6729,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4234,Z7840,(R Z536 u12 12)⟩,⟨(R u29 Z1475 29),(R (R (R Z5191 u14 14) u78 78) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2299 45),Z6094,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3067,Z6993,Z3067,Z3067⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4763 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5349 u84 84) u124 124),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2505 49),Z6282,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3382,Z7209,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,Z7307,(R u65 Z27 65)⟩,⟨Z991,(R Z4785 u84 84),Z991,Z991⟩,⟨Z1735,(R Z5385 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2526 49),Z6386,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3761,(R Z7531 u99 99),(R u1 Z195 1)⟩,⟨Z1183,(R (R Z5067 u14 14) u78 78),Z1183,Z1183⟩,⟨Z1956,(R Z5614 u124 124),Z1956,Z1956⟩,⟨Z2747,Z6550,Z2747,Z2747⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z4136 u14 14) u78 78),(R Z7683 u24 24),(R u80 Z387 80)⟩,⟨Z1381,(R (R Z5137 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u44 Z2140 44),Z5976,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2970,(R Z6823 u24 24),Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4378,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1500,Z5252,Z1500,Z1500⟩,⟨Z2329,Z6154,Z2329,Z2329⟩,⟨Z3209,Z7089,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,(R (R Z7334 u24 24) u99 99),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),Z4827,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1770 39),(R (R Z5414 u84 84) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2574,Z6426,Z2574,Z2574⟩⟩,⟨⟨Z277,Z3826,(R Z7572 u24 24),Z277⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R (R (R Z5084 u14 14) u78 78) u84 84) u120 120),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1976,(R Z5695 u124 124),Z1976,Z1976⟩,⟨(R Z2784 u120 120),(R Z6596 u99 99),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4162 u14 14) u78 78),Z7725,(R u1 Z421 1)⟩,⟨Z1407,(R (R Z5155 u14 14) u78 78),Z1407,Z1407⟩,⟨(R u44 Z2197 44),Z6014,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3000,Z6857,Z3000,Z3000⟩⟩,⟨⟨(R Z748 u16 16),Z4556,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5303 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6204,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7120,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R Z7365 u99 99),(R u1 Z92 1)⟩,⟨(R Z1121 u24 24),(R Z4856 u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1834,Z5516,Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R Z6462 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3874,Z7608,(R u39 Z310 39)⟩,⟨Z1307,(R (R Z5101 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u39 Z2035 39),(R Z5751 u124 124),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6674,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4180 u14 14) u78 78) u124 124),(R Z7784 u99 99),(R u76 Z499 76)⟩,⟨Z1431,(R (R (R Z5179 u14 14) u78 78) u120 120),Z1431,Z1431⟩,⟨(R u44 Z2248 44),Z6062,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3046 u124 124),(R Z6950 u99 99),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4714 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5326 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u44 Z2446 44),(R Z6248 u24 24),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3335,Z7168,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z148,Z3680,(R Z7501 u24 24),Z148⟩,⟨Z1145,(R Z4891 u124 124),Z1145,Z1145⟩,⟨(R u109 Z1905 109),(R Z5578 u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6502,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z352 u103 103),(R Z3986 u84 84),(R Z7646 u24 24),(R Z352 u103 103)⟩,⟨Z1349,(R (R Z5120 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2069,(R Z5849 u120 120),Z2069,Z2069⟩,⟨(R u113 Z2927 113),Z6793,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4262 u84 84),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1484 93),(R Z5197 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),Z6114,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3105,Z7010,Z3105,Z3105⟩⟩,⟨⟨Z934,(R (R Z4767 u14 14) u78 78),Z934,Z934⟩,⟨(R u80 Z1649 80),(R (R Z5359 u84 84) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2509 113),Z6350,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3412,(R Z7227 u24 24),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3427,(R Z7235 u24 24),(R u1 Z10 1)⟩,⟨Z959,Z4772,Z959,Z959⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5370 u84 84) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z6360,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3726,(R Z7507 u24 24),(R Z163 u12 12)⟩,⟨Z1165,(R Z4901 u124 124),Z1165,Z1165⟩,⟨Z1936,Z5588,Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6516,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,Z4028,(R (R Z7658 u24 24) u99 99),Z366⟩,⟨Z1355,(R (R Z5125 u14 14) u78 78),Z1355,Z1355⟩,⟨(R (R Z2081 u103 103) u120 120),Z5868,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2942,Z6800,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z547 76),(R Z4280 u84 84),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1489 93),(R (R Z5204 u84 84) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),Z6126,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7047,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,Z7314,(R u65 Z34 65)⟩,⟨Z999,(R Z4794 u84 84),Z999,Z999⟩,⟨Z1752,(R Z5397 u84 84),Z1752,Z1752⟩,⟨(R u49 Z2532 49),Z6396,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,(R Z7537 u99 99),(R u65 Z232 65)⟩,⟨Z1193,(R (R Z5072 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1964,(R Z5644 u124 124),Z1964,Z1964⟩,⟨Z2757,Z6562,Z2757,Z2757⟩⟩,⟨⟨Z392,(R (R Z4143 u14 14) u78 78),(R Z7699 u99 99),Z392⟩,⟨Z1391,(R (R Z5143 u14 14) u78 78),Z1391,Z1391⟩,⟨Z2161,Z5988,Z2161,Z2161⟩,⟨Z2989,Z6829,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4454 u120 120),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1507 29),(R Z5264 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),Z6178,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3235 u64 64),(R Z7098 u99 99),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3581,(R Z7341 u24 24),(R u65 Z66 65)⟩,⟨(R u93 Z1088 93),Z4838,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1822,Z5424,Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z6436,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z292,Z3843,Z7580,Z292⟩,⟨Z1254,(R (R Z5089 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u39 Z1994 39),Z5701,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u39 Z2793 39),Z6616,(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4167 u14 14) u78 78),(R Z7736 u99 99),(R u65 Z452 65)⟩,⟨Z1412,(R (R (R Z5161 u14 14) u78 78) u120 120),Z1412,Z1412⟩,⟨Z2231,Z6030,Z2231,Z2231⟩,⟨Z3009,Z6887,Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4608 u120 120),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1566 29),(R Z5309 u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),Z6218,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3317,(R Z7128 u99 99),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,Z7385,(R u1 Z103 1)⟩,⟨Z1132,Z4863,Z1132,Z1132⟩,⟨Z1856,(R Z5529 u124 124),Z1856,Z1856⟩,⟨Z2646,(R Z6476 u24 24),Z2646,Z2646⟩⟩,⟨⟨(R u39 Z320 39),Z3879,Z7625,(R u39 Z320 39)⟩,⟨Z1327,(R (R Z5108 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u39 Z2040 39),(R Z5771 u124 124),(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2843,Z6682,Z2843,Z2843⟩⟩,⟨⟨Z512,(R (R Z4187 u14 14) u78 78),Z7804,Z512⟩,⟨(R u76 Z1451 76),(R (R (R Z5184 u14 14) u78 78) u124 124),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u44 Z2259 44),Z6078,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3051,(R Z6974 u24 24),Z3051,Z3051⟩⟩,⟨⟨Z901,(R (R Z4755 u14 14) u78 78),Z901,Z901⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5337 u84 84) u124 124),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6258 u99 99),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3352,Z7177,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,Z7249,(R u65 Z20 65)⟩,⟨Z980,Z4778,Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5376 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6368 u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3733,Z7512,(R Z167 u12 12)⟩,⟨(R Z1172 u24 24),(R (R Z5059 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1945,Z5599,Z1945,Z1945⟩,⟨(R u113 Z2720 113),Z6528,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z380,(R (R (R Z4126 u14 14) u78 78) u84 84),(R Z7664 u24 24),Z380⟩,⟨Z1359,(R (R Z5129 u14 14) u78 78),Z1359,Z1359⟩,⟨(R u109 Z2115 109),Z5938,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2958,Z6808,Z2958,Z2958⟩⟩,⟨⟨Z556,(R (R Z4300 u84 84) u120 120),Z556,Z556⟩,⟨(R u93 Z1493 93),Z5225,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),(R Z6136 u99 99),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3180 u64 64),Z7066,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,Z7321,(R u1 Z38 1)⟩,⟨Z1009,Z4806,Z1009,Z1009⟩,⟨Z1756,(R Z5401 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z6408,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3794,Z7543,Z247⟩,⟨Z1197,(R (R (R Z5076 u14 14) u78 78) u84 84),Z1197,Z1197⟩,⟨Z1968,(R Z5650 u124 124),Z1968,Z1968⟩,⟨Z2777,(R Z6578 u99 99),Z2777,Z2777⟩⟩,⟨⟨(R u80 Z396 80),(R (R Z4148 u14 14) u78 78),Z7706,(R u80 Z396 80)⟩,⟨Z1400,(R (R Z5147 u14 14) u78 78),Z1400,Z1400⟩,⟨(R Z2183 u108 108),(R Z5996 u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2993 u124 124),(R Z6839 u99 99),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4492,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),(R Z5274 u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),(R Z6188 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 Z3245 128),(R Z7107 u24 24),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,Z7348,(R u65 Z70 65)⟩,⟨Z1105,Z4843,Z1105,Z1105⟩,⟨(R u44 Z1826 44),(R Z5439 u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2589 49),(R Z6450 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3855,(R Z7597 u99 99),(R Z297 u78 78)⟩,⟨(R u93 Z1281 93),(R (R Z5093 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2000 39),(R Z5721 u120 120),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2802,Z6656,Z2802,Z2802⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4171 u14 14) u78 78),Z7745,(R (R Z481 u12 12) u14 14)⟩,⟨Z1417,(R (R Z5172 u14 14) u78 78),Z1417,Z1417⟩,⟨(R Z2238 u108 108),Z6046,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3037,(R Z6905 u24 24),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4652,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1580 93),(R Z5314 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),Z6226,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3323,(R Z7141 u99 99),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R Z7489 u24 24),(R u65 Z117 65)⟩,⟨Z1136,(R Z4873 u124 124),Z1136,Z1136⟩,⟨(R (R Z1865 u99 99) u108 108),Z5545,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2650,(R Z6484 u24 24),Z2650,Z2650⟩⟩,⟨⟨Z340,Z3884,(R Z7637 u24 24),Z340⟩,⟨Z1335,(R (R (R Z5112 u14 14) u78 78) u124 124),Z1335,Z1335⟩,⟨Z2045,(R Z5787 u124 124),Z2045,Z2045⟩,⟨(R (R Z2862 u24 24) u64 64),Z6694,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z531,Z4200,Z7813,Z531⟩,⟨(R u29 Z1470 29),(R (R (R Z5188 u14 14) u78 78) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6088,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3061,Z6984,Z3061,Z3061⟩⟩,⟨⟨Z926,(R (R Z4759 u14 14) u78 78),Z926,Z926⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5342 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2493 49),Z6272,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3372,(R Z7203 u24 24),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,Z7270,(R u65 Z24 65)⟩,⟨(R Z985 u84 84),Z4782,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1730,(R Z5381 u84 84),Z1730,Z1730⟩,⟨(R u49 Z2523 49),Z6380,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3756,Z7519,(R u76 Z185 76)⟩,⟨Z1180,(R (R Z5063 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1951,Z5606,Z1951,Z1951⟩,⟨Z2737,Z6540,Z2737,Z2737⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4132 u14 14) u78 78),(R Z7679 u24 24),(R u80 Z384 80)⟩,⟨Z1369,(R (R (R Z5134 u14 14) u78 78) u120 120),Z1369,Z1369⟩,⟨(R u109 Z2128 109),Z5962,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2965,(R Z6819 u24 24),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z593 76),Z4318,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1497 93),Z5236,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z6148,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3197 128),Z7085,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3540,Z7327,(R u1 Z42 1)⟩,⟨Z1042,(R Z4823 u124 124),Z1042,Z1042⟩,⟨Z1761,(R Z5411 u84 84),Z1761,Z1761⟩,⟨(R u113 Z2556 113),(R Z6416 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3813,(R Z7567 u24 24),(R Z268 u14 14)⟩,⟨Z1229,(R (R (R Z5081 u14 14) u78 78) u84 84),Z1229,Z1229⟩,⟨Z1973,Z5662,Z1973,Z1973⟩,⟨(R Z2781 u120 120),(R Z6586 u99 99),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z402,(R (R Z4154 u14 14) u78 78),Z7720,Z402⟩,⟨Z1404,(R (R Z5152 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2187,Z6008,Z2187,Z2187⟩,⟨Z2997,(R Z6850 u99 99),Z2997,Z2997⟩⟩,⟨⟨(R Z745 u16 16),(R Z4538 u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1552 u78 78),Z5297,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2381 u78 78),Z6196,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u128 Z3294 128),(R Z7114 u24 24),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,Z7360,(R u1 Z89 1)⟩,⟨(R Z1117 u24 24),Z4847,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1830,(R Z5490 u120 120),Z1830,Z1830⟩,⟨(R u113 Z2603 113),(R Z6456 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z302,Z3866,(R Z7602 u99 99),Z302⟩,⟨(R u93 Z1293 93),(R (R (R Z5098 u14 14) u78 78) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2032 39),(R Z5744 u124 124),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2831,Z6664,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4176 u14 14) u78 78) u120 120),(R Z7772 u99 99),(R u76 Z488 76)⟩,⟨Z1424,(R (R Z5176 u14 14) u78 78),Z1424,Z1424⟩,⟨(R u44 Z2243 44),(R Z6056 u24 24),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3043,Z6946,Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4700 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z5323 u84 84) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2424 109),Z6242,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3327,Z7150,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3672,Z7493,(R Z139 u99 99)⟩,⟨Z1142,Z4888,Z1142,Z1142⟩,⟨(R (R Z1869 u99 99) u108 108),Z5572,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6496,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z3979 u14 14) u78 78),(R Z7641 u24 24),(R Z349 u103 103)⟩,⟨Z1344,(R (R Z5116 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2049,(R Z5808 u124 124),Z2049,Z2049⟩,⟨Z2893,(R Z6736 u24 24),Z2893,Z2893⟩⟩,⟨⟨Z538,Z4236,Z7844,Z538⟩,⟨(R u29 Z1476 29),(R (R Z5192 u14 14) u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2300 45),Z6096,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u44 Z3068 44),(R Z7001 u99 99),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4764 u14 14) u78 78) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1643,(R Z5353 u84 84),Z1643,Z1643⟩,⟨(R u113 Z2506 113),Z6284,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3395,Z7216,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R Z7308 u24 24),(R u65 Z28 65)⟩,⟨Z992,(R Z4786 u84 84),Z992,Z992⟩,⟨Z1736,(R (R Z5386 u84 84) u120 120),Z1736,Z1736⟩,⟨(R u49 Z2528 49),Z6388,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3762,(R Z7533 u99 99),(R u1 Z201 1)⟩,⟨Z1184,(R (R Z5068 u14 14) u78 78),Z1184,Z1184⟩,⟨Z1957,(R Z5621 u120 120),Z1957,Z1957⟩,⟨Z2748,Z6552,Z2748,Z2748⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4138 u14 14) u78 78),(R Z7688 u99 99),(R u80 Z388 80)⟩,⟨Z1382,(R (R Z5138 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u44 Z2150 44),Z5978,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2972,(R Z6824 u24 24),Z2972,Z2972⟩⟩,⟨⟨(R u76 Z599 76),Z4402,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1501 29),Z5253,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z6156,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,Z7091,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,(R Z7335 u24 24),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),Z4828,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,(R (R Z5415 u84 84) u124 124),Z1789,Z1789⟩,⟨Z2575,Z6428,Z2575,Z2575⟩⟩,⟨⟨Z283,Z3827,(R Z7573 u24 24),Z283⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R (R (R Z5085 u14 14) u78 78) u84 84) u124 124),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u39 Z1983 39),Z5697,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2785,Z6606,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4163 u14 14) u78 78),Z7728,(R u65 Z440 65)⟩,⟨Z1408,(R (R Z5156 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u44 Z2198 44),Z6016,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3003,Z6859,Z3003,Z3003⟩⟩,⟨⟨Z750,Z4561,Z750,Z750⟩,⟨(R u29 Z1556 29),(R Z5304 u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),Z6210,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 (R (R Z3312 u120 120) u124 124) 128),Z7122,(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,(R Z7367 u99 99),(R u1 Z99 1)⟩,⟨Z1122,Z4858,Z1122,Z1122⟩,⟨(R u44 Z1835 44),Z5521,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2616 113),(R Z6464 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,Z3875,Z7609,Z314⟩,⟨Z1315,(R (R Z5102 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u39 Z2036 39),Z5755,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6676,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4182 u14 14) u78 78),(R Z7785 u99 99),(R u76 Z500 76)⟩,⟨(R Z1437 u12 12),(R (R (R Z5180 u14 14) u78 78) u124 124),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u44 Z2250 44),Z6064,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3047 u124 124),Z6951,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4751 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),(R Z5329 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6250,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3337,Z7170,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z153,Z3684,(R Z7502 u24 24),Z153⟩,⟨Z1146,(R Z4894 u120 120),Z1146,Z1146⟩,⟨(R u109 Z1906 109),Z5579,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6504,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z353,Z3996,(R (R Z7652 u24 24) u99 99),Z353⟩,⟨Z1350,(R (R Z5121 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2071,(R (R Z5863 u120 120) u124 124),Z2071,Z2071⟩,⟨(R u113 Z2928 113),(R Z6794 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4265 u84 84),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1485 93),(R Z5198 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),Z6115,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7014,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z936,(R Z4768 u84 84),Z936,Z936⟩,⟨(R u128 Z1650 128),(R (R Z5360 u84 84) u124 124),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2510 113),Z6352,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3413,(R (R Z7229 u24 24) u99 99),Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34771 ok34771)
