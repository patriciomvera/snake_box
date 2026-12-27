import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s31808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 130857722298476) (lf 57349)) (node (lf 999903581552459918) (lf 16912449603) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094009373) (lf 8265042157312772997160) (lf 4094009373) (lf 4094009373)) (node (lf 9445746397716005191888) (lf 1130538760359821392) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 13356032135) (lf 3514795) (lf 1044953873959944260) (lf 13356032135)) (node (lf 11342766217) (lf 1135017065582231568) (lf 11342766217) (lf 11342766217)) (node (lf 57729259987013) (lf 1008905279020466228) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 8707745983091911983112) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961448981879765196806) (lf 918841536568459288) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12282405043) (lf 9298059816646293913624) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 118757658787848) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248919761) (lf 17181032462) (lf 17248919761) (lf 17248919761))) (node (node (lf 118207768879239) (lf 11544059948) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651826838) (lf 8264898036627138740254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 15570526312) (lf 778333) (lf 778333)) (node (lf 1711436585662906428) (lf 107763145932836) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 1597575) (lf 3359035) (lf 7305739405685070168100) (lf 1597575)) (node (lf 99517413531813) (lf 810733698323546128) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309023) (lf 9297969755648862617644) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 1130537662861443182) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370119) (lf 3342701) (lf 8707908152260916215888) (lf 110511187370119)) (node (lf 3154485291) (lf 9297861658262689251352) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614601) (lf 1008906378532094006) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960491) (lf 1153051256106614792) (lf 7449960491) (lf 7449960491))) (node (node (lf 1225023080250834952) (lf 89620667170844) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 101716973740197) (lf 9297870667660967264284) (lf 101716973740197) (lf 101716973740197)) (node (lf 712787) (lf 1130533258238197772) (lf 712787) (lf 712787)) (node (lf 16577880275) (lf 90169885884436) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301653) (lf 98966985769012) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339638497305) (lf 7527082316872943042590) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826971) (lf 1130512369127571492) (lf 1826971) (lf 1826971)) (node (lf 3187075) (lf 129753513033766) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 8707908128071660404772) (lf 4630683653)) (node (lf 100617059377319) (lf 1134993975837704208) (lf 100617059377319) (lf 100617059377319)) (node (lf 581699) (lf 9298077842039919706156) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 972859992011096072) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 11611234469) (lf 6420241640352802766872) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443769480) (lf 1135019264605519936) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788191944442740780) (lf 134149814779916) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 3557007381) (lf 783715955963707422) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424759972) (lf 7527055294175667142684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12617996332616565440534) (lf 1130504671472320532) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 134706416615604) (lf 972878684514353172) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 119309428007049) (lf 13087719478) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717040758936) (lf 7896125284738862252062) (lf 101717040758936) (lf 101717040758936)) (node (lf 6241755165) (lf 1130511270958104632) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 114362363281476) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 8560226100085774745656) (lf 4764803079)) (node (lf 22542605918217) (lf 1008901980485435408) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026932878448541828) (lf 9298059828740921819182) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 6789140484234552836104) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835717) (lf 100059182293008) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452267) (lf 8264952076524132401176) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082885) (lf 138552827412566) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 81373390077966) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 819747502097350696) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104703966975552176150) (lf 1008892084880932892) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571270) (lf 1130537656955863062) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805928128694) (lf 6789140491931134230550) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10478164998020038606868) (lf 13422362691) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056383) (lf 7527082322370501181480) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 1130537660042870852) (lf 15101321375) (lf 15101321375)) (node (lf 3490077) (lf 129756331606096) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3326251) (lf 135255903092846) (lf 155655)) (node (lf 352291) (lf 711652306021711888) (lf 352291) (lf 352291)) (node (lf 12685058205) (lf 9298077839840896450600) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564909264) (lf 138004682965102) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 13745036271621) (lf 3228003) (lf 140751985475652) (lf 13745036271621)) (node (lf 128104447402121) (lf 14362001424) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 8265042163909842763828) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258153) (lf 8560181037701221892104) (lf 7047258153) (lf 7047258153))) (node (node (lf 86871016292486) (lf 963853888912908312) (lf 86871016292486) (lf 86871016292486)) (node (lf 16308920467) (lf 117657945423896) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 1130534357481406472) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105577) (lf 7305649321597894688782) (lf 2105577) (lf 2105577))) (node (node (lf 118209782145171) (lf 1135001675037114412) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813353) (lf 774706001621647390) (lf 31339772813353) (lf 31339772813353)) (node (lf 778315) (lf 16846274670) (lf 778315) (lf 778315)) (node (lf 9445872513900345131228) (lf 127554355527716) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335443) (lf 3375425) (lf 7305793448880598712356) (lf 1335443)) (node (lf 125906229502117) (lf 918820090991050768) (lf 125906229502117) (lf 125906229502117)) (node (lf 516127) (lf 100067101294636) (lf 516127) (lf 516127)) (node (lf 1925283) (lf 140754334679156) (lf 1925283) (lf 1925283))) (node (node (lf 110512261111941) (lf 3285391) (lf 1099005866923688040) (lf 110512261111941)) (node (lf 15772000427) (lf 7379409281792660979736) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013061) (lf 7896107283534492270646) (lf 119311039013061) (lf 119311039013061)) (node (lf 15772246187) (lf 6051198665889813790732) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 10940022812) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 8264898035527627112476) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 10403037198) (lf 14430134419) (lf 14430134419)) (node (lf 958579) (lf 108861583835156) (lf 958579) (lf 958579))) (node (node (lf 1261038683667218452) (lf 918833290969448500) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362543145) (lf 819741997895434270) (lf 4362543145) (lf 4362543145)) (node (lf 2056395) (lf 1130538757407031332) (lf 2056395) (lf 2056395)) (node (lf 3260675) (lf 17181229094) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 8707800042780114944038) (lf 11074084997)) (node (lf 127005875314855) (lf 918826688060915728) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 8265105209906579554348) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 101164197019656) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 15906218149) (lf 7379472332187444281368) (lf 15906218149) (lf 15906218149)) (node (lf 15772262603) (lf 1008923970718318656) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 7231862344203410636812) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99516339626131) (lf 89620801388574) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 9297942725255005323292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 1130538756333289492) (lf 119311441748119) (lf 119311441748119)) (node (lf 974963) (lf 1062968269248233492) (lf 974963) (lf 974963))) (node (node (lf 7969822186296669536392) (lf 1008906383028650038) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516147) (lf 123155906297886) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 1130531062167699512) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 134153572876356) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 1098997068683182136) (lf 2617434119)) (node (lf 57727112241161) (lf 1135006070465789968) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 117659421818926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 7305658325498614562824) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891447050372) (lf 1335312) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040452239) (lf 100065759117336) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871693) (lf 698136016694919176) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943791) (lf 90169483231246) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517438318590189256710) (lf 918826693899681832) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 8265042150715703230492) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 16845684774) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913385) (lf 8560027923010472411158) (lf 7986913385) (lf 7986913385))) (node (node (lf 121506572181645) (lf 13691543628) (lf 121506572181645) (lf 121506572181645)) (node (lf 1400987) (lf 819747495453573160) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348688) (lf 138003206422598) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440927) (lf 17181573200) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 17181884534) (lf 1106053)) (node (lf 1400995) (lf 900803493189845008) (lf 1400995) (lf 1400995)) (node (lf 16980091037) (lf 7527055302971760164908) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 1130533264412213352) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 40134926082057) (lf 3211625) (lf 1044953874094161990) (lf 40134926082057)) (node (lf 101716168319113) (lf 5829873772398985314328) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874249) (lf 117659824472116) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257833) (lf 1153035862943596552) (lf 15638257833) (lf 15638257833))) (node (node (lf 9346855575561) (lf 1134990677303123992) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 9298167903037351002136) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513262256791060552) (lf 1130484879725854732) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1990771) (lf 9076536752677232869390) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145159) (lf 95668450885678) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558553) (lf 6715398556030482104350) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 16510050422) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 135250937036836) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 872488965) (lf 3506497) (lf 972886382169604132) (lf 872488965)) (node (lf 8412526037914533249156) (lf 756691601501437968) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105015575691422) (lf 1135001672419377196) (lf 105015575691422) (lf 105015575691422)) (node (lf 1876069) (lf 78074452492296) (lf 1876069) (lf 1876069))) (node (node (lf 900812293645844612) (lf 3539315) (lf 140753864687732) (lf 900812293645844612)) (node (lf 8633859947400709554314) (lf 6346436649659320827928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 117659958689846) (lf 128106595131529) (lf 128106595131529)) (node (lf 59930564993069) (lf 101164465455116) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7748434236364146507923) (lf 963856087936163868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 6715389547731715719196) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531287651155066948) (lf 1130512367651176462) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 8389566517) (lf 129752305074196) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715094462613) (lf 1008905283517022260) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974313) (lf 918821190502973470) (lf 101717107974313) (lf 101717107974313)) (node (lf 794717) (lf 1130517866820010022) (lf 794717) (lf 794717)) (node (lf 3514795) (lf 14497022008) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 7305793459875714990136) (lf 13221601413)) (node (lf 127005875298439) (lf 783720896249823248) (lf 127005875298439) (lf 127005875298439)) (node (lf 5167980613) (lf 100067235512366) (lf 5167980613) (lf 5167980613)) (node (lf 15906676933) (lf 14496628744) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143965709) (lf 3359103) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 9297933715856727310360) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 117661166649416) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 8707601870102859120652) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339626117) (lf 10603749406) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508519) (lf 8264952078723155656732) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 1130494776001740822) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 101165136543766) (lf 7986667575) (lf 7986667575))) (node (node (lf 253979) (lf 1335360) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 774711499179786280) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 1130538758749208632) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 14497136710) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134560903) (lf 3440987) (lf 1153055657374416952) (lf 10134560903)) (node (lf 57728185999369) (lf 12214255632) (lf 57728185999369) (lf 57728185999369)) (node (lf 127008023044231) (lf 9298167915131978907694) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 7305739390291907379208) (lf 16577798375) (lf 16577798375))) (node (node (lf 17043571204107) (lf 734172511369134104) (lf 17043571204107) (lf 17043571204107)) (node (lf 1433773) (lf 900803493190172696) (lf 1433773) (lf 1433773)) (node (lf 130306155323533) (lf 10402988040) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958125) (lf 108861181181966) (lf 1958125) (lf 1958125))) (node (node (lf 84023517546408279781031942) (lf 1008898686447255592) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 117658213859356) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441666201) (lf 13154607172) (lf 119311441666201) (lf 119311441666201)) (node (lf 1693418338862825528) (lf 972878684648570902) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 990895282651873420) (lf 1008918473160097859) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548349) (lf 8264961092519480180776) (lf 1548349) (lf 1548349)) (node (lf 193520556802128) (lf 1130537660177088582) (lf 193520556802128) (lf 193520556802128)) (node (lf 3178789) (lf 16376332404) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 972868789983297572) (lf 1597573)) (node (lf 55528894341157) (lf 711654505045000208) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592303) (lf 7379508371979579588652) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 140754334580840) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869319544422404) (lf 3178861) (lf 1153049061244076102) (lf 79791760605869319544422404)) (node (lf 15637749897) (lf 702645109048705048) (lf 15637749897) (lf 15637749897)) (node (lf 128106595147973) (lf 900819985864589366) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 140751984984072) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1224988445433233416) (lf 774704902311346204) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93089501971846011145191444) (lf 711654507326717980) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206733) (lf 1130512367516958732) (lf 15101206733) (lf 15101206733)) (node (lf 13651122103080490516530) (lf 1153035863346249742) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 7896026202252887867526) (lf 13087653934) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655833) (lf 8264925058224903012382) (lf 3825655833) (lf 3825655833)) (node (lf 1810587) (lf 2097403) (lf 1810587) (lf 1810587)) (node (lf 210014103650366) (lf 108862791794726) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1062968270321975332) (lf 1409392645)) (node (lf 88859811120685952419553314) (lf 86865713807376) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 175926223028284) (lf 9298059827641410191404) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258149) (lf 972858892499451912) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3424633) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723173) (lf 7379454317788934766616) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443769540) (lf 13422362688) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429788191944845590604) (lf 14496661516) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1946361877) (lf 1134992876326379548) (lf 1946361877) (lf 1946361877)) (node (lf 134702859460773) (lf 7895981168451274506268) (lf 134702859460773) (lf 134702859460773)) (node (lf 1531287651154952212) (lf 10403086356) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 139104664461493) (lf 17181081620) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119309428007063) (lf 1135014320561684532) (lf 119309428007063) (lf 119309428007063)) (node (lf 833265998702641304) (lf 109961766567966) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 761933) (lf 1130534359494672422) (lf 761933) (lf 761933)) (node (lf 3260681) (lf 134152767569976) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3244369) (lf 1153029269094957112) (lf 1105927)) (node (lf 8486322021408760414342) (lf 11543085072) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026932878649893058) (lf 963865983540789294) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15369543845) (lf 134149546344456) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049483) (lf 3506559) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142112669538808283150) (lf 6715425574329711493144) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388872717) (lf 117661435084876) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 1153022669072302092) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 810731505810817156) (lf 1134993975838007326) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65425170161703) (lf 7896026204447548293148) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116164759) (lf 1130517865746268182) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805995245751) (lf 129752439291926) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269899) (lf 123156241842240) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 8264925063722461151272) (lf 2056381) (lf 2056381)) (node (lf 778327) (lf 138003206406212) (lf 778327) (lf 778327)) (node (lf 3375389) (lf 135253218738246) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 1153030369411907652) (lf 11208351879)) (node (lf 11342766245) (lf 123151745286160) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 9297978767246163886132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 1153022668803866632) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603766799) (lf 819744752580083736) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466419) (lf 1008889885857677336) (lf 1466419) (lf 1466419)) (node (lf 130306960629901) (lf 1130504670667014152) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958097) (lf 129751902421006) (lf 1958097) (lf 1958097))) (node (node (lf 87421443301511) (lf 810742501865848876) (lf 87421443301511) (lf 87421443301511)) (node (lf 7010591510958326464662) (lf 6420223629252828135454) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687640) (lf 13959913552) (lf 123159866687640) (lf 123159866687640)) (node (lf 2072827) (lf 1062968269382451222) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613777399822) (lf 15033720928) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389140541) (lf 1008898681950699560) (lf 8389140541) (lf 8389140541)) (node (lf 123709890961617) (lf 138003206504528) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309861) (lf 130857453863016) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 134156257230956) (lf 90117)) (node (lf 8191210140077751713934) (lf 16913031292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 9298059825442386935848) (lf 8389107757) (lf 8389107757)) (node (lf 1013431976714764496) (lf 127557845606504) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7305658333200028598407) (lf 3539297) (lf 1062968272469459012) (lf 7305658333200028598407)) (node (lf 15637749927) (lf 13690830864) (lf 15637749927) (lf 15637749927)) (node (lf 40136939708425) (lf 1135006070465888308) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 1153029265873731592) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911371) (lf 10939990040) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170899) (lf 112160387203096) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 138003205914632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105581) (lf 6125057700878335901710) (lf 2105581) (lf 2105581))) (node (node (lf 118209782161559) (lf 963864889196724268) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 6420241643651337650206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 16846225512) (lf 761939) (lf 761939)) (node (lf 1711436585126035516) (lf 108862657576996) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 1204363) (lf 3391803) (lf 972878685588095012) (lf 1204363)) (node (lf 99517145063557) (lf 819740897712504848) (lf 99517145063557) (lf 99517145063557)) (node (lf 516151) (lf 819749694476828716) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 1130538762373087342) (lf 1892515) (lf 1892515))) (node (node (lf 110512261111943) (lf 3162479) (lf 1153049061915164752) (lf 110512261111943)) (node (lf 90068884478223274941366282) (lf 6346391613663047041048) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668906183) (lf 1135007169977516086) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726091) (lf 1153056753664835592) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 918823944650850332) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 6346436651858344083484) (lf 134702591025331) (lf 134702591025331)) (node (lf 942163) (lf 1130537656284774412) (lf 942163) (lf 942163)) (node (lf 9224480056519836713138) (lf 91269397528596) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759301641) (lf 900818886352863267) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639465) (lf 98966650126366) (lf 3825639465) (lf 3825639465)) (node (lf 1728715) (lf 1130533259848810532) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 130853024677926) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 8560118003799113007142) (lf 4630814725)) (node (lf 96218610196615) (lf 819747494782369808) (lf 96218610196615) (lf 96218610196615)) (node (lf 614467) (lf 117659287601196) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 8707538817509052563464) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 11611234445) (lf 6641602569237720039448) (lf 11611234445) (lf 11611234445)) (node (lf 8560262142083443753096) (lf 14362001472) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16980484331) (lf 135249326424076) (lf 16980484331) (lf 16980484331))) (node (node (lf 83417800140907063963435012) (lf 810737553727979550) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759956) (lf 95667980976156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672278) (lf 138003206012948) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135041812513980596) (lf 9002839851673342902292) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 828746454143238280) (lf 963870386754863158) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716906541208) (lf 8265060166213724373022) (lf 101716906541208) (lf 101716906541208)) (node (lf 8389369885) (lf 1130512370469748792) (lf 8389369885) (lf 8389369885)) (node (lf 3440913) (lf 14497120324) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1543626759) (lf 3490133) (lf 9002947957855609290808) (lf 1543626759)) (node (lf 57727112241189) (lf 98960341893136) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 112161863598126) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 8560027915313891016712) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552966797) (lf 109964249595920) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 9297969744653746339864) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082829) (lf 138553498501216) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960495) (lf 6051198666989325418510) (lf 7449960495) (lf 7449960495))) (node (node (lf 47830836387863) (lf 92369916002344) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407757334) (lf 1134992876326354972) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 1130538756467507222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1112522164304265398) (lf 7231862349700968775702) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10478164998020038606860) (lf 13423370312) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466539) (lf 98967321215016) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 1130538759554515012) (lf 14967038111) (lf 14967038111)) (node (lf 3522845) (lf 130855843250256) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 286727) (lf 3375405) (lf 17181818990) (lf 286727)) (node (lf 417827) (lf 756688302966505488) (lf 417827) (lf 417827)) (node (lf 16980091061) (lf 123156577386536) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214430691536) (lf 138005085618292) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 22541666230281) (lf 3309923) (lf 1153049061109858372) (lf 22541666230281)) (node (lf 12416524453) (lf 15033171984) (lf 12416524453) (lf 12416524453)) (node (lf 57729796874309) (lf 9298059832039456702516) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047028777) (lf 1153030365385375752) (lf 7047028777) (lf 7047028777))) (node (node (lf 95667109314694) (lf 1008895936929988632) (lf 95667109314694) (lf 95667109314694)) (node (lf 1482805) (lf 123155503644696) (lf 1482805) (lf 1482805)) (node (lf 44535388905489) (lf 1130537656016338952) (lf 44535388905489) (lf 44535388905489)) (node (lf 1908945) (lf 972867688995258382) (lf 1908945) (lf 1908945))) (node (node (lf 100615985488007) (lf 1135001672419401772) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772813337) (lf 94568603549726) (lf 31339772813337) (lf 31339772813337)) (node (lf 778267) (lf 16375832692) (lf 778267) (lf 778267)) (node (lf 9445872513900345131196) (lf 129753378816036) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597587) (lf 3408193) (lf 972885282657959972) (lf 1597587)) (node (lf 6641602578041397330052) (lf 10469212176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292335) (lf 8264961094718503436332) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 140754334695542) (lf 1990851) (lf 1990851))) (node (node (lf 110512261243017) (lf 3309935) (lf 1108013066178445416) (lf 110512261243017)) (node (lf 11745452171) (lf 86871619387416) (lf 11745452171) (lf 11745452171)) (node (lf 114912455598217) (lf 8265042165009354391606) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234301610) (lf 9002677717688710758412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 10469531676) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 9297915703657241051164) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 16845488142) (lf 16309182611) (lf 16309182611)) (node (lf 8389566579) (lf 114359142055956) (lf 8389566579) (lf 8389566579))) (node (node (lf 1261038683667218440) (lf 12080930868) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362543129) (lf 7379517371482252951582) (lf 4362543129) (lf 4362543129)) (node (lf 1663131) (lf 1130504672680280102) (lf 1663131) (lf 1663131)) (node (lf 3326211) (lf 107764488110136) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 1062968270456193062) (lf 13221568645)) (node (lf 100617059360903) (lf 11274616848) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 9298167914032467279916) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 107761266884616) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957888523) (lf 3473789) (lf 24740957888523) (lf 24740957888523)) (node (lf 12684992653) (lf 94568200896536) (lf 12684992653) (lf 12684992653)) (node (lf 13758980235) (lf 1135030259721961536) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 7305649320498383061004) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86321931657349) (lf 900809546275553310) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 7379508363183486566428) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 140754333892628) (lf 122610110881991) (lf 122610110881991)) (node (lf 974951) (lf 8707908119275567382548) (lf 974951) (lf 974951))) (node (node (lf 972878684850667656) (lf 1135007169977540662) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516139) (lf 138549069316126) (lf 516139) (lf 516139)) (node (lf 16980353229) (lf 1130533261190987832) (lf 16980353229) (lf 16980353229)) (node (lf 3162391) (lf 135253084520516) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764917767) (lf 3490135) (lf 1108004267937939512) (lf 4764917767)) (node (lf 31338833158153) (lf 100059853537296) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023060679) (lf 123156980039726) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 8560036922513145774088) (lf 7986798663) (lf 7986798663))) (node (node (lf 918828892453707914) (lf 1597456) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 96218744414351) (lf 7896026202248525037592) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510062301381) (lf 1130481580922486792) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 91268994875406) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546408279848181778) (lf 11275624488) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 105015777091735) (lf 112160655638556) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 12348489755) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913337) (lf 9076536757075279380502) (lf 7986913337) (lf 7986913337))) (node (node (lf 846763051944411276) (lf 13690830915) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056363) (lf 7379517376979811090472) (lf 2056363) (lf 2056363)) (node (lf 193520556818524) (lf 1130531063107223622) (lf 193520556818524) (lf 193520556818524)) (node (lf 3473695) (lf 15571026024) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 6789149506826970382372) (lf 1138821)) (node (lf 1466531) (lf 10200743952) (lf 1466531) (lf 1466531)) (node (lf 1135011022027194524) (lf 95669054717996) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1892581) (lf 1130534363923857512) (lf 1892581) (lf 1892581))) (node (node (lf 79790579942186610048679940) (lf 3228009) (lf 1098997069622706246) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 6346382606463792283672) (lf 128104447385737) (lf 128104447385737)) (node (lf 12101532526851584983048) (lf 123157382692916) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15638241481) (lf 1044953869933412360) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361898509) (lf 734173611149213724) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864357) (lf 6346391615862070296604) (lf 64325255864357) (lf 64325255864357)) (node (lf 1513254010118275088) (lf 10403020812) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7986913395) (lf 972885281181564942) (lf 7986913395) (lf 7986913395))) (node (node (lf 6715326495144419672198) (lf 918829992434565166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543159) (lf 783713200876404766) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 16846340214) (lf 1810643) (lf 1810643)) (node (lf 7986864191) (lf 17181212708) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 8560181053094384680996) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 774706000279355408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 7527172396562072010796) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 972855593964519432) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793297612932) (lf 3252619) (lf 1153051262549065832) (lf 7379454317793297612932)) (node (lf 1417261) (lf 6641584554839210524696) (lf 1417261) (lf 1417261)) (node (lf 119311039013001) (lf 123157516910646) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792429645) (lf 107761535320076) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1220629) (lf 963877533110681628) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 774704902110019612) (lf 134702591025317) (lf 134702591025317)) (node (lf 1531274456344330260) (lf 1130517865209397262) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 958517) (lf 130851816718356) (lf 958517) (lf 958517))) (node (node (lf 119307280507029) (lf 1008913530995081268) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107974297) (lf 10603724830) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321741) (lf 138003206160422) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 127555697705016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 972885284000137272) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 819749693805658128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681079912863791333380) (lf 8264961095818015064110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 127552476479496) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217707533) (lf 3383707) (lf 42334217707533) (lf 42334217707533)) (node (lf 1433647) (lf 7379481339386699038744) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 123158724870216) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980484301) (lf 8781388846397831544844) (lf 16980484301) (lf 16980484301))) (node (node (lf 6641530511650192507012) (lf 13087522846) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508503) (lf 9297969746852769595420) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415255) (lf 1130504671606538262) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986896983) (lf 108861718052886) (lf 7986896983) (lf 7986896983))) (node (node (lf 1286299) (lf 548928) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 7379472340983537303592) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 140754334187576) (lf 6510338135) (lf 6510338135)) (node (lf 3424537) (lf 127556637229126) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 1153056756886061112) (lf 11208302727)) (node (lf 10920724715757726105608) (lf 1008906378532012048) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1035945575462789314) (lf 819754092523339828) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 7674674271766769500168) (lf 15638257863) (lf 15638257863))) (node (node (lf 25839664226315) (lf 702645109250031640) (lf 25839664226315) (lf 25839664226315)) (node (lf 1433769) (lf 918817891968090136) (lf 1433769) (lf 1433769)) (node (lf 130306960629957) (lf 16845438984) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958121) (lf 114358739402766) (lf 1958121) (lf 1958121))) (node (node (lf 87421443301523) (lf 1008913530189774888) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669463) (lf 123155772080156) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622395033) (lf 16845930564) (lf 123709622395033) (lf 123709622395033)) (node (lf 206716105818168) (lf 972891878788300822) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 8117414155484147122316) (lf 1135019264605519939) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575925) (lf 9297978760649094119464) (lf 4362575925) (lf 4362575925)) (node (lf 123710025179345) (lf 1130538759688732742) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195173) (lf 16510550134) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 8560036937906308562980) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 756690501989793808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 98967589650476) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 1130534364192292972) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869320014209030) (lf 3195245) (lf 1044953874765250640) (lf 79791760605869320014209030)) (node (lf 128105521160329) (lf 85772107743256) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 918834384642506806) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 8707908112678497615880) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389073414974177288) (lf 783715955829489692) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93091568025198314593337380) (lf 86871887822876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206729) (lf 118757658820620) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 1062968268845580302) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551489900678) (lf 1008901984982138926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953542185) (lf 9297942726354516951070) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827027) (lf 1130494776941264932) (lf 1827027) (lf 1827027)) (node (lf 17249050849) (lf 114360350015526) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 1071975469576732708) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 918821190502694928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223028280) (lf 112161729380396) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852630117) (lf 82472499068936) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 59926403915789) (lf 7895963151853741735960) (lf 59926403915789) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 1008916274136809536) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429788191944845590572) (lf 127552744914956) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3556974613) (lf 1135014318951071772) (lf 3556974613) (lf 3556974613)) (node (lf 134702859460757) (lf 8264916049926136627228) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 16845537300) (lf 1761367) (lf 1761367)) (node (lf 138554908754148) (lf 7231862348601457147924) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 101715094446217) (lf 100066497396790) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717040857256) (lf 8265042151815214858270) (lf 101717040857256) (lf 101717040857256)) (node (lf 1024093) (lf 1130537658029604902) (lf 1024093) (lf 1024093)) (node (lf 3293449) (lf 135252279214136) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3293521) (lf 7674737348549831868472) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 1008900880973791248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 918844288368394372) (lf 1008901980485582894) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041038983332) (lf 135249057988616) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112710479093899) (lf 3539327) (lf 112710479093899) (lf 112710479093899)) (node (lf 11142328850567594852366) (lf 810731500105793560) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162573) (lf 123158993305676) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 1153035863212032012) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 810733704834072708) (lf 774711505823563816) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633159703) (lf 8264961085922410414108) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068487) (lf 138003206029334) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805189939383) (lf 135249997512726) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1286173) (lf 123151745310784) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 6715425583125804515368) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 1130531062973005892) (lf 6376054815) (lf 6376054815)) (node (lf 3391773) (lf 17181491270) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 972891881875308612) (lf 13355835527)) (node (lf 101716168335525) (lf 138546787123216) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035945575395639430) (lf 900818886352961588) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 7305793433487435923464) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603750411) (lf 89620398735384) (lf 25840603750411) (lf 25840603750411)) (node (lf 3691421747) (lf 1134990677303099416) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 1130511267736879112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248919785) (lf 130851414065166) (lf 17248919785) (lf 17248919785))) (node (node (lf 100615985504407) (lf 819749701120606252) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925158) (lf 6715371534432717832222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311374549144) (lf 16846028880) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056435) (lf 8707908120375079010326) (lf 2056435) (lf 2056435))) (node (node (lf 855771350710796430) (lf 15033172035) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 1134999473396121640) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474265) (lf 1130531063778312272) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162407) (lf 134155988795496) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 135255768875116) (lf 155653)) (node (lf 303139) (lf 1135024762163740739) (lf 303139) (lf 303139)) (node (lf 8389107741) (lf 112161460944936) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564942040) (lf 138004280311912) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1122313) (lf 3162467) (lf 1071975471724216388) (lf 1122313)) (node (lf 101716168335497) (lf 1008918473160097808) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874311) (lf 7527172400960118521908) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 7674737322161552801800) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 13087473688) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 8265060162915189489688) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 1130531058946473992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941713) (lf 6789140487533087719438) (lf 1941713) (lf 1941713))) (node (node (lf 100615985488019) (lf 1008900885470511148) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 6641602572536254922782) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 15838961772) (lf 761931) (lf 761931)) (node (lf 14020088509751603462204) (lf 114360215797796) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1335435) (lf 3506491) (lf 8560118002699601379364) (lf 1335435)) (node (lf 125906229469349) (lf 85766202163216) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228243487) (lf 7379517379178834346028) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 1130538762775740532) (lf 1990891) (lf 1990891))) (node (node (lf 92919001325701) (lf 3211631) (lf 1153055658985029712) (lf 92919001325701)) (node (lf 11745468587) (lf 6715326495137909162008) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 7527172402059630149686) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726059) (lf 78074720927756) (lf 15906726059) (lf 15906726059))) (node (node (lf 1543675923) (lf 918820090991370268) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 6715371533333206204444) (lf 99517816152213) (lf 99517816152213)) (node (lf 7718232147) (lf 1130538755796418572) (lf 7718232147) (lf 7718232147)) (node (lf 2007157) (lf 101165002326036) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 900818892459933748) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 8264952079822667284510) (lf 3825639449) (lf 3825639449)) (node (lf 2056403) (lf 1130534359360454692) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 134151559610406) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9076626837863919976486) (lf 9463472261)) (node (lf 127005338443943) (lf 92363272028176) (lf 127005338443943) (lf 127005338443943)) (node (lf 680003) (lf 123156845821996) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 90169080578056) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 12684992677) (lf 6715389545532692463640) (lf 12684992677) (lf 12684992677)) (node (lf 1663051) (lf 15033172032) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 17181016076) (lf 15906726093) (lf 15906726093))) (node (node (lf 86321931657363) (lf 819744752982736926) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 7895990175650529263644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 1130533258775068692) (lf 119311441748167) (lf 119311441748167)) (node (lf 138554908639412) (lf 972886381095862292) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 972861642219094152) (lf 963870381587324982) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516157) (lf 9298077834343338311710) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 1130517868027969592) (lf 15101305037) (lf 15101305037)) (node (lf 3457297) (lf 127556503011396) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 1153035866164822072) (lf 2617368583)) (node (lf 31338833174537) (lf 12080021520) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736550504451858498) (lf 7896125293534955274286) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986864231) (lf 8707601867903835865096) (lf 7986864231) (lf 7986864231))) (node (node (lf 774704907278172292) (lf 112161125400592) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11745419407) (lf 819738699360550936) (lf 11745419407) (lf 11745419407)) (node (lf 130305886871749) (lf 137997836312584) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927727) (lf 82472901722126) (lf 7449927727) (lf 7449927727))) (node (node (lf 47832447000599) (lf 900812295390167080) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957927) (lf 7527172387765978988572) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 11007123492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805122822326) (lf 7305649325995941199894) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 85837127663780156267462668) (lf 1135017068199903304) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 8264952085320225423400) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 140754334285892) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 134154378182736) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548871) (lf 3391789) (lf 135256305746036) (lf 548871)) (node (lf 1351843) (lf 774702701744422928) (lf 1351843) (lf 1351843)) (node (lf 12684992669) (lf 138549740404776) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 138005219836022) (lf 843877) (lf 843877))) (node (node (lf 40133852274697) (lf 3342691) (lf 1153051260133146692) (lf 40133852274697)) (node (lf 11342749833) (lf 16912449552) (lf 11342749833) (lf 11342749833)) (node (lf 44535120437257) (lf 112162266251316) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 972891877848776712) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95668115988618) (lf 1008913529116033048) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339638579237) (lf 138548666662936) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395921) (lf 1130538755527983112) (lf 53331750395921) (lf 53331750395921)) (node (lf 2105553) (lf 8560027918612425900046) (lf 2105553) (lf 2105553))) (node (node (lf 118208171532423) (lf 810743601377476654) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655861) (lf 8264916051025648255006) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 16846323828) (lf 680011) (lf 680011)) (node (lf 9445872513900345000124) (lf 130852890460196) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 8560172045895129923620) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 1008892084880637968) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292319) (lf 11543248940) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 76974940848136) (lf 1990819) (lf 1990819))) (node (node (lf 756688309476966532) (lf 3342703) (lf 140753059381352) (lf 756688309476966532)) (node (lf 15772016811) (lf 8264852997332330070040) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906181) (lf 112162400469046) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 90169349013516) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 13087506460) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 6420241642551826022428) (lf 103916265447573) (lf 103916265447573)) (node (lf 1089988771729391762) (lf 1130494775464869902) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679221) (lf 14496727060) (lf 7852679221) (lf 7852679221))) (node (node (lf 1261038683667202056) (lf 13087703092) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 3825541145) (lf 8264961087021922041886) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956932425629850) (lf 1130511269750145062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3416479) (lf 108863999754296) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 3375433) (lf 8707908129171172032550) (lf 10000375941)) (node (lf 127005875364007) (lf 1008898681950502928) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 98967723868206) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 108860778528776) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740152582149) (lf 3506557) (lf 24740152582149) (lf 24740152582149)) (node (lf 15906218125) (lf 7895981166252251250712) (lf 15906218125) (lf 15906218125)) (node (lf 15772246155) (lf 112163608428616) (lf 15772246155) (lf 15772246155)) (node (lf 16980484325) (lf 972867688861040652) (lf 16980484325) (lf 16980484325))) (node (node (lf 99516339658901) (lf 918823944785068062) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772796967) (lf 98966515908636) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881943) (lf 10403102742) (lf 122610110881943) (lf 122610110881943)) (node (lf 974935) (lf 90170020102166) (lf 974935) (lf 974935))) (node (node (lf 972878684850651272) (lf 112161125400640) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 417835) (lf 9298167906335885885470) (lf 417835) (lf 417835)) (node (lf 14832738461) (lf 1130534360702631992) (lf 14832738461) (lf 14832738461)) (node (lf 3211543) (lf 17181474884) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 9003056044246666379320) (lf 4765048839)) (node (lf 57728185999397) (lf 900819985864507408) (lf 57728185999397) (lf 57728185999397)) (node (lf 118210990497927) (lf 138550143057966) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798631) (lf 8707610875103090622472) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828892453707908) (lf 123158389325840) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8781505959233624260750) (lf 8264961083723387158552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 1130484879457419272) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 101164599672846) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84023517546404981246148614) (lf 13087604776) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505339063) (lf 7896125283639350624284) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509769) (lf 12349300792) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986815033) (lf 6789149499130388987926) (lf 7986815033) (lf 7986815033))) (node (node (lf 990878240020267148) (lf 13691805772) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056347) (lf 7527091329569755938856) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348688) (lf 1130533262130511942) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490079) (lf 15839461484) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 7231871364596804927524) (lf 1204357)) (node (lf 1351717) (lf 1008889885857349648) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 8264925065921484406828) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1130537662458789992) (lf 1925349) (lf 1925349))) (node (node (lf 79791760533807327459983364) (lf 3309929) (lf 1108004268877463622) (lf 79791760533807327459983364)) (node (lf 12416524425) (lf 6420169582758764707864) (lf 12416524425) (lf 12416524425)) (node (lf 114912455614661) (lf 138550545711156) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241449) (lf 1062968268442927112) (lf 15638241449) (lf 15638241449))) (node (node (lf 44531361898505) (lf 756694358065217564) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864341) (lf 6420178592157042720796) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556937) (lf 16845471756) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679251) (lf 9076680867865308987406) (lf 7852679251) (lf 7852679251))) (node (node (lf 7895918115861830975622) (lf 11677319203) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772715033) (lf 95668115193886) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 2097179) (lf 1810635) (lf 1810635)) (node (lf 210014640652350) (lf 101166210285606) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 9076689887159191650340) (lf 2483101701)) (node (lf 1368103) (lf 810734797835190288) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 109962706092076) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 1152999579059339272) (lf 7852597349) (lf 7852597349))) (node (node (lf 900812294652502150) (lf 3375481) (lf 1153056760107286632) (lf 900812294652502150)) (node (lf 59926403964965) (lf 6715371531134182948888) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 138550679928886) (lf 128107132035209) (lf 128107132035209)) (node (lf 59930162339885) (lf 108861046964236) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1946329107) (lf 1008895937198424092) (lf 1946329107) (lf 1946329107)) (node (lf 134702591025301) (lf 7379472334386467536924) (lf 134702591025301) (lf 134702591025301)) (node (lf 1531287651155066900) (lf 1130531059349127182) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 8389566517) (lf 134150351650836) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715094462601) (lf 1135006073083625524) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107875993) (lf 1008893184392560670) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389402717) (lf 1130531060959739942) (lf 8389402717) (lf 8389402717)) (node (lf 3178761) (lf 129754720993336) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 8560172056890246201400) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 94562295316496) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907840344261) (lf 918829986595995694) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 129751499767816) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957888517) (lf 3408255) (lf 24740957888517) (lf 24740957888517)) (node (lf 61026049810471) (lf 95667712540696) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162635) (lf 138551887888456) (lf 59928820162635) (lf 59928820162635)) (node (lf 16980484269) (lf 1153011673955860492) (lf 16980484269) (lf 16980484269))) (node (node (lf 702645114753925252) (lf 963859941058854942) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 30239992635415) (lf 819740898383806492) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 1130511268676403222) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896951) (lf 14496743446) (lf 7986896951) (lf 7986896951))) (node (node (lf 1302683) (lf 1597504) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 8264916056523206393896) (lf 1548459) (lf 1548459)) (node (lf 794719) (lf 1130512371275055172) (lf 794719) (lf 794719)) (node (lf 3473689) (lf 129755660517446) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 972886384317087812) (lf 13355786375)) (node (lf 10920940896786378440740) (lf 112155286831120) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 963880284776317062) (lf 100067638165556) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 972878683709046792) (lf 15638257831) (lf 15638257831))) (node (node (lf 17043571204103) (lf 774708756306296856) (lf 17043571204103) (lf 17043571204103)) (node (lf 1417385) (lf 10201071640) (lf 1417385) (lf 1417385)) (node (lf 121509793800333) (lf 1130493675550572552) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248936145) (lf 14496677902) (lf 17248936145) (lf 17248936145))) (node (node (lf 100615582834835) (lf 1134999476013858856) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968418983) (lf 138548935098396) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687688) (lf 13288824902) (lf 123159866687688) (lf 123159866687688)) (node (lf 206716105719864) (lf 8707800033984021921814) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1302559) (lf 14362001475) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 918826688061112360) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490649) (lf 140754334302278) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227941) (lf 2097368) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 8707610890496253411364) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 774704900767711248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 532543) (lf 7896017206044386557996) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 1130537662727225452) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869320014209028) (lf 3244397) (lf 1062968273274765392) (lf 79791760605869320014209028)) (node (lf 8560118005452542083208) (lf 7895909108658213191704) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119311039013063) (lf 12214337590) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315742763) (lf 1153049057083326472) (lf 7315742763) (lf 7315742763))) (node (node (lf 1225023080250851340) (lf 810737553593761820) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93091568025198314593337364) (lf 7895918118056491204636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734856) (lf 138003205947404) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662547) (lf 82473304375316) (lf 16443662547) (lf 16443662547))) (node (node (lf 1253401) (lf 1008913530592428078) (lf 1253401) (lf 1253401)) (node (lf 35737953542169) (lf 810734798640676894) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 1130504672546062372) (lf 1827019) (lf 1827019)) (node (lf 17249042656) (lf 14496874534) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 1098997067341004836) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 10603446288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223011896) (lf 7896125292435443646508) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315693637) (lf 6124994647185017716744) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3539321) (lf 9597722763) (lf 9597722763)) (node (lf 11068316684945203691532) (lf 8264898033328603856920) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560226109437932765320) (lf 13690830912) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429720636300764741676) (lf 129751768203276) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 29139004465157) (lf 756694358199435294) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322458773) (lf 9297933718055750565916) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 1130493676355878932) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 972867689397911572) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 119307280490633) (lf 918834390481076278) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717040857240) (lf 9298059819944828796958) (lf 101717040857240) (lf 101717040857240)) (node (lf 761885) (lf 1130538757541249062) (lf 761885) (lf 761885)) (node (lf 3326217) (lf 17181376568) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3375445) (lf 8560181064089500958776) (lf 1543577607)) (node (lf 1384489) (lf 1135001672419213328) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 1135002771931004974) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 17180983304) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 83565232717840) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 7379508360984463310872) (lf 11745452199) (lf 11745452199)) (node (lf 59928551661581) (lf 138552156323916) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 1062968268711362572) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 810733705035423876) (lf 783718705078321192) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 93696104730989123407855654) (lf 9297978754052024352796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976533143) (lf 1130531059885998102) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805928259798) (lf 17181098006) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10478020865789331144716) (lf 918844288233209928) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564843) (lf 810740296198815784) (lf 1564843) (lf 1564843)) (node (lf 778271) (lf 1130533261996294212) (lf 778271) (lf 778271)) (node (lf 3440925) (lf 14497218640) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 8707800059272789360708) (lf 11208417415)) (node (lf 92919941079177) (lf 918844280247222288) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 918833285130879028) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 972885280778911752) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961376916589078724614) (lf 900809545872900120) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7717953587) (lf 109961363914776) (lf 7717953587) (lf 7717953587)) (node (lf 8117504253868195217548) (lf 1130512367248523272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906709713) (lf 134149948997646) (lf 15906709713) (lf 15906709713))) (node (node (lf 118208171548823) (lf 94568939257900) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651925142) (lf 756691603112132638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905540248) (lf 1769627) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056427) (lf 91270471270436) (lf 2056427) (lf 2056427))) (node (node (lf 999886538786652302) (lf 15033983072) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074909) (lf 7527172394363048755240) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474257) (lf 1130534362313244752) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211559) (lf 135255500439656) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3457321) (lf 17181802604) (lf 286725)) (node (lf 319523) (lf 702645106632753168) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 8265060171711282511912) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 138004548747372) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13745036271623) (lf 3195235) (lf 1108004268743245892) (lf 13745036271623)) (node (lf 128105521160359) (lf 1135019264605519888) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453641) (lf 109963242962996) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274537) (lf 972886380290555912) (lf 7047274537) (lf 7047274537))) (node (node (lf 783713206178758790) (lf 963859940656201752) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308953267) (lf 9298077831044803428376) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 1130533257969762312) (lf 1712209) (lf 1712209)) (node (lf 17248886993) (lf 7231862345302922264590) (lf 17248886993) (lf 17248886993))) (node (node (lf 118208171532435) (lf 1008913530458210348) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558581) (lf 6715389548831227346974) (lf 35737953558581) (lf 35737953558581)) (node (lf 778323) (lf 16846258284) (lf 778323) (lf 778323)) (node (lf 141304224719085) (lf 14496858148) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597579) (lf 3350935) (lf 9076626836764408348708) (lf 1597579)) (node (lf 99517413499013) (lf 900805692213133328) (lf 99517413499013) (lf 99517413499013)) (node (lf 516143) (lf 7527091331768779194412) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 140753863868443) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370117) (lf 3244399) (lf 1062977069904658536) (lf 110511187370117)) (node (lf 11611234443) (lf 711652308303462424) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 109963377180726) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 81373255860236) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422740499) (lf 10469269532) (lf 3422740499) (lf 3422740499)) (node (lf 134702322573477) (lf 756690503600504860) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 140754333827084) (lf 16309215443) (lf 16309215443)) (node (lf 8389566579) (lf 107762072190996) (lf 8389566579) (lf 8389566579))) (node (node (lf 1261021641035644936) (lf 900818886352986164) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35737953443865) (lf 9297969747952281223198) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728667) (lf 1130537657895387172) (lf 1728667) (lf 1728667)) (node (lf 3227907) (lf 135251071254566) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 972885282792177702) (lf 10000343173)) (node (lf 100616656707719) (lf 900812289282998288) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 138550008840236) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 91268592222216) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611185293) (lf 774702703086764056) (lf 11611185293) (lf 11611185293)) (node (lf 12175328511995280900106) (lf 16912449600) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906726061) (lf 6125057699778824273932) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190675) (lf 878301993499017246) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 8264925057125391384604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 1130537656821645332) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 8707800032884510294036) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850667668) (lf 963877534855512118) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499763) (lf 117658348077086) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 138003206307896) (lf 16980386013) (lf 16980386013)) (node (lf 3522833) (lf 129755526299716) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 1044953873154637880) (lf 4764852231)) (node (lf 57728185999399) (lf 1008905279020367888) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736542807803314182) (lf 8265060175009817395246) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 6789149491433807593480) (lf 7449927751) (lf 7449927751))) (node (node (lf 918820095354028164) (lf 112163272884240) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16040452263) (lf 7379517368183718068248) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 1130480481410842632) (lf 112713566560397) (lf 112713566560397)) (node (lf 1648378493627318318) (lf 6051207674188580175886) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 47832447049751) (lf 900812289283219496) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669491) (lf 109961632350236) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076770979996205891734) (lf 16845668388) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1112522164304265398) (lf 972867689532129302) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 103914386137229) (lf 13690830883) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056371) (lf 9297969753449839362088) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 1130517868967493702) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408159) (lf 135253889826896) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 17181868148) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 810731499300257808) (lf 1368227) (lf 1368227)) (node (lf 16980091053) (lf 783720897457799212) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 17181925592) (lf 876645) (lf 876645))) (node (node (lf 40134926016521) (lf 3178857) (lf 972891882009526342) (lf 40134926016521)) (node (lf 15637749925) (lf 1135030259721961488) (lf 15637749925) (lf 15637749925)) (node (lf 57729259970569) (lf 8265060178308352278580) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 8707800026287440527368) (lf 15638257865) (lf 15638257865))) (node (node (lf 95668115988614) (lf 1134996726496591896) (lf 95668115988614) (lf 95668115988614)) (node (lf 31339638579221) (lf 8265105198911463276568) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750363153) (lf 140754333794312) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153052362330144976) (lf 9002749776382260445198) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 118209782210711) (lf 819750800632234030) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558569) (lf 9297933719155262193694) (lf 35737953558569) (lf 35737953558569)) (node (lf 12765570287955020955674) (lf 16509747227) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9445872513899808129212) (lf 134151425392676) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1089541) (lf 3473729) (lf 9076680879959936892964) (lf 1089541)) (node (lf 8412490009117514285188) (lf 1134992876326060048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 1008900880973955116) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 8707493781512778776584) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900803497552822404) (lf 3482023) (lf 1108019663248212084) (lf 900803497552822404)) (node (lf 15771984011) (lf 9297870665461944008728) (lf 15771984011) (lf 15771984011)) (node (lf 119310502109321) (lf 8265060179407863906358) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792478797) (lf 91268860657676) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161207443) (lf 963859940924637212) (lf 14161207443) (lf 14161207443)) (node (lf 134702859493557) (lf 6641602571436743295004) (lf 134702859493557) (lf 134702859493557)) (node (lf 7852302357) (lf 1130511268139532302) (lf 7852302357) (lf 7852302357)) (node (lf 1024117) (lf 127553281785876) (lf 1024117) (lf 1024117))) (node (node (lf 84122774184073) (lf 963869287243235380) (lf 84122774184073) (lf 84122774184073)) (node (lf 94298575369917379513745432) (lf 900806791725056030) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1810525) (lf 1130512369261789222) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 114361557975096) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 3293515) (lf 1153056755678101542) (lf 11074117765)) (node (lf 127005338427527) (lf 1134999473395925008) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 8264952088618760306734) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 114358336749576) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957921293) (lf 3539325) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 8264916047727113371672) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 9298077857433082495048) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676941) (lf 8560027917512914272268) (lf 15906676941) (lf 15906676941))) (node (node (lf 99516071190661) (lf 10940039198) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 7896017197248293535772) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 16845553686) (lf 135804250415303) (lf 135804250415303)) (node (lf 974903) (lf 91269531746326) (lf 974903) (lf 974903))) (node (node (lf 237595) (lf 524323) (lf 237595) (lf 237595)) (node (lf 11584834534455200006170) (lf 6715389554328785485864) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 16980353181) (lf 1130537659237564472) (lf 16980353181) (lf 16980353181)) (node (lf 3277079) (lf 114362497499206) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 1153049060304551992) (lf 9597689991)) (node (lf 57727112224777) (lf 918834384642424848) (lf 57727112224777) (lf 57727112224777)) (node (lf 127007083520135) (lf 9298122879135705120814) (lf 127007083520135) (lf 127007083520135)) (node (lf 6912794663) (lf 7231952413996934955016) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 138546787147792) (lf 1171471) (lf 1171471)) (node (lf 11745468585) (lf 9297978751853001097240) (lf 11745468585) (lf 11745468585)) (node (lf 114912724033677) (lf 1130485978969063432) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248936173) (lf 107761669537806) (lf 17248936173) (lf 17248936173))) (node (node (lf 84023517546408279848181766) (lf 963862690173468712) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107859607) (lf 8265060165114212745244) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509721) (lf 16845832248) (lf 123709622509721) (lf 123709622509721)) (node (lf 7852597305) (lf 7305658333195195957270) (lf 7852597305) (lf 7852597305))) (node (node (lf 990895282651873428) (lf 963882476215304259) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9224227824150015983770) (lf 100066832859176) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818512) (lf 1130534361642156102) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522847) (lf 15973679214) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 7305658340891777351716) (lf 1335429)) (node (lf 29140078370853) (lf 1134990677302771728) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592311) (lf 810742495222071340) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 1130538761970434152) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605864921497911300) (lf 3342697) (lf 140751985492038) (lf 79791760605864921497911300)) (node (lf 15637881001) (lf 6715317487938654404632) (lf 15637881001) (lf 15637881001)) (node (lf 119310502125765) (lf 9298167918430513791028) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638012073) (lf 1108004264716713992) (lf 15638012073) (lf 15638012073))) (node (node (lf 44531361882121) (lf 774708756574732316) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987297813) (lf 6641539521041959993372) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 1130494775330652172) (lf 14027432137) (lf 14027432137)) (node (lf 7986896947) (lf 9076734911060837531662) (lf 7986896947) (lf 7986896947))) (node (node (lf 7896026205551489900690) (lf 11678277678) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655849) (lf 7895990176750040891422) (lf 3825655849) (lf 3825655849)) (node (lf 2056413) (lf 2097307) (lf 2056413) (lf 2056413)) (node (lf 210014640521278) (lf 107763280150566) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 1044953871812460580) (lf 4630585349)) (node (lf 30239724216359) (lf 819741997224149008) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 8265042159511796252716) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 81372987424776) (lf 7047258181) (lf 7047258181))) (node (node (lf 900812294652502148) (lf 3408249) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538124849165) (lf 756688304577249304) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107668906121) (lf 8265105215404137693238) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 114358605185036) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 29139004497941) (lf 1008892084880957468) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 94568469331996) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531287650483863572) (lf 1130533258372415502) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 139104664576181) (lf 135249863294996) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119307280507017) (lf 1135006070465912884) (lf 119307280507017) (lf 119307280507017)) (node (lf 101716973658265) (lf 1134993975837982750) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321693) (lf 1130533259983028262) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 130854232637496) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 9002893914660080746552) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 900814488306286608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713432342661) (lf 11677466670) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 130851011411976) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217805837) (lf 3441023) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026049777679) (lf 8264925054926368129048) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 9298167929425630068808) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906480301) (lf 7674674273965792755724) (lf 15906480301) (lf 15906480301))) (node (node (lf 810733705035423890) (lf 963857187447791646) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 65424633258007) (lf 100066027552796) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 1130512368188047382) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 127553416003606) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269907) (lf 117658683621440) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 9297933724652820332584) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 1130517868833275972) (lf 6510338079) (lf 6510338079)) (node (lf 3490073) (lf 130855172161606) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 8560181070686570725444) (lf 10134610055)) (node (lf 10920940896786378440712) (lf 524304) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1035937878814244998) (lf 8264961099116549947444) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 8560117987306438590472) (lf 16577847527) (lf 16577847527))) (node (node (lf 25839664226311) (lf 810737553325326360) (lf 25839664226311) (lf 25839664226311)) (node (lf 11678351528) (lf 963853888912883736) (lf 11678351528) (lf 11678351528)) (node (lf 130305886822541) (lf 1130494775062216712) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105583) (lf 127552879132686) (lf 2105583) (lf 2105583))) (node (node (lf 118207768879251) (lf 783720904101576748) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 8265105201110486532124) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905540248) (lf 16845946950) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 206715971502136) (lf 1044953870872936470) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10551960982613777399830) (lf 14362894422) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 11274813480) (lf 4362575901) (lf 4362575901)) (node (lf 141302345490641) (lf 118761215713360) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260709) (lf 129757942218856) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 7231952429390097743908) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 783712100156669968) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 8264952087519248678956) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 140754334613612) (lf 1990887) (lf 1990887))) (node (node (lf 92919001325703) (lf 3309933) (lf 1108004269548552272) (lf 92919001325703)) (node (lf 1400875) (lf 8264843990133075312664) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 963870381587300406) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960523) (lf 9003074032256896827400) (lf 7449960523) (lf 7449960523))) (node (node (lf 1225023080250851336) (lf 819744752848519196) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93091568025198314593222676) (lf 8264852999531353325596) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 1130531059214909452) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 972859992816402452) (lf 16443662515) (lf 16443662515))) (node (node (lf 13745439023113) (lf 819754099167117364) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543157) (lf 7379508364282998194206) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 891802896575283236) (lf 2056415) (lf 2056415)) (node (lf 3162371) (lf 127554489745446) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 1108004266595762212) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 1008893184392282128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 8265060173910305767468) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 7305586267904576503816) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 11068532865973856059404) (lf 9297915701458217795608) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560262138234951729288) (lf 1008918473160097856) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429788191944845393964) (lf 130851279847436) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1946329093) (lf 774708756708950046) (lf 1946329093) (lf 1946329093)) (node (lf 6936804533563976614036) (lf 783712101364776988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248672326) (lf 1130494775867523092) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 138554908754100) (lf 8560027921910960783380) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 119309428007061) (lf 12215148598) (lf 119309428007061) (lf 119309428007061)) (node (lf 833265998702641304) (lf 112160789856286) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389369933) (lf 140754334040102) (lf 8389369933) (lf 8389369933)) (node (lf 3162383) (lf 108864805060676) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 1153030368606601272) (lf 2617319431)) (node (lf 31338833174565) (lf 95661806960656) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026930679425286276) (lf 109962840309806) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449944167) (lf 6125057697579801018376) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093893) (lf 86865915133968) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452175) (lf 98966247473176) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114947084) (lf 123159664394326) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 8707908114877520871436) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 810740302842593320) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 10469507100) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 1130534358420930582) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805928259766) (lf 6125057705276382412822) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10478164980977407000588) (lf 13422362659) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564827) (lf 7379508369780556333096) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 1130534361507938372) (lf 15101321431) (lf 15101321431)) (node (lf 3473693) (lf 127557308317776) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 1153035866970128452) (lf 13355901063)) (node (lf 12416524455) (lf 13422362640) (lf 12416524455) (lf 12416524455)) (node (lf 44535120453701) (lf 12080119860) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 8560172030501967134728) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961448974183116652550) (lf 918823944382414872) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7717969971) (lf 8265042148516679974936) (lf 7717969971) (lf 7717969971)) (node (lf 8707800064226900869260) (lf 1130517864806744072) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941737) (lf 135249460641806) (lf 1941737) (lf 1941737))) (node (node (lf 100615582834823) (lf 918828892922937388) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076626847213796245654) (lf 7379454321087469649950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866572952) (lf 2056408) (lf 123159866572952) (lf 123159866572952)) (node (lf 2072701) (lf 101166076067876) (lf 2072701) (lf 2072701))) (node (node (lf 999903581552459926) (lf 16912769148) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107765) (lf 109962437656616) (lf 8389107765) (lf 8389107765)) (node (lf 141302345441489) (lf 1130537660848177232) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227943) (lf 17181769832) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p31808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x112423951f591521f3a1a4c07b08ed0d161a483d3068947ce2ef8602a263020489851f182fa178c2b251ef8a9e11ca8f6d1eb1906100c60b51eb87f20fcc1fa8c20a3d30114056801b01d1066e7d881a51e59065e0cd801d032d479e8f391e91f1209ac7d951e984de09c47bf51e79ca639241368e44a3cb403c7c983171e71478e71b8e59062e39128f0c20d009e08aa8efc41b0bae45ca8eec3a107120e6c5724745875a0ea456d473f8e8a185c39f51db8046036c87251d98b8e146c8ebc79b0c0d47562df80d322ee1adc15f91d3919620464578810a3a3196411951cf817a03928e6c71b0e7908061eb83d10bc208028e5c42b06f147260948194a38f11043468467911e22fc4208466a38b034c5b74897904e225a10dc20500760aec10d51c3825205628e0c0bd021546fe05e8106a37b02f407447658ef21e723b0c7610c3e1d9287dc1d521f616b28ddc10b054e02f4168460b888e171423046098c16164430451b9888e195423051b786e6158a0f8c1d303e146d62f08602a3670844153802ca33b01848ce435186a208f28d8c01f0c5d46be08b8fe4a35b19bc8d5c44108cd42be857876f20d546a6220806d08d1469e18083eea34b1dac83351a38ff61ed28d0c12f0a9214b2534c7330e5e29a23f9c7f311821eda8cfc7fb111d216e43a885aa33b110423380972337210445f87b491a32344469885ca33300740118108a32f12442428cfca32b373c1888d46a32714c48c8c8c910c322ec430518f888e12bc025845e8e4318bc3bd87210b594636102803b0c72087a8c5c399075632628c4c3cf1052234c41048c5883210d23d6c8c50f5a21e42f55187919222e63b987af8f5e22e2229c43f08a511962208464a30b22fc420518386a22faa8c0c205043545fe03880aea2f71dec8bd517d887e18dc2458452a2f71c742d65179862218e401f821c81db05f42f1820281d703ac00980eca1c310b48705173a2e617aa0b0c1d1084205840fb51638832458a8bbc4030d6e1e0a8bac5ed22e710e43c7c87f110220c20ffc1d503fd0a462e5878e82bb1de43c6878f0e36193c317415782ae00540ae40b7841a012432b8333052208c205ac0b7002202d23d2c05508b51e8e00787a50f451a9e35384cea2e3030427180e88ab315642d6428780fe0a1a8b7c5ed1e9f1e643e9d0c910ed11ee45d87d2850f11242af867d08f50a0e325845884b7083c1b7828704b1043e02e805f00c2016c02c810f1de23d4c7cc82e5041e0a0c7e9825b0cfe3f643b68fad04fe0dbc129425b85063f4c107916f04b63eb41bb876d1fb111d631c821a821f017402f805b00b2112423a8d4d1dca3d3c1728681021e11ec89b85e3085a07fa23ac11700be016c02c84751de63e6c1728681050644dc8b78fdf06ee3ebc3b68fe688eb017c02d805908ea1a048a9917322e23bd28b9c68122a60b9477a516f841e45ba8a9c44922a545c689b86810892043c0c7847aa2df09fc1b78258a2db153c23c516b8cea0962141c20f0cea0a0c12b5169860e0fba8b3c30106f5459602a8158a2c70fe421c481f9152207a23ac0591f3a112423a5161888e083402b802c8f9323043e448a3917e228a8afc65900ae117241ec8751079457646087f2a2b70c2c1de5159870e2aca23ac551093a11d28abc49f22ab19cc8a351538aa2127423c412b82560fba8a8c053067a05623b1c54f0ec5031e0ec80c6a29f0b8c16e83eea29b0314084514b889211d28a3c44908ed44fe22491468f671fbc2f687b311051f9689f87e4a2930bac1f751478d0211da8a2c67f04b1450e107825aa283145430150bf8b9242fa89fc8d310ed44f633e913b889211ea89cc4490d0211ea89bc20f0d02096a44ec8b3113944d638d873aa2671de43c74839918220e2898c68104b144be44e88b31075219e4698866a25b1f6c43c480d918e2032895d0d110f121ae440886a90d31ebc434512383a6448a005c00d001600043228453043a20f443a87f8a18317348605129903622ec3ee51238b9e448a893c83911822242892c1d503b20422891c41103e1448639883ff0f01447e309875ea23b3fac3b78fb0a23710f446651198f2e445e86488c2a22b2354889d0d122070ff4881511187060f8c176510f81be07c2886c21104260fba885c43721861e62884c779081e1b743c851078ed23faa882c2631f21440e2e187310f010d7e20b835ea20320ac3edc8c70fb543fe875843498730fe41fa8c38a1fb041410050fb825e07fa87cc31d21ef20ac40cc8c7103143d6225844d0b5943ce2908534a1e30c04877c2a5080e0fba876c1cf0b860782875d0d1105543a620490e7829a07ba872c1f103da10240ac435f85f60d7a871c5c30f0143860ea817b03fd437e32a845ea1bb1fc43fdc8bf0ff5436e861843a821b043400d810e910b236c21a88338f6620ca3d0c7a1110a184286cc17f0395205e4578816a1af17743cc481391a6204a86ac1290059434e0ea8200a1a3231c46250cf9052433646987e4a19723643f6c8810fd9432646988d0a18f184444788bf1109431621c90c391a2234c41450c183a6038c85fc40d03e142f620c87b187ee073c21c80cf1062078c21ec7b10fc107be0e981ee887710f41e2843aa177073c2db83f703c142e60e885d7083607da2f8c0ab039917be2f885810bdd42de1c884170875) (ReplayFast.packedGroup 6 0x3ba40898eaca40f01c490352aba24e4a92903d14b240e40cc2459028a55343340fb52a78cc246aa952c6370d194a568d69215a42a489a939c2d70de63e3292ac0711f0e488e0db80aea42f13648be520da2964752903c48508fe40b28fcc65108b947567c484851f0546962f090d2a23b17240f6510f85ce19ec12b50fda06211fc81550e58d0211e2469c67308f1231e87a927284b309fc12c48bf80be47e245dc1d321c922ce33392229163199c37348af88064752446d11d1fe1222e0229294911301bc94a4881837e485a43fc447241921d6036920690e701b492a48718ed2469223ac20508e907860e781e083f307440fc486f8b9a443a10fc205043d0876102821c83c7073c0f141e5839e07920eec1cf03b9077e0e781de86bf0e1c1af41f783a207da11fc207047d11a622084688477081c11d4239840e08e241ac42f21f91fbe41a87ee8fc720d43f147c7906a1f1a431c88110fd209e44088628faf22043eb42a3904e0a8a3d5c8270f551ef641387bc898f21d4263484990ea2122429c8af10a5201e45788068f8b22bc3e2481b9176206a404c8c710111ea646387a890a3231c428482391a6208a40ec8d31039216645988588f3f22fc3cf471991621c62308c88d0c2121b64458610909f2224308458f90e6163a412c8710b1d208e436858e901321bc2c744c7909e131a1e7c825079d1ea641183ce85472024151400f8f52003a3d3c7a7001d1e7e3cf800e8f571eac007523b80ce48ea90cc1bf24314a8e2e491b4a44f01b4913438188920e021a4c4490691474610691d0843718fc10d51a1889a46828d6c06d235903b60ea80ec8d4f112c35342918ef20a428bcc26d22f11e9622387a48507111c141515380fe454a85fc1d3217d04c60eb81308e471dec39142b184220ac212bc20f04ad09561078254899f112c26741eb83a607aa0f6c1d303d907ce0e981f2846708341194231841a08c2116c20d045908be106822e84a7083c129445b888e116a230c44708c11aae3be86aa8f1b1de43c6478b8ef21e2a3c4c7790f1111e622484788a5b1134296422b841a08aa0fec1d503f9080e0ea820283f707540fd47918ef21e42871c40521c51176223845c88b3111c22c437780fa0dda460c67d1181096e03e825aa26f020489b515f888e457a884c5cb22114a86033806d1e054a7e3a78a42a53b05cc016529b850a44c294cc32907dd4a5e2529146a52b0a5405652938cfa451a948c075251f19e48a3528d894a11242a78380a47f194491f457d8bc215f2878c42b21e11f863f083cf11022092918c073050a48c2402c827100949161339244a517164c2b0436586ca0fba944c70305a14a1e31686230eb94a1633b875ca33f467c34652838cc2119a940c04b095e4812062c0c5021545be2ea916e88cf11042335145815a004c0854377841e0ddc8a2527f8f96223a93ec5a30ad549ee10783710cfe095212cc20f04b2095c1b2914ea3b717348ed5231841e48c28f7c67d23dd49e643c885f918e217a93bc27f226149d68808432a4e745ec2d6812f0a5944e60409138847b081c11e5245840e198c922527188160fba937c27f06de0f02911c20724760b5c911526d85a64702907c661241d49ae0888096a263083c1b79130a4d301ec89d526786961d82918c67f2461499638d92638cfe1d7244bc7bd112e1a32454c1bb115148f62ad923ca3ff01fc8ff48c1889201fc2af847888ef112403a84769137230444d526183ea06523dfc8bf0f7d229e45988a6915b06f4454c047016520864028827115912b632584ac8f9f234c41083ce8f731f3c45487b8a4bf0bd4072525d8ce21a6430b875ea4b7101c1a34367840e0d2c1b3823f24b30b4c17b5249a49248ea92bc2990169183630691aaa4ab0d3c9135253837a494602380aea49f1c6c3af524d889219cc2538476a497083c898516b841e45aa22fc44708bd492607f87c11089491e34c86170eb919b6258866c8f9722fc3e55245869e08f291fc44700a248fa04ec20701390db634d86bc86cf0d9c1b682caa48704940b651ff8ce6112425191fea4830b4c085520788820d6c9039227242b4854424523f89ee117227ac4f509ce16b291ec5550b5945b62248671094645b291dc667235548e60c181caa46f1c7c1f748879182221c3085235841e0962919c673093219b6325869886a3081c02f809d8cda0d4204dc09b00020272918c37104b112b622384ac8abb15742d6522f8fb61f9a916c2ad07dd48ae103866d06b608f2914c71b0eb912b602a84aca44f081c337823c84b719d412d521d8882487423452258aa61d82256c4ad08bd488e4249215047548860e0921f852a02d290ec53b0ec1437e008802121bd0b2e16582c307dd486e41c8842a433004400e9217866a056290ac8751005484e2ce84fa908320dc45f88412355484616684f701d1483e3de8827109646aa2a6c54d0a9216b22b4c6250e75159e2b3859b0ad144fe040913ea41b1c6c32a862ea41719548c75209888e437a002c05d02da001404c51f786b647da903c66b0a7a11a23ddc8750f7548160db807101650e0633e807508f10dfe1bf83db0701480e02291bca403192434c5179840a45e28fbc20723ed1f0645987c0a3ff154423c51fd802a00440c951fb802206528fcc20704ca08ec8d18098a3ef198c034823c88e7)) (q (ReplayFast.packedGroup 6 0xcfa335c67f04ad0a26156862e814704c4016400380060a247c280a30f5602a4033847d24623e4433591ab108620e414280731f123e1c25781c11f023b9c3368eac8f57000c0548f7f1f121db43b78f9124ca3e3a3d1d21b24750d9e19783c2820302fc15840fd906e03ce8c291ac80073ba400180a98e123e4a04ec821047d000e04e82890006028c0548f7d1f0e3e2414484af08fa3e148d6884b100a210c3378067088203cc08992ad1f023d3407e80450cda491400e8f7f11020d9a079c28908fa3e148d688431072019c4258805095e3e04773866f088203cc7bf8101008e02b490c83679aca359c7568f8f0ed20d9c7c841019f0a03f641c92b11e4201048be84d109ae1e8a07dc4d722f903ce13392950732282a054cf7d00ce11f48d6884b100a3e1c0e080a91f11028e1448f87094a3e0a001c09d051211f47c280711d5219b495680a300ce1eac001901b10823b1a001c289089e019c7c2844100e219b4956847d040e19bc8d68843108a212c41c87c1100a1fbc07d80f301fa040400182d722fa3b4c26b8ed10dde3b523d5c7ab203212bc80a47ab80ce118c22080710cda11f4103866f235a210c422884b0f8220143f787ab095e3b2407d88748f57485c3d5920c8147028c80b84a52031028e0518ea900e2081c0328ecd094a40cc0798eca9d9b0194103903701e63b32051cecf094a028a767d031093640aa754c47d036e06d481b9019241a408c3b7866300ca1db481e903f1dc640ec45982d7206208ec24d87fb258640aa43ac0b901f91e8e7c582cd23d10d9e1b383c081f720e4032820703ea06540cb91c902460d2c11f80fb0f4621d476480411d5121d677380391e751eae03881b511163b3405c80fd03ea06548e481230f563cf23f7c0710cda3b3c05c80fd03ea06548e481231e7e1eae01c87aa8f7f171c3c4479f80d24912079c43f01723b9c01e80f3106d19b602280ac88cf19e489d40f38f7e1e7c07e812324c102a67bf92451e99027614c809c814712bc814409d8512097423e8295013a028c80d9025258240cc25290368147027414a825d051211f40518f031e0a0d3c94a80a91e11028e04e8289014603cc233865d0cc244ec80b446788ce405431b806304ba11f480c84a5238e405a233c4af203103ce14a825d08fa03cc233866d204221d494a9267204d19b6252902288cf198c031825d08fa49141a788030ff6212444791ad08ce129478744679e2240aa079c29508fa126c257902300c649144018849235a40c204ec28904ba11f404e8f031e1a198c0548f092542119c78340a9894a3c2a04ec25d051211f404e8f691ebe198c0548f65235a461444780f3254a3d8a079c4af1ecd02a614a80a3227a1fba04ec2950512028c055825d08fa3dac054809d2066406c812902d0882019c8d682070cda4a54421884b069620140cc823b024604a479f80410f4603cc1cc8a12813b097404e9017202a019c33092c52355027612e866d013a4084964901e813b019412e91d5047a02741a59035235a461444792a50ec240ba81ac7612069475640187fb1092223c8d68f0fa54a40a2054cf6b1e1e0a247c484af203212bc05180ab0152097423e866d206246b494a91850696223c0cc8023242240e4319868c9ed70a5414484a520463e243b68287207d3c46331823d0ff64b0a787c289014602ac12e847d1f0a3c449009273259a3c3c80b8f6b20293c3e10391d51e1e10fc81452cd9d963b1c76492cb8cc24b268d692c5a30a4b0e44792a49e1f02e4032866d23aa40a401e8f0ea4e711f412e80ab095e485e818901923aa3b32900d03320363b3c8eac0650172044c8d69295108a0d2c3e0819703ea03f2788c289094a3e1a787cee7106e1fec3cf823d02460d2c0cc4f078d1a4a9431a8f071e1e482c7854ee7807a485a771c71b2509211e0b284688f4f0f441c140ff8f4e03fa144c2890af63e1a336c6630cde40ca2bec6710d310a267c381c124e63c14903857d23aa19b4022884705123c343b68f110cfe1d743b7871b1e1d211e7738f03033a3c240de81c11e0a4b0c78682991e0a0d3c77181251e1201ac8d6884723ea05b429e8f110ce248041a28f0f062a321a939cf87240e475433680450afa4b140e082891f06019c7a68f7f1efa0d3c8d6866f10962014939823ea58b011496292c780e60a0405852c583823e0c7a68f7f1f123df4961c34f04ce4a52960c34f25294ae61818130a3ab3e148ea92b8a48f19c49234c5198d2059c6284289851201cc05851d58cda01148ea92bf8c96117a95eca65073e29da95dc30502614abe2e681ec8cdb3e1433692af2573481c7c1847f1f011e9e3e087a6a56f16743014841807a485c3308840a56b0a04039910e9ed71984033803d1082485a7b0c85910751fbe7b48f610eda3daa2c7c7ef0b1d19b63368f87037a07049058345190e3dfc79083151f1d4ace2f081fca56301941038f211d5a3d34092803924ab02e43d1520da04640dc1339018a40f01d48a5466da3aa0a647c381c1241619b43388f7f1f221dac7c751d59f0a481c03a91d4a40f48347c251118996031a6cfcd9f1b4216b287ec42b2221234e26c84528c1b1834229457d8afa495402292af1f0915f6038920711a6495402580151f0a43f40db8195033210b42be90d2a40f3e1492a804b008a481c957ca7f255b) (ReplayFast.packedGroup 6 0x4f26199822ca78f035c0f146c58d8a1b3c3174245848a1a0a9e2c5b725cd4f0e891804d26f14f060c3818d00594efe2ea81cf0b6e20229c2c33d27094ef6223844b09f54eee36686c30c5d4ee639b87390c5d4ede2ea90c7a66e1f4c2f546b581160482358c6b50d62431a9dac42d0bc6063c0ff53b38c3e184c3a053b1898612ec339913aa75f16dc9c853ad885a05ec0fd53ab8bc605f40fe53a98bc605f40ff53a7885a062c0fd53a58b6e4e4489685eaa74744b42f653a18bde4e7e08e87c711054e760478120a73707cc81584fea7331954815845f272f037c0f9539583f24e4e3f285eaa723100406781e2a71f12342458e9ca0ff41fc741849121154e36123837ea18f431c346538b88221e329a9c5cf26a54de62e79378a69b0e7c9a65389829a0d129abc3f526ad4e1e2e784110f1a1c0c3c8501d9cca4104134901ca70b195c119537b8b9e4dea2c6c58d09a614ca8bbc5b322ed4dae204936aa5f716cc97d9176a7071b4c27d53318bb64cc29c0c02d0c52133a983c18103954b663cb92d9073e4c1a9bfd0d125bd4df62e490e8a6f705349bcc41103dd13c6208912309e20a429bbd0c30f2d4dd62ef856f0c054dce40982d8a6e30a84457536f808e02c29a3c07904a523269a388c8a1af10a486b536d87f6085c1d1831ea6d705340f553698ca608ba982c1332609090e121824b077d4d9e8c390e2a6cb1dcc96c8796a6c701f41295361846e0b629afd11725c14d761e6831aa6b716c42f353598cae194c3c8535785420afa9aac6b70b7e1e129a9c41122654d462df9176a69f1b348b892e8a69b0fd49a4882b086a0f2c1e482bf063a206c4075349901a20649a4534b8bbe181a9a4c2bf079a0c72971d2e310554d1e4308534a68b092c8e546d1883a10d2363c6d10d8e18ba9a1c41d2627176498953418e9a4cfe20e8796a67b233c96f533b90d6150a99cd0c9266f175496853358e9e1dca468c5210e9a14d44688796a667176c864933188524c4a88cc5db08521d3488c92dea62f103c98b532f873610d2996c30106854cae2ce8500a65343ac3c053278ca2117a992c3f921fe1e02991c5dd25a14c868758782a63f172485f81ef009a03640a2802ca6230ffc988531d8ade182298bc5c7262d4c6e2e481eea6331c3430148658fc6219245ec83311794c5e3cd92fca62b43fc97953138e9a1e5a988c31d10364c3e4648780a61b448c2e782cd22654c2e0a68342a61308841a053078e661dca982c72506854c0e11b835c99531d343a78ca8a603177c2b78604a5ff4adc28052fd8daa44ca97dc8cd25f3218c2f352f78e9e4b6c96852f587321d3c968872f25b54bce2dd9120a5e30cd439f52ef8bc24382976c4290f2e432c0fc52eb8cfa11ca974d17b0e814b9e09b81e0a5cb2354971d0d122414b862dd872f0f014b7e39790e2a5bb445c3c052db8ee64b663d788d6a5af218429852d5856a1ea2969c7570f2d4b46211874f0f2d4b3e17d87ce83cb05040f252cd8cea0952435c86b11b14b1633e8476a587195c11652c191921ebc3bb52b1899e16b2429c8cb10a6137a955c7db0fa14a8602a91f8a4e7014c115527182be1d1c1be526b8b9207c27b7c07f229539a63e287ea9c7f10ac1b282ec9c7b3dbc71f806d00d638f271fcf6f1cd201a471f4f6f80ba017c0308f6ea4cf1934024822ea4cb01340ad81d303d216b286ac07721a949863a0873b249b0c0493852458c7200d43db87b522ba1fec23a821d0a0a0fec1508814821f0264087809a902b198c02f8505047a0bec20f87a9102a0b6a920c07b251d48ee185821ca4631f3c40582bea447013c117503f8cb240fa76ac65900ae3b5290dc25721e248d290bc0530cae0cf4118520d80a2116a901c49708bd480632c805708c147564158436a393198424480350c7240ea8e3c037013146ee31286150e8146b6018805b24d544c613d9130a2ff154424b90e4a27b0a2c1998230a07f015c22f503d8062197c08b903b912e025a81bc4e109d640d62a585450b5940ce17291c0a0630b5c282502f833e0262816c65f238d40ae02a9208a0530cc4118502186264082813c07f22a9408e3228452893f19cc24f50218c860872469c64511a5407e3338031022e467280cc4c90d55405e180837ca02b01dc8dd4f81869e2faa7b5c08104b13da6334805f022a0b5c04b91a30475127e24f83489ecf0b1412c8613046208bc19082c1229e0fbc1b48252858b0b14195822a9ecb1a0412b4f6385820fba04ac05b2476466c04a4f5f80e602ca7a6c1b722fd3cfe1a78ab49e7b114c893868c904301bc05e88209e7701bc9114f1180d20d3c11e4f0f8cae08c2786c30108560df2785c5910ac93c2630991469e0f05dc0984f0580e206d40594f038c9a08ba771c59b0c0515762ab855c9dab48d412b823121e208ba769c65904613b4602584ab01613b3e32c822e9d9b0b1c1174ecb80e206d40564ec9809208aa763d15d071a0872754c073050202b2505d15d0439129e03a84a70161220603a924c90eb012c25880b090af053442ac409109717340f74841808618e4346889110724574229918109a20acc90145058cc609a411d44ff89fe165428248218cde01b43fd924104751fbe0168185020d1f069558ee68007000c77446a58d4a0402306c03d09b2144c42b88551072461430647ab8602))) (q (q (ReplayFast.packedGroup 6 0x527a94ec179253918ee1fc82a3a8f210e205dc5c3080e0acc41594cb0fb643449e4941121c61e0c05d863b054551be17a946ea91f01bc058546f8efe1e74a4d8fbc930f038ca47422587f210649b99163167620a441585c310261f6c868930528de0b640f087810f060f5461f81330e4a1ab480c8345044a261aa67cb8d287e2c7aa66cc15287e2d1aa5bd4b7185541862449060a96b3114a1f8b72914320744098237071e52d234ec1cd038e01c405842a38d3a0a8c45086bca99720ac41481cf260a0be43e7435d879a0b541ae54c9884a07e2a63d0d3009e46f2a62c857197d43be0eb830321dd530e2e18405297a0782a4cc10529314e5e0a89396a9833bb49a38f94a97f08dc7ca54bda236438aa5dc8110fbd52e6086945b1dd952dea1f8b5aa96b4c0c1e682d8a9672d6ca088cae933b2d1ca088c66930f261c31782a1133952c686980bd28b14dce20c916305424dcc41454af8e760d0aa56d12f0d7952ae0a48151005952a61d5839315d9529e8808438a94b433c21c54a3a19e07e2a50c3a907562af2a4fc3931f7952761d58ad6a93732cc1c78c0a87d30f8c1ea83e905115266081802ca1f707fc87d8198a92f1cbc807549586820d0c029822e930f26144c3862e8faf1f5c4185493860600b2a48c70f0d2e0bdaa47c5cd03e5523641587db287d522e06481f2a9131734204886f03de20d48ed9487829200b2a42c3ef053e0afa2d5c2ab05d916662cc85ab27ee1402a41cfdf1f0a098c7cd54819dd63ba41318ef6a8ff0144261547783de51dc0f84289a21a0a241f7547d8836105c5d6547b809e3c0aa34c41928d151e641590d1283151de02680e8a8eb07c40f7804d237951cea1f9471a20210eaa37d0d10fb64d44a088b3aa8db2f544578c06a8d73ba477b826f04c638c4a298eeaa8d3105c629546781f207e2a32d437068d518e086945b1e0146361598efb1dee3bcc77c8d290d3618cc7b18ee904de046426d918d0d7a518644e87f4a02b07fc80a90d2a8bf0fbc88682a90c5d516ea2d8c6aa8bb301ca088b28a8b703e45e4545983fe434c03b810a9ec7101c1908f62a8af014423054558046066286ed0dd0439514e03982528187030c158545186420fbaa27c3ab1f79505e35b9416a89b087486e823ca89720ac3ed9410915f0fe49a888af119e0f2ca24c8330871511e21683eea88b0aa43554ecd809e3b32a21c8331a39510606481f0a87f170c9c8543787c60b42192c32505a11cae3958886a82f034c15f5407881207ba35ac0d30d691ba637486eb0c5d4e6e2e6939a8c1b11fc3064f6784f63d9a9f5c485280d163633193ea8b0b16142c6538188964e02619c03b18653dae3408f6aa493019c924502d890a40b23e0c48b0f81476e00991daa73319549cc54098c8650229fcc06127f14f5e01993d6a5db1774976530b88124c2a986c40f26194b9e1fe92e6821f00c40875309880e4c228e4c26f239140c602f903091a700ec469521180a24842151c2090545131e22184c6a78f10049e3540f8bba50da969c42325a54f262029416a06701e481950238086408a9aac6572791480e2019354a3df015490142c585160b128bfc07f22fd42be22491eea0d342bc3b4876d20d121be0e9886e906b075441a538b8caa503a767c0571d9d499e2e7938a85270a4c93350e5810243928e8c05723a150f621490cd21921774a1b81f70e8e057c2b2535da6ba0af29e3c5c1278d50ee2e0843722024f1aa1cc1f1278603a2a1bc4290f2d4c1620285c30fb643440f0930521c550d62dd8139080a0782a19c24123954b4e2ec92d2a863176420e874d26ee3472a17c3f508654e6622c85cd273150b62de9390a8231704a08542b8cfa155423c54298baa17aa98fc40d263d509e2e985b70bd534761d5843a9a37347468d85aca84b0e3c21d542383f239a408f54218bb6058c0fb541f8bd650763e98796a6774cec3cb541b82f610b41bc541987f24b82a0bc5c303c550562e681f0a8271b74148541181a2078a279c417054210cc1e7834d05b11396024828d26d10d8e27284f30b590d861b183c906c1141602f8504a81f0154230540d8a9e1d82a05cd13022234a2a04c317043913b632884eca80f01b4816519fa33e08ea459c06d116546060218645230146c601091b09443501c50781391441501e0a0813b140d50163f887cb02d9456e0ce915aa80718dc22953db892a4f6a167c04f059d500602b9368a7ff060c0e353fd835e02b2167c653059e08ba628c2d718a22e529b4c2c926d144f632b913ca7f71fcc8bc53e38caa4f8a9fcc48323554fde2d581d30b32076407580e500a213ea04dc2710346026a9fac261012d4fce334848b04c61f029f8c36f04a54fbe2b9856f08e54fb62ee81f8a7d718cc134868ca7d316dc8ef53e7a19e10da9f2c7031b2d3d960408f64a07b124431c826f207949062ee93232196058280fc487203d29f624d924094af29f451380d714ad4f8e2548458a70b014c9c24a5181ae2942276c4a909da11628e4c06123914f860308468a7bf0cf40ad53db8ca24f6a9eec3710ebd4f6e276845ca7ab0b5c6314c33a7aa086a59aca57166a034461953d9893a4a3a9ebc05d033e024a9eac7f90f76043a9e9c5d727294f4629d834b248701740cf9242a79f19d412b53cd8a9e0df29e5c41b086d3b5634080811da9) (ReplayFast.packedGroup 6 0x101c1f782c1067d544e1cb83ad15d9502ea058cf0aa131774214830106f65424a5ac74702be52d2a88c0d103bd543e2ce80d9018d54362029410aa171d3497650ed880a43b265bc74d196d3a162408e84aa130c041bc550797022af49208bf098cf10142e18c66aa0b433480a550383fe01dc8695501880e054406e81eaa9ff02b4336804703d553f646190c925a553ee02280aea9f301bc0838013111153de04583951c91432e07c808b075a3bb4724806f219602b299ec40521da1f8c99e50cb8026041a0b3c5db08524b4c0b390caa9eb53d413582651ef953d6723825f1c8953cea79826704ca394aa79cf9f04e2391aa78c427262553be0fd914580de4512492c40700e2249405654ed84da3df2492c22712493b9603c807d1dc950dea1b8cc4a9d701c410154e1811a32eaa6dc071033152e600a8198a96701cc335549b80e648d2a45c01b01cd51aea2488cea8bb24341d38972a86f4634671522f9146226290dc08d035946361fc82a3883a0a8a80ac5dd02c13b5e2df84db0f052c3e045808d18012bfe20b8391086d27c63ca8c01016a0234724499d95ae519c9898aad276a2c3a49bc0d10c1d2496023833e90a35284a5c47958f2a0e9c1c88bf08f2b2bb41c78abc8ee3022c0478afe8d7f2a7c59486bf01163922360c43b08720fdc35fca9f07222d6a344c3f90f01137e185810d28b646321b0c79d1f790aa63b28d98817702ec0a6937929d509ce40887ea84af162c3cb4229971a519c60a4127905210ea05dc0bb01da107421c882b0fb62dcc2de9391188903dea168b8c81db0fdc1fa8b3a817703b4a7580bb04520bc41d983b7070a0acc205841d033a3b5c21d8829105620bc41690cd219220743ed8851100e1ebc45094b328ba2674969874f046e53b4a3393030f2a0d8407b82f90416049c17f86e30dca05a43e68257068e1c943b88689110e27c4a08893684af226ca59874f0f2e16042c48385042a09d413986890222045444386bb1db2137c4924229a9d61b5407683b3076e102ca0985cb22120ccc1788385087620ac3ed8829103a2284605822901923b645b9422984521c24086945b28d508a694483dd0e1a14042ce901481db0bc417a94eb0d7e48bc18086d50266102c3bc943701da1b040ea817b283610b41be820f07de19fc154921b004201e49dc82030b221e42076c301083a10ec414882b219a43243ed80ed07ee2d1c989946716ee2c7c2f1817d283610b4101837d00f21d6c12b40ed8602102c3bc899d28ce4c4c07687370e72536c5e19411163d03b6180840b0ef20d043c882290b5e078458f8b77283610b4a6d80ed00f2187c12b5437a9d61afc917830108161de488487370e72536ca1b94b8a45f0bd476bd49b0266107421d88291056432440e87db11423b5c3a787970b0207845b94ed7a9c22d6a450d49b07ee2d1c76b8b5a8d7f0bc4a75840b11420c0419f822106861ce439b87790176536ca5c86d50d821afca0946c1875210745948bd91702301c1fb922f28cd1afe15984d128b6043477c870d0e121bdc163860f09fe3bdc77d889b207e18cc32f889108fa0ea4346460f8d82183c35f54378752302a450c2f105ea22821aec35d0f292286a1b949b29d610ec41587db11422d6c1fb8ed98b7a078a450d49b087620ac3ed88292192228420e8b470e9e0fdca4548a1a93610ec41587db10522074864840b083a3b5ca7788a1067e0be4a784ed7883a53ca450c215293610ec41490c9105e201c41587db083a53bc11b8273114204541638ed90e1a3b5aa77cb290e9e522ea4581e2a86f53aca4d80c90daa50dc65994ef18d553ce1e383f7165253c63a79302a9df10ec10a882f100e22840888c0b046e09ca450c829083a228460554ed90561f6c414841d11425172a1bc407286e0cfaa75c0bb19c54e76285939ca9d3529ca1654e7a94e5042917d22f28215396111833ea9c708541a054e18b7a0782a6fc40729bd512ea25843aa9bf0b443c38344a9bb0f7416854db83aa05eca0d842d07de0df433f82a92362095aa6cc14f067d535e219942f07ee2cea148c6d3052153561fb9410817702eca69c38529a30fe420e9479086d532e0898fe891431d3c45054c7837207faa45c5810f2d02eea4580bb07f2107421c882b21a231149a8885719b551be1fc841b28dd52de0c0846d0acd52d6a0790cba19607daa4fd40f24e207daa45c0bb083a0fe4a37c43910561f6ca5a5389842a0d129b9c3a908754cae1099492a1cf0e3c4e440bb85e202ea633c78322364f22112c591265502ee9c480bb07f2107421c882b0fb6319c1fc841d087220ac868880d105243341809467044a10240a6930b21ce0cfc3928b8d042a1e0415082bd0b5e522a112c41d07f210e441490cd28ce20ac3ed94cf07f2107421c882921920c04216941b02f608d4107837d0e8e19fc3cb87950ba21764370820301de01e49b9825718921d6411240bba7120c0405d930b0e4a0fe420e8439105643443c093058b5e43a205dc3f9260a2d1c20e80bb08714c169c48419080e0c041fc843910564c145b94c67982a22bca1f8c6710ae2d1a9c4d46928de0fe421c882b21a2527c873945b28d20fe421c8829219a4fb45e450e78812215c9b590e70b2216bc3c0872526164e241ed94c6a8cf1774a33549fa8de51a41fc843910561f6ca5b877f0f3a)) (q (ReplayFast.packedGroup 6 0x14a42d651d388120544a724cd78e4a4cd24f8d0c318e108a64f882291792109ca3390cd10523314638c3f5087108a64f8842703be30bc11480bb219a2b3c4148d1c93e3077c60a8b9918b610a41fa843913e220a23f4c7e9179b11ec0d44bc38812074c2e6885710de476ca43940696231f9c911833e933b1e7408e481788122f0c2dd85cd0f0207c439280c926791fae2ee8429219a4324a4f47e7867e195c1a1411d823a331405d80f724ce4d4c3bc81df0812074ca31937922460ca435283ef085a267217fc7470ad50b6e216837a823b047417f87e701761fac16d8b108fd751e48b147e7a92e332a17cc1151f5d047617f81df023a0be4392949519c61c9420194c515f23ef47fa857907324ed465042f98e4a30bc62583f92652458a15fc301288d04760ef80f705fe109ca8b82a1023a0afc2048bcd176a100c73388af1b2a20ac5e183cf0b9a510215fc11d03be0bfc213951701ee102417c951505b6100c3f380c901a60afc0f847e783a20a841e787e728cd0f3e40693890f510be60e882a101764c2c66582f908060f3ca3342ff98b602eca4e8fbc823b1c940ef8c71084e545c08e8bcd2a262ed208ec1df0e4a525407b8c71084e5454a8b82a105b6474c08e82bf8b9a513c65f411d83be1c9463880f9084e545c150840903e2047406486ad057d0b6ea278cca823b10240f880c903be1c9463884272a2a03e4a8b82a128ce1f9c3f590d10f8a205c08e811905b6141c04686e129220bfca0c8cd6aa2f30bc62583f91cce433c114551595f22b3c1fa95171ccd31c662d8c71182a544e1fa94c59cce4ca62dd9328a92b03dc0ef80bb1996316c61782a11197474ca6243cf8fda0f3a408c3410ca65252405c40325c10afe20182bf1016204486688cb03f216043c254e38542474aa66c0f925d90b66734811881ef03dc5b942158b961b4c3c840f7839e533420580f718d6516c20080cf05420b64a718214aa2323643f69420a9f34324a0754cd96e6338c2e18cc5299a42f4a2d54cd83be0fdc63894cd29e71f6c4158e67883a10e216cc4010fb2202c0ee82d9057908562008341068608540998e66a9c70be421387cea9af0eb404581ac86bb107c864881d06ba1f3a9c4c2f9267b538c15e4e679cce077216cc133271103de0ef872501ee2d845a380bb08322a7c1d594d71f6220a44168579219a1ebc20c94670ee62c7c3a7933c81ef077c18587df297a53dc07b80cf0802073c16c942ca9d3033c20081cf15f20b6426f40f78fbe03e4662841901ee53849da8b0b2862337aa70c0cf2952087a07bcaad01ee440468e54bd83be1f7c61780bb07ee106456789db8872440426f47df98b63054279c3f7083a53a217fd4e115f10b6621382a10fb21f7c3ed843d10261f3c3e2881110560b6c16c820b02320afc15e86e50dc6017c130863f006a08743f887fb047a0bfc27989db0f4152ee87590e2a82f135c811533da76a2d6a901c1392679474e201920323a6505aa50c5e3031e080aa45c67d0ebd516e0ef8c44a86f50b4955c43d11b13b8611a82d89cd752f4a1f4e67a9760af23abc7571d85397e7338e5f04da39aa76ccb8d019e2c7a5bbc7d9084e4334a334b69a9e639247ca82691f6527c6866945b27d92676a548fbc924b161c42f853491730cd49bc485b953e2d6c85b874f117220b210fc3f7086e20ac3ed8ed883bf0bd4a1b821f10b61b540ef485b880e4de419a885083bf0bc40ef42cb95f204e45b041df843e0e14a1b840729ee0f040ef91090f2216bc42d8bf915f22d8465f808b0272544495581ac83bf53dc10f8385066a077c21d882b0fb60b2c55e95191651137e2de8b688597087ca1b94f7066a077c1c28407124a504c21d882f0f8a20a486490cd0e121c3437b833307820c043bc899d13e20b2c0ea84de93e350dc20394130e121c3437b85cb043e1de41688501054e137c2ce9458933b0f7420a842d05a203244ce808b28b60462492c21f29ee0cd40ef83c1070a216e21d8829105643343ed885b168e2a7c20c946728622c7c9da8b7690b716f442d41df87820e145fc8af916c2022c2de8139035a38dc79687d1016a15e425987db276a3cac0ef94f902263b82450c66d008a522a449c5cf26f20cd43c8485b87ee0784a088139160921462e79123059a1e4210fc2f1286e1de43bf840705660c2c36a885b29ee21440ea889306020fbc165951505820d04a6f8fb5043e3ac2449d4f7286e1b543bf82b30f2a3ed44508bf917b22af44f8847d1f7a1bdc3848fb71f661a6c37286330d761a3444e8892914350dca7b879510a2216c7de870d0e1224947d78e4923ce045c1638eb08f2b1e54a898bf8843f3dfc01d863f043e1fd444e860f09a213749c58faa90b7302ca1b94f710a23314a50842d0daa101c42d85cf26f24c343c8833d0e12479c7bf8fb328a6432a42dd4370daa53dc4288cc529423ed421684150efe0acc7de86f70e1a1c2421d8fb71f5e3ecc414882b0d3618cc32f90c9103a1f6c35d8899113e461442d868b114154662de83f716d304e40f048a1a9422284989851108ca135ca088fad1f561afc24d8b68aa2f433ca3350cb84c63e52428d4f710a22fe457c8c5b21962ed2a7bc0bb198953be5fc8af929ee32820bfc17f2689537ea508bf9075a2be2492d4ef124a01c41f1866d015a089c02394deaa2b) (ReplayFast.packedGroup 6 0xbcc15180f5017603dc076842b0602102c3bc81df29be1dc46b6851707de0b7c7d794791dd90a8e0ef80f70176525417994de843f077c07a840b0522189c08e40bb81ee03d4076842b0602102c3bc81df01760ecc6178b61285a1f643f58bb503aa4eb48a4941a823b03ac76240ed81da03d49bc814927864dec07b811d085e102c3bc81d5221a205c10f82f313fa0f0415194991c923bb438682f8843f03dc07a80ed26f6205c891840b03be22e417991e881db03b407b82d303be0c2c21088171126087a210c0ed01ee047421781df275202ec664876119422c7c3ab40eda9ee03dc662949f03be53dc0768817087620ac3ed842101ee0bcc8e2942d0d7d1b063a78cb688432b3c26f8b3a843f3ac41e0828b04fe0a5c14a825d1d5a3abc75d90dd1c59047648580f5043e448c0ef811d08423b64a3e922d0d82033c4148b5b2a0a2a7a58fcc2f019e2d82170c4d108161de43bf82d306524e143c3914f07de3dfc7da8f9505be0b8431f8eed1f6e019434d866904761ff444d86b88d4b22e47de421fa9221a9208ec90b102e077c916842128fa087ca178b1f023a1e56a7c882888432ed45b0842119411a9648580f508161de407b81df0f2a1a940e985cf26f20f048f487091f66541c381879106524e148a790cb1efd47a69e1935305221c148f491bd1f5e392408a8eec8d4b242c3ca81df238a0f04a778e4928fa1afca7086a4884310842ee874f03be30bca1b87969217077c07a937b188a32cc48587d921924c8c5e4545d989252e407454418e9e4b6a9f6c01102a9204620588110f21312600d801101d12e063b090729217242c2de8b729127224c6224b11804e0064072422384465362582c5dd085207da4b9c045258d243621493ec92174e445b940f581ea242ca5483b3276a1e7466b42a3885e0a8a485cce301ee521c18080f5288210bc0ea81df29ee2c445828409198a0bcca7f890b115e24345c08e4928c6022c4b98bc29703077ca2e83a7178651b2582cb1129ee03dca43830101ea51040ef8cc5293a0bcc5c083a701162c125c0c403291a2ca2588d4f701ea521c9da81df18912c1672494951f7a19b4056804b0e061c3427f490d921a2f0c5824817996633141c88b0a8fff102458842a3a9fe041403881fa853f4e24024833e81eb338c0ef94a9053e1e7407a8b8d176a100c15140f59b2e0aa41d883b301ee10ac180834b05a6077c40b840907de453c17082df1f52402c780866901ea08fc3fe87ff1072229c373869b200e1c147f48113022a3b1472e91e9059e13dc05a84d11f263f3423e9022902f365c15481df07620ecc07b842b06021774214881729ca527486690c927da07dca07815f0e8e0e0c8a7832d1e72067c72e8ff5016a471425994cb1d89205ea378c2e8ee302d4a6f8770853f52f407b82f301ee52a4215830103be533c0e98409298a2e345da8aad1702100c73383a7115e20ac6b7880d21a20fbc14f8816a98b03dc180842b03be5314201840903a603dc21583012a121fac125882929fe399c99e8cf3229d533ea748b8d176a533c20194f2a9d353143f594e588061f64414943f1cce2d82a62cc2f07f2106c21c87eb105152f6a5480bb176a02ec07b842b0602077ca5e8b6108122c441209508a97b02ec0ef8c2f01ee10ac180943f0fd61f62588c14d16224daa86ec5050c7200d486e54a9a90e53dc07b949f85e60f02a4ec40315f22a7ca46d48d1ccd1dc63b88e48a92b03ac3138eb0a90f521ca48c2f301ed405621b90cf2029521ea7b879506c151e608981151d6247147244c49985e2b3ca188c489217005c4ec890b221a25c405683a7011633e22a1c5830a85518ea36808b1609444615580db2221516e20b8432a88f032409981f2a883062c9a253978caa140a9c4c33f0fce08ba916cacf171a49046154e478efa48b2587c18b030a00b208ec74f16b503de0ef80f7023a0ec417b485b9ca6391c1318e448fbf004408547718ee22c3c55e411d81ee0c2c9cb938904ba09fc14b82950516047489187df0e1a1c0c42d945b1127033c5b9485b9d5e3aec7168ead1d6e3af401a8639043a12448ae88910b191f7e891840b03be0a443138ec4823b077c9cb840b01ee5104381889303be03dc9cb94410dee1c0c38680c927120a2c14a829704ba0474205877f070a0c2c07584d1042a1c9419a944728b61f7ca31885b16c1518e213821f059653a408a8f2a8fbf1f7c5a3545b83be52f459d54479c8a394c72a8e571c6e18e434d803f0d72518410e5441881622e4a2046278c4e2cec0688c3ea8830a4407548b99172499a7b0cf610a214e5e07b830b271209743ce827f052e0a541458fa91ffe39747c9805f0cc618e401a821d0fe245743fd8891047a1a34244874f1fea3f6ca069010a71303dc08e83c0a67b2be40458bf8a38b19b4022801b01c9335e2bc8ff4933b14bc7e646a5959e022c5ea4627819e47121e7c5cd08124e5a114c71b223e1cea08ec0f703be0edc17b40f7845203dc4ce85cf0ef210240e981df26f2448c9e18149023a0c0421693b5221a0fbc35280bf0f220ac439b86270c3a00b43ae818b06f90476a2d80f7133a448c064937b023a173c2048cd7084e0a8466283f518e252a4415882d1ad61ebc1e78725266a32ca66bcc5b18a61074a4e8c71105a1c0c3d78cd70f2121ae435853ea653)))) (q (q (q (ReplayFast.packedGroup 6 0x122c749557188061e02ab7c02302a955b620081e2aad74f1c6115569a4ea078a181c147060524ee397893aaa0f03e4a83511ba2364d42ab3c41b2841532607c94c8aacb006c00880e4aac71a043174a478922291aa2bc4f728ad0dde1bb8560855f0abc3554e6f9cde12047385055a0aa120c82e5465a8ca116aab0d5472a9339f4aa48e92a5f34be446c541da83a17b2aafc5d5267d55761ed83d10681556e2ea841d22e955662f795578f1e10eaaaac023002a03a2aa9c5cf0f2128de9db8a36aaa302340d548e7891e41ea15fc1d5057d07ae20382c703d5238e473850911c507ae19e81eaaa9f52ac0f746bba8c21aeaaa6c44d0c5618843af856aaa970fdc0f15547aa8e42042419090aa93120474355478912123c83a5545a74a2c62733c3f91ccd550e952912728050c0e2948302948329045195541a2be11643d28655068954fe2e79123017a50e22b4c64f0ad21b7aa9ec5b1276d54cea99845aaa77433c6385539a1864cfaa9bc41d28d5209e4138830a8cb015ca324b598e9e2d62a1dc4012875288e9db8a22aa6b102c9dc8790a83f1754a0f55338812054402881eaaa63172c27d532b88124cac1a18341041a52aaa97c5cd09f553de106820f053928ee5198a19278e28ea783c0d116250c0e1818f069493286c9e38a48817702ec7bf545f880e517aa77d4f729dd54b6847909b09123a32a95cf7f05763ed2a94c65108b1515e3289456aa0b0f6c1e88346a8a354141d4839316f52cf61fb83f507f22cf29c9ceed1f5e044c7585025a04a4e4c75b81111c9d4e4e08981151c59410e03a8049016140967798ea5022e38c280dc5d7272607da809c41b2945398e19594509cc3308c53593a516a9397e73190131cc2098c1378e5ea027398c13882671cbd398673082692025398e731901b04be09ac72f501ba086098473b4e63a04a406c1328e62aa4f154c0ff5465880e014402a9464aa4b1064a3555238abe07faa90c6fb0979547e86681268c3f187c296551d8606051c098499181f22642a8dc5b50b663302a8bc40903a6524e886949307dd545630f86130e75544e392946b87f251ac34450ffa8320fe487f5511a1a24d42a84c5d708361f962f687e503f1541e21293d2aa0b2df41cb8ba894834d445205303883e4c0a9cac5d708364e52a57c3430e361f9ca574a5d87ea0fe452e54f9873229aaa2ac01b28a953de5fd840317a153be9708bfaa9d30074008815aa9cf4f1c8808c70910b10744429312a9cb18ac30c87408a87150c89041df8e66077a1bac375229d538632b873ca9bf1cbc3998c96820f4c8c083862e843f087c5f88be5070e2fe20a5c0dd029607aa3efc0130fbd53660da81fea99f004c0088108a99701240564107a362009c0835071871a41c20f2c3fd03c90d769bc814506ba4eb2a62c21717f107962de81e4a97b1d3c5f854958b9a052ca4a477182ea1dc2a5cc88525a552d6649839b1815261e2068986a95303e4a115467884e519aa50c389297d527675891e11efd0c761f9831ca92b037c0f6549187e60fd460f435da786526212bd0c904ae0d72a46c3f30871162e1fc878282d743240b5858b25a1521e29385ac8e4319f439054798e7e403aa37c13b21e51ea615083fb0f511e161ff8784a8db10a4a889312a8c7004c0118158a86f4de49e18158996f03bc65b54338856090421485dd286652d41bd5413881e504a9fbc40f07dd20461fe8810a67b19543a041df87fa077c2105323804a007c08353118046007408552cf883e4b3a973d0c326452c469738b1119014b9e1cf838d194140562149014a217107488552e5894202ba295c52b0e4548b69d48760a3d3008c00a80e6a38b1cd42dd813b26210c661c583189db30fcc3f0416f87ee10e20b5c2fb1db100260b7800902d545261fb94e6a2271f6c21050dd8842446c97950cb873a49d497341df8282077a76cc74f06b903de2e180f68fc310743f04ed38da61e226b6c829199343249894cb782be1d1c37090fc979b44a40ee4b3b8e660c7258fc6730c5d2c461c98c76959f10b4a50490b8e364ecc3af48b9848243f2449cbcd0fb92046889882b0fc30e7c21b4771860a50ca3abc7e103b90c361e6830d05791afe32682308c4f445c98940f781ee440a210c3fd0b7a05040f042f9808e054a170c5c325ca4c8a16fc7db03c10b2e02b8ed2854701bc085421f843e31dc1cd8ca0843f0e241c78c8083bf44a418e40f7919a10f497340f5802a007405640ed804a005c073409d83be03dc07a8779081603b4180842b013a074c2e7937907de0aaca1c821f066a085210fc0f705e6077c07a840b013a173c07b80ed08560c043bc81d307de0aaca1c912326f64de4408938529be3dfc8f48709229e0b8405dd0cb1f65027607b80ed08560c041a580f508161de40ef821f0176224c1698d1307de1c0c38486f7229e0b7c75e8ebb1d7e3abc75286630d36019404e86e68177077c07b80f501da087c215830108161de407585cb0da602ec0ea83ef05560394028870d05be13ec2ce90d2817703d420581df01d6085410f80f7017603b415183b1238a0cd41658385087620b43d787390e6e1c943698b1108560c043bc87090dee1c349fb83ef0512453c15582df01ca005400882f907061a0c0ca85511fba394408a8ef485f31d1c3b942cb85964cf471b42a381ee) (ReplayFast.packedGroup 6 0x8fa8e3c00527be471c682847d20854f7e106864d01e51d8e3bd867d0ec54f3692593cd21c94b2637a8df4a50b01740d18872a50736343b78d6ea4c7130c8a35225806e03ea90ec77d0ef61124ab1472b91361cac35c400584f2001290ac5530ef6498a002c28b000936f66d983331b7647dc3b48dbca3ef1dec71151d18ef6522a817c3331a15388e33e854f0eb937ce3b490049aa7123c6eb4b1f8ed2388a578c77d2b610cce3bd877906665382147c77b0eba1d7c29d834b02c90016002828f1b052b9e8c58ae707262bc20b2d2150cdd03ce3be877b08922c7a002cd6f000a0a340798d5319ee059467d4df189a2357602782c7237905961468df119fa340c2a88d5d0ef605926f8c66304ba12049644d5381e635bc002825d0ef61de43b6876f1aa6195c39d4d638efa16a41f6859f0b2e378c6ea84490e41354e3bd95a31c1638947148dbb0aa64a1402f875d1c4219f46f8902d0e1a37fa079cd6f01e637cc3b78e0a81e735bc07986591ba256a2079cd631aa656b432c8d6f0ef61de481786770e76097432c805708c240fc25480f30ede37fa079c48901e6223c3b78e21203e163469184f71c3940be6b7876d2b8637ce32c8dd18ef6373e3bc873a9ac719646b7877b0ef21cec146876f1a15358602b93de9aa71964223828d1ade1df42d483ed0b3e165c1068d5319fa1c846aec76d1a19354e6a98d5d1bda1c0c6fa4d5d9aa635bc32c84470efa16a41f6859f0b2e08343908d5d0e0656f26aec76d2009354e6b780051aba01fc6a9859f0cb2083422385970efa16a41f687210eda38326aec25d1ade56b432e80051b5e017c3b68df31aba223c3fd823d069648946f44d5d9aa216326a9c551092e452a3b3c7790ed254546e744698062045c04b41658cfa1d72002c28d04ba1dec1f083e706f20a3c0028cf91b5637246a986631aba37446b08d631b824a940b28dc30cfa1d9c2a78dc682cb198c02f888f112a1fec8c287bb244e11a40b288729ac70a3467c828f1b92358402f877d0b520fb42cf8597041a111c32c87211b864a0c1468cf9051e37246b0825d0ef61de48178dcf1ac60884a70502f8cc618d43464d63a3a20f643bc83e7270a52ba6b0c48f091237046e1867d2b593576146800519f236ac02f8d53051e372412e91f710061eec17a8d5d08fa123c81f8dc09abb1da46e793851a8200cc8174d4989ba114a002c28f04ba00146a48d611b6a357402f83510346200c3dd8d631bb600dc04c91c7891a37ec71ec70d1c31358e147877b0ef219643b5873b1c2935863b680049a930a3c146876d1a09001614783e707c20de4146825d0ef600146a4948b1a1935263bd8d491b7a19f43b3854f1b65352602f88490cfa385c6b1879f0346200c3dd88731bc635246a8c47d207d21ce24791c6909311243be877b041a18bc32b88492b861d9c2a7877b0b3e16943af856490931dec70b87670a9e3812002c28f07ce0f841bc828d04ba2124ad680052b4a21cc244848f1ba921ce14695c719f9001671e877b000a1d7c686400590e600146a848738ef61d7c6b14005869e068c00288730f3e37aa002c77b1002200c8fa87bb000a026429d80370ece378a6a8c77b2b6921261468e3d051e0f9c1f0837904ba19744248db519ee35446d78dbd091235843da9185243935860d18489021e026468b8033058e34fc9c295a890930a3471e828f04ba212433b8e171a1a358c6f984890f3e068c40187bb1a93043c04c876f1a4a00cc71282c7270a3522424c28d1c7a0a3c1f383e106f21a0c424834f1aba184c3bd87790ede1cec6b048498cba0a3c146825d047a200440191f50f7621243b0853b2b9237ac6ab8cfd0346001423e848f207e3752ae4c28d08d211f4ae38489207e5692ae3c47d051a3414240903f19f557166f284831a1d271e3a689c6ab4f569c6e895c38ede3892ad3c76d2b4d57067008dc58eda3712adfc76d1b8156f66e9876d1c5556ee2a88f6eab7356e4242848b1ba956e66f384811bad56de6f484811bb156d63af8dbcab67180c3b255b18cf21bb2ad7c6130eb956b63be877b041a111c32c862eab571db471155a98ede36eaad3c7691b9d56966f58ddb09063412ad1c6370c6a37827b0d41709ae3d82ad0c073050a02c213ec073009209f4058559f8bf240d2acec47f09ae18f48d5800108a5566e34d82bb0d79566619891e0a33f198c8cf559790b609bc1348f7c912704e444984deab2b1074abfc5b52afd564e2d89428a2eb106c2eb9174ab230e4ca2d50e7a1ce425a3f9c7f32041563e1f283df06f1439e74c8483211127664b890e713b156364b08963070e257aac5c06f015d4fd601a93f4ab130b1c76751a9858e51ea337c66f2351561e7bf8f9504c23922ac2c2bb1ca9560ea5390baa6ef10742ec93771ccd560697c933ea83b1754a0e53ed803a4fb2abfc3f92852507c43c888321a220cc344876b086d461e8c38688aafb0e1c21a557b8ce611ca3f0c5ef0f1e1f82abcc5b7145540661f9839f11091b263649018aaef174c2f548c9a5e61cd44645409884e507a428c40f10a1476e0e991da8ee30ed43b853c5807e5022295c3fd27890c26184852aaaeb00d47c2481584d22052922c26924894d761fd935c91a31764468534987f64d223f7c0770fdd4b6620e92d8aad30fdcab44f4f8baa3d3c2f555739cfa)) (q (ReplayFast.packedGroup 6 0x349a281c7530c660efc165820d1b8e09c4346888f0ff6140c6f08657243a358c1a88dac8a070b2c01b94031c16195c28147298c1a08fc6ab457d8cbe18cc16588910d1a16341388dab227e12746e3450599f21dbc6978d0a847f356469887530c660b2c002823f1122223c41c87fb0666351c2828cfb1a1600f42978ce70afa33b2282c33310721d4c31982cb000a14148188dad1b7600f42978d171a7e15f616395988a0b1d4c37088390a0a197c34d863305961ca4103826900be08f41a5857c8e5336b4696803d00f6470468b45058c660b2c1f583e105a60bb42828dad007a00dc68b8df1280515f63a986330afa0ccc8e88de31c4a10fc3948886847f11243a982cb0efa16a41f6859f0b2e08342be8e2b0e4247dc6288db30b1a08fc711457d86661a14386857c9ab30efc6bb4d31877e356469884b31bd134c602486e1059600141f583e104fa523c6d78d3105da0b5c62f4d59800a1c3a6a3c0050b3e1694340924b010244c41b89147227612742b2423f9a06127411f4d239c3a1da48fb90048ea71c143868e1e8e1f128482146bd9bba194c333d1c71ac518361df8de727be37ec29283bf1bce4f7c6fd84490efa16a41f6859f0b2e083432b872106665702292cdff0ed238048fb8df888cb52b401e43bf88ca0efc6bd446588ca1bdc6cc451189f6370a033c06702261832232cd89077e13ec6e183bf09f635cc6ac82cb000a1de438785250c263b342328e111a421364773883b10b214442f2879c88cb35cc1df84fb08c60b2c002863d09ae33344f384bd0092119411788430566226c1b645258cce35cc1df84fb08c6110416580050efa1dec3bc820d1b0e18f426b869b199a279c66e89ed097212f431786571b621194421889b10721af422982b300821cac6a38d23189206f4a6544658d3618f433384412b3a46ac232883700d6176445187a10dce1d4c2928427267536c634d84d70c7a199c220803d106e20ec8c288a30f42216423286e70ea6356e28884270b6a507a6acc64d059600143be877b041a36c426b84d91ab200141678d5a9b6333344f68db09ba7136c08985129b871df43bc86531b85374603392a69b8303ec8938dc09b870b2436f4dc18cc24a926d8c68f0c5d35263978c02807b00f46a44d5b8df6349a6accecd1a4134ce0028d329aab1dbc6e343bfa95e35541df8d578e1a355a6a5d1851a95355e3b78dd29aab34bc6c64d4b8cc24fe268dc0610066069404c4503800a16a42cf85970b4a1c1428143bf9a3638ac1df8d4a98a31dec33f93dc877f1c341998c510e160b2c002877b17de0cc40df92730c62184c32983bf0eba0dc429d8d571aaa376c6828e111b6a00dc337884310720b1c22984dd1a3d355e25980b49aab343c6df8269051d352e68d8463000a1dec2cf85a51bb238341998e0b0a5e350c5f786130eba46dc3af4d3380920cc40dd80f502b1140e7038ecd0a0534be32b8dd09a37346ca5747558eaa221a68dc70b0e1a1d1c2be83332b7931467148de50a5e352a5f7c053205118463b48dd11c1515f670c87691c510d4613283508a07137468d42cb88fa0b2c2be850322be18445f787072b892fbe5f784870906375a5f7ccff08fe33ea308c2cb08fa140c8af86110afa33f46ea848d1bce2dee3838df48a0715f400285031d9e0b1c5bd45038afa13ec00285a90b2e1c148d4850289f700142d4859709fa0b3c27d4b7b800a16a42cb8b7b1d9e13f437e850296f716a42cb86d70e1614022bec57d1b0520163b48d0c8afb18441658d77091233ca1a7d19719fe12246f342cb8c2211f40028049291615f435f82cb100a37acadb80b500e601c46ab8daf07c20f9c0e0834f1b85201630880050afa0b2c02486bf291601c403988050902360a402c47d07c20f9c6ed8dad1aaa56dc910834f1b8115f61f0948b00de167c038820300e6184423e800507d60f9c2d28b7b17de356c402864d0afa1bcc1c1856b05da34bc23f8d331b6235646288dfc9a5f0fac1f082ed0b3e080c6d68d2f1aaa31446ef4d5ba802457a402d5b910092fbe5bd861117de193432c95b91bd52fbe30884e516f6012423e80050b52165c11782c70a02457cadc8deb0e1237d25bdc47d000a02d43088b7b17de1c2c6f54befa91601c43088d5700e636bc00283e107ce0d3c6e181c12ac50d3e1c28267069e0de45f74b7ba916067418583e100de167c038820300e600143bc83e7295e1204ad1838506f256245bd83d907ce356ca248d54ab130f641f38db31b5a51260de958896f70d3c133879f17e62dec400876d0852207ca0783af11b60fe4a2455a387b20f9cab181c1037a3704ac4d20b0685558e308847d207e56daa57c70b1b05522e024847d000a02c271ecdeb100b376c23f8dfa8c2311f4002861120862012308c61127be11f4a458ddb22be38f4a00c0050b52165ca0095890a0138f6a4593df1c79522e30884910ecf388cad6948b0eda1da43b383331bfe1c34714548b8b3e112410685970efa16a41f686590e423804715c70d1c55388e3bd8dd9238e388c6f151c78eda1da46e083331bc120163088d5119f518468e3848f08fa122c3088cff0e1a343a308c005208508fe32b86530c2618dc21f83491e12016403f808100ea33bc67b8d031a0e342c67586630df2342434d82d7047e47dc686423f840e1c4c1ad8611100a) (ReplayFast.packedGroup 6 0x19f627e847d0892111c402883f0cfa3efc7e284891c963f0c39385ef10f24344871884703821dbc7d5484780420064057467d900a19f443c85ef0e4d20fe384870b1fd120f623f8fd0900b13f440287090f7920162248447100a3efc2428fc4900b11fc2458fd28f7b11242238fcd08fe3f6a3d0c48f1d091d9e1cf93ca8ccf446c9e344fd8cce27f427e87670cd319a46bc8d7b0ea63fa23b3c62b0efe186439d872f1fe11c8621781fe8ccf13f42f786670cfa21e2333c4fd0cce27f439085ee8ccf1d9c33384470bee17f46b98d7121e91d9e2238fc08d7b1884315875c89fb13f435e47538bf617d487a46bd8efe1864315873b0d791ca63ee88610a651af6223872f1f9113f635e89e30cfa21e427e872924061d4c2b889048ea7170c39386f50bd513f639485070ae613f490189008e53141c2248447097218ac3bf86190e761cbc38490b08e4f437439344fd8b8a13f2393c8ed013a26ca390d37f10f11bd62e989f68de710143ed90d11dae4f2235ec4d909ae319a33ec7db21a243b429790e28cf31c9409994c28cd317fc6cb85ff0be617e46cc90f489fb112c22393bd09fa1ab40648c668ccf111c7e64611a362042a306c2d713310da6022947e86cb0da41b2451380e622a2049c1110125144602d81150922025a232c05d08c9140e3fd9185108e08f227dc6390d19119601a81a304d60262229c0b9022249221f6c1b529b50efe2f0860486674bbc916403d8c7a00f2165cfeb1fba12147e840fd88fe03f4a0b42938d3622c2002c00501671c346cc40058166001211fc59f0b2e56ca059d401240100161658005041a08fc28384fb016602146ac93df05260ccc3408081243a18c432b910f227e44ec261854f0ae20efc71184d7244a20ec42c8c050a26022c58143bf9bb638547098e17087e00dc26b84530d361994389883d13ce21b2199c2931ab24f7c0598085047e141c27d82cb077e376c6da80370c7a135c103805f08a620dc41f87bd07da025c1328dc9066638542888e130a0619a423245118dee3862281cd351b6a0fac1f085031c2511966ed863d087e141c03d84651c261a6c3d087131c2e19f48fb926288cb0ba457843ed9ab24f7c059823f0a0e13ec08a81171a6a357468f43bf877e388c6ac43bf847e0a4c6ac80b30596489441c88910b1a0efc1388dbd1b550efe16580b3052608fc912883911221634952865f1b7e1bdc6dc42939ab24f7c224823f000a1df43bd820d05260fb46ee8e1109b2348402783bf1c3619e431786571c3a0b1c115852f0ede35141988dca877f0fb46ac93df1c2208341df8db7243a195c70e8e0701021a0489d854f1be50efe1f6823f0526377426c8d211ab24f7c70880b3006e141c27d82cb04d23da46ae8d36852708fc28384fb0526370c6ee42939ab24f7c11f850709f618340598037010a35649ef823f0a0e0a4c261917d106e1fec1f683bf1ab202cc2328db70cc6017c11e834b0e9e1d8c80244659ab2083490e86571a450efe6ac80b3047e141c27d82711b86372c1998d22852735649ef80b3047e141c27d82cb000a2ff46e18e1104d244fc6db40b381660efc9ef8cfd05260acc6ea864d047e141c27d82cb000a370c7668ded1a3218f426b803d107622741b686f31bdd02ce1df8d77047e141c27d84650c2202cc6e18d0687db08fc283851081670efc10686bd016634bc224877d0b520fb42cf8597041a381c70586530ed21c8470640b3809208fc28384fb059600141f083e7094a4a340598667240a492c26c8d4f194a35a41ad8d928ccf00146c382cf1a291846232823f0a0e13ec306cdc31c211196232860d1b0635cc03a8049000a0f841f38611249602cc8878e08816701d4252928d016648140e0837c8c23362411f84d71ad208343bd877d089219e43178657047e141c27d82cb000a1de4308826717fa3024252872f1c15184603a8049000a184425280b3038235ba308c6f71c1d183623284490efa1dec1068d051a1219e431786570943342c3b48d0d23ee340a232c23f0596001434d84651a0a33ec319865f09ae128467387c11dce20dc41d889d10b21ae46e98ceb0c1a33dc1728f648c1b33ec21f820704ce1e8467c8727205d128611f8cfb09ae1b8428384fb000a0fac1f08ecd1aba184c32b8ceb1a16340c250913b010233dc281c2ed27a912862a7880488cb12843098477094a3764250865708ca1294705852f1a8634cc6aa44a188ca0124002822f058e0efc10686670092001411782b30b3e112410685970efa16a41f687210c6601d411f84d706da227c41e8ee701f6349402086111a2212944564465809208fc34d82cb000a376c31e84d7094208bc76682b308ca347a250c0750c264a5c702423f847e18341df84a11bd60efc5bd44a1847e4f7c6c1423f847e183428184a08afb01c49fe44a19ab2128468486f51a1d128625092911b11140e11f860d0a060efc9648dee8a0708fc30682cb000a140c19986f91c421de42be8db904d2382424e8d488afb492c1b88b1e8a0b09a402f919e8a0708fc30685050df2127434282cb000a0f841f38dcd04e2140c8a993cd06f2357c5f583531091141611f860d0df23822281c67d2b5508fe306823f1ab234c432f87530c660b2c00287790a0a15f441c87290a0612746b7827118061c343b38037007a500c35b8bd3058e))) (q (q (ReplayFast.packedGroup 6 0x238c81989df17fe1c0c496893319ea341c67586390d3637444218845110e229c14982d30e9249ec6864933800a09bc6b3492d800a36941378d08920b00142d4859f0b2e169467e8d9f04de2ffa475c97311c7366400283eb0b520f642cb877919aa32e43819289187210742808c35086a3334a88882a907b20f489f88a9ab7238f241ed13f107a012cad0483d869e37ec68284871bd520163848d988fc32f6c1c98bdc8f7b011c03881af015d1c9e1f083e70e8e0dec8c1462b88360fdc2db81e3a94e078a310d163219e519a226cf511c92067c792444b9ce239dc2428e728893112455b839f156511261d283ab17b905bea2b933d0f21008600a91fa80331c9c4ea841d003227f4010815f0b62406a010c16f0042112c310844d08921d1c3158d3521d105be4ea801913fa16c420e816f1a1624b43a9c3f722e5188631089e3135a00644fe89d507e623ac3f0472782de254a37ac3b31e1918ae41e844b803227f44ea816f1a164cfc46c88630c421074a0f85ef0b6a141c471844b1405188601086211a8e18ac0b7801913fa342c4ea89f70dea430c9a0462b804218846a3801913fa27540b78d0b0ae218ac99f88db10661bd64ea937312d918ae0b7801913fa342c4ea802108921d1c2b381830dea22a443b95928c4300644fe89d502de342c01084490a0e18842f688772192557c3a3862b0ae2159c45481830deb05bc3a789468c5700644fe89d502de342c9a089f68c4300642d889fc8c330fcc99745f7883a31c200cc0190e4d17d61fb9590888f10b40bd83b3202d05be2238d1f13fa16c40108ced285221dc86486f513aa05bc9a0893282df27f42d889d5083a50a4441883302dd111e22384491fa2008467689f71a3e27f4223802119da1bd44ea85b10bd621dc86492d3267e270429e817b1ea9111e68f802119da15d401085f526f206f420885cf26f6112422394e524ce1e4438095208beb008468f8ced0042188430c862b0eba1e7439d9011201e271c3de830107664c2a27ec74d25b1006601085730031008648289fd0bee278c48289fd09fa074c00c856d0bea1de440287530041224e39785bb11a113f648289fd003234fc2b684fd100a224a69fc9e31a7e24164ea9593120a36dea2188829b6b0eac6d9c5b728521e3c6d64db187e636c2454d0cd219242e4454933e9b630e7421b4daf87f2477a6d6c3f70da1347e40285f49127224c496402b8dfe4d4a010c02b004206547ae8d1f12a535f67d3900905ae3bfa37dc5d50df5358e97c933686eb0dd48e54d5f8802137a6acc72f2ae1355e214942091db23b47c947d38fa64d6a6aaceb51f060aec7ea4d498e1a403a6a3c449088e1a5c05584bc91d7143c47547838f5a1e0a6a2c485092239ea6a1c5bb0a4204ec4644d3f8bee27f22c2c5210272161441149dd883a0eacab448e391c6143428789dc9a6f14347f44d358b2215aa449c9f7120a254c4ea83ab02c6224a699c41b18e11ef639787bc9a63106421c49c78e9e271a697d38f20fd34b69d193c69a4f069478f4d25aace433c9e54d23873a2662449c3f7112534862db83f722e9347e4fb8163120934663c784369a2f09847c24d1185e25162687c6d326a5342e2eb89529a071094a544cf9885a05ec80b4ced8892178c0be93b52a99329617a869898a316f4602c73321e52ff62e7841126a60a445e9478b881e1b543c54beb881e4bf2225c5cb08952f4e36a943896f71084432853493cf279c82a8e76963f1cd479a4affa1d64f2a578c8bd0eed07ce20881f293db102c1a149e79cde122424790509373120c72949b38e9a4454a07499987fe4c5249dc3f915fd240620e941e91db39741308fa891633fc47d883131f0d22a60af87470acd227ea7a95868df714342f6444b8896111c9c140198df6146c00c87090c1121b61d48884900b171c3bc844b089a2012424d125281520f63a689f6900b075442440198032278c22484470a3612e22fac5f514051bee00c89e28cfb177c2b1460d8bc2172430240198cfa111c402883d00320a6437d40278b8e177c3004019900a19f414c870d215a20f424084470cfa20140138f1308fa006496386f905e6411c3069084909317842d64847885e4ea2013c021100a009c179810a907f16440f7483d88923f42402c019004211f4058867c8df71bec83d848121351bee242847f21011af693c85328cfb111c22486bd0cfa551c38390e68d7b19f435e87070df51ef639989b88df7112422395488d7b112422390e68cfb1124223867d1cfa3a1c23f8e8c8cfb1124223867d090e123483a467d8892111c83d8483211d13f650184fd125919a621790d28beb17d43bf86190c561ceca4b45f589fa1dfc33e87bd100a112c223844d0bea24b42e485ad0bbe1af44fb874d1f9517d62fb85f50cd2278c22484470e1212e22fac44b088e278c49685f50d5a135ca9789ec8beb11242258447089a24b42e485ad0bea177c25c86bd13ee1bec3a69004900b1dfc30c862b0e761cbc6c647bd8a361c9e2fb89e28cfb074c30c862b12761cec6c545f7889217da27ec44909fa19f42fbc7270f7a17dc6be8d7508fe19a23dec4491aee120423f883f1b0517de3de8727089611342fb88050bea17ec2d64805889220f441f82ca8bef112c22685f70bfa16b23dec7bd0cd23fd2393c4471ae63f346b887531f85) (ReplayFast.packedGroup 6 0x7c00b821111520394107820d1d623ab47578d1307620ecc88680ad081638b4130897512b651cc48a48f191e2033c47a40e7803600440734cf7a7ce07da67ac30126890d0e18083b3068533be2e080d12ad133b62dd880899cf106ca5294c899cb10bc8d246c988360fdc86242ad855a1b22645c6b713f931ee2178018978714cc099940696ff1ccc4684b7ba5e644ac9ad4b4b8ba624b2587c7330a692b7629481870ac92ace3c785ea941710741d59313218636b2501d4db002a3d324fec3f9264210e23d6c5d50b621eb497945e98bd227de93c853493c704cc3ed90ec8faf06b43eb843693bf178441a40198bc2469400c81fe8fd3106c3f481f693b70fdc4ed44dfa4ea137a4eac5bd02822dea4e3c36f28a5270605380a1005926b605e804d003125ce86983d103e125b6037925292a751c49c849478b8e178420881ef24d64f0c8d281ff017a00620eec137073a51c40ee493b807e1a34448813b14151c5e0cf8716812701ec8a5405b80b600c404949339fce3bfc08a8e5a925b16c42f5472d87f24b84875893a8c83190421f9181043a1cb4358467b8cf60b9c1b28254920b0144a2b84610caa1e42351c6a30182133a00cc01921a923ae00c954e91c7006499548d98032517a464c0192a6922b600c949291530064a8b4845803252aa402c019161d1fbe00c929c86bb00641ae47ed80322f0a3c1c01929111d9600c94988513006414443e980320fa23b1c019263d1b1e00c86c68dd30064374474980324f02393c01927751b1600c86c48e1f00649dc4677803246ca0aec01902b918be00c862e805b006401645a98cc6017c13580350b5208f433b8399013119de31c8ec70f6d16a602f863904d600d43fe880322ba1eec10e83a501310b3616691bc8943451c30e84ce86b3017c9228238869f04548ce428f84f23b5211fc28d0e1d028e0dc84a927c615ec27584e10a9900066cc8001094235fc051823f0e1a0a3cadd828f07c20f9c1bc8763069e1d241ac8e010916378a1acc359091637121acc7492b7d0d3e14783e107ce0de43b195a6851f0f9c1a786851152482c02583e11e9a0de4ad3877b0ebe184c8c7423f814635fc250868500023664002823f053a1d941ac80050bfe35ec6b48d671ade18e43b68d93251a35dc9f5828f0cee362211fc5a90002128405183590b3e0f841f38d691ade434c3938b7f11b210a42ee87ed03ee057c11f47278002128405183590b52167c1f08d691ade434c393940f16fd16a600084a101460d6434280050ef216a414e8c030f0630042da8d6919e6359c6b7805f0c721c9ca04919e8f07000425080a306b21a1400285a9053a03bc6bf859f07c235a46b7872725da364c5bf833303fe154c2bd466b8b6a17543c145a980de00042508d7f000a0f642cb877907ce494c19f8d671ade07bc69d831119162d2c63d85c30ede54da149c0451e75028e05180011afe1fbc00085a9014636642508d7f0cd60a4c40292152b4d201600283e707b20cfc0e18d4f15ba33cc0cf8d3a8cd700141f383d9067e44fc342877b0ef21c3439e8749100916a60518d99000212846bf913f0d0a00143bd83d90ef20f9c33585a9068240ac386873b100b193c8f380051aee359c6798d731af6361c01a8dc08cd701cc14088ac8b53000425087790e7e4a0a051c0a31b3200042508d7f227e16a4386834e8b530f841f38073050219ac0db80b48147366400084a11afe44fc107868507d616a41f385a505ca1c344028073050225cc45687ef018e028c4544805869e1a1400291e705e62ffa3f7c00507b20f9c0398281115a0cfc6438d6f1ace0c4469d40a380324a0402580a28f2714843aac5bb119119ae335837d04a51c5e01a805d01311a8631980648cdf18e40324359800a19bc1ac8d9c8cdf001413682671b351496962856286b309b41318daa862b0e4480a4293800a0a4c6ce8da7062a34f2149d19506260c5c6a0423f86f23e0211cc05f27e900066cc870d0001003617293f08003366400284a1000218e4319852480030004149823f094208e40068d6900be0d2c00283590d422244447889522ba46143dd866f0e2e36a2337c05f000a47443b0853b0cde368438bc035043a456c04c46a18cc61a321acc2930942000411c874f001908e6002826904de366a006c001094208fc6cc82930dee001411c8da51b72198c02f800c84730004250823f1b32001432f835900be08f411c87fb111e1634292c7031b450d661498d688473197c006c23d0ff6223c27d400180321494250823f1b320a4c37b8385000a33fc67b8d0919ea339410386630c72098c27d93eb1122223c67e883922ba1fec0328ceb00f6201406480bd108a00340008069043a11d467783fb118234341ac823905aa1a8416991bf031e1c0c23c8d070c46505c3f7805119f51a8664c87930dc610d444388290e2e1f3a1acc3fb001a081c1ac82fb0eaa1a8434d9230908b001467a82630cc613ec448915d100a01ec31c926d233d20160028cf519ce086c3818d068a4b128411f8293000a0a546b48d6704c62ffa032c2d700ca467a250c8051b0508fe4028d831b3208fc91084a10e921494248848b19f514966a98cfe89430d3c25084910a4920f6025845a8e931dec3bc86550e750a4e6cc86f7100a360c6cc8805227e09fc41e8385000a23ac48284410cc2)) (q (ReplayFast.packedGroup 6 0x83c10680bb0e123ef210cc20f041a3ab4757825f1d6102a6066820f002e007c10680a91d5a3abc10c826304c23aec71684a710ea1c2c37f8eb51d663adc07e8ebc8433033405483850432258c89189151d8a254c3cd85b712e1086692c895d085603340548d15070a086467d896284330334054895f12ea186c316873d0e623b02054d259070a033430d820f002e0844316820d004a039420983d103ce104420480a912c625744ba895f0a2a086439e87311f4a479421d870d0dee1c244178fe505da3fec3e280ef02321244282451592be25d430d862d041a1cf43988f8e8153007c10685150152391444581c11f0d02a6106820f1efa09a40548f888a2b005c01280e50826102420882171342534c4da4413802e009407280e90b9a074c311861b041e007c3168213041a07bc20982f708560a246b38d6904c233cc0dd888a8827074c92c80cd0c46186c10782110c5a084c106896312ba10ac14487791ace35a44ba8e671b32000441787030dee1c2423e87c51b0e0bb46c1863f01de141408c40cd8826033417b42b7803e009408540cd8826260406780d3019a03242cf81f526460adc1e8851501f2174477645159326505448d42b78826167c0fa93231302033c06980cd0192005c00f85151dda4e4c08880f91c92264c48d82b70dbe02ba28ac4130b3e17444c042b7856e033c0698993123614542ee89128ba307d499180c9041a0a5481287050e1a23fc33742b7841a0fc415b8d671aca44322cfc4131302033c06980cd0192007c01286a10216253c0ea9459234a167c2e8910d07e224a4489c0c92246274400f80250216083c109841d086620a486487970e8e0dec3ce8f01052a23fe0888e5c8d430f442168913282a2532209c41305e625aa337cee905763be21c0d0130875033620980cd12b60bcc0668385041e084c1c0893f276a12d6216928706f50e0606684b5019a25dc07c81f5264619bc209895b070a032447f86a1041a3ba41078eeb0e0a1bc437f8ef3204a3bec77b80ab070218e49f58ef091ff07d4991897701f2083c1bf8eff03061d344c1466f819a0e1420980c9041e084c106866f283624fc47f837b085625f44bb93230c4203e477c8ee91312086c89187f5122e227449b48ff819a0e1433786230c5a1d74350c747041e084ca0d893f0306472ca6689768cdf033425ac8f5075625f2066c3850826032410782110426083406980cf096a1a841bd8379019a23fc48e892f0576359c1f7866f0a2e3e1427f81171c8a12bc7c3492f819208441098d8707de19bc28b8fe109fe045c72a84af1fd9247610680c9002e007c05788c11aaa247415d8e55022e3f84385892e923b083472281171f0a1c2ca7b891d1f1124bea7b8ff7123b12244b248ff9aca0aec6c2466f924623fc20489a9073a2732066c413096a19bc48e8017003e02b405780cf01a6032431486230c3618b410680250d2e0bcc378870319fe24bc06686111dd124be00f802502163bda066c47d019a18e4682889122ba08748109179061624ba682c68d0cbe402a67fc6d32246248a497c61b002e00a431681590e863cd248ec91d022e1c0c72e491d8e0a1c0c7f4466f8192005c00f820d01de044c088891d0d5a24bc05780ad0cde1c147c2492f8e0a409248ec017003e083448e82bb1c8a3e1405784b31f0d247600b801f1caa3f8405784b31fd91a86069841307a224bc089811119fe083c00b801f041a24747be8e451f0a0a6405787050df23e2423e8f8b0d423e3248ec2bb123933fe0648cfd282a25a248ec20f002e007c106866f015e247414e466f841e11f434b866f1f423fdc7f0863900ca1be4800466f8e0a1bc47cd8fdf0cde3f8a497c42d08564c8c1078017003e08347748eeb05763be417b8d050e0a1bc4a7b8ef71de63bec057863927e64fac777849b1de112d60678385041e084ca0d84b5122624bc8e5837f12361d1ca66492f819e083c109941b1226057c0c1892f0bb633fa682c42b26461bfc77c4cff819e248420d953b03ed247637f8e54896b0e14064936b224612d4478c72f0e6626d236fc20f0426173495781f1035e16661e88378896b03249b5861b0c5a448c3a18629041e084c1068f8f0576400c36f85cd255e1c140f88fe507a2045c1bc81af1cb1104e25a8623041e18b41098413276a10b42cc8d0511e1166612e820f002e007c109820d1a11104e4c08cff019e034c12e80c9041e083447883b305ee10ac2098d0d022e166438587052b2e3fdc15d8f888b33083c1068d171f35104e12e80170422007c109820d016206ec0e08d0b0a2e4abc209891d042e16646b383ee8b334f942cc4d0b841a26a410b8f868827007c1068517255e104c48e86d30b96085c2808f85229a4ab2478c8f11a153436107820d10b6391437f95849a1709741e14d09ab0e506c0564d0582f61d741c144b584ba083c00b801f042608341c294f5015a506c12e8017003e083410794f5016203240128d0504ba005c00f820d041e53d4058802504be09b47cf84b51f36044c0848eea9a0b3df41338f89096a3e1408492ac99ff0974064820f002e007c10680250176561c05884b502124e4a478c8f104ba005c00f80ad19fe3972478c0c9041e0834042808b29ea561c1d988f111ea10240f880d30b9a23fa67fc20f041a1c2442d4cfd92b6033c48a4cfb804a) (q (ReplayFast.packedGroup 6 0x4fcc79349ab8b8e46d218bc4050b6a560c18b946a935325bc4d04983880a10e44188863284e260a4d2c38f086d0dee1c2837a93134ce4414497f925225fc4ff898912dd26461d5839311f12626106841d12b525fe49489ff083a0e141fb843712fb4dfc415497983be1f6c1e491d492df24a420e83f712de26d41cf89758866444c415496f883a170c478946a92b7170c1fb843912b651aa4a6c0cf01a225fa472c993129a03e4472495f8426083492d495b8e4a20ac4f183448cf30d0433c833e929310dc41490c925a623e4692894492871d349bb49378a3646d2497c5c52369248e2dd872f230d24761fc88849237105c992491787f20e7c57f9120922b44acabb491385f64712487c5d7125923fea5d843689bf0fdc26f48fd8836105c4a248a9802e084400f802521fe10541e488a9238a250a47dc5d70b6a17aa45ec773117a10ea47bc5b528d507ce2e781f28eeb10dc45e8774815302a44cf89bb073a23e247ac5b52ae1238e2458f3c86a3083c10694f706a10b6e107801f0052084c0ca82db033122c61ec81ee8e87005c01481590c3618b43a188fd13ca269409d8b1e90b7178400f8025256607fc217810a9097103407447e98b8a4bfa36fd59710b63e7c1308f888d43083c1068f931f52098c3858ffe8b3f005c01485c902b512d620e8d228713176c0b187e886a3397c4af41e9922e034c49141e79fe614f47aa411587120e6c4dd40cd87fa432a054c0a907160e1c47d40a991ee0e444d0400b802e007c01280cd01520454005872503ce07a447180e51d620a643b78eba83d307a44d542d985b224320f4c1e700161c9408a80a9019a083418583510156167c0f488b1041e005c014821302b205941e8837b0aa60de20f4c1150052007c0f380a906a202ac0f484b5032919160e987790822443225ac213041e12d20f4c11500160834107821306f2472c21681e88b3f3ab41898eb086a3045400581e7002e0d447a6872501520a644464351822a083c10981e7002e007c057941b001608348e581e9a64607a415bc94f01f2265a0f4ceed06263ba20f3c20d0152083c08a829d00160974066801f0696079c7568eaf1d6238b43218313006a08743f887fb244e0d4475a8ec322da3ae20f3c0a9022a002c3928017003e009407280e911c61734106820f053a1c9437f87090f1223c2005c115015203341a581e7056e10b4215800a82cb005c01280e5109603a2005d32307a2167c005861b002e007c31680250e761d040b281e9015e05340728eb883d3083c00b820d004a0a7438586ff0e1240949a980e482cb083c10681650d2e0a720b2c299004a005c01480ab02aa448c074932307a2097410782910dee059477a8f9d08fa07a47fc82d7132d07a631c80651fdd05961068f8680170f4412e861b041e005c00f862d041a009439d874106161a8407280e903d2215c26886df231e494c23e84b7094a12cc14886f70f3615e429d800b1efa05947c1400b801605943228ef080173e7c7cb8f991f363e8c31c800b205919160b28fbf1fae3f4c32280648dbf009400b80e9041e083414e86d30e1244ca350c20f002e00a4106912302aa06f414e870b2049167e991861b002e18b4109820d004a0cfc39e937901ca3ab47588ea51d4e0c4420942b783ce033430d8017042218b401282b701ca34546899260856f083c08a821306f6186c3168dcf03a6186c00b8211003e084c01288a907de10448e641e7802e00940668ec101ca03a43508025002e045400f80cd1d8203944718fb9056e079c21593231dfa104c1cf89911291104e4a180f91319079e15b8025002e007c4718d8d041a3e3c7dc8d8b041e0844109837907de057c0f38f35062225e44d089b51286106c638946b1052160495442b7804a005c00f88e31b1a08347c78fb91b16083c1088213085a506c1f781e71e6a0c444d083ab11ed0456054861b0c5a0ec41da859f08261cf408a93b5085a3fc415b91a50af10ade17982b6822b02a430d862d0762104c39e859f05e64c8c77e82951cb204546a48fe48827005c012834b019a02a41d883b50826039401494368b3f005c012834b019a02a41d883b50826039407487250b3e1a8620882148ba32acc21d459f81520ec447845158bba339a209c5152246186c316873d1d82167c2e8841301120a5471645d1841a3ab400b8029062e0564753459f91ee1cc44874515841a3ab430d8017005218b40a98ea7007e104c18b87411d81104e1078eaf041a3ab412e8297052a3aec71686390cc6017ca26421992f223d409b89168153260410c8963019a02a42098eb11a26345410c86230c3618b410982f708560a242cf89150a2a102c4ba943f0fb620ac733459f841a3ab468a861b002e084400f862d004a448c454895f06261d0c7604413843202a4311861b041e005c108801f0c5a084c106802501ca074c2098d6f1efe0bdc215828906f622a40f3841112be3c9418b91cd1f71104e10c80a9002e009407280e90b9a258c00f82f7082619b487485148827084c107842b06f6472c0e98413081214561cf895e88271d1c215910d0ef225d49bb8d99000225bc38687090aa6157c26042198152033410c8017004a03a4107801f0426083417b91cb08263dfca7a866d0162506c0c185170212000a209c20f003e083420994f504be19b40db8f9c8827) (ReplayFast.packedGroup 6 0xb4c0858efe8147253c0288ec304623e4419c8ffd04c626146848e5b00be3fcc79b8d911b26225c23487171fce028c7ad489786723ff431c8896929f08c47c883391ffa098c4c28d091cb6017c79b803f1fe6363c6868ec31a26403432a845f092e12a47ec8fe7203e0d3c4a784689a270ce47fe82630c72344c79b4d0d84623e4419c8ffd04c626146848e5b0c723cdc686900d1a274f148ae88910d19343619c8ffd04c63cdc01f8ff30caa118422f84ef092e3f9c7ec8d0b80da0d3c77f4d099a123fca4c2c2311f223fcc15d8e5b09db0a544a242bb88fa0ce47fe8263046a3fcc02f848909223f647f382bb0026004402893d91d8612543f887fb04760b4c0858d7c892b3fcc10d84ed20090aee9ed9005092a0aec76187f589de483224ad3db200a0ce47fe82631e6e00fc11a84750fe21fd43fd889d04761be48048d7d130a1254268861308b908c66a88230928b11f41b5c1c1016908c67f983391ffa08c41348d0a8463015c32c828b045e364411889451d9a3b0c89e900d1fe60ce47fe8f3706d6342e72d8d09895e48821b5c63506d6225c087436b833a067c1e0836b1eb53416499903a99ff198c32f8fa72012020413f910e9043012c22f4815a27e3e9a395d0350125125624a83488b1b44fc7ec4359a45e1ae204ac09520110d3e243834e86731c2480842b9a3823b0a15ad3c5201901b60368ec300a20ad472d806f057211f467f80b0857301bc02882630cc618e43468891111e45743fd88211fb2126c05880af052a3eec8bc8f1106710ad60368ec3017a484480282630c7203bc6c78035092216342828891111e0b4c8ae87fb08ea087415c82b5102a4fac7ec807b238101b60778d8f00da396c02f8491022e40f41ac406d8e56098c7ec806d0c7240b480486f7202133fe14a8fbb1fe633ee9058a7d8ede4032395c04b04c629f424d900913924c9c80243399e6e06bc7ad432784ba1cac397900d26aa4b0c19c83271f760a7c42cc2711cb51cae90b9273201a0cc43b78fba800f135c34d865f091618dc21f88592b3a03ec8118843000e01047c8872b1e6e485c80648598d3620dc41d88a3113a21643738d5b0d71314695a90091f760a041368f91009213948028ff3095e12cc7e58fe709ae1dbc80692171e1e0ce41938f37053e010415980fb225e261258fc70d20212bfe4d68f3695bb00448a549e98822554a2bbc5ad206a17cc2bb49d9802a00440cc49c989b618fc10d94612b3526fe345808f1d2526d61cf86ba93633d040cf8e74851f0014147499b8baa4d024cbc14118a126261389284930b18cc1b647a189161e8208ac1152b1915f6023857c928f178c56e46458c8a251a289c2850a2525c62428dd087d30f741f446a389d21a8a4b4d50321f5253e02f92448f07215c3c1494da8aa5172475d52928c90f1e20488ea861b0f1c1864945800a3d8a49ac0d32739247e0028f6687d700147314223876e088a1f4c3eb07d1231e99988768ddb16d460646bb9a3217aa0bac30502ea472a337c77927ed0c760688c6684af1d3c12b41f587262212001c8e9000627420eec38705f60c72001c00313f2077420885cf004a19bc0fa891f28ee0bc435d93230a1a0bd447288c712d119be33786bb0a1a27a431486230dda0774860800b0c5a188c3af820f003e00944df810b132e1d3c6be46e3a20a3e9a35dc1dd0822173c3bf820f002e0834012891f28ee0acc98686d50f2246e438486f70e1a0bd47e094831fc63e147f0863d2302257437186ba923f0774860800b137e0e4c86d93368cdf0774322841505e210bc215893f128a2624638411387ee106c2eb8d210872044ca5144138b6e0fdcaad41dd83ba0bc400580030cde005c01280e5041a24d404e89b1130a033c75682f3042e25c20eec0030ef2083c00b8211042600940ee81d5123e03944a7840f07de10b4209899b013a27244b889d9077652fa48fc003123e002c4fc866f93a2260449489bf082e16dc3d841dd8efe0834991894d04ba253c48f89b503ba134436982b71dd23be4337821b28c2183a4dac94d129e4c8c15b8ea4929f005c012925e929b000c4a680c9125227e44e8862b129d253617b891f8422083420786d505a1231e106820f29021c2478045a187ee560a209c41311b620cc4e8896b284a26fa209d337137d0f7e48f80cf12f50c4637f870926a508661fe9410822b04544d0838f133d000e01285c70006104498b879b052250e20f4d539086507764a681e882a710ac1c140a987ee0772001d31715fe005c014820d0016000c18885a102a602a41de8eb11e4a0864067952b01a633fa188d31700161e6c2e38017003e00941e891330e0a181c2f081090862409417980ac80071e6c98b8aff0b8e186c00b801f0052083401283df0b422c7c3c486d30e0a181c30493750bc215cc084845d02b6409446386f10dfe48840018929136a4e4c4a6831108263a9258fcaff07be168430d862d0e8116863cd85c70ef2005c108801f004a102c45691330b421c1430343dfa62e002c3cd85c70ef218a400f802507a244cc3c68291099e0f7c21781090e0a181c30488c7802e007c2f98573204a0bcc05843df87be007c012810b08624acc9d585e1118d2bfe00b8025262e0392559cfc10f423f7a4f2c0f90701278e4bf89d0936b083c1068f231e663c847978ea71e56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196032901081f7198c40a406580ca396c0068fcb06723ff401b821b1072500c7f384d91d8603ec802823909a218dc11d90090cbe1a3444a87bb0a223bfc0968d5d1f2104b68ae800d1f960ce47fe8637043a1ccc8068787025908e619c8ffd04ba08e211dc00d1f96019472d8037043620e419c8ffd1fce03ec3779004847309bc1678f908437019472d83391ffa00347e58843043609a43438fa7227e4fe47ec423180be01747d392771eb5086e10d901080af0ce402b8ffc843722440068fcb06723ff431b868d0cbe1bdc80442058bfe4042096c83922ba408c8c084d1056615a2032c0651f4e0a045ff83391ffa09740968f9104da3eec1b58ff2825b019413e8fa680cb0ce47fe806504ce3eec9108ff2821f1394802406580ca3e440878fd9051a410a087c00d1f960ce49658ffc80cb0ce47fe8663001a3f2c131806511224a92032c3391ffa098c0068fcb0086457423a82b30c6e087441c94030cc6081c042843f00ca401408780fb0d62137435b86410a460bf438c87c702422a02032c3391ffa098c331800d1f9618dc378870520123f9c9f980651d86210477f410f89a20ce47fe800d1f96401407d84dd1fce3b0c386935301d5026e0db8a02812b1e8c8044077a56a4022036c46504d61fca006c00d012a01dc0368e5b095e3fca036c00d00da02567fe84ad1fe501b603b820500da3f9c11892011f2101b60368fa7012a3f6403b847d010a003422a821b1fce08c47c8810f025a01e403e8fbb1dfe24cc7ad89712336026a118c06d1f4e02547ec866104de00d41a78eff00f2043a10dc20500ed01b603b823108aa086c006806d04763e42036c06d0f762254134866300ee11f427d423184d201dc7f98497095248047ec8fe704623e42036c07708fa021413c8f91047208147f3806d126509e610d800d0cb208ee1458bee843709a403b847d001a3eec2d48f910476086c76182c7270a29f211dc00d0f6a1fec3cf876f1eb64034094938b270a43046b0421b80be11f42348fe7040b12a47f9412d84f62fba087c00d00aa3644087827104de3eec48f8f90821f02547ec866100ee043c80482e7221e09e47c880351fe612a47f3834f1dfe472408b82b8821f02547ec8ff300c201dc2548fe7205a407c3198ec328ae401204ac077092e3fca03bc00d205640343b7810f1f7601dc04a827f1f4d02567dd8ff300ee0a5472d805f0cc6081404a800d00aa36446c981bf0f4a4c9c802828f047613bc27084eb025a04a476185771eb6086c6198fd90a061fc2102c077001a36446c982951cb612242488ff31fb23f9c0df823b0f4a04b427084eb0aed01de1028e5b00ee3e9c15a84890b190ad603b8fa7041e0254006902b201a015415a8ff30f4a117c99386130c2a15fc2e2872f0e66300c4648bde80ef003403b82b5837e3fca03bcff300ee081472d800d00aa36446c987a508be184c15a848909223f647f3903708f10ad60068055264e40143d282051cb6017c33180951b22364c55c828f047613bc27084eb025a3b0c2bb821b1fb21fc428181291eb50a3e72d805f0cc600d404a800d2056403431a8fe700da341203bc2051cb60254006801d00ee3f6403d823b1fce24cc523423b80aa45943d28155065a13bc27581f080ef007402f8663006a0254006902b201a18d42448ab904623f9c11d8eff00ee3d6c28187f12476459211dc8b30df24022118c663006a342a102c00d037602d204ac00d04ba08c47dd80951f2209bc1318e5b0a263e9a04ac65917dd003619c8ffd001a3eec1028095046309b40874095801a3eec19c8ffd14fa081404a8fd9001a3eec7f983391ffa3cdc9058e5b207e122468d93fb1f21081604a8fd9001a3eec7f983391ffa3cdc23e84af1cb609c4030920f1a3502567f98497012a043e81f8f90814756ec7ad40959fe600347dd83391ffa025467d8e5a812b02540068fbb06723ff40518fa7057616a2051cff3092e44fa04ac00d1f763fcc19c8ffd1e6e364433086630cbe3f647d39009092e0a3c8bf90e5256a0b9c7c88f5b0a76396c89b917900ba067c092834b2809003619c8ffd001a015e3308cff1fb100367f983391ffa3cdc6c88d9301463e9c13f810f1cb600340198f9100ae1964162828f123e3b341178fd900f201f476182c109123bfc7ad867b0222067c04a400d9fe6028c7d3827f021e396c19c8ffd0c7209bc0068ec30476443c8048231040a125c2548fd91fce0184816423186723ff47f9827f021e396c1378f37046212443e68fe722ba13bc9e293e3201908160518fa704fe3fcc0878e5b0476443c80483391ffa09bc0068ec3247e401434d86391e6e00fc102896709f622448ae8887278a0874388900d06164cf211dc3391ffa09bc79b803f1fe601e4040807d1dfe3f647ad8489069e1c5c7f387b70952457486f82b4821f012c25781c11ebd00360518fa704fe3fcc79b810f201a482c72d823b112e1c5c8d68f5b1dfe3b94006423b86723ff479b823109221f347f3915d0929043e0518fa704fe3fcc19c8ffd1e6e4f143f887cb021e08c44a28e5a846311f413f84891fb249dc92590e527a23d6a087cf37278a1fe43dd80a31f4e342472d8717021e3d6c0ce926e81470ce47fe8f3704623e4413189851a12396c02f894f002600440288ec3014640349e287f10ff21fec3dd823b235a) (ReplayFast.packedGroup 6 0x105c21c89fd00c220aa02bc20d1f26083c00b801f12c225ec10b88ed133e015c05640618d5a083c7d483f9002e08344c0806106aa0d347ae8fbd1d9623b44b540258016083c00b801f041a009449480e51d8a044c67e83df019e24fc4768417130610bc9d480ac814723a40058097041a00a402f8f93041e3ea40018017004a028c49480e51d8a0f7c20b831712de03ec1c2895a81470bcc474800b012e0834014805f1f26083c7d48d991b2a365c1fc85b5014603b407d838501fe26344cf84190542458c1a6918881ff005c108801f042608340128409115a0d0420a951281f7097421d8fbd10620a5414b88631cba3ffc01a86630c7208748ae889109f6143c2f740ed92ee106405cc72f28d5028e17988e90016025c106802900be3e4c2da80a3070e0c4ca92898e81474b8c21d4029805227e204bc02900061e72014c02900bd01963a68006805323a400186230c5a01944e883f912fe17240148077012e002c47e89911fea1c34301875f0bbe001c4a4874f1385025e001897f00ee23a431486230c36005c00f862d05ea0bc40568107012e0adc7804097841e083438486df127a18844ae40778b92025a014c9d107f2019403b80a3017200a421689070c46083c31682130eba0dec4424029803e00a40cc885a81734ed44c888f9016f16ec397891a814701dc00189d112fe172403288e9014615b49da899110b6057c05b847b105a10ea05bc1a92aa204cca0387428147019403b85e111d2007c014802510b60664005842d1a2101de032890300ca23a400189d10c36005c00f862d00ee02b417a829500161cec4c8872f1f7101de03288e9000627444bf80a319e602dc20d85c907f20eac3eb8e490266501c03b898700160ef205bc3ab1151028e4bf85c907f2022c04680a3127a252c17982f50756146c01b89410016255420c89488147106c04cc3ab21fd025e8da870d0c190196032800326fa278a032c00313a225fc2e4806700ca025a033c5df26ea15bc0334097a832233c41983f9128626bc3b38954812b16ec96e933080cf1c3430240658c3618b4001873d11d223c403380650b8a17242cf80ed12fe26a449089cd028203447554067800623c4977856f00ce26844dd89d7071a176497b4067800625fc97785e103aa186c31680030e7a18a4311820f002e00a410680250b9201942b9856f0002117c29685ad00ce181c384809503de44741e8820103fe531c308829305e6397c08a896511e2415c836848b20c50256107820d036606fc0de81ff29ee397c20a811512c626641a840778b92005c01281ef10964472033c017003e00a40128519270101962f09319077d01866ca8f9325aa401a02fc00313fd015e204814d02ca4daa021c211041a1034168403da4960dda01bc56d23e5003603180b901fd001e0068fcb06723ff4003847d0902122c2478fd91fce396c01b913f047e1b8a01bc3391ffa00347e58007091e396c2458fe709023f6401b823f1f2100de01b8fbb000e11f40068fcb06723ff42408fd901f6123c72d80751fe644fc7d392531e6e45e43f887fb1e22028a01bc3391ffa00347e58007091e396c2768ff2800f00347e583391ffa010c72d80611fce001c3db8839244a00f4802400786720034021806500c2130c25e8fe71f96396c01b80071ffa144477f807b00ae017c7d3868100cd015e19c8065001a010c03084bd0986396c02b8fbb1f963ff44c48f5b0aa200dc0038fe70a223bfc04c8469033a069476182db15fd015e19c8065001a010c03084bd1fce3f2c72d8037000e3ff402b823100ee224444a88390f76500c9128ee7012e13448028ec3025a24ca03bc339001a015c7e58007254a3ff2030c3391ffa010c72d800d1f9600dc03b8fd900c2001c04a8099033a198403284bf0c6e1a34447918527c214ec1028578812b0ce47fe80771fb200340218fcb1cb6352c3da407780ca12747f9406b907e07fa033c05d227615447ad4043800e00347e583391ffa18dc01e9005163e3f9c26b80670d1a238c3e0888f005e01040218ec30ff63cdc7c882c7051a3b242be83311eb63eec7f9879f037a3aa47d3406786723ff4331865f00ee3e9a01ec7032021001e0039005007a019c72d403d807a3e9c12e83391ffa36446c9827104de3eec10d8f9080cf001c802803d1f4e019412e83391ffa00347e58073012a3e441368fbb1fe6129425981c11fb23f9c4458ec311a6019c41b8eff230a0b9495389c700d63d6a04ac007021d00f619c8ffd04d2098c72d84e51f21001e12e8065001a3f2c19c8ffd000e3e9c134826304ce396c7c88fbb1fe6012405b81c1094a12cc444900d1fb23f9c77f80671d860b1c8f0852f06623cda003c25d00ca00347e583391ffa00f47c8826f1cb63fcc95a84a5096640247ec80071fcd00f6032822b04ba00347e583391ffa18dc6c88095221e402434d891f009e3b0c01e84dd107622741b686b905660c9a115c3391ffa3eec6288858812b097419c8ffd001a3f2c6c88d930036004403c807301023bfc72d8fd904e23eec162822b058e0b04761867b012a00f2115c2c5045608bc19086130c2a453c12a82b106c9086e32982c926d208b4009801106560c8412c914f0c3a0ac41b28252825b00347e583391ffa18dc1188d5d059a21cc7c8804d12763cda032cb1f00c903ee19c80fb1ff9)) (q (ReplayFast.packedGroup 6 0xeacaac443da5c244ac496427586020ec4a1940f7960a03dc486413d842e09d43b4936d288e4d7207bc00b0e62018c07b910329862334092813d087a05b49e492550f99110e22b93b083ef195422c400b801617540fb844508864efc254c8791259129e20c9148893b106c87f44978bc608341014495a1ee0772249c3f32b2111d62778320877f104423a9399077e07ca23cc1812246110606d80df005910fe324864713d107de005843f0baa16d42f5887910be07da21fca010016175421f844088eb0154815932713d111069bc892a887f04cc21f84450b621af449643bfa8ae27a2166c3f305990dee294818702924ae21b6c54b0aa207fa1aac42f042607ea1a7c5b5122a4482190c4110b9e24140f980552716118432889e88017002c4fd42fd82760dea0fbc43f088a0bf2005c9d3069e177c0fb85c500160db42b783550a320c84303879b12710d560fb85c50a32181c3cd8355077d0db623481f783ee27aa1a7c41d069e27d2166c733086a209c166400b86420db4005437b8e660b321b6c5c906f614641b6879b083a0d3c502937512220eac23a90c113160fd4a0389b711de04ec220447586da1e6c2e4851906f610741a78a0526ea24441d590c113160fd409988ef088302343eb436d8a32172430385df1a1e0db4502400b8b92074c0fb800b087e11044f9841d069e1e6c3bc912326f24d4c4f786a32542177c2d690790a8a0ce2234c5c50a32180a232c05124110f7e20690bf01b207bc06e82528673171c19c41f783ee1e6c1908a0083ef07dc268800b087e11048449097078f116c22c80111e110efe190891086f7002c4f043398f36181215ac731073e16fc99241f783ee0ce415a4061869601821bbc761000d0ce62b783390bc243843b0800706da1d3c4e2433986da255a16dc4592a5219543c442b5856a10fc16d879b1f990b6e2e384d100161164a9486550f361e2215ac1f709a2002c21f84410af60c844ac891106720eac9da89cb0e9e001ca068fbf1f5a54cc1de41f78bba074420e843f088a110c0fb85c90b72208c414885d0a6604cc0f783f1087107de2dc81f70bba0744222844310460ad4414885d11aa503c21f844506da0ddc2b782db12610dde21f844511e60b6e298876b1b5907de2ee81d1088a110c0fb82db0b82208c414831685b706742ee81d1083a111422185b905b60eac411833910524c5c21b83f5123107de00585dd03a2107421f84450882110c1bb85b910460ad40fb8829109a217446a8db1281e269c29885330ed2067c24943778b721774221844503a2208c42e85c9087e2f0a1b5c13b0fad0d3656e845a867324e41aa89108017146c00541638b92103485f800303dd002e0b1895102c60d34005833913562564951893886730ce4005834d02c60dac00589ab13a6002c1a68377125e27ca1bbc0d10b8253543ed882b13ba17d448892ef13950db620e834e86d7237c4d588ee8017274c2b68573001610741a7835512110d7639989d486ab10fc22285bd02721ca4a8c400b869a002a030c76100c1002e4e9841d0ada058c1a78a0512ae24c4322842d0ec2002c4e2434f888a11041a743518e9a21ac989434f8e9a4c4c2ec886a869b16ec4e98341883a02e219cc16312a10cc62f085c90c0d0c5e1d58dac82c70c5c0b1851b0f3618220fbc1d1088a110c0fb432d8a3600da195c3ab07f24f2a193c5c5228107de2c781f6862f28040e885dd062d0c8621f84450e5e16ec8c9941886270fe4344876b2795058e2b6857302c60c4c48443178b760b6a189c5db088a11043a683130a7d058e2b689f50bb6058c189c86911ae4cc217ec72f0b7614c216dc43f088a110c39792d71049058e222844102c61502167c08b074206b2166c5370b0614e2164c3ab035249c43b942c58426080a160c301265a0d1c1d8922285770c044f642b9883e4d8215bc5bf0df50ad6221844510110ac69798755119a161c14bc86312590a4e1c98399071a2b6a147cfab1f6612047d6428b8bc208c611881fe84fb1044a9f427b87ea556a13cc9d91e0909b615580c684c710340f84003800626b212cc0031381094e0018c7a8033000c00c40f3800603ca11fc003078d08ee00188c88473000c422423180062012117c0030fdd08b6001835c8457000c3f6421b80061e0a109c0030ec9084600186c6841f000c374420d80061d22102c0030e4d066600186c482cb000c387415d80061d8a096c00310fd0456001815c821f000c317402d800600b2034c0692455041e91b878c81ff085c9ae40fd8b963b4a07dc51b0c1103b62d983f32ab5028e2ee92f6812f17249ba40618ea2001a02fd01d00be41341308e9a80bf09bc1318e6c80af085c18f404382c2433c85b4029a0fe34bc851848f1d21009638486de803f175c673401788321cc4a35400b8e9e001a001c9d100be00a42da809711d2000c1fc800b05ea0bc40128929002e257420c946b2b061c944b7813312bd005e00582f5012e08347c9820f1f52005c00f88ed0d42098c7f48fff0dfe129c43a90071fb603f47e64025841a3e4c1078fa91b32365c1fc85b5002e007c860840d221a105421c89fd105e1ab43e28043019225ac47686a104c200940568fe90232143407789bd275a2392012c20f1f5208dc3508d371325002e014805f07f216d404b88e90016028c17b802500ae) (ReplayFast.packedGroup 6 0x179415481d303b616c49e980f9276e05a20edc5b1085250a49e9887b01f211ec63f8af518ae04eca6b82ef17ed052e01990c10bca076c9bd90e90f3a164c2c8814b0b62175c2f285eb10ee21e444190c9287a4344419940f0ae20c4c28e8cd50a1e3fa20a5c14b06064dac06c802d0302430417f41db8b6200cc0ed84290bae17ac43b8883219a20cca33843905e20fcc62641db829643040ed93792246051406c802d03020bfe2d88429007e45bc370941f27a64edc3a380ef01f232742888c5683b717943ce8cc70d6231fa0b4cc9d21e2315a020c07525c900ce0208033176616c4a14888310663474555404183b64ed401990c102d20104a80805905fe11142868c63195a16c43a7940885ff43049da95950bc60bfc89180c901b208340fe80ef2b264e7c2868b0285ff16c49db8aee80834ed42f185e5077a5654020879d289e2b8a0b4c1db006605a20edd3b5218200fc2f788772192061e99b8c9c80834de489193c3286e010c06c8059008105a686081688083061c02041698b620fcc20e85d502d22c0c1ce86ba82d30fcc286955a828702bc7a6806f03f904961ee95030ced01662f1842f21a607fc0c382128083042c0fe403f8a1a32f2019c2ff0296067486081db0bca14ec32383cd0d7a4dec0a6830326d61e7479c80d9005a01640c08f5d024a05a43e687c9028600cc01f80411cba3e4c7e680a122bd1af60a590c1174216cc37d88792b2a240442f8ba70e8e4de489186d50266051406c89e9005a1c9429c8451173e1a8e2b894b6879b0bfc32390c10bca2ec45ce850d26f61e741e68ff48c8f1b142ea814b21822ec43518bb70b621ccc496850d0b9e4de4891832110f22fac099814501b2217c29c802d08a22ebc2b8825908da3f7438384be879b3fa42b8851c85ff4eac9da86bd079a0bfc64a864702964de4891814501b20bd401683bb17c64d1c03782c7113d0bfe2d882fe879b0c2c1e686c59db21b0e41888632b250f3632382f507991af62f2877f0b6a1e7417f873f292d0bfe9d48415275605f42f1814b05fd1ac63bf830b0e6251e217fc37b21d24dac2c980d9005a01ec17f941e8d4716d45d892f322561bea33dc3870e6a246a320c571005a0964983458f8716244a1e6c58f27564ed49a385e30bca0f343ce91230e120b1c8e0806f1cbe2fda1e6d0c1079a19022c7d3a907b6052c9d5817d081a4ed42f1858e8c831cfc2ea8641193631cc651850d16f519062ea867b266e190463e467b8e6641c22c7c3bb06f64dec874814d26d6164c06c802d00f615ac11482c7068d0f360ea85cf22464d4c93386a30db64ba215cd303079a0ae2021c01d0022056200fc01f0c5a010c98b879b1a1e0a4420583f11512330c5b88c430cf63242021c01f151218b498b80430b1e03ac343c79b1d89010e316801f0f364c5c544935324ce1ab4361872519861ac4021937d26f2448c09980c918864d3464840438e4a1a1c3928165161210745e38c4307ea17741d58cf719ce22f4021815f18d21d1c0a9c301049a054a358c79b262e1834272937904fa06cc9594687961210746218c91073a50bc66c882b01a604ec9a444f189e2182233dc39f12f250b2331c3ab0cc351c4a8c45698e661dda288c24b21f9007e00f8cde84e709cca3342cd873a04ec166401f803e330c20e85b10baa310c209c3f522e5007e00f8cc321822dc42db841d218217543a98b7083c70fdc0f140ed8f1e50a200fccc315121a1c20e801f01da1984288850d0825144661e87b116d9104e13d841281db2a24316851126f603b42d8827a803f330c3438a890ad214441788661003e17542f6955b10ee220c1fb867b219220ccaaf843b0e8e2d641c28cf88ad318b4544851126f616c4331955a803f15a42868b6d178231941fb801e8d0f1a1c6618a890a2217bc20e8883106631c421d83ab159903b661e80ed18391a1e6618a890a2217bc44188330d0d1a861d589e48d0f111421d83a905ea2aea09ec235074604f2340c0dd005919ee1fb83f3169d19e612691668cc70fcc64845698ad219843318d2122922f02331cb45163a03e4a84400f82da47d4007441388262ce2330c5b70b662db232cc6db0d96043a329c74f193d1946364940e83bf0bec1c681de8c9317546b142b7aa1a44b415b4647885e0a94206814b00d60d54109822f2a1e434a035c173028a01aa320c50d0fa518b63168ce08c6b012c0e6462f8ae60c9a316d18d198518ae1e894b08c530e8c07f414b881a052a311c5d70c37100c21e46118806175421e459f96ee54322c7c58f01a6034459c458f987a033c5b6458d8bae1ecca3345878bba106c2df83f913fa51ac21c86b30d5e20a4864933f21ae199438985768b071a6c33287130d6615de37388a70aed0f7e3bd916880872f1c0218cb0801b17241ef400b80160032007c00b001d15de005884e8ad3106c20c8b968a97103425645018b761cd43c244c5898a140208dc90d1cd2046a29fc6d701c6089229bd20d0f4a4472299cfcd0bfe3f0a298c40909590a5e14b88308a4716d41fc955a8a27084c88844fb8baa13ea288c50d19b1140e2bc8ff50e1a3f7227dc41d22e5044e089862a89db445c47a44eb872641ca272c5e1067247642bd44b3885e33940ff8173042512b62e4926b03de0134145c42d051602f48d24221880e08841808678888b))) (q (q (ReplayFast.packedGroup 6 0xadc01985b30f0a175c0b0832b0a1a10a4582890d21ae503c3fc815f01de1b843a388b921fa0d9c89193c326f208ecaaa815886cf14342f2879d08061d1452e8f0d070a1b42195c2b70b660d9c19547e58856469a1b3c03304fa17941548877219a175c0b090c90f0a2c1486b940f02be1b843a387e506ce1fb23f2c0330fca32721b3d0c9281e435c37091230822173ca3b80bf04fa0d9a3fcca53082629aa195c5e50f3a0aa443b90cd0bae0584441883321920adc0198785160a243486b940f02be03bc37087470fda0cac41c47ed83a622e487e874508120c048a742b7915a00cc07588790fb60adc51d850d10fe21d43868eb6856f36dc2f282a910ee43342eb816110f243443ed90c900661e143f690d7281e2c14486842b0dc21d1c0af80ef05e643f415b82dd0ff200fc1b347f99b2e49343a2436785e61c343848d791fbe1db43b48faf1fca0d9c71f42b78066100c3fc8805056e209a456c5b3285122a63588b8485830ac4663423b8ef2074c208842b06020fbc1558e470b9e0934125823b02ca1f3411c86cd0581229e1fc83f7164122761fa8b12912f2edc97d8b888e8b0f0c7de844988920e843a24895a5824482448c13b26d9222ea2093368a1314242868a7e911324b48968d5e910f14340198a588b1316cc2c4487f9d8a21d60698f0685af3bd416b8fee90e728ac9e38a5890d721ac06880d3165921ae5288a1e90d303440698b3690b7549c7fa47b587ea0fe4620447980aa1ed213cc1b504f10c96203832482ef05dc23c40618a760182036c03500d92166019801e90a701bc3364257883e095a427c3f711fd1e4620d8cf68437074c10d440f881e1b543c8484d87ee477a2e8c5d70ba1212e1d595572b2521161d585d090830fd48ef483b907645ca3c2c785160600cc4208c6318760eac20c86c3285d210e2db83f70d751e163c288410b6636dca1447858f0a19ae2868a128807143453d8a5508061adc335403f807e29da420ccbd0f0a143453b483fa78e30b241dc3f518251e163c2844510751e163c28ad49077315c3c2c83b088a16c43c24805806620123c2c7850b1a29da3c2c785176520ee2d88af50f0a2aac2eb85ed110620cc40a803315950cae1958cb4900b201453a48398bae546c2f68877219a20e443c90d1106e05846519351184520e657981611935162697d93510d6e1624429483795e62bec97d8ac6904f546c6608b631862175469647edaad62d523c2c7850fda1e1401988270b6620dc2228784906f09ec56048278b6600cc3c285d50bda220c4198815088a2b2a40ac41918e120261fa9590900b29ec97d8a548ff32d8c8bb8b328f0b32f49da85b30f091fce1c9933721860fd446247ef8c922ea23e9c74f15c9148e99b8ac4899b133413d85230fa51fb62228b028fcb09ec614874f0e4513362da85b309991f4e2228ad0899b111458342af899a0aba3e6c23903e508ce1198053009e07ca323c0450c8d1f2683490a88f8f115c25e42a7854e159a3e0c59124251ede30b911e8a1f143c5ff42a78a4e1d7a063c2a7018d1ed68fc902b0f211ece2868c8c84cf44fc962837e84bf03e463640bb8176097c13394ec84bf3e2412f8f9e8f47012c8dc479f834638da0cdc19b1ca11e3e7d88e5104ca3e72297cf2d1fe214bc7e1412b83ae04aa3c6c0e729f51e2607c8aaa8f0b4edc64e473b8e763ffa019c2f100651e0e2878cb8806700cc53b803318ae16c42ea93b70bd6327443b93b5219a519c5d94777925a44b4a1a47298e522eca3aac4b900961302019c2f500661d5452583a91b6628aa3b3c5d50bd60ea4aab476594da1424537476388b21954475475da8322f2a3aac755083a0fdc21c85b701d91d56ac98877219a00cc3aa8b1b28ce0bc45a14755806616c49db93b516ad1d262e5823a895312a42104743883a1aea254c7db09511cf65af842118fd1cee2408fda8e5303e462b47278f3a403a391c5d52b011c6620c948c8e2f28942108a628e271c4c38b848113711c5e7e9848f1c991c4e7df8fc50912392a388c1d726511c3e025805503891bfe20d948c8df729a47dc46ef875653e216bc2d71f391b7620681ee8d97175c3f24251830205dc12846c78d9646ec4f442938dba0a4c36346dd85261b72374c191031200b2371c3bd1f791b761d5839f15b11b1e57283a518e51966399872f190509460b49122806700cc36e82510b6250a4441883304c73b6453242518d8e4dec36385e510a21cdc36e8033218216c448087470642173c20681ef04c6052419a81690dc606441bf807304a2020432c856726a615fc384870d09791b8e480874f14e11b760198a768db705a413146c780661b1a364c5931e151b1e53b959515190f8e5098a8d05622992192c3e306491af618083828d6310746d842d18dba44248a882d0896f159c25b86828d031cbc29a420d81b20832162c42f05890ac609d82b08cdf143c2868ccc841b03741064647808e07ca288c5270e450f36011852925610bfe99b8cb485df060c37a41db910620cca46416981b21a020a5c1810ac601d40e240338bca0aa4019814b02d2076c2d885d703a617ac43b8883219a20cca3393b71a3a2b548788ae883b716c42eb81d30bd621dc43c8883219a4324868883328ce503c76c83130e9e313464a8c75054a10aca1b83050cdd05a60a580330852) (ReplayFast.packedGroup 6 0x2164071937b0319038e23780330bca19242bc80e30d95192642c818d831a2d0a237cc1306cf0fd41b343dd80ca5654636418d87ba509a032c18d14ca06342378649169a1d44019885900ca21423a8c46f031a19245a687510fe6007c9c38065a76648a403247f3a24603242f193ab02fa4ed4077827d017a042c03d84110da60854485856b0d46168c1df95310a0e4e823a8c18d10962b7a324c3f7107e34c442c883110c6509a29fc751124511be0c6959519290c9620c85d506490b4620c85d505a10f7643b90c913350c96abc875322e60fd450e42d1a2e621141fa8a0c831b063442c87f31695038e2e7840f0e721cdc5f586d50c92102c3bc81d501c6261c17a8149064a0b44384870d07ba19dc29f939b11b211bc260914529d51fce20c87f2831b0634443937b0b6210642ea875322e6225e1fa8b36910f16c444385d5108a2b2a443c0ed102921feabb87f3999221da0c6c18d151a1064abf422b8f3a2e020c6c18d045643a42c8840926d6053442b84190bca1fcc47b872529620f6c1a3879d2402267479c47f3a1d21644870840926d605342f294b107b61e743f988590066037406c82c70ec208bc1a3800703fa3d74a8a926910eb14f47ed47f385ee0edc7de8393196908ae20c87f310b2174c11585d308321d4c5ba47f388322cf421c882b0fb6565462393af16e906360c68874845716d41fc9172831b063486086ca83e316c4422418d8bca1e7420485ed05ee05642f1825d0b9a08ac0f8818d019207f4077903300de01ec7d48e5d1fb656549d08487252a1fcc623487590ea56545ba487587ee16dc20c85d522e521962db841d0f6120fe2db90bd18350a8e0a6936b280e037406c8591045e07f415181c28f4f2cf42d891728ea716dc3a945438e621dcc45a88b710ce43442a143d387a61e9a41cc3d3026120deab98e8c904f3a54853826920951ffe72f87fe8f130bec3c44805875622123cac3930e9e13122ccc3d30b3113163ca8dac83cb16f40f289970a42032442e84c510451ffe4f38c00868310a41a047f98ec21b0400347cf8e660504210912926d9003e09a800e87130eac1c446d98db21d223c4c39d21f236c2119c4110b9e4d6411947238e9a4b6ca7846cd8d9a1d02378c3b30a291a0620e94b883c717040f1460d87ee1fe20f2c1e510ca265a2f8c3b70be1145618087fe89cb05042724147828e053c01644e58e660772105c52106b90826104820b0f9d129e3c48ad4886b14843404227844e00b21c7c3a908690d062dc8b7e84e709cc1c7915884e72ad41cd8ad880532c0c57a8b0b00520d0498b8b0c80532c2c139802916050f561ea82ab28ed00a60148af48623533cac5402980520c4456883418b7e0d02188c029094e107418894e7115e2a82253c41d13e24c4c00f85c9083a0bcc638882b105e43443e29351142e2afc49a832d160100a63cd80290e450c4620e94e7140d00a6253879b26a6177c2e382f306221c14300856d064202d42ef85c70c0215b40148afc894f007c253841d2626236c419937305e62ac2253c01f083a35b4638427396162c0c56a8af504e61bc45654273894e09cc2f085c903a614543068b0d0ef213945fe912304fa03042a681fc8a2b1e6c58642739596284c55583f50a2a034c58693530d5a09cc9ab45158f36145455747f988420e6c93a46f18b7e1bc23f7d2e71db11fb695593128fcb0e1c54b47238e460472253ca13094e2a6a3e6c007220e3fc23c2cae907262bd23a2c73f20051c8e39180d301a22a4a391ca0701ae2832378c41919151b4631085868d9716c436584fb02b2007a365c44519791ad639293868b0b1f642c287dc8cd720fc5af458590c2073c2c246498026004406e87cc8bdb179466b4523874a298a281c2ab0fc9111622285b302b2148c2868503003d148e22285b302b213ec54445038e9a1c8a27dc74d12010c3618687a8888b29dc2868159088913363928850888b179428144038de21bdc9a9432ba786470c9bc43138ec2019213dc74d281105660ac8b0302b209ec18983ab00660cac1fa953d184d0cae368882921924cdc65643138f0a179413d82a900660c4c0e981590806173c208912328ee5554155832a880700cc3da83678b6213ea189c15916d636d413dc159197903de88188c3219a03da0acc1590cd60c4c2d9827b02b22bd2189c033159605660ac8313110e0fd42d984fa862711140ac42b787ea13ea0acc03f02b105861cc83fb05f604ec59d41598b6600cc0ac878502c20adc2d985d50bda21f43e286b50c920bcc5f442b78c9229aa02bc3a507f6015a0acd3b502b105863248c2282b305840ac8aaa82c305640b080330f0a19ac21485d70b6617b48b7941d0d961b8407782b706ce21dc8668b0502be220c41990c90e8e0c4c69987d286cf10442e794770556448caaa81d30ef20cae3f294368627148c56388b926e62ac215bc883106621e43ed82b7278e34cc54c42b7941a2a4c0898ac682c300cc2d9866b0852175c2f6941d106e21e444190d110660c4c6998ad082b322b415b81d3006616cc3c2887910fa220c86887c5106605640b085cf0822448ca3b80bf065614342f282a90b660d9c22287ee86cf14343f283670d6a0bcc2228b7c86cf22a45c4432b94721754519841d0825058652085d50a1a133444b4159910620cc43b90c9219a)) (q (ReplayFast.packedGroup 6 0x65c3b084971eaa001c575835306b1020e17f8aa704462bda031c40b042a0c2c05c87370c7a083c156816502a6018c42a833504760bfc20582150e4a2bd415b841d10aa0cd418580b90e6e18f410782ad02ca08fc2d88471049e17949ca901b283e03bc0af874705e617b425b8082856f038c552423b885608ec16e40638816085418580b90e6e18f410782ad02ca054c1698af503e2018c0898a9a80c7281c46e806283e30bfc18580b9152216c49db89011b662a943a38385085619e20a9c2b7061602e4214924102a616d447d959520364f4ca0f887902be03bc3a390d103e20f3c42a9111029200b41648c230e5e23d20f8c1530efe56544434153856e49040a981f1056d054e15b81530b6221540a483cf08520c2c05c901b27a6507c0af80ef0e8e44440168c9d059310ac12586bc82a70adc21485d7061602e418185b10da617ac80d8f4f283e21e40af86e10e8e1f6c15682e302a61d2215bc2b70b6a17542f5887921a20bfcaca880b17110ade2d885d508de0bfc18580b90bd64edc43d888308f61ebc41982c9176e0adc5c742c98812085442a8329066a1c9445c814902660f3c8ed823f0bee10ac9a282c905e61c24374861116f917de5d485f7170d11be17f85d50b6217ac43c87db08de10742ea91731b6a2272171c84b16a90b763ad916684d3365c138826904de3ef47d48f9305c60b7233fc42920351926925949b0cfe159a31ec6130c2a1b62308c195049601c45b4423f8b9a476c11f45ed8afe02d47d88e511f3a3d543c781a31e7d0b7e16f887887d7121c84842dd85ba0faa0fdc1fb03fe473c11245cb844a01443e045b380fa45aa287c1a10f3d0d6654e8db315ed0bfe17f853b0bda0d6436544978a760c4a056cf730a7a423a039c073015906360c68bf686b30bfc29d85e50af2134418580b905a61c2437b87031fd63fbc7f6865f0c661a6c3ce86e70efe0d620f0c4010b6e07821bdc50f14950a9e153856285ff007c17f85e5061602e42f1842f21a601649da883503fe040c24b879d10b6001c58695950fa50bfe00f830b017205641bd85b3276a16c42ea85eb10ee432417f87770c9116ce18580b90bc610bc869810303fe20d402c849782b2102c10a830b01721ce439b820f055a059432e85e50da622e43bf801509a20b4c38684971fda3fbc34d85b30d72226445186e68b6718f431f8fc322c23e1a24bc5530aa215fc22b868f09fe40cc341437b885e0dec1e782132222125a253c4a7142513ee6938e40817302e43a8803888df2e246af8b18887b1a5c26044258b62541a192caa30c222aba05cc01f08de13ec01c80b9084a0c9442c85b30eb90c9642c83250b95109623784fb007202e421e8039084a175c3a98b6a887b21642eb83250f6a339c21e8a8689f702e423784fb0b6232f442c85d70bd621e43ed866a89f713ec42c877f0c451636286858c89f705649bd8cc688df02e4032803909f656545e583250b6211ba27dc06517650c969bd8158817302e400f42d187ea311a05cc4fb017200e4192885905a2215c3c2c5b1167a477a2e5c5b10bae541c52e843d15190c962e582d121d216c4a8383248ebb175c2f58883106620544268b36864b00cc19242d1806616c4a8382d089f702e427d80388c47175c30744fb8b6213ea307c785198d13eea838a76817300e403280b8883320545c540b981722f1a076c5b50b6e2c8205cc0ed176616c420c80b9179503b65d980ed0b624dec237c4190066175409fd1730ea62272076cbb30b6200cc076813e860730c457d888916c50abe4598b7483f320ac0c7d0d10eb904fe20c8c7108760eac55140638bae04fc496400f883616dc2eb892d272a210c80d887900c60e4c3ed800e807300e4626413f8b6e106c2eb887710f243343ed90b903f242ecaa5813f026a002a01cc06500722e542da818f04932164102c8c72aed063e0328039172a188c6094039831e019401c820504923174637841b10fe16bc2db90e9169109262d88249031e4dec20d887f0bae106c307424998b2088e9998877169508165c984fb172d032e2d8887e8073063c032820518da063c01c937b0b6200cc20d85d70bd6220c419846e8073175c9bd8223167d003e200956d0196078401c800e844700cc52f93a5181d08161818b931736102c20e85b10baa4edcac9941f1e9e2e4443c87470dc20c041d981830fb60dfc9bd8b15108642ec1d4813316f20d0c3f38223048e092439b802d040a0abc087460f8ea62d12237c75308dd07c62eb81f0882716c4209446f9a662cb20c7c065116a11bc42c860f031e13ee2d884fa8c1f11bc36a85e5006615e47f68cd70efe0acc268860f1132228c38486f71fd63fbc34d865f0dcd22e62058290916b315c5ca8c6d116716d46d7446f88de315a456c72914bd079e0f38fd0831f111462a4065831e019462b48a9a74a306a0c7c065031e31fa445c7df2b15221e5af8863a406331a425cd5f1845204e57d8d59158d194e3a68652857320744098397057121162db887e907f16dc9db418f80ca063c418c751003d1fce1cc9334831f00cc21385d5185a0a842d8892d28124edc43b8747193a204c2168301159e063c0778ee107051e1630d8c2c8ea31d342d894088c934b445ab427b8b6e09ea1eec3930a7d06361d5878481c70e4c445406580ca313403283dd08de) (q (ReplayFast.packedGroup 6 0x21dc43c90c921a24c4c1e292e11929063e2ea818f09fa29da035c1e1108e007c29081c30baa16c49bc93c3064208b411d806b10ba217c0af81b3035e432443388790a82179c2318507097607220e1c22f04964ea49da84150bca1e74004873f0b6208e432c81c3198d08e62ea800923d6240411c86ba849708bc0f0817300ca007c11f80090e7e17943ce865918ae093c713842729e21c8c1878c2d0f522352117c1e102e60194a4a85d50b6200249bc9123082204cc0a280db088208bc126801f0bc64eac9da807b049629dc3998215121615ac351851f0f0617a2125c1e1049a007c9bc8145224611049d5807b276a178ca4a80db045e04cc208817300ca17542d8800904ca179c28386d3042a242c35190df049509962d8887710f2432442f955f0e8e15ac28f8b0e849b4de4099817300ca0934127c5b10e6623442138c5683f307e446a41f18baa16c40f8424d82e6019411fc5d509f905cea4a806b02e6144c117406b885e0d540ff814500d6166c41c41f183e2179a11dd37902661ad429a41fb8e66403a0fcc85f180907c693c8c0483c307842ea84a9001229942ea8009115107865af81f1083a07820f8c84716e22d7c00490191699078603283f30baa16c44da418f801229920bdc733071a1c8a0b2c3e90d5504fe0ff85cb03f504d61fa838e82634b4c53840098616002405c411381f2542a071c409076e038c00287aa81c70edc20483010ee200d40bf91d3005901b62d8806c80130bcc00440d58b62210203fc40127d101b62ea841d027d002e05581ca8013003c036937b01c6003c004806d0ef2102c03f81312af228dc00795790ef2102c03f8a23001e1de4205807f0bae17ac08988790fb621dc86681e12ada03549db82d311c204d4582800b1219044e9db8a5281db1c14386935281c7003c036937b02ca175c08993a5001e00240368779081601fc07680e316bd044e0b2800f001201b43bc840b00fe044ca9e8b308227175c089883f1cc10596007800900da1de4205807f026251440f840ed82ca0ea41cb8e6080ff0c041d980ec80db01fc2eb806d0c1d03b6017829e80ff01b40988bb70baa04c430d8b8880db01b4076800f260a22cc2e891df075201fa036c00f01da05342048009026201b41c2945106020a7a076cb3d01da55e48ef81310ece28c2076c17b0baa03b20bdc113055d03b609880ed0bd6063c43c4009801e00240bd937b047616c40fc83b30bae431c730423b80120e1400783b302f64dec0fc80e38bae106c2d888430bd61aec44183f51066038ca128b3083f3003c0bd937b03f105ee11d8009070a05ea11dc00f00120e1409881f926d6215c064806d176e2e2451c8bb10a1a16220fcc00902620e140f8c5d50b6217ac441883308762e24aa28a38838730b4276818682f716c42eb85d10c1d01fe1fa8bd680db07e421d4009801e00240e6813100da1de4205802f001e16c40e5815f00fd020e92592350cea130203fc07f1f6101b600485e50f3a3fd2017c30102fe00d40a3400982620024036815f005e3ef42d8807f8cfe5142017c00f02620024017937b0816054c2b8807f0e1207c411f959280db003c0988009005e4dec0e18133029e020c72e8fbd0b6251442eb85eb10f2220c3ed883300da038c0f081648107003c0e18131001200bc9bd840b02a615c403f870923ce07c419e823f042a05ea03fc07f06f608543928082805f003c2f2879d1cba3ef4a28802f0386057c11d826504e23ea42d98ffe84771bb433f402f8bae003c0a7814d0b6217ac43c888321a220cc017806d84e209ac7ff8f031f2500bea778d3301c500262f282a905a6003c0ce842b060205fc004840b006a051c0e182bb0f561f9c9c481830e6e3b3c017857508fa01b46cb8e5d1f7a453c1448fa90cba22fa036c7090e1a12f4143913922cd00d60ec8502801317943ce8fbd1cba0aa4007851505a616c400481830baa15d42f5847d10f2434401a94ef04ca09a41358fa91ffe3e4c17282e723fe51ec780900b1fb6114c7624035883a1e9a004cfbd1cba365c1a5830b001e06742f281c31eba08ec1f8833b066e403c7c98643006a09ac036821d08fa1fc43fb85750f96207c29d800923be0eba125d52f0f8249f211fc877110643244199337175630946998c9884770c041ba86f484731dac807417b8bde19bc2848a8282cb2c941c98b26826310bc0078165060205ec22383b302fe472c12693a921c24eb42cd8103028e070c0988355009248a41a2420786764a620f8d1e716d23b3c9258712839319bc9698764832f15c405381c882cb10bc00793a902a70c4c00f407f86f617bc43c88830fb620cc071807f1491038e5e88bcf0bea2c8a041c5ef110620cc43c87db10ee4324041807f266e290a03fd3af00fd020e5e880e3179d01fe5928b2710122c8a007c00f06160bc405c40639e9e507c9e98cb72035003e3658153001e16c417f830b01720c942eb85eb10ee21e486690c921a22c14486940f02be03bc3a388130f0a21548888239059216c49db8aef0c362b12007c153061602e42f2840b042a22e431e8737041e0ab40b280630af2020c0078855066a0cf400f8fb11f0e08fc24b8cf5049601c403f870d0e123e747288feb059616a2007c5e50af20bfc18580b903e2065c1268f9d040e003c20d80ca801f2b340078a9c832f) (ReplayFast.packedGroup 6 0x29ca032c00918ee059c5d2403f807e032c0ac80650359078695981ff03870f44a3a41ad8b92178488e862b03dd05ae1c6816a82f700246594161801232bc9b88c2a82b34064065803f0616331c098c5c90bc2074c89193c30f364c5c1989267269e4d4a06ac4cf0b5a14b438e8850819b002467140cba03200e205cc009151500fe80c803f1765025600480f918d5022600486c0807f00fc036c3ff0e620252032c1330f25015e2ed8ce6807f406401f8057198e018e3cd8d0e80af002401f90c1176a332c62d8c2f03a210a42089123042a032499887250e462354406830c807f331c9bc8321026600fc98b879b04fa499c9a98bb314ee1ca4185853b276648a465e81d10bb214842dc874d180a3c540e1829e807f00249bc8133176a0d0465f403980123312019c4cd0e45003e05381ca8013003c01f8008801f003c01c8033007e015c0318db5007e00cc0bd406395b621945614057801e00e401982ad1b6a298a007c00f169a00ce00785d50066125c06584a900ae0fcc0f0839d0fc9015e2d88033092e032c2ea84a910b2015c2f588791032003c59981611cc1015e00793b7152d00ce2ea84a90d8a16c402b85d50bd601942ea85eb10f611ec43c87db0196003c019801f15324ed409d8131059e10a40318241164d019643c87db001e1c5a02bd019041600e4007826b153100fe1788032801f015c20e85d50826003c125803305e200fc60d4057801e00fc1258c7e807f003c2ea80b90f5a00cc00785d5007e04ec496887b08f629ec167806c807f00cc007823b05e2175420882150e4a24b443c8819185a22440fc400f8072003c02b803305e21b0c20e8c71007e10e202bc03915e900fe1f98ac2807300cc178803e80671754019803900ca02e402b40338066022456a80cb90b200fa044c03900ca406402bcc57006700cc01c806501aa00cc2ea803900ca015c2d881590bd5015e019823b0baa104410a8725125a033401c80650066032c42c819d047e109c2ea887710f221ec44190c91032217c23d87af10661e6435886e5185a04ec1d282fd04ca486c02b81ad0112550a06ac5d5125a21e444187db106614ac06a41c9874a1c8a066c033007203340324159910620cc35882c0819b175449680cd110503563588b5e819b20cc3588a76806700cc213803900ca033457a81c915350336066803f10b2109c4228b5e819b00e4032803f20322162019c03900ca00cc0ac8af50d861c62019c0331061032e09d82ae81730a5c358403981aa02e401c8b8306ce2e4a01cc0d5017200e442c9019172502e606a8205019602e421380cd04462c6c2db8bb30f622e2a111c85904f62a441348b16819b55e450c8a09146a033451c42058b62035406582050baa17ac441883308322eca102c2051555032e01f842701950816860823a81ab088c10282490072035442c803f18da0ac486e8a9481ab00e406a82268493109412482058446098c102803918da0ac456a420582b20812131c42504c50ade332857684c7088c102815901720f8a102c5b100660814316422384460adc21480cb81962162111c223049310a42eb9579049200fc9e985eb110620cc53b8a2b062e129a124d5790491088e11186d313d21c9415d8263056f10942d884290bae20ec62b426384460adc2eb892d110620cc1318a76857721644c38133055d088e0198223003d089e01c834f169100d620383b3006a00bc18087ab02fe089a15bd0c100110abe2d88b4b0a4227da0acd0c1007d00ce0ac8033007d0ab60078a0e85531d345ac429f8e0a3c5a144c3f307362312143c3f328b509c68f0927303d907862d881e084d7174c49685b10e6649e4a374269a8da406458c418f8b76063a017c3b3005d09961d28568849f16ec21a40e3829a038a126c039189d092e0ce800e81730c2c05c423f89a2111211dc19d0d9508e60eb83cc820f1dec08340f785c203da117c2f3165508b612c90d9005903561fe80d483f71d1c9c640d58b6205042eb82df0bd500fe06a803f185901b61798bfa807f01b4004803f01aa16c42ea8a7701a617ac43c8819101a2ecc2c68c7f0e6618a462b81f985e62fda036c06d01aa32f20f8c39318f104d618d83c9026907862ea8742830f12540c341c390c2134c4124187882e55f209ecd6d1a6501b606a8c2d007e03540368623176501fe34f86e7098e22aa036c5d5125a01fc03684110012035453b85d50b9a21dc43c887d219a43244068819100e53244868b05281e435c077815f0e8e1b8463f818718ae0bcc87e813d17ed01fe03f80d581aa070c01f890f1715070e06a803f110620cc0e1841b01aa0024a468c1a8387220c41980091db22e1206ac0d50385076e80c801e8387002401f85d507ea16c45d1839f0e85063e39a92f3232214e203fc03f176501b6036803f0b622ecc2eb85eb10f21f6c004873c80db01b40c7807f0386106c0e4c1410b41070e0048c1a80ff01fc0c7c0d50836175c2d885eb0012076c597417b801231fa036c03f00d904c62108b1880d719ac65e403f807e019403585e50f3a002439f81fa80d701ac0f081c304fa4eac00f93ad26f204cc01f806503e21434631817b195901ae0f081c304fa4eac00f93ad26f204cc01f80650b6207e4098403f8386211c00f806b031e072411f803f0baa2dec66341c98baa16c400487b30bce))))) (q (q (q (ReplayFast.packedGroup 6 0x245c6426b80123112134c009187d098e0048c2e84a3002455e424b80122f92124c00917b1091e0048bd4848300245f8423f80122fe211dc00916c108ce0048b6e844f00245a84225801228b2111c009165107ee0048c0683f300245b941eb801228520e1c009168d06f60048c6a8303002462d417f80122c2a093d43d024d059e0bf8a2702ce28a20bfcb6b0a162d9a0bbc73f0a21059e2858a2a82bb15b42ef8326828b1dec3be810e826321cc54141158b92501a07ec6d301fa1f042328224820f00cc00f93ab03864ea207fc7330e5e2e9a05fc079005502063e4872510e241a4855402b801200aca6f873f017e403a015c081005602fe3848080813f00246178ccb197e4dc462d4081813e0204051c00929be51e204fc79d01030194019801f0b9e10449bc9123044e02040df81b1013e0454933409fa6f202040dd81b1037e089c1df91230192051403284110066007c05f821508824ecc04f93b50bc64eac03d82a6813f08543928385013e028c07f40bfa6f202040dd81bf044e0efc8918065046610442e787790066007c0e9827d28ee4eac05f809f01460eec1b281fb00121b7c60040a3876a07ec111409f870a07c40fc83b50145020611393790066007c04f926726a6193c04081bd035e07aa04fc227077e448c06493c300ca08cc2088081010a027c0ae80b1047e01d4624841d042a0a3c0bf409fa2464f0c9bc81450102027c01680c1035e06f411385cf0ef200cc00f810702624e1c9d984768263159c4859386820f00cc00f81d3020e48f4963837e820f1c3416581588103002411383bf00ca08cc019801f0102072c0c0818302ee2c44083823b0a3a059a083c29d270e0bcc9d99142810300cc00f806526f2051411383bf278608cc89185cf0ef2074c0d9813102ba08ec4f3854f206a030401680811cbe0dfc0838006847700248f38c00826300241df823322460a7411d8441227e056412381308477448c20885cf0ef2074ca3b80c1206a1c4c0ac4227a2464de4019801f0ae2089c9a99457047606ec38284c28477089c019801f047602ac0ae8fbc844f00cc00f857126f2051489182410376089c236844106421c34261424188fa448c0649379028a4f0c03282330066007c32080db064208ec04280ab02ba08fc20e938702ff05743928787001205847da8f7f1f5610dc415882f02fe1f147b08120847f06b47bf423ba2464f0c9bc81450c8203042b885cf0ef2074c0e5855d044f130423a84be822b4ecc8dd81151a1e159c6249146844700246448bbb0fde32aa051c009176a028c65040ff83f2058420e84371056203440c80ff03f71c340fa40ff801230dc64480ff180107e60048a79197626fc5fc41f5906e07d484d848d210107d624888e683e300243998c8083d74ecc3a0871b08ee159a0d6c009185e531464041878012302a0bfc009103220345338a5b01fe29320b3c83720ce123c8294161801252420aec009296a32041d18bf882b3002466941358012299c1cf8a7882632c444f341138e5e1ccc5f34107801252f2036c829219a01b2065d445021d019603280798b9200cc033801e80cb0bc400480650e7e537c3934065a6f20514891816901b204cc3638033003e094486080b90072133c428872500f2027403285dd070a547c0364079801221449bc8145224605a4860832104a2173c0e993b50bc64eac588890b22f601ec03c806f0ace1a8c3a081bf087e195c17a87fe80cb00240328b110195038e1f981868197002421d882b1032324c0ee8cb2813b00245e440658bba01b4866882900c901b600494c918d5019600493730dfe09345f280f903f64bb2019c00900ca4df40198107019601b404e816680db0024032806d26fa338a065c0e30de101b69bd806580da01940838113019647b409885d9026a1d349af933e827b15cc49b4135974e4bbc0f8888482631d349bb841b027a3082065c03300ca14ec3cd80cb0625044e0368c7e820f0bc401940fb8bc212ca06ac57301f5032e21585c903a610449bc93c324ce4d4c0a2864f0e820c1c1ef82a505560f5401684f1243205fa036c497203201949778bb300da00cc032842b198e17240e98411262e018c3cd83d5020e499c366935280cb032c0a6403f873e085c09a4033807e00cc9be8c4d00ca250c0894065822600fc019806525de4df406a813118f247b40fa413180664df409840d5807e00cc9be8c950066057403285e1217e0364a8183e1003a430429d85c926fa074c36380d4822700cc01f815880cb0194019937d007e044c5d14159a6fa31fa032c03326fa00fc5324057a9fa1e02019c009007e00cc126820514c100ce29d803f00ae01943b0808900661dfc3ce815910ae059c01c83f9035a058417b83b709d506b6151817b070a1a020b3c00902ce29e20acc00918ee2c4429f8c80829b00246494033807e015c032803326f60332019c00902b231dc64b8b110d020fd40198c1e80cb0024870859121d2324a02bc03f00ca00fc0fc8057081205341d983430f561c9401f8057084e16ec0d686270d1106b601f81eb035907e600481f90012299c0898ba483f307e4102c009013907e69bd8a8e80af0024640800907f2299c02b8ba4835b00246178a7919020a8439788ca82b30024665937b190101960ac806482cf00241ee8a7282b3002404e8a3f02ce) (ReplayFast.packedGroup 6 0x50415240f5827604e411340e385662cd2041c74f194d01f69be806480e7178407181de807b03d4039825b06de01f413f9277010609440ac85df080e00f2039c285036a02d40da929b04b61d5403940f5a272096c07a84c103ba0dbc0efcca906ed03d61b781b5050a03d41f641dd84b60dbc23e8251050a09e20cfc00901720814371417f8e9a1312013c79b004d05de2e4911d03de53ec037820081c715bc23440a98ade071204ec759060e05da04ac0a902fe02e404e8095040a067c03280e30387070c15183f7044d070e1f983fd0475038e04e80b9012a08140cf80650386038c15841c38172027404a8205033e01940e181dd05c60a8c11394d522020eba0eec0b9013a02540cf820500ca070c17881df03ba07e20efc2df05c20bf43ed882b05110776a0887db10560ebc01c41c3843e092c12081fb044608fc1439410833f081405f821f077604da0b0c2ad007e0aba04ac0cd08ca027406680b902f6081410f816107760bc408680951dd9058605c820503be02e404e820502c105ee10283bb0072087c05f841d033e05f40b082f12212111c48593b30876111412a882910561f6c0e18237208a3db41ab81f907ee095a0b0c41d043e05841358433105220ac864881903ba11143a7817a83bb088c12584e50481067e00f821f087620a48648424813b033405c82f3013905860b0823b07fa0a8a0bdc7970b021ec40fc409d88ca08140ef814d08e2114c0fc4095812a027209bc0eb01ae3ac2071c41d00120c0c67781f8815302e406682bf04f602a42e780e3081e1c9416e820505fd038e01c8137073a08140ce83bd02f6038c13e8eec81c710746d8882f0f8a20a440e8411042a1c94071813303e6032408c819f0e9e0d7a09bc205029902a613d80cd040a07740a6813704920b9c14b80cf015109260fc8137082e07ae1ce84de826f081416f826304760a8c17d83fb019e04dc0f581ad05e6060420f82a083bb067410281dd05be08ec151838b026e0bd41dc82bb047d0776102814d033a08141ce82f505e20ee4a608325049208d46d8882b0fb620640ee86f705aa05ea0eec78b28261c94170813b03b90bfe0ce82ff05e24c44a1b42dd85960b741949379040a04cc16781dd21ee36c213dc0cd057e09ec19a83cb0746081416743cb8daa0cd44f480ef06161c949bc82ff02660b2c07182dc866b067410283bd040a03bc17a82f10492053419e809d0bc607f40bd818726c6528213dc0cd057e067413d8205066a0ef40ab8f2502760a8c330822684f74e1c392827b074703bc10282ff801206741de82ff01121d842bc906a85ff178c19581fc84f709ec16582dd06520fd49bc820502661e2416740d790d2035c13442f98bc619a2150c1cf019e0a843ab42bfa48205ea15dc08b05f1086610282190545061615d82c0824b10b415f81ff030a049215ec72f26cd0946a9683eb08363a1a119cf53033e3ca2112c6172b5d085e10b83a50746094210bc24b075a0a9201fc009017e00fc1518225044d00fe39980bf001200e4112822307f6085c407880d103620ac01f4217817e002401c82250446085c1fd80d3057a0f2c30c882b10321ccc9ae42258b82254a06bc23305fe035c112423381a6033c11942b3856611dc52b80cf16c911de4348a5688eb4a2c30242bb85460aec2c782de88e310742138180811f023c046825088df3b048d791e28387093421081c288cb4dec05f445387ee00244ba41df854608ec0ef82de85c30b8417342d5870e0fcc2498d6b1f2a3edc41482d5259d111e11f82410446092c2108287a2020a1a222c2e70c1a0b8a170d4d505c110d611180d103f51096969817a8837121474943eb89220faa20cd06520de124473c4413894a481a203c5931dc5100601b845e87ff121c83043f184e6477456d43e987a253721e7c3cf15661e846a243e79eb239540cf8f3087c73d5c0cf8f2e87bb0f741d3839519350f765fa839117d90f567968e51033e3d521e7cab3079e123423f8e88879f39fc2439076879b0dcc3e643c98b2a4ada1dfc6c926e903de4d980f6875f105c4d243518a420d420f4c41d03d10e361d2838c871f0224839438d8bb21d342a1437b890e123482f923320b10c6e01787aa83d704dc5e681ea861b227c9e791e68493070c18d8249061a022c102824d026e0e8417ccf251c9203d417c437590d6033c5a041119caa3af40888ef886cf05142d641a5889a38ec0d28f1c86cb13ec7b843199a7233c40cf8d4c800b0f9c002833e83d70bec09b831881471e74051413586a605fa004c03906a600240f5839f040a0a92004c03906b204d4004802b06ca0e7c27982f5055d0d961cf822686b3081405c4353875600e21a7d3d70f72490a1a1c4b1104101ce14280728683103400690bf03de083406c804302164aca004c009296900a60048028867b00243fc421f8012087a19bc00929bd0cd6004881686530024a3e4325801251a2190c00915590c6e0048a60862f002460a430f80122e62186c00915ad0c0e0048cda85ff002454242fd8012314a173c00916b50b8e0048c7685c3002465742df8012328216ec00917590b3e0048ba4859700245da42c180122be215dc00919950ac60048cbe855f002460f42ad8012323a152c00915c10a8e0048c80853f0024576429d80122a7a14bc00918550a3e0048c4a84f7)) (q (ReplayFast.packedGroup 6 0x38607285e10112038489c8045010601cc28b91d913be4a8c10d873f2276129425183bd0526184c1798ecd1cbe03ee0898fb881cb0224022949f02f50226179808300e60384022846d0a2e19b404480e501f611ac2f181d50b8a15b44a3836909860b1422a84e70aae0d9a07dc0950efe1e740cf40e5808a1c241e0818b1f79022607085e3085e548a022c84701c2020c039851705a644e43b080450bc21f0404a8089093612643bf90050f3a3a8c82790b50c661412022c0e1227205cc04180730a2e10bc07a846705e203940228443298e15cc0bd40e5885e03948e785aa81eb007400881790589038607a82f3010601cc21780e101f604fc0bd85e10b8a46948ec876103fe040c1098853000604bc17880e4825f10bc0ff812f010601cc28b81d5043607bc39f83d9061225a427a84c903be1a3c349810e82f702543bf818c827f527c07dc0e101ea03ec19e40e181ea0bcc04180730a2e10bc008845701be011407093b10f8204fc4ec81b90c5e02e40bd818d8012063207ac2f3010601cc28b842f03664ea402c845701be013425d856d012a1dfc04780b9040a1cfc19b821701ea3d0a0f9c08300e606cc28b87c700b106ce0228058828b0514a434105a8aa2764072409b8dd61a44122408f817208141de408388fa0bcc04d80b503160f04047808308fa080c0d9810522aa0bcc04d83c1031602d420c81f30f3a1dfc04a41f38bc610bc2e2836d0c05020e179809b0782062c23e80b50106023e28c870d0172023c73c41b385e6026c1e0818b0ec206cc28c870d071d06ce179809b08fa02d410181052296062c1e0808381061c2473c837b20c9026e10182e505e60bc4082847d085e05cc0f980fb0bc24ea42e285190666452c00f91b503fe181ca6381b301361e6c38481df1d9e014472f80830442089e52789431489088611083450e4a001c113806117e5089e15486530b8654da110c7e102261cfc23740838106112a0f9c2f3085e4ea405c817b03e5020e1ff808320b5080e21782f9234a02e404a877f05e607ce004818d03d708141dd418d811208aa0c5c18d075a0ea41cb8ae482df102c3cd829081230244039412d89820944039412b81122e02080c227203208ea061c77f012a10b420885cf03aa0d6410a8291276646ec0958043031607cc4c380c303d605bc096871f07be0df41c18243020107ae369870d2a61030e0c58011003a46ec216841103aa167427384e3058a080c061807b00de0f7c3a0843f03bf12f41e7807282570d64208821527661dfc04a842d0ef2077c2ce84cb044248a411881f303d604ac094830504060e0c175810a846310b406f823084431dfc9da809483d707cc208821527661b4c148802d22ca191c27f87070a2e01cc2bf91472ac1077e3698411042a173c0ea83590ef2077c2f1871122f611049cb874083bf0d6420882152766007c2bc9229065644ec0f34159aac201ca078c45100e5038e2ec874d26c9020e248848720b900d6877803480e701cc65c407f884609aa02bc72f00ad01ce53f807f00e6020ca0788db106634cc61a408380fe077c039841d02b22ee461a81eb26ee160400f87b116ce01e457e93b52316248a03fc083177229fc0ac822116ce01e43a381df01c601cc61c841d03a217743108249115e399c414882b15fa317c86690c904b60c544868b050f32177c65380ef01e2057c370866521fa01fc89f856b0a3e33b2124c0731869088653f81df00e610742e187b11869020e0398c3503d6176400f93b5010507ae0ef841d18e220a486481eb1286007a0f5d3b525a2329a0efc0e319a901ce0718cd503be2d9c860815903be2d9c03e840d07f201cc53f802903d602d411089a317be32141d3808b04922e7c2ee8ce70b0d092625683b91c9108860ac81df16ce01f413c41eb883a07ac1108ca706020ec498487250b7651aa110c15903be2d9c03e872d005107ae0398c8683bf0fe420e897d087105ae1d8822080e710740ac816b00f22d9c4088a7f02b205ac03c8b6701c610740ef8bbd25de329c1c3807319de333a0efc0e314fe0fcc2ee8ce7049105ae0718cd507e605ac25a8a7f15520bc42ee8ce715a505ae1f980e3083a05640ef8b011b6220a40f58b67001a152c630816b194d07ae20e81ea83bf076c185815921ba2d9c2e4834081c7038c1fb8b6702b201e41f983f502b24c5c3cd8c1915920eac35240e382b21e6c98b827d03be171c3bc80e3081644cc356841d177229fc61a8ccd0bba095c6738d3301a6539c6538c5f10562d9c180842b101a074ca4240e382b21e6c98b827d01c601e4933935300521c943568c8714fe30d466680d302764d32071c0e3190e2d9c20e839f04aa55a213ec1590b8e1e6c45c85192696007c80c8c8683bf0564144912327860a2c65381df0e9e001c03193172786448c2f081d50b8e1de413e80e9256603042ac428982b20a2414b80eb01c61a1a14bd31702b10a260ac851902b217842e391d6850f1d3400f425782b249043ca825700510a1620e809884f7230c96f4279883a43fc1c2813507560ea4573853115720c045548a1128661884569426b87321d3c3f99365116e1604492425b9aae334212bc07916cd09562de8b6684930bc4630423787aa00a210fc44d0a1e06920eec39518e504e609c83a707420a8a09cc23f073a092a07ac0f5053a) (ReplayFast.packedGroup 6 0x226c35c84d109ae46e47d5406586b202e4032813505e20934187818107e64f2c2ee806c807f3f3c7e081b91fbd005e28d83590a2e005c01f80ed017e0d640ee8028807f146c28b83030a36145c00b809f007e03340fc835901720e140e1944a819b0d6405c823f0476058417880d6807f146c28b83030a3602e401f80d103f100fe04f851b06b2005c05c8517019a058409b81fb007e091a0b0c263007e0ac209bc51b06b2145c00b809f017203340b0839b026d033628d80170a2e033417881f901af00e41ac80b908e2035c41587db03420c0a06bc619029903360fd823f044610740f1409f8a360d6400b80b90a2e00a409c809f026e0bc43828fb5019a3ac445080e7058e0c340c340cd805202e421a808b1c9212ac7d584dd0605027e00b851b06b20f0a00bc51b0172145c12e869705ea033407580d706b2005c3bf809500120d2c04f80291d7604dc37c8705052a09fc75f8ebd1c5a3abc32f8633010e08c411e409f8a36145c17a80cd06b2005c3bf8095001202e41da8136802f0bd428d80b90a2e0bcc00b809e819b0bd428d80b90a2e0d6401c80ed05e6005e00b80cd115e0c0a00bc269055e0a3c18b85bf002d032e10880ca850f0bc41aa8059129907761a9810b87860d8205ec51b078606347d740ad815a427a001c0bd0006042a084c0f11c95000e0018108828b05140ee8be907162f720eed1dd03b909f60038fb10eda3faa13dd19902b509e6019801e84af030412b426b9fbe01cc7e0425984b209aa139cef103e63bda135ce4b1ca606e47264205840a02fa12dc17f00aa18d212cc2591f8a073c7e9425983e601cc7df425789c6133a11bc0ab01ed08c63fd888f042d08ae008845e827b3fa47e681f5036604f47ff422987e60daa110c74d0c59070628d81c083d729a4510873f1e69079e2e480332602007a0ebc56d016a068c3848e52838315b40134035885600d209ed57b1fb503fe44f92cd23cd03de0f581c101ee03fc09e85df08d220f209ec0f701fe012c0588075036a070400f825703cd03fe0e081eb01ee03fc19c879b0bbe1824903870b02fd03fe07b81eb036a07040dd8237076604f403380fe827b06ec0e08237076603dc0f581b5049e03fe00f92070ec2079a07bc13d01ee08ac0f581b5038206ec1c281d701aa146c3cd84070462096407f8221055608dc1d9825b0b2e1714297872504520c8c1978007033e0fbc329804505521054677884f1789096e0dd81c103d603543cd80ff046e0ecc0a9c32d02a503fe0e081eb01aa1e6c050813d01ee06d424d8245003e079c3b083b30e7e03fa110c13d037606d40e081eb0a36101c11880d50f36075c05080a704420ecc11bc73f0a5d088611085df02a5088628d86030b2e14bc11b867705ed04f60f581b5038206ec2f092ef25660ce40378221291e04f42c9815323e20914114852e84ab1b2498041d9850e001a0ebc1d903ae096207fc0ff1fe105fe12a8fea824f3f0c0fa8fdc81ef096c07b817f036a07040939207248e079a12dc0f702fe481c0da81c1024e3fac0f382550096095e112845e824f05fc0938cc284ab3f440dc8fc282ff03dc0f581b5038205fa093c0f703d606d40e0812702ff05fc128d301049f164c36492c50cf905fe3868242824f007c07b822b070a07042ed81b5240e079c3a38761098a07a41d983f3169903de11581eb070a049c00f80d50f3603dc48e8061070a05fc5ae901907662d4a07bc0d50f36007c5af8cc700c2273c64e80f7076631fa093c22b03d606d40e0824f02ba177c1c2832d23b2164c3648747024e1314a1e87d9197a54346634127824e2d7a127c1c1036a07ac2ef822b070a0cb48ec85930d921d1c1278a25093a28ba127c4c5198e50f413d4249898a2912122c5df1da2126c20385628487177c2038525033d08de1dd843106460cbc1f74231aa3a4aec1dd422b80f207aa110c1b503d617840ff842f0fbe4aca10dc885054507ae0f583b3029a00e40f583b3017e07e40c3841d0c19086611f81dba76a076a0f5c1eb0171085e23e868c80e7123c03942138a1601ca101c48d00e507d6245807283e7122403941e5890e01ca0efc48500e5073e24180728373120403941b388fe01ca0d2c49100e5068e3458072825f04bc84840578b76015a0d0d4d50431067e2b783be833b10741a8419987660c6a0c6c19d089105be0b78358800b0f64002418b8c960d0a0bdc1cf03c905e62dc858482e70e9c1ce839117b5051613983f1156d04fe903957b011d04be7bb853d215504ae2ef8474811b023403941259126093c39785bb078a2184987411386ea21a460841058c161002081caf11db103861d585228113038404481a48203071411b40f5878604941e040e5a766451a070c9b106c9023e0fa84c300e502260d081a31c71020e039873b1f9901163a68a888007032402286ad0da6022431680030bc202e404a817b011e05cc1028c670201000e02284f9010601cc28b80e1236a011404484e909f21b5c217800301c2022402284f7010601cc28b842f01ea4ec4a6c817a81c3022402284e909f21b5c369808300e610bc07085730007434c0ff8969020a000c45840e18f3a0024217812b05e6531c1e04089808a13a427c808300e607542f180890d1e11ac0f940898d9e05140cc40458112011407285e101c210bc0ff82f10209))) (q (q (ReplayFast.packedGroup 6 0x3762b9800881b71e6c00440d98bc20022067c5190011033630480088197181c00440c78c0a0022061c603001102fe3008008817b17fc00440bb8bf2002205cc5c90011028e2e38008813b171400440958e9a0062045c61308bd021e534874480fb4c6c004406da62e0022029c4bf02b100ce0469422801f45c42a6400b8306000400b85710f361bdc007800b012e0dfc3ad87592b1e4bbc0ae832d03964ffc1e4810d0b2e16bc050824505ee08440658033058e0b0c8f4865b02b61c94103841501762fdca358c0c806700040c18571039602849ff837f0eb61d6410880c7045a051c182803307d20de2019c09d001600040c194e10066014c0cb4033800215c435f888c8017060c000857100150006019870d000100ce0c18033001215bc0f3930104aa02a40e5806d01da1d6ca7491468067060c01980088003000498e800880030004024c56f001100060c180010092072c036806fa6ea0022024c0090306090a000c1830002099c01cc3b501ed00060c1913f00020f4c364819f038a068401c879d042a11e2000c0010306156c2aa8709011e01240e287a506c613d4033c7e90011019651882491435012611d8d00807300e400480490e7d00e6004879b001201941d980390e7d0196032856f247101962b7818304a101260248066809f10741d58733059a08a4081844f010a1a1404740398b8e4c02019c56f04a100ae4348c3b019e2daa012d05f019a416200cc5d9083a431499f400986b2053401c800903b60062004c009012a00940158095004a16ec33d402b896a0a7a012c0950efe0d640c2800980720d6405f81c3004a0534004847112ea07e2012c02506b202e405f81c303f21074004843310561f6c1788421285a0aba012c2f306b202fc0fc82a308421f7440d81f906b20a8c0a081c3001207c418f82f1035900661ac8019038607e405c800900560a8c1658025084208fc3ec87cf219a098ca3382f1030100ae20e843310561f6c210814c804b0a8c16584210bba1f6486682f32992060200cc039014602e405f80190efe4de4a1b8095001204cca318123069600ac0328025059e0a942ee86a0804b10741f9843710524334a338024805710442e786d317a5009620e83f3086e20b43d7847b06421ccc16694d704ca1f5c0d487730c6e0234043874b042e49fc0b84019803200cc01280a326f204cc80c82cf07120a92012c2cb28da0b0200cc0390386002480c821a801b42241348e988007000c1ac800d000600ac00483c301860d82001c00d0006215c05f4003801a43042e6800303de21bc93580db04a60bda001c00d0bc20f4410095030032037c14580028033003428c8409001a4abc1e885e103fe04a48b2826b06610036006801900fa17240834019801a081405c400d804a0d64012811502a20524298840924d6178414382f701b2006407a85e1004a1024935811502920544298828705ee05a4a8182c700de013c014800d2aba03ec8dc808d0211013e01284090052013c93581150a6205240a883dd078201bc14382f71c92003407d808c809f0d64012c029004a013c05e80dd011a022c07dc5c902a5022e014804f004a02f406e808b085a19141e1818d0e7e03ea06ec06f0bc2032406e842d234a07fc077815f02321f0c23d818d035503761dc8e4902e6051205ec04f004a00a409c80bd077203740458e4910a619b403881fd0bc60cf206ec0bd049607ec11f8241082e0ad404a40bd805204e40278025078602f4724808b0432092a05ec853274e19b2027c025005202e42e4806f01fe004c06e93c3009e51dc10080bd07864ed400f82f705ca227c11340bda7860ee439f80bc81ff02e403785c9004a0a2c1dc800d03c246f410091c303dd003605c8a4b001a0b1c07f4025804a448c014873f078602f60c686fa804b042c88e90bf03c204a48b285e10b9225cc077815f026609c40379123005202f47168e451c960bdc17482e51cae069c3e887d521a21f1408f850709b20cc401289c917c2140460440bd811a02f41e1818d022e3ac2085c0290272448c08540198b920f841ec801903dd07862e485e103c109ae38184fe80df01bc038857d0cda4472037c5e1256607fc03783d129fd09361268fc084d3073c84b424fa0f63a340e7908e849b393c0e78fce848f1cc444a423d9c9607947df423b9bee069470140af815e08ec72581f51ca508ee0d28fc5040609aa118c45d0caa08943e6403f8e1200fa111d0a104063a6a0f1c1f500e63a3a0eec7b70f9906f68d1805a83431c2404741879cba3f340e78fda82c33a5409bd08300e6429a093c709025902069c5808081af0fdc44b40af84d6393a024c3590b8a03b406b85fb0bf204dc024883d024d012605a83b10a9e154403a9251015e405c02483d10f5504de09b813481af0d642e280ed0052035c14184590f4a20f4aa08655079a0f5206bc35901ae17f47fa40d786b2182438480d6826f3fa41018e5c826b3f347f48283107a3ffc0d28e5c824f3f347f481b31fb503b61ac856f03060ecc12781ca81af3fd42fe81271fd501b62c8859300d900fe01f80d71f8a06cc7e940d783ea077c7df40cd839e39e204fcfad1f5606e47d9406da36e1582032c065037a002489180c927860d649a980bf13d21dfc384840301da0bcc1e1949d1f6a3ecc7db8faf0c7e197c34d86e7114a) (ReplayFast.packedGroup 6 0x82446788230f321e5c8718715056d044665e8cdd0ca218842e18795122e1d1c3a68c63195a3234177862c80d3013c53b8a2b15061e545388069151a534433392bd075229640b58a4a80d328ac53b83f700da53cc098404f8a0e02e408881810a0e044406d804f00d2041c01480b7197a084c05c8162809f141c083802900d2044406d80b70246337410980df248232d42ee83ab13ca31b421584290a0e03d40e9804f192a10241788301188e0fd463883810f2207a4885882901de057c3a386e1287a1fac87e85670b4a3daa091c507020e00a41d5849d00d102de2148a7701322a32034c5070222041c014806914ee28f40a393b501b61bbc53880b7151901a628380b900d2036c0638037276a084c66e8cbd0e5a32b2063cbb3050a2f2a034c0b90a0e01a40a380c68223007c28381070052044465e8a77042651b45d980d901f6331c0928d430266045463f4111803e141c0839431005101865e5901900c232540b98cb4820f025c13c40e98dba03a408340f3846607cc1f140e59b0235c40dc80731aea104c67840c784262efa05fc8751eb9024e02581428117014402a810680d303d406f80be80bb08f40d982031c9900c6018805d1caa07947f0403180623f5202fc0cf017603b4024845908b6185c30a8013002a133c296818a80bb3fb405e900680b702ec076845b08b2004c30b8615234200ee267818a806300c4227803b02c2016c05e8ea100e602f4859405b807600c40f1822280771c2401d957b01ea19cc1a491551b0a044402d80c70a8a032c02d80110036062c06784cf22e21854652405b81720274073403b8e1655ec07a853b204e455489f86730062033406590af023e02e480293ed1d42080c8248f751e8e0d6c1a7825d04c21a643268f848063024c01d808b00ba44fc7e3805b006240fc02f4031a27e41346c290a703f656ec8578f7b200a0d6c03487fd100245748fa81f90a7603d42a2924309ea40fc7a58edf208247bc01886310c2608748a3830b0085016e02d8fc681270f1c7e3408b9c22377432580f280bb00ec7408e9b00b7192c11591548077016c7408e9503f2154401d87a507ce07c201dc1f9207e399431c85511c86153c802854501ea341c3428d8509ea38bc89f803b1cda017c03487fd22ba087418587691d3e437c072405b826e3fb40fc805b034a36142a8805d03de3f8202ec7a507cd016e0d2868500ba427402d90e5104e43948258f6f25d60d340498f79200a13bc78d8069037a3b7202dc1a500ba427481f903904de0f1c89f904b0fea3b7407a853b1c0e361404e84e10b5a48f42ab90051ef20d6c0348801100647d43dd924300b63d2478d805501160d2202ec1a51b0a07c40f781fb03f214ec2a78551207e40147ba8f852aea44fc02e863904de41241ad80690ffa20048ae91f5043a490c0b6830b1e8e048c8b241f9a29607e423941fb8092047c8a581f98c2608aa0f8c02900920d320f7c0bb01da13840c5854503cf452c239801d0c3d04de0d28685026e41f405e908c83c312bc41e41db9fd6077c7ee41d78e9a42520e3cef103723bda0d7ce511fd601cc7e141999d3242b4039908882eb05d484c907900e63a2a0bac175037207cc741418b816616b20bace9d039e422a0b2c0e72295056e11c8013117503160ea810903fe01ec049842f018a40d209cce97215607cc84a410f80420402081c1c3001501c612780711cfa06cc74340b1a57e062c02a81cc814b1c2438580cc80e3093c0f2820320e900be07a80c302e212e408187b70ac1002607a8049029a00bc00480ab014a116a017c02f001201c4055829500924b1413e4071805e0024055804902fd00be14c8009809203dc09c80710162043c342800926de002c0e3855f04f900260248685097211ac05380f50186028c2cb80cd012e03dc024827d111a157c89a873f249e071c32b833b0012012407b81c70c9200bca59410f80e202c40e180491fd50286087820f02c900262cc8009033205d40ad4071827201240388075014200040eb817e8163012407b80b1008e071c0d7855f110209f20d7c70b01ee029c024825a8163005c05841398272076c07b8fac8273062c02481db0096424409c8f45035e065c0b884ab2412078209cc0f50092076c0c59091009603dc099869d02721e8c0f0c76f2125076e0258075093602c20ebc5670ce203d415341c38092070638480cc837f192c08241bb85e6293a032d29f00c9068602487030199053e1d981bf0362053c0dd81850f6e04140d041ad9f863f440d98fdc8017002c83d907503be4202005c00b211e06e484d400b836607d48484009801600220d5c1e1001106a63df8008815302a400441a783ae00220cfc1c10011065e33e8008831b152c004415d82ba0022095c12b0011025e04b8008804f009c004417782ee00220c2c19f001106069a5800882e714c40044105820a00220b8c407001105a61e48008822b045400440d581aa0022031c063001101e603c800882c70cb400441598a6e00220a9c533001105362348008828f0cc40044145867200220a0c163001104e61938008806f00dc004407780ee0022094d59f0011047e9f78008823349ac0044117a34a0022085d2ef001104269598008820f447400441038c16002207fc201001103ee8ec800881eb177c00440ed8be6002206fc56d0011)) (q (ReplayFast.packedGroup 6 0xbe01385dd085200040678029002e02342838d03006622b46098c6301a604843e28005105e50ba013ca3d019e000401480b7019e2a0c00c80b9002e036c16d80f102a500660678019004e10a40178001019e02dc014402f95060004014806d14ee29641d5943b1455009e51e8019802e00040678029011a043401380bd1cba0004067810d002e009c05e878d1d8a006400080cf005200140008017016a033c382921f051a0bd4a9588691875009e00b8001019e00a40468e51016a1e3475c86f905020bd416b81128033043400080cf0052005c00c8027011a34ac6948e310082481c03a80131dea1284094402780320434067801700020f1c777802f1d4a039c3c69157004e01cc77b402f802e033c1e38eef1506137477c87011e01006600c810d019e005c41e8e31050609ca00cc019021a033c00b80011d4a3bc4777878d039e38c200cc10d006a043400b8019005e071c7774035819e2a0c00b8eef09ba071c37e8ef8805f000400b92568033005c00080cf0052023408680191c65009e6748ceb002e451c8a5861d04ae04a47194019817a38d2005c2f3078500161d58728800300040138bb3000a009c0178035223232f4017800b003201e400b80d1009e331c06d806d01d63b6a01ac02700f22d7a002c027007210a4000802f003201e458c85d90e9a109c2118b93175200ec5db81250e5e082c15e81331cd62e741c28b89000a00d201dc00b005e01e40008b19013a005c01d4039805e1fb401c403b8da605bc0bd8b9c8073009c03c803d16be009c01f802f007200ea01fc001005e006403c942d163100f6000802f00f200f458c8b8900da2edc989937f11a900f603c8b5f005e176c01d809d005e002c00b806d0da605bc0bd8c168077446466340278016009c017801900f200ec9a1874d012a542c46d937707ee03e44198b4926e608ba01dc02f00f200044538094800300bc000810b0625006601d803d0032118c01c8cc70bb2067201ec0390076331c0008279145e0fdc4368a4e8077250c53b40398016009e06d80d48033002c00b80dd015610f2005c01900161c2c01780010016009c97580cf069a481c3a690ab210e01cc74b402f8002007a013c17f0016033c0008027009608c2013c001003e009c3a68138804f000400580cf00a6089422c400b8016006400080cd004e049c00f80f7007206d414d8761007d009e000957b240e000400c80cd004e023c01d834c8017002c017800103f100be00c803d005d00fe09780ad03be075a01ec0190381002e01e8001003204fc005829900e100f600c8001007a04fc01f803d8092006401e802e8093006400092eb246609f201fc019035900f600c80b0804f006401380a5005f076c7e84027800209e401395652295009e000827902ca1b5c0a687c125d655ec9038f6f038a40ac3e6400181ea01240a68000801303d42b192930ac90006013800903ee0a0c024800103ba1162013c0270e1a01247fa402780120124013802f00e2455481380970012000402480f502e206140a581cb29d20edc92e402f8012009c02488810205009e024808f007a002a004c01701ba05740138009039a072c017855f007e0204047403f81ba005c0e0402f825a12ec02a81be8013005c06e8171019a029c0048463032e060c384802e807b118c004402782ba005c06e8237007a0614013810b007e1edc047870f08c1009e00b80dd004e08dc01e80a925e203340a7817101ea01bc2cb815d02d2068404b805f23d2499202fc05f204a533c13d405f94d22a0c0438fe509b63b0201ec237002e037401381b1007e04b42af803d0be21cfc3e6403d82ba005c11b80dd007e023c096855f007a0da48dc87cc807b08dc00b815d01ba060c01f808f240204b42af803d02fa0e1404b87cd0dbe46e403294cf204900fe00b81c280771c0c0334019807e03740248019023e07ec8a5957b03ce02bc30e801b01ca03b405d80cf0075006602f80db017a006202fc08301ba01ac6cb805e80d70374035952903ee06a400c406b81ba027403580d6810700fc06e808300bb0174126403f809200fc20980cf03c2020e05e80dd0e16020a01fc0bf007e01240ec403f81ba01249468225231e00fa05fc049082603ec0db8049003e02fc00340fb80920374112918f0279035e067801981ae01240038761021618b40838019198e2ecc88c8b5e803300649bb83f716e9035e0248220815f037402481fb2af602ba035c0fd0195015e5ba8b6b124e1b4458d404f8056036c0278b5f198e32f40888405176601ac014810b193a1d3c02b872f25c2330c46188472756315c07794e3057230b417a8bf680d700ac06d804f110d00ae0158a77197a084c06a8029005601a453b8cbd0426480c0358cc6805701a40158663005100ae03483f7083a00ac28380d701f62efc0858cad01aa04d43a7839303ea1dd207dc0d50425035e51e80d9021629c4065874f0726028c4918a8c80d7013c036819f003e17645058cbd02f201aa034c02b009e2c6c0b380d900d203ec5ba4069a31a2d7a015c04f00d200ac0b3892716d62d7c06b86d116e9035e036819f01ae02545b8402b80d2013c091806d00560472091c0690223048c65e8cdd022253441d58028824710a40919149198d048e2e084290bba0744202950d0b3e0c7437987d90fc61abc26a86b311aa) (q (ReplayFast.packedGroup 6 0x2740c08009000b0034002801f1416003a006c0f50017001c00180cb1fd202740154005800a002c0038003163628ac2ee801101be02340098b7525ea2d5c006809d030100360028b750e5e28ac58d80070006000403480570019004e001800701460602008c00528da2dc2007cbb328da330a004c0011556001454d8029000e2c2488c8521161a0d7445c8ade800b0014000802900c62c340038003028e2aac214863b15e90016004841d0756001c00181470172060400f80e30e4a499c00240098172000c0038181003e051c0008008801b3a4485280b506221cfc13a87291e31002e00380030199001e06d8001001a001c0088b0d19c251b4030800a800f004400180f5001a036c0008b0d0756107400989db001e2dd405c8037018600545e593b5196a1d3c00387b70aa642bc0ff810907a2046403e896d009a041402e40158bba279454640138006004406d800d083a000458689db16ea02e401b83ab00262f2c92085dd196a005400b8437221607a4414882f0dc21d1c86682f3100e243460680ef0122068c87e823504ed005e06d83f505e2311a00ac0b902be06240c887910db60b42009c00301ea02e40618037000201643908015011656ec02e4011a31a0032007cad5013231b2006c0db000600046638af5001a2d7c05c8a77001e0454204813302321cbc092807f0192007c64e8037276a02345d980110e520b62008c00d16be003c06d8cc7022a04cc092801f0e5e000457a807f193a4ed45d98a77000602e401b808d01ea030c13a81a717ed003e0068b5f0172000457a80db198e000c63f800f0e62330c004838d039203640af872118ad003e6638c7f0e620e9401b873f0b7604ec7f2824703ea063a006c00115ea036c431400b900a282c1fc8b7480132bd4a368bb2800b0eaca36888507f22f2a001c003017a005c385800d001602140ba800501b2075406780010af6116402d93b50f6e07fc002842f02121f7c00680170002033c014800b011a036400380450ad6116c2d18008801b000c05d80b3000a036400b95bb018900260018001002e15ec05d80b30016021400281d5206a0962001c017019e0014005800300121c34042819901b205140008029011a2a0c048808522be1d8c22d81f70f4a54a452c80132a0a00c435b81bb28b1002600b80cf00160214383800905060032001c00501b2051400180170002033c014800b011a055c0f54003800a01dc0018005002e000406780290016023404280bd004203840088109022e56ec216800e8023000c00280170002033c014800b011a038401080bd0166021400c81ab2b76004200cc0b901b200040a0818d018a003e1de80248007001405c80cf002e000408a814902a222ec00c857b001e06ac00282f50005003e05980b903aa0834007401980ee001200ac177008e1ef4ac581088017005c000870b001602d490f828d05e6222c00a8001002e001406c81fd022e03fc3de83db085a0cfc1498fb0802b001406c8001002e024c0fe811701fe56ec3de83db085a0cfc149809e80171c3472e4009800a005c813849f0211001601a8005002a006400b80270002005c2bd80bd0166365c09440058002002c0028009002a006406780170e16096425080132add002e0028001002e15ec00580bd002a0064008c70b02e9002e0e980bb01da02cc06780170002451c094861d0942095c0ad400580120014000801d0022010c0aa801b0176033c20482f128ed002600a8019000a00040678029002e00d405e80ed01760024005821f0632062c016801b0d4e061c000913f215e01ec011402d806a03b400480170176006400080cf0052002c18c818b043e00148a6802f227e42bc9478023a1fa527a005c035002e00ca004c001006a005c2bd8527234200142d180350166169c0008017003200542bd81290a8e149c12c86fd0072008c00480cf0052087c1e083c30592002c016403981361a5405040238a5215ea005c00b0b4e168c01a80bb0166001400b826d0e5600ba005c00b000a033c17880ea801700d405d80ed0166002400c80050002033c01481d301d207b408a801b004603042d680390016087a01cc549032900260048035802a006400b870b035d002600b8009006756ec017c0150032005c013c70b04b1002600494cf002a00640028001019e00a400b821f004e1c2c37c90fd227e0962013c0050002527a004d4cf002600640028001002e00242bd80bb01da000406780290a8e154c10f83190316133c35386250c3a1aa43af842b06e20bb2004c015003200040678029002e009c0048089118200ba004c011002a0064000800906e647f2004c017001250ac017c70b00a5009e00c8001019e043a010c0cf002e056200ac017019e116c00c8001004e005c067915f0052004402a8051002a02f405d93e308b20b6c30991470042016c0798e5c80430f941eb88491b160d1c534401580aa004400a8001019e00a400b8101033600840c983730e1a0f1c0954027819e005c1414019800a000400b82f30169001600280270002033c0148bb3177e005c04685071a3a20bc3e280c7024201b40698b8a800b10a40138001019e00a400b808d0032141c017840d000a046c0648118800b01b4000802901f21ca412f899518c616fc00288291056432486890d7281e1a242c1858a800b1ca41fc8005086d) (ReplayFast.packedGroup 0 0x203640054001800e000c00080050052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31808 : (runProg 6 (evenMask 217) (s31808,get4 s31808 0) p31808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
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
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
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
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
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
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h42 h44 h60 h63 h64 h72 h80 h88 h96 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R (R Z7479 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z774 u80 80),(R (R Z4643 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1508 29),Z5377,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2482,Z6624,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z130 65),Z3763,(R Z7748 u44 44),(R u65 Z130 65)⟩,⟨(R u88 Z1021 88),(R Z4866 u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1821,(R Z5603 u96 96),Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z6843,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4088,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1281 93),Z5019,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,(R Z6002 u44 44),Z1974,Z1974⟩,⟨(R u120 Z2880 120),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z547,(R (R Z4338 u39 39) u103 103),Z547,Z547⟩,⟨Z1411,Z5203,Z1411,Z1411⟩,⟨(R u45 Z2297 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7401 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,Z7513,(R u65 Z27 65)⟩,⟨Z920,(R Z4755 u72 72),Z920,Z920⟩,⟨(R u29 Z1565 29),Z5441,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),Z6692,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z176,Z3817,Z7803,Z176⟩,⟨(R u29 Z1044 29),Z4919,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1851,(R Z5658 u96 96),Z1851,Z1851⟩,⟨(R u49 Z2694 49),(R Z6877 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4146 u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1335,Z5071,Z1335,Z1335⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6084,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u113 Z2933 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z568,(R Z4426 u96 96),Z568,Z568⟩,⟨Z1427,Z5238,Z1427,Z1427⟩,⟨(R u109 Z2321 109),Z6368,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3318,(R (R Z7418 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,Z7552,(R u1 Z44 1)⟩,⟨Z967,(R Z4782 u72 72),Z967,Z967⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5479,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6772 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1122 88),Z4952,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1869,(R Z5723 u96 96),Z1869,Z1869⟩,⟨(R Z2760 u56 56),(R (R Z6943 u16 16) u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u42 Z478 42),Z4198,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1355,Z5106,Z1355,Z1355⟩,⟨(R Z2211 u44 44),Z6192,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7241 u44 44),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z611,(R (R Z4484 u39 39) u103 103),Z611,Z611⟩,⟨(R (R Z1464 u96 96) u124 124),Z5279,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u45 Z2338 45),Z6496,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3385,(R (R Z7445 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,Z7706,(R u1 Z92 1)⟩,⟨Z992,(R Z4821 u72 72),Z992,Z992⟩,⟨(R Z1763 u106 106),Z5549,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2578 49),Z6795,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z292,(R Z4001 u72 72),Z292,Z292⟩,⟨(R u88 Z1178 88),Z4986,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1951,(R (R Z5826 u39 39) u103 103),Z1951,Z1951⟩,⟨Z2787,(R (R Z7038 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z518,Z4266,Z518,Z518⟩,⟨Z1384,(R Z5143 u96 96),Z1384,Z1384⟩,⟨Z2236,Z6284,Z2236,Z2236⟩,⟨(R (R Z3048 u124 124) u127 127),Z7309,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4559 u39 39) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1492 93),Z5343,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),Z6560,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3456,(R (R Z7463 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3525,(R (R Z7484 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4734 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1532 93),Z5388,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2486 u80 80),(R Z6640 u44 44),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z152,Z3769,(R (R Z7753 u44 44) u64 64),Z152⟩,⟨Z1025,(R (R (R Z4877 u39 39) u72 72) u103 103),Z1025,Z1025⟩,⟨Z1828,Z5612,Z1828,Z1828⟩,⟨(R u60 Z2643 60),Z6850,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4099,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1299 93),(R (R Z5030 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,Z6016,Z2041,Z2041⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7086,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z554,Z4362,Z554,Z554⟩,⟨Z1415,(R Z5211 u96 96),Z1415,Z1415⟩,⟨(R u45 Z2303 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3205,(R (R Z7405 u16 16) u80 80),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,Z7522,(R u65 Z31 65)⟩,⟨Z927,(R Z4759 u72 72),Z927,Z927⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5446 u39 39) u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2517 113),(R Z6708 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z183,Z3823,(R Z7820 u44 44),Z183⟩,⟨(R u93 Z1077 93),Z4927,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1855,Z5666,Z1855,Z1855⟩,⟨(R u113 Z2726 113),Z6903,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4158 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z5083,Z1343,Z1343⟩,⟨(R u109 Z2122 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 (R u42 Z2949 42) 60),(R (R Z7193 u16 16) u80 80),(R u60 (R u42 Z2949 42) 60),(R u60 (R u42 Z2949 42) 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4434,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u60 Z1431 60),(R Z5247 u96 96),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2325 109),Z6396,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,Z7607,(R u65 Z64 65)⟩,⟨Z971,(R Z4790 u72 72),Z971,Z971⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5494,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,⟨(R u88 Z1134 88),Z4956,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1905 109),(R Z5738 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,Z6949,Z2768,Z2768⟩⟩,⟨⟨Z491,(R Z4210 u96 96),Z491,Z491⟩,⟨Z1359,Z5113,Z1359,Z1359⟩,⟨Z2219,Z6228,Z2219,Z2219⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7273 u44 44),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z615,Z4494,Z615,Z615⟩,⟨(R u29 Z1473 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),Z6512,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3413,(R (R Z7450 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R Z7715 u44 44),(R u1 Z102 1)⟩,⟨Z999,(R Z4836 u72 72),Z999,Z999⟩,⟨Z1789,(R (R Z5560 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2588 49),Z6809,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4018 u39 39) u72 72) u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u88 Z1184 88),(R (R Z4994 u39 39) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1960,Z5958,Z1960,Z1960⟩,⟨(R u120 Z2817 120),(R (R Z7068 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z534,Z4278,Z534,Z534⟩,⟨Z1391,Z5152,Z1391,Z1391⟩,⟨Z2240,(R (R Z6300 u16 16) u80 80),Z2240,Z2240⟩,⟨(R u60 Z3054 60),Z7314,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z715,(R (R Z4590 u39 39) u103 103),Z715,Z715⟩,⟨(R u93 Z1496 93),(R Z5352 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6576 u44 44),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3463,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4741 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1536 93),Z5422,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),Z6656,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z161,Z3794,(R Z7776 u44 44),Z161⟩,⟨Z1029,Z4904,Z1029,Z1029⟩,⟨Z1837,(R (R Z5626 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u120 Z2661 120),(R Z6862 u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z354,Z4115,Z354,Z354⟩,⟨Z1321,Z5049,Z1321,Z1321⟩,⟨(R (R Z2051 u39 39) u56 56),Z6036,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2893,Z7093,Z2893,Z2893⟩⟩,⟨⟨Z558,(R Z4378 u96 96),Z558,Z558⟩,⟨Z1419,Z5223,Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,(R (R Z7409 u16 16) u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R Z7532 u44 44),(R u1 Z36 1)⟩,⟨Z933,(R Z4768 u72 72),Z933,Z933⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5462 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2522,(R (R Z6733 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z190 u72 72),Z3841,(R (R Z7831 u44 44) u64 64),(R Z190 u72 72)⟩,⟨Z1091,Z4937,Z1091,Z1091⟩,⟨Z1860,(R (R Z5681 u39 39) u103 103),Z1860,Z1860⟩,⟨Z2744,(R (R Z6935 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,⟨Z1347,Z5090,Z1347,Z1347⟩,⟨(R (R u42 Z2157 42) u44 44),Z6136,(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨(R u60 Z2959 60),(R (R Z7197 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z594,Z4450,Z594,Z594⟩,⟨Z1441,(R Z5259 u96 96),Z1441,Z1441⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6420,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3337,(R (R (R Z7437 u16 16) u44 44) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,Z7688,(R u65 Z68 65)⟩,⟨Z982,(R Z4799 u72 72),Z982,Z982⟩,⟨(R u42 Z1723 42),(R (R Z5524 u39 39) u103 103),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2554 113),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z262,Z3880,Z262,Z262⟩,⟨Z1146,Z4964,Z1146,Z1146⟩,⟨Z1924,(R (R Z5762 u39 39) u103 103),Z1924,Z1924⟩,⟨(R u120 Z2773 120),Z6954,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z502,(R (R Z4223 u39 39) u103 103),Z502,Z502⟩,⟨Z1369,Z5122,Z1369,Z1369⟩,⟨Z2224,Z6244,Z2224,Z2224⟩,⟨(R u60 Z3009 60),(R (R Z7296 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4522 u39 39) u96 96) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),(R Z5316 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,Z6528,Z2382,Z2382⟩,⟨Z3433,(R (R (R Z7454 u16 16) u44 44) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R Z7731 u64 64),(R u65 Z116 65)⟩,⟨Z1009,(R (R (R Z4841 u39 39) u72 72) u103 103),Z1009,Z1009⟩,⟨Z1811,Z5579,Z1811,Z1811⟩,⟨(R u113 Z2603 113),Z6830,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z302,Z4050,Z302,Z302⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z5002 u96 96),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1966,(R (R Z5970 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R Z7073 u16 16) u80 80),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z538,Z4294,Z538,Z538⟩,⟨Z1395,(R (R Z5166 u39 39) u103 103),Z1395,Z1395⟩,⟨Z2277,(R (R Z6310 u16 16) u80 80),Z2277,Z2277⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7346 u44 44),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4603,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1500,Z5358,Z1500,Z1500⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6592,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3488,(R (R (R Z7471 u16 16) u44 44) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R Z7494 u44 44),(R u65 Z23 65)⟩,⟨Z901,(R Z4751 u72 72),Z901,Z901⟩,⟨(R u29 Z1555 29),Z5433,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R Z6672 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z165,Z3810,(R Z7786 u64 64),Z165⟩,⟨(R u88 Z1034 88),(R Z4910 u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1847,(R Z5653 u96 96),Z1847,Z1847⟩,⟨(R Z2678 u124 124),(R (R Z6868 u44 44) u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4131,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1328,(R Z5062 u96 96),Z1328,Z1328⟩,⟨(R u120 Z2070 120),Z6068,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2916 u61 61),(R Z7151 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z562,(R (R Z4392 u39 39) u103 103),Z562,Z562⟩,⟨(R u60 Z1423 60),Z5230,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2317 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7414 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R Z7547 u44 44),(R u1 Z40 1)⟩,⟨Z958,(R (R Z4773 u72 72) u96 96),Z958,Z958⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5471,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6757 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3860,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1113,Z4942,Z1113,Z1113⟩,⟨Z1865,(R (R (R Z5709 u39 39) u96 96) u103 103),Z1865,Z1865⟩,⟨(R Z2755 u56 56),(R (R (R Z6939 u16 16) u44 44) u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u42 Z472 42),Z4183,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1351,Z5096,Z1351,Z1351⟩,⟨(R (R u42 Z2162 42) u44 44),(R (R Z6174 u16 16) u80 80),(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨Z2990,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z601,Z4464,Z601,Z601⟩,⟨(R Z1460 u96 96),(R (R Z5269 u39 39) u103 103),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6436,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3355,(R (R Z7441 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3691,(R Z7696 u64 64),Z88⟩,⟨Z986,(R (R (R Z4805 u39 39) u72 72) u103 103),Z986,Z986⟩,⟨(R Z1759 u106 106),(R Z5536 u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2558 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z281,Z3885,Z281,Z281⟩,⟨(R Z1169 u24 24),Z4979,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1937,(R (R Z5790 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2777,(R Z6991 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R Z509 u106 106),Z4247,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1378,Z5132,Z1378,Z1378⟩,⟨Z2231,Z6264,Z2231,Z2231⟩,⟨Z3041,(R (R Z7302 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4534 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),Z5335,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6544 u44 44),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3451,(R (R Z7459 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R Z7740 u64 64),(R u65 Z126 65)⟩,⟨(R u88 Z1016 88),(R (R Z4854 u72 72) u96 96),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1815,Z5596,Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R Z6838 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z308,Z4074,Z308,Z308⟩,⟨Z1254,(R Z5007 u96 96),Z1254,Z1254⟩,⟨Z1970,Z5988,Z1970,Z1970⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z7077 u16 16) u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z543,Z4318,Z543,Z543⟩,⟨Z1407,Z5194,Z1407,Z1407⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6318 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7378 u44 44),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4630 u39 39) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1504 29),(R Z5368 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2472,(R Z6604 u44 44),Z2472,Z2472⟩,⟨Z3495,(R (R Z7475 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R (R Z7480 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z776,(R (R Z4644 u39 39) u103 103),Z776,Z776⟩,⟨(R u29 Z1509 29),Z5380,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2483 u80 80),(R Z6630 u44 44),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z139,Z3764,(R Z7749 u44 44),Z139⟩,⟨(R u88 Z1022 88),(R (R (R Z4868 u39 39) u72 72) u103 103),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1822,(R Z5606 u96 96),Z1822,Z1822⟩,⟨Z2626,(R Z6847 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z340,(R (R Z4090 u39 39) u103 103),Z340,Z340⟩,⟨(R u93 Z1286 93),(R (R Z5021 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,(R Z6004 u44 44),Z1975,Z1975⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7082,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z548,Z4346,Z548,Z548⟩,⟨Z1412,Z5208,Z1412,Z1412⟩,⟨(R u45 Z2298 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7402 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R Z7515 u44 44),(R u65 Z28 65)⟩,⟨Z923,(R Z4756 u72 72),Z923,Z923⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5443 u96 96),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2514 113),Z6696,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z177,Z3818,(R Z7807 u64 64),Z177⟩,⟨Z1065,Z4922,Z1065,Z1065⟩,⟨Z1852,(R Z5661 u96 96),Z1852,Z1852⟩,⟨(R u113 Z2713 113),(R Z6883 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,Z4154,Z406,Z406⟩,⟨Z1337,Z5073,Z1337,Z1337⟩,⟨(R u45 (R u42 Z2089 42) 45),Z6092,(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨Z2942,(R (R Z7189 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z573,Z4429,Z573,Z573⟩,⟨(R u60 Z1428 60),(R (R Z5239 u39 39) u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2322 109),Z6384,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,(R (R Z7419 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,Z7582,(R u1 Z45 1)⟩,⟨Z968,(R Z4787 u72 72),Z968,Z968⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5482 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),Z6774,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1124 88),Z4953,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1870,(R (R (R Z5726 u39 39) u96 96) u103 103),Z1870,Z1870⟩,⟨(R u120 Z2762 120),(R (R Z6944 u16 16) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z480,Z4202,Z480,Z480⟩,⟨Z1356,(R (R Z5107 u39 39) u103 103),Z1356,Z1356⟩,⟨(R Z2212 u44 44),(R Z6208 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2997 u106 106),Z7245,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z612 u80 80),Z4490,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1465 u96 96) u124 124),Z5280,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u45 Z2339 45),Z6500,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3394,(R (R (R Z7446 u16 16) u44 44) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3713,Z7709,(R u1 Z99 1)⟩,⟨Z993,(R (R Z4827 u72 72) u96 96),Z993,Z993⟩,⟨Z1765,(R (R Z5551 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z6800,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z293,(R Z4012 u72 72),Z293,Z293⟩,⟨(R u88 Z1179 88),Z4989,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1954,(R (R Z5830 u39 39) u103 103),Z1954,Z1954⟩,⟨(R u63 Z2802 63),Z7039,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z519,(R Z4270 u96 96),Z519,Z519⟩,⟨Z1385,(R Z5146 u96 96),Z1385,Z1385⟩,⟨Z2237,Z6288,Z2237,Z2237⟩,⟨(R Z3049 u124 124),Z7310,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4560 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5344 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z6564,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3458,(R (R Z7464 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3527,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4735 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1533 93),(R (R Z5392 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2487 u80 80),(R Z6644 u44 44),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z158,Z3773,(R Z7758 u64 64),Z158⟩,⟨(R u88 Z1026 88),(R (R (R Z4878 u39 39) u72 72) u103 103),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1830,Z5615,Z1830,Z1830⟩,⟨(R u60 Z2648 60),(R Z6855 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4102,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1307,(R (R Z5031 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2043,Z6020,Z2043,Z2043⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z7088 u44 44),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z555,Z4363,Z555,Z555⟩,⟨Z1416,(R (R Z5214 u39 39) u103 103),Z1416,Z1416⟩,⟨(R u45 Z2305 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3206,(R (R Z7406 u16 16) u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R Z7524 u44 44),(R u65 Z32 65)⟩,⟨Z930,(R (R (R Z4760 u39 39) u72 72) u103 103),Z930,Z930⟩,⟨(R u93 Z1590 93),Z5449,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R Z6712 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z187,Z3824,(R Z7821 u44 44),Z187⟩,⟨(R u93 Z1082 93),(R (R Z4929 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1857,Z5667,Z1857,Z1857⟩,⟨Z2731,Z6914,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4159 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,Z5086,Z1344,Z1344⟩,⟨(R u109 Z2128 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u42 Z2952 42),(R (R Z7194 u16 16) u80 80),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4438 u39 39) u103 103),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u60 Z1432 60),Z5248,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2326 109),Z6408,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3327,(R (R Z7434 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R Z7613 u44 44),(R u65 Z65 65)⟩,⟨Z979,(R (R (R Z4791 u39 39) u72 72) u103 103),Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5501,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z255,Z3877,Z255,Z255⟩,⟨(R u88 Z1135 88),(R (R Z4958 u39 39) u103 103),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z1906 109),(R Z5745 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,Z6950,Z2769,Z2769⟩⟩,⟨⟨Z496,Z4214,Z496,Z496⟩,⟨Z1360,Z5117,Z1360,Z1360⟩,⟨Z2220,(R Z6232 u64 64),Z2220,Z2220⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7278,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z616 u80 80),Z4507,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z5290 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2363 109),Z6516,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3422,(R (R Z7451 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,(R Z7716 u44 44),(R u1 Z103 1)⟩,⟨Z1003,(R (R Z4838 u72 72) u96 96),Z1003,Z1003⟩,⟨Z1799,(R (R Z5561 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u49 Z2589 49),Z6812,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4020 u39 39) u72 72) u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1186,Z4996,Z1186,Z1186⟩,⟨Z1961,Z5960,Z1961,Z1961⟩,⟨(R u120 Z2820 120),(R (R Z7069 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z535,(R (R Z4282 u39 39) u103 103),Z535,Z535⟩,⟨Z1392,(R (R Z5157 u39 39) u103 103),Z1392,Z1392⟩,⟨Z2241,(R (R Z6305 u16 16) u80 80),Z2241,Z2241⟩,⟨(R u60 Z3056 60),Z7318,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4591 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1497 93),Z5353,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6580,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3464,(R (R (R Z7468 u16 16) u44 44) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,Z7490,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4743 u39 39) u72 72) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1552 u96 96),(R (R Z5423 u39 39) u103 103),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u113 Z2506 113),Z6660,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z162,Z3795,(R Z7779 u44 44),Z162⟩,⟨Z1031,Z4906,Z1031,Z1031⟩,⟨(R Z1842 u44 44),(R (R Z5627 u39 39) u103 103),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 Z2666 120),(R Z6863 u44 44),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z357,Z4122,Z357,Z357⟩,⟨Z1322,Z5058,Z1322,Z1322⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z6042 u16 16) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u49 Z2895 49),(R Z7130 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z559,Z4386,Z559,Z559⟩,⟨(R u60 Z1420 60),(R Z5224 u96 96),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2314 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u63 Z3229 63),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,Z7533,(R u1 Z37 1)⟩,⟨Z934,(R Z4769 u72 72),Z934,Z934⟩,⟨(R (R Z1627 u16 16) u24 24),Z5464,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2523 49),(R Z6741 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z191,Z3854,(R Z7836 u64 64),Z191⟩,⟨Z1095,Z4939,Z1095,Z1095⟩,⟨Z1862,(R (R Z5682 u39 39) u103 103),Z1862,Z1862⟩,⟨Z2751,(R (R Z6936 u16 16) u80 80),Z2751,Z2751⟩⟩,⟨⟨Z459,Z4168,Z459,Z459⟩,⟨Z1348,(R Z5091 u96 96),Z1348,Z1348⟩,⟨(R (R u42 Z2158 42) u44 44),Z6140,(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨(R u60 (R u42 Z2962 42) 60),(R (R Z7198 u16 16) u80 80),(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩,⟨⟨Z595,Z4452,Z595,Z595⟩,⟨Z1442,(R (R (R Z5260 u39 39) u96 96) u103 103),Z1442,Z1442⟩,⟨(R u45 Z2331 45),(R Z6424 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,(R (R Z7438 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R Z7690 u44 44),(R u65 Z69 65)⟩,⟨Z983,(R Z4801 u72 72),Z983,Z983⟩,⟨Z1735,Z5527,Z1735,Z1735⟩,⟨(R u113 Z2555 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z263,Z3881,Z263,Z263⟩,⟨Z1148,Z4969,Z1148,Z1148⟩,⟨Z1925,(R (R Z5763 u39 39) u103 103),Z1925,Z1925⟩,⟨(R u120 Z2774 120),Z6955,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z506,(R (R Z4224 u39 39) u103 103),Z506,Z506⟩,⟨Z1370,Z5125,Z1370,Z1370⟩,⟨Z2225,Z6252,Z2225,Z2225⟩,⟨(R u63 Z3011 63),(R (R Z7298 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4523 u39 39) u96 96) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),Z5317,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R Z6532 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3434,(R (R Z7455 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,(R Z7732 u64 64),(R u65 Z117 65)⟩,⟨(R Z1010 u24 24),(R Z4844 u72 72),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1812 u103 103),(R Z5587 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),Z6831,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z303,Z4051,Z303,Z303⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z5003 u96 96),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1967,(R (R Z5972 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z7074 u16 16) u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z539,Z4296,Z539,Z539⟩,⟨Z1396,(R (R Z5167 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2286,(R (R Z6312 u16 16) u80 80),Z2286,Z2286⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7370 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z722,Z4615,Z722,Z722⟩,⟨(R u29 Z1501 29),Z5361,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2466,Z6596,Z2466,Z2466⟩,⟨Z3489,(R (R (R Z7472 u16 16) u44 44) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,Z7495,(R u65 Z24 65)⟩,⟨Z906,(R Z4752 u72 72),Z906,Z906⟩,⟨(R u29 Z1556 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),Z6676,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z166,Z3811,(R Z7797 u44 44),Z166⟩,⟨Z1035,(R (R Z4913 u39 39) u103 103),Z1035,Z1035⟩,⟨Z1848,(R Z5654 u96 96),Z1848,Z1848⟩,⟨(R u49 Z2682 49),Z6869,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z375 u16 16),Z4134,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1329,(R (R Z5065 u39 39) u103 103),Z1329,Z1329⟩,⟨(R u120 Z2073 120),(R Z6074 u44 44),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2921 113),(R Z7153 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z563,Z4402,Z563,Z563⟩,⟨Z1424,Z5233,Z1424,Z1424⟩,⟨(R u109 Z2318 109),Z6352,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u120 Z3304 120),(R (R Z7415 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R Z7548 u44 44),(R u1 Z41 1)⟩,⟨Z959,(R Z4775 u72 72),Z959,Z959⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5473 u39 39) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1114,Z4946,Z1114,Z1114⟩,⟨Z1866,(R Z5712 u96 96),Z1866,Z1866⟩,⟨(R Z2756 u56 56),(R (R Z6940 u16 16) u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u42 Z475 42),Z4184,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1352,Z5097,Z1352,Z1352⟩,⟨Z2189,(R (R Z6176 u16 16) u80 80),Z2189,Z2189⟩,⟨(R (R Z2993 u106 106) u124 124),Z7205,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z605,(R Z4470 u96 96),Z605,Z605⟩,⟨(R (R Z1461 u96 96) u124 124),Z5272,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z6440,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3357,(R (R Z7442 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3694,Z7697,(R u1 Z89 1)⟩,⟨Z988,(R Z4808 u72 72),Z988,Z988⟩,⟨(R Z1760 u106 106),(R Z5537 u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2574,(R (R Z6791 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z282,Z3886,Z282,Z282⟩,⟨(R Z1172 u24 24),(R Z4980 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1940,(R (R Z5791 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2778,(R Z7015 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R Z510 u106 106),Z4254,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1380,Z5133,Z1380,Z1380⟩,⟨Z2232,(R Z6268 u44 44),Z2232,Z2232⟩,⟨Z3045,(R (R Z7305 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z671,(R Z4535 u96 96),Z671,Z671⟩,⟨(R u93 Z1489 93),Z5340,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),Z6548,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3452,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R Z7741 u44 44),(R u65 Z127 65)⟩,⟨Z1017,(R (R Z4857 u72 72) u96 96),Z1017,Z1017⟩,⟨(R Z1817 u103 103),(R Z5598 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),Z6839,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z314,(R Z4078 u96 96),Z314,Z314⟩,⟨(R u29 Z1255 29),(R Z5010 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,Z5992,Z1971,Z1971⟩,⟨(R u120 Z2877 120),(R (R Z7078 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z544,Z4322,Z544,Z544⟩,⟨Z1408,Z5196,Z1408,Z1408⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6320 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7383,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4631 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5371 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2473,Z6608,Z2473,Z2473⟩,⟨Z3498,(R (R Z7476 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R (R Z7481 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4687,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1510 29),(R (R Z5382 u39 39) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2484 u80 80),(R Z6632 u44 44),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z141,Z3765,(R Z7750 u44 44),Z141⟩,⟨Z1023,(R Z4871 u72 72),Z1023,Z1023⟩,⟨Z1824,Z5608,Z1824,Z1824⟩,⟨Z2628,Z6848,Z2628,Z2628⟩⟩,⟨⟨Z343,(R (R Z4092 u39 39) u103 103),Z343,Z343⟩,⟨(R u93 Z1292 93),Z5024,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,Z6008,Z1976,Z1976⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7084,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z550,Z4350,Z550,Z550⟩,⟨Z1413,Z5209,Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3183 u61 61),(R (R Z7403 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,Z7516,(R u65 Z29 65)⟩,⟨Z924,(R (R Z4757 u72 72) u96 96),Z924,Z924⟩,⟨(R u29 Z1567 29),Z5444,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z6704,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z181,Z3820,(R Z7816 u64 64),Z181⟩,⟨(R u93 Z1070 93),Z4925,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,Z5663,Z1853,Z1853⟩,⟨(R u113 Z2714 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4155,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,Z5076,Z1341,Z1341⟩,⟨(R u45 Z2095 45),Z6096,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2946,(R (R Z7191 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z579,Z4430,Z579,Z579⟩,⟨(R u60 Z1429 60),Z5242,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2323 109),Z6388,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,(R (R Z7420 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,Z7586,(R u65 Z62 65)⟩,⟨Z969,(R (R Z4788 u72 72) u96 96),Z969,Z969⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5483 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1132 88),Z4954,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1871,(R (R (R Z5727 u39 39) u96 96) u103 103),Z1871,Z1871⟩,⟨(R u120 Z2763 120),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z486,Z4206,Z486,Z486⟩,⟨Z1357,Z5109,Z1357,Z1357⟩,⟨Z2217,Z6216,Z2217,Z2217⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7258 u44 44),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4491,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1468 29),Z5283,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),Z6504,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3395,(R (R Z7447 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R Z7711 u64 64),(R u1 Z100 1)⟩,⟨Z997,(R (R (R Z4830 u39 39) u72 72) u103 103),Z997,Z997⟩,⟨(R Z1786 u39 39),Z5553,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2586 49),Z6801,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4014 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u88 Z1180 88),(R Z4991 u96 96),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1956,Z5874,Z1956,Z1956⟩,⟨(R u63 Z2805 63),(R (R Z7053 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z522,Z4274,Z522,Z522⟩,⟨Z1388,Z5148,Z1388,Z1388⟩,⟨Z2238,(R (R Z6294 u16 16) u80 80),Z2238,Z2238⟩,⟨(R (R Z3050 u124 124) u127 127),Z7311,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z696,Z4582,Z696,Z696⟩,⟨(R u93 Z1494 93),Z5347,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,(R Z6568 u64 64),Z2435,Z2435⟩,⟨Z3460,(R (R Z7465 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3528,(R (R Z7486 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4736 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z5395 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),(R Z6648 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z159,Z3774,(R Z7762 u64 64),Z159⟩,⟨(R u88 Z1027 88),(R (R (R Z4881 u39 39) u72 72) u103 103),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1831,(R (R Z5617 u39 39) u103 103),Z1831,Z1831⟩,⟨(R Z2651 u56 56),(R Z6856 u44 44),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4104,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1309,(R (R Z5034 u39 39) u103 103),Z1309,Z1309⟩,⟨Z2045,Z6024,Z2045,Z2045⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7089,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z556,Z4370,Z556,Z556⟩,⟨(R u60 Z1417 60),Z5217,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2306 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3207,(R (R Z7407 u16 16) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,Z7525,(R u65 Z34 65)⟩,⟨Z931,(R Z4763 u72 72),Z931,Z931⟩,⟨(R u93 Z1591 93),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3825,(R (R Z7822 u44 44) u64 64),(R Z188 u72 72)⟩,⟨(R u93 Z1083 93),Z4932,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1858,(R (R Z5672 u39 39) u103 103),Z1858,Z1858⟩,⟨Z2734,(R (R Z6932 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4160 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,Z5088,Z1345,Z1345⟩,⟨(R Z2133 u106 106),Z6120,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u42 Z2956 42),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u42 Z2956 42),(R u42 Z2956 42)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4440 u39 39) u103 103),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u60 Z1433 60),Z5253,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2328 109),Z6412,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3331,(R (R Z7435 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3652,Z7618,(R u65 Z66 65)⟩,⟨Z980,(R Z4794 u72 72),Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5513 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z259,Z3878,Z259,Z259⟩,⟨(R u88 Z1137 88),Z4960,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1917 109),(R (R Z5753 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2771 120),(R Z6952 u44 44),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z497,Z4218,Z497,Z497⟩,⟨Z1362,(R (R Z5119 u39 39) u103 103),Z1362,Z1362⟩,⟨Z2222,(R (R Z6234 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7293 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4518 u96 96),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1477 29),Z5305,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2364 109),Z6520,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3424,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7720,(R u1 Z104 1)⟩,⟨Z1004,(R Z4839 u72 72),Z1004,Z1004⟩,⟨Z1800,(R (R Z5564 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u49 Z2590 49),Z6813,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4032 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1200,Z4997,Z1200,Z1200⟩,⟨Z1962,Z5964,Z1962,Z1962⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7071 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z536,(R (R Z4284 u39 39) u103 103),Z536,Z536⟩,⟨Z1393,Z5159,Z1393,Z1393⟩,⟨Z2273,(R (R Z6306 u16 16) u80 80),Z2273,Z2273⟩,⟨(R u60 Z3061 60),Z7321,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4592 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1498 93),Z5354,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6584,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3465,(R (R (R Z7469 u16 16) u44 44) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,Z7491,(R u65 Z21 65)⟩,⟨Z883,(R Z4746 u72 72),Z883,Z883⟩,⟨Z1553,Z5426,Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z6664,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z163,Z3799,(R Z7780 u44 44),Z163⟩,⟨(R u88 Z1032 88),Z4907,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1845,(R (R Z5630 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u120 Z2667 120),(R Z6864 u44 44),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z360,Z4126,Z360,Z360⟩,⟨Z1323,Z5059,Z1323,Z1323⟩,⟨Z2067,(R (R Z6044 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u49 Z2901 49),Z7135,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z560,(R (R Z4389 u39 39) u103 103),Z560,Z560⟩,⟨Z1421,(R (R Z5227 u39 39) u103 103),Z1421,Z1421⟩,⟨(R u109 Z2315 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7412 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,Z7537,(R u1 Z38 1)⟩,⟨Z936,(R Z4771 u72 72),Z936,Z936⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5465 u39 39) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R Z6747 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3858,(R Z7842 u64 64),(R Z192 u72 72)⟩,⟨Z1102,Z4940,Z1102,Z1102⟩,⟨Z1863,(R (R Z5685 u39 39) u103 103),Z1863,Z1863⟩,⟨Z2753,(R (R Z6937 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u42 Z466 42),Z4170,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1349,Z5092,Z1349,Z1349⟩,⟨(R (R u42 Z2159 42) u44 44),Z6148,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u42 Z2965 42),(R (R Z7199 u16 16) u80 80),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z599,Z4462,Z599,Z599⟩,⟨Z1447,(R Z5263 u96 96),Z1447,Z1447⟩,⟨(R u45 Z2332 45),Z6428,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3351,(R (R Z7439 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,Z7691,(R u65 Z70 65)⟩,⟨Z984,(R (R Z4802 u72 72) u96 96),Z984,Z984⟩,⟨Z1750,(R Z5533 u96 96),Z1750,Z1750⟩,⟨(R u113 Z2556 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z264,Z3882,Z264,Z264⟩,⟨Z1161,(R (R Z4971 u39 39) u103 103),Z1161,Z1161⟩,⟨Z1927,(R (R Z5766 u39 39) u103 103),Z1927,Z1927⟩,⟨(R u120 Z2775 120),(R Z6958 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z507 u106 106),Z4230,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1374,(R Z5127 u96 96),Z1374,Z1374⟩,⟨Z2229,Z6256,Z2229,Z2229⟩,⟨(R u63 Z3012 63),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4524 u39 39) u96 96) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),Z5322,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6536,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3436,(R (R Z7456 u16 16) u80 80),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R Z7734 u44 44),(R u65 Z118 65)⟩,⟨(R Z1011 u24 24),(R (R Z4850 u72 72) u96 96),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1813 u103 103),(R (R Z5590 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),(R Z6832 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z305,Z4062,Z305,Z305⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R (R Z5004 u39 39) u96 96) u103 103),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1968,Z5976,Z1968,Z1968⟩,⟨(R u120 Z2874 120),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z541,Z4306,Z541,Z541⟩,⟨Z1401,(R (R Z5170 u39 39) u103 103),Z1401,Z1401⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6314 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7372,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z724,(R (R Z4627 u39 39) u103 103),Z724,Z724⟩,⟨(R u29 Z1502 29),(R Z5364 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2467,(R Z6600 u64 64),Z2467,Z2467⟩,⟨Z3491,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z7496,(R u65 Z25 65)⟩,⟨Z907,(R Z4753 u72 72),Z907,Z907⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5437,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2511 113),Z6680,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z167,Z3813,(R Z7798 u44 44),Z167⟩,⟨Z1039,Z4915,Z1039,Z1039⟩,⟨Z1849,(R (R (R Z5655 u39 39) u96 96) u103 103),Z1849,Z1849⟩,⟨(R u49 Z2688 49),(R Z6873 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4138,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1330,Z5067,Z1330,Z1330⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6076 u44 44),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2927 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z565,Z4404,Z565,Z565⟩,⟨Z1425,(R Z5236 u96 96),Z1425,Z1425⟩,⟨(R u109 Z2319 109),Z6360,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z7416 u16 16) u44 44) u80 80),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R Z7549 u44 44),(R u1 Z42 1)⟩,⟨Z960,(R (R (R Z4776 u39 39) u72 72) u103 103),Z960,Z960⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5475,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),Z6766,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3864,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1116 u24 24),Z4947,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1867,(R (R (R Z5717 u39 39) u96 96) u103 103),Z1867,Z1867⟩,⟨(R Z2757 u56 56),(R (R Z6941 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z476,Z4190,Z476,Z476⟩,⟨Z1353,Z5100,Z1353,Z1353⟩,⟨Z2209,Z6180,Z2209,Z2209⟩,⟨(R Z2994 u124 124),(R Z7208 u44 44),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z606,Z4478,Z606,Z606⟩,⟨(R (R Z1462 u96 96) u124 124),Z5275,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u45 (R u42 Z2336 42) 45),Z6444,(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,⟨Z3359,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,Z7699,(R u1 Z90 1)⟩,⟨Z989,(R Z4811 u72 72),Z989,Z989⟩,⟨Z1761,(R Z5540 u96 96),Z1761,Z1761⟩,⟨Z2575,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z290,(R Z3973 u72 72),Z290,Z290⟩,⟨(R u88 Z1175 88),Z4981,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1943,(R (R Z5794 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2780,(R Z7017 u44 44),Z2780,Z2780⟩⟩,⟨⟨(R Z511 u106 106),Z4258,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1382,Z5136,Z1382,Z1382⟩,⟨Z2233,Z6272,Z2233,Z2233⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z692 u16 16),Z4556,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5341 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6552,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3454,(R (R (R Z7461 u16 16) u44 44) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,Z7743,(R u65 Z128 65)⟩,⟨Z1018,(R Z4859 u72 72),Z1018,Z1018⟩,⟨Z1818,(R Z5599 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R Z6841 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4082,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u29 Z1261 29),(R (R Z5013 u39 39) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1972,Z5996,Z1972,Z1972⟩,⟨(R u120 Z2878 120),(R (R Z7079 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z545,(R Z4326 u96 96),Z545,Z545⟩,⟨Z1409,(R Z5197 u96 96),Z1409,Z1409⟩,⟨(R Z2293 u124 124),(R (R (R Z6322 u16 16) u44 44) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7398 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4632 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),Z5373,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2475,Z6616,Z2475,Z2475⟩,⟨Z3500,(R (R Z7477 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3512,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4733 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),Z5385,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2485 u80 80),(R Z6636 u44 44),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z146,Z3767,(R Z7752 u44 44),Z146⟩,⟨Z1024,(R Z4874 u72 72),Z1024,Z1024⟩,⟨Z1825,(R (R Z5609 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u60 Z2637 60),(R Z6849 u44 44),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z347 u72 72),Z4098,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1293 93),Z5027,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,Z6012,Z2030,Z2030⟩,⟨(R u120 Z2883 120),Z7085,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z551,Z4352,Z551,Z551⟩,⟨Z1414,Z5210,Z1414,Z1414⟩,⟨(R u45 Z2302 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3195,(R (R (R Z7404 u16 16) u44 44) u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z7520,(R u65 Z30 65)⟩,⟨Z926,(R Z4758 u72 72),Z926,Z926⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5445,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2516 113),(R Z6705 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z182,Z3821,(R Z7818 u44 44),Z182⟩,⟨(R u93 Z1076 93),(R Z4926 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,(R (R Z5664 u39 39) u103 103),Z1854,Z1854⟩,⟨(R u113 Z2719 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4157 u39 39) u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1342,(R Z5077 u96 96),Z1342,Z1342⟩,⟨(R u109 Z2121 109),(R Z6100 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2947 60),(R (R Z7192 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4431,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1430,Z5245,Z1430,Z1430⟩,⟨(R u109 Z2324 109),Z6392,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3321,(R (R Z7421 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R Z7590 u44 44),(R u65 Z63 65)⟩,⟨Z970,(R Z4789 u72 72),Z970,Z970⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5486 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z244,Z3875,Z244,Z244⟩,⟨(R u88 Z1133 88),(R Z4955 u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1894 u39 39),(R (R (R Z5730 u39 39) u96 96) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 Z2764 120),Z6946,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z488,Z4208,Z488,Z488⟩,⟨Z1358,Z5110,Z1358,Z1358⟩,⟨Z2218,Z6224,Z2218,Z2218⟩,⟨Z2999,Z7267,Z2999,Z2999⟩⟩,⟨⟨(R Z614 u80 80),Z4492,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),(R Z6508 u44 44),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3399,(R (R Z7448 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R Z7712 u44 44),(R u1 Z101 1)⟩,⟨Z998,(R Z4833 u72 72),Z998,Z998⟩,⟨(R Z1788 u39 39),Z5554,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),Z6807,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4016 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u88 Z1181 88),Z4992,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1957,Z5956,Z1957,Z1957⟩,⟨(R (R Z2810 u39 39) u56 56),Z7054,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z531,Z4275,Z531,Z531⟩,⟨Z1390,(R (R Z5149 u39 39) u103 103),Z1390,Z1390⟩,⟨Z2239,(R (R Z6296 u16 16) u80 80),Z2239,Z2239⟩,⟨(R Z3051 u127 127),(R Z7313 u44 44),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z714,(R (R Z4589 u39 39) u103 103),Z714,Z714⟩,⟨(R u93 Z1495 93),Z5350,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6572,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3462,(R (R Z7466 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4738 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5420 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2491 49),(R (R Z6652 u44 44) u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z160,Z3793,(R Z7769 u44 44),Z160⟩,⟨(R u88 Z1028 88),(R Z4896 u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1834,Z5620,Z1834,Z1834⟩,⟨(R u120 Z2660 120),Z6858,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4114,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1310,Z5042,Z1310,Z1310⟩,⟨Z2048,(R Z6028 u64 64),Z2048,Z2048⟩,⟨(R u120 Z2887 120),Z7092,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z557,Z4374,Z557,Z557⟩,⟨Z1418,Z5220,Z1418,Z1418⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6341 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3208,(R (R Z7408 u16 16) u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z35,Z3617,Z7529,Z35⟩,⟨Z932,(R Z4766 u72 72),Z932,Z932⟩,⟨(R u93 Z1593 93),(R Z5459 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),Z6726,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3830,(R Z7830 u44 44),(R Z189 u72 72)⟩,⟨(R u93 Z1088 93),Z4935,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1859,Z5675,Z1859,Z1859⟩,⟨Z2742,(R (R Z6933 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z447 65),Z4166,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1346,Z5089,Z1346,Z1346⟩,⟨(R u42 Z2156 42),Z6132,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u60 (R u42 Z2958 42) 60),(R (R Z7196 u16 16) u80 80),(R u60 (R u42 Z2958 42) 60),(R u60 (R u42 Z2958 42) 60)⟩⟩,⟨⟨Z593,Z4446,Z593,Z593⟩,⟨Z1434,(R Z5258 u96 96),Z1434,Z1434⟩,⟨Z2329,Z6416,Z2329,Z2329⟩,⟨Z3333,(R (R Z7436 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R Z7632 u64 64),(R u65 Z67 65)⟩,⟨Z981,(R Z4797 u72 72),Z981,Z981⟩,⟨Z1712,Z5516,Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z261,Z3879,Z261,Z261⟩,⟨Z1140,Z4961,Z1140,Z1140⟩,⟨(R Z1920 u103 103),Z5759,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2772 120),Z6953,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z499,(R (R Z4222 u39 39) u103 103),Z499,Z499⟩,⟨Z1368,Z5121,Z1368,Z1368⟩,⟨Z2223,(R (R Z6236 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7294 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4521 u39 39) u96 96) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5315,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2365 109),Z6524,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3427,(R (R Z7453 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R Z7722 u64 64),(R u65 Z115 65)⟩,⟨Z1005,(R Z4840 u72 72),Z1005,Z1005⟩,⟨Z1801,Z5575,Z1801,Z1801⟩,⟨(R u49 Z2591 49),Z6829,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,(R Z4043 u72 72),Z300,Z300⟩,⟨(R u88 Z1228 88),Z5000,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1963,Z5968,Z1963,Z1963⟩,⟨(R u120 Z2868 120),(R (R Z7072 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z537,Z4290,Z537,Z537⟩,⟨Z1394,Z5160,Z1394,Z1394⟩,⟨Z2275,(R (R Z6308 u16 16) u80 80),Z2275,Z2275⟩,⟨(R u60 Z3067 60),Z7323,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4599,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5355 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6588,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3467,(R (R (R Z7470 u16 16) u44 44) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,Z7492,(R u65 Z22 65)⟩,⟨Z894,(R Z4749 u72 72),Z894,Z894⟩,⟨(R u29 Z1554 29),(R Z5432 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6668,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z164,Z3800,(R (R Z7781 u44 44) u64 64),Z164⟩,⟨(R u88 Z1033 88),Z4909,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1846,Z5645,Z1846,Z1846⟩,⟨(R u120 Z2673 120),(R Z6867 u44 44),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z366,Z4130,Z366,Z366⟩,⟨Z1327,Z5060,Z1327,Z1327⟩,⟨(R u120 Z2068 120),Z6052,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u49 Z2908 49),Z7150,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z561,(R (R Z4390 u39 39) u103 103),Z561,Z561⟩,⟨(R u60 Z1422 60),Z5229,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2316 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7413 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R Z7546 u44 44),(R u1 Z39 1)⟩,⟨Z941,(R Z4772 u72 72),Z941,Z941⟩,⟨(R (R Z1629 u16 16) u64 64),Z5468,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3859,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1112,(R Z4941 u96 96),Z1112,Z1112⟩,⟨Z1864,Z5693,Z1864,Z1864⟩,⟨Z2754,(R (R Z6938 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z471,Z4171,Z471,Z471⟩,⟨Z1350,(R (R Z5094 u39 39) u103 103),Z1350,Z1350⟩,⟨(R (R u42 Z2160 42) u44 44),Z6152,(R (R u42 Z2160 42) u44 44),(R (R u42 Z2160 42) u44 44)⟩,⟨Z2979,(R (R Z7200 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z600,Z4463,Z600,Z600⟩,⟨Z1453,(R Z5266 u96 96),Z1453,Z1453⟩,⟨(R u45 Z2333 45),Z6432,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3352,(R (R Z7440 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,Z7694,(R u65 Z71 65)⟩,⟨Z985,(R Z4803 u72 72),Z985,Z985⟩,⟨Z1751,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1751,Z1751⟩,⟨(R u113 Z2557 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z267,Z3883,Z267,Z267⟩,⟨Z1167,Z4974,Z1167,Z1167⟩,⟨Z1936,Z5781,Z1936,Z1936⟩,⟨(R u120 Z2776 120),Z6984,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z508 u106 106),Z4231,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1376,(R (R Z5130 u39 39) u103 103),Z1376,Z1376⟩,⟨Z2230,Z6260,Z2230,Z2230⟩,⟨(R u63 Z3018 63),(R (R Z7301 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4530 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z5325,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),Z6540,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3437,(R (R Z7457 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,Z7735,(R u65 Z125 65)⟩,⟨(R Z1014 u24 24),(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1814 u103 103),Z5593,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),Z6833,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z306,Z4070,Z306,Z306⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),(R Z5006 u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,⟨Z1969,Z5980,Z1969,Z1969⟩,⟨(R u120 (R u88 Z2875 88) 120),(R (R Z7076 u16 16) u80 80),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z542,Z4314,Z542,Z542⟩,⟨Z1406,Z5178,Z1406,Z1406⟩,⟨(R Z2290 u106 106),(R (R Z6316 u16 16) u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7377 u44 44),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4628 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),(R (R (R Z5365 u39 39) u96 96) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2469,(R Z6602 u44 44),Z2469,Z2469⟩,⟨Z3493,(R (R Z7474 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,Z7512,(R u65 Z26 65)⟩,⟨Z908,(R Z4754 u72 72),Z908,Z908⟩,⟨(R u29 Z1564 29),Z5438,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R Z6688 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z175,Z3816,(R Z7801 u44 44),Z175⟩,⟨Z1042,Z4916,Z1042,Z1042⟩,⟨Z1850,(R Z5657 u96 96),Z1850,Z1850⟩,⟨(R u49 Z2693 49),Z6875,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4142,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1333,Z5068,Z1333,Z1333⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨(R u113 Z2928 113),(R Z7181 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z567,Z4422,Z567,Z567⟩,⟨(R u60 Z1426 60),Z5237,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2320 109),Z6366,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3317,(R (R Z7417 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R Z7550 u44 44),(R u1 Z43 1)⟩,⟨Z962,(R Z4779 u72 72),Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5476,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z6770,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1119 u24 24),Z4950,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1868,(R Z5720 u96 96),Z1868,Z1868⟩,⟨(R Z2758 u56 56),(R (R Z6942 u16 16) u80 80),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u42 Z477 42),Z4194,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1354,(R Z5104 u96 96),Z1354,Z1354⟩,⟨(R Z2210 u44 44),Z6184,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7209,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z607,(R (R Z4482 u39 39) u103 103),Z607,Z607⟩,⟨(R Z1463 u124 124),(R (R Z5277 u39 39) u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2337 45),(R Z6448 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3382,(R (R Z7444 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R Z7704 u64 64),(R u1 Z91 1)⟩,⟨Z991,(R (R Z4815 u72 72) u96 96),Z991,Z991⟩,⟨(R Z1762 u106 106),(R (R Z5543 u39 39) u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2576 49),Z6793,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z291,(R Z3983 u72 72),Z291,Z291⟩,⟨(R u88 Z1177 88),(R (R Z4983 u39 39) u103 103),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1948,(R (R Z5823 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2785,Z7022,Z2785,Z2785⟩⟩,⟨⟨Z512,Z4262,Z512,Z512⟩,⟨Z1383,(R (R (R Z5140 u39 39) u96 96) u103 103),Z1383,Z1383⟩,⟨Z2235,Z6280,Z2235,Z2235⟩,⟨(R (R Z3047 u124 124) u127 127),Z7307,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4557 u39 39) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1491 93),Z5342,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z6556,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3455,(R (R Z7462 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R Z7747 u64 64),(R u65 Z129 65)⟩,⟨(R u88 Z1020 88),(R (R (R Z4860 u39 39) u72 72) u103 103),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1819,(R (R (R Z5600 u39 39) u96 96) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2616 113),Z6842,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4086,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1267 29),Z5016,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1973,Z6000,Z1973,Z1973⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7080 u16 16) u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z546,Z4334,Z546,Z546⟩,⟨Z1410,Z5198,Z1410,Z1410⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R (R Z6324 u16 16) u44 44) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3158,(R (R Z7400 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4642 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1507 29),(R (R Z5374 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2478,Z6620,Z2478,Z2478⟩,⟨Z3501,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31808 ok31808)
