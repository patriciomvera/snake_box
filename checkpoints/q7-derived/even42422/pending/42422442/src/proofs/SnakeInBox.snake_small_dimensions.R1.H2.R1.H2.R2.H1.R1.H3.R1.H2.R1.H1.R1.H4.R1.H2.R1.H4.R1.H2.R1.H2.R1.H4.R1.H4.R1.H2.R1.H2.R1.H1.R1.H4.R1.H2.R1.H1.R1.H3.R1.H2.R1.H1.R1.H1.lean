import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s32726 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 15973351534) (lf 57349)) (node (lf 101165338640520) (lf 900799095143464976) (lf 140753461166168) (lf 101165338640520)) (node (lf 12685058221) (lf 8265105214304626065460) (lf 12685058221) (lf 12685058221)) (node (lf 999920077649821850) (lf 882780299661443080) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 13356032135) (lf 3391829) (lf 96768029818916) (lf 13356032135)) (node (lf 57728185999399) (lf 7084360455804573614104) (lf 57728185999399) (lf 57728185999399)) (node (lf 118210990497927) (lf 1044920335097200652) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 81373390077966) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049477) (lf 963877532305375248) (lf 8560226090190170095654) (lf 95118293049477)) (node (lf 106114751783085) (lf 7896161312436369653788) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114897932) (lf 882795697320525860) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407344877742) (lf 129752305074196) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626131) (lf 864790095440904244) (lf 936849883469054008) (lf 99516339626131)) (node (lf 100617327796375) (lf 100067101294636) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327403610133) (lf 1153002877594271752) (lf 64327403610133) (lf 64327403610133)) (node (lf 135256306679992) (lf 7305649325995941199894) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1597575) (lf 3506477) (lf 127556503011396) (lf 1597575)) (node (lf 157234323701774) (lf 7527082309176361648144) (lf 157234323701774) (lf 157234323701774)) (node (lf 105565935550638) (lf 7822338327135587500096) (lf 105565935550638) (lf 105565935550638)) (node (lf 14832738461) (lf 1071931485487562760) (lf 14832738461) (lf 14832738461))) (node (node (lf 79791760605869319544422404) (lf 3490139) (lf 1153029267752779812) (lf 79791760605869319544422404)) (node (lf 59926403964965) (lf 7896125281440327368728) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745223) (lf 1071941932995690510) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 130851414065166) (lf 7047274567) (lf 7047274567))) (node (node (lf 385039) (lf 963859940656201752) (lf 101166881636408) (lf 385039)) (node (lf 16308936883) (lf 1008901980485435432) (lf 16308936883) (lf 16308936883)) (node (lf 7449747527) (lf 11812429912) (lf 7449747527) (lf 7449747527)) (node (lf 1108019665060905138) (lf 6789149498030877360148) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7822230218758660702340) (lf 12886237248) (lf 7674737355146901635140) (lf 7822230218758660702340)) (node (lf 35737953558569) (lf 116559775957036) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761367) (lf 101164197019656) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 7674674279463350894614) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 130855843250256) (lf 4630683653)) (node (lf 55528894341157) (lf 6346382606463792283672) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620096901296) (lf 116561923440716) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589652176) (lf 81373255860236) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1138699) (lf 3309929) (lf 1153052357497307172) (lf 1138699)) (node (lf 130304812916909) (lf 6420241642551826022428) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035271) (lf 10403102742) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 7305739393590442262542) (lf 16577781927) (lf 16577781927))) (node (node (lf 1225023080250834952) (lf 954870333855924252) (lf 1044943977013116998) (lf 1225023080250834952)) (node (lf 101716973740197) (lf 1008911876090232872) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223377) (lf 1071965573368102982) (lf 6510223377) (lf 6510223377)) (node (lf 16443547861) (lf 8707691946493453205524) (lf 16443547861) (lf 16443547861))) (node (node (lf 100615582834823) (lf 1008922871206674499) (lf 1153049061109858372) (lf 100615582834823)) (node (lf 12416622745) (lf 7822320302841473335342) (lf 12416622745) (lf 12416622745)) (node (lf 1108003719927611542) (lf 8560027915313891016712) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293449) (lf 140747555405846) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 134156391448686) (lf 4764803079)) (node (lf 88859811120685952419553314) (lf 963853888912687128) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 117111747322053) (lf 882790748243132424) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 792723703766220812) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 3277175) (lf 828753596807315494) (lf 42334217805837)) (node (lf 97318524477583) (lf 98966515908636) (lf 97318524477583) (lf 97318524477583)) (node (lf 876619) (lf 13288824902) (lf 876619) (lf 876619)) (node (lf 1941613) (lf 1153052356020912142) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 1335336) (lf 1071986465498316908) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 7084333445201925619756) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912656949392) (lf 1152998479547695112) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577781943) (lf 1153049057888632852) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346057) (lf 6641512492847125954576) (lf 1062963868517204048) (lf 48929945346057)) (node (lf 1564827) (lf 7379562419573154644020) (lf 1564827) (lf 1564827)) (node (lf 12691792317210304249880) (lf 936845488643768328) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3277079) (lf 108862791794726) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548871) (lf 3309861) (lf 107764488110136) (lf 548871)) (node (lf 1269899) (lf 6641602564839673528336) (lf 8781713156148537688168) (lf 1269899)) (node (lf 1548461) (lf 7822284278442500816950) (lf 1548461) (lf 1548461)) (node (lf 6510321693) (lf 1153029265873731592) (lf 6510321693) (lf 6510321693))) (node (node (lf 22541129293831) (lf 3408215) (lf 140749300858916) (lf 22541129293831)) (node (lf 57727112224777) (lf 7084369463003828371480) (lf 57727112224777) (lf 57727112224777)) (node (lf 963880284776317062) (lf 140747891376140) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443580645) (lf 82472901722126) (lf 16443580645) (lf 16443580645))) (node (node (lf 6346382602072256233604) (lf 9664225296) (lf 1071947978161979430) (lf 6346382602072256233604)) (node (lf 105564995961004) (lf 117658213859356) (lf 105564995961004) (lf 105564995961004)) (node (lf 112713566560397) (lf 1071946881670430756) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976937) (lf 17181081620) (lf 7449976937) (lf 7449976937))) (node (node (lf 99516339658901) (lf 12080144436) (lf 1071957873766629432) (lf 99516339658901)) (node (lf 135802505322647) (lf 7896071249239915102252) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762974726248130400632852) (lf 792716006916276232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248985325) (lf 792724803948953622) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1335443) (lf 3506479) (lf 135253084520516) (lf 1335443)) (node (lf 157234323701774) (lf 7379562399781945344016) (lf 157234323701774) (lf 157234323701774)) (node (lf 1441187619047702584) (lf 7896161332227578953792) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401323098192) (lf 8707908112678497615880) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 110510650499207) (lf 3408225) (lf 9076689887159191650340) (lf 110510650499207)) (node (lf 11068532857727317475340) (lf 8265096191712208519192) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874309) (lf 140747891392526) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 7305649321597894688782) (lf 7449927719) (lf 7449927719))) (node (node (lf 79174434898054) (lf 13087473688) (lf 1107986675215024184) (lf 79174434898054)) (node (lf 1482805) (lf 954862082686615592) (lf 1482805) (lf 1482805)) (node (lf 1504246260973486094) (lf 1044936279022436408) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 1675403390463148084) (lf 8781397857995132813332) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 1677910035) (lf 963880282359513160) (lf 1153030369411907652) (lf 1677910035)) (node (lf 35737953542169) (lf 8264952088618760306734) (lf 35737953542169) (lf 35737953542169)) (node (lf 47834326425623) (lf 9127526408) (lf 47834326425623) (lf 47834326425623)) (node (lf 3285391) (lf 1153022669743390742) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 15570108504) (lf 11074084997)) (node (lf 99517413499013) (lf 7526974227183351070744) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 117661971955796) (lf 680003) (lf 680003)) (node (lf 827427) (lf 792716007184711692) (lf 827427) (lf 827427))) (node (node (lf 13624254603) (lf 3375473) (lf 882802295128490022) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 7527046286976412385308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455598217) (lf 85222218203158) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047028777) (lf 1153022669206519822) (lf 7047028777) (lf 7047028777))) (node (node (lf 114908697059465) (lf 13087506460) (lf 1044949474571255888) (lf 114908697059465)) (node (lf 103916265447589) (lf 963880277192015912) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535388905489) (lf 140751448268880) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443547829) (lf 7305793440084505690132) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782145159) (lf 14362001443) (lf 936857580050448454) (lf 118209782145159)) (node (lf 499755) (lf 112161863598126) (lf 499755) (lf 499755)) (node (lf 48934106603593) (lf 792724803009429512) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244301) (lf 11812503588) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617434119) (lf 3342663) (lf 17181884534) (lf 2617434119)) (node (lf 100617059360903) (lf 6641602569237720039448) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747289221) (lf 1044920334828765192) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 96766419206156) (lf 1925315) (lf 1925315))) (node (node (lf 86321394720907) (lf 3187075) (lf 9002839861568947552294) (lf 86321394720907)) (node (lf 131403519221903) (lf 8264961085922410414108) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772246155) (lf 1007704) (lf 15772246155) (lf 15772246155)) (node (lf 15906726093) (lf 6789077440436839301140) (lf 15906726093) (lf 15906726093))) (node (node (lf 7748434236364146507923) (lf 918828892922937388) (lf 7305793459875714990136) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 7084360466799689891884) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 81372987424776) (lf 5839167571) (lf 5839167571)) (node (lf 17249001717) (lf 91269531746326) (lf 17249001717) (lf 17249001717))) (node (node (lf 48932092846101) (lf 7895891089861657165840) (lf 8781695128555888640080) (lf 48932092846101)) (node (lf 855787295240175770) (lf 8265006135112823734324) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007691) (lf 1107982274484158472) (lf 1007691) (lf 1007691)) (node (lf 3490073) (lf 129753513033766) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 127555697705016) (lf 1106053)) (node (lf 1279072875734867988) (lf 6715398548333900709904) (lf 1153055660595642472) (lf 1279072875734867988)) (node (lf 4362592303) (lf 8265060179407863906358) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 9076689871766028861448) (lf 15101305045) (lf 15101305045))) (node (node (lf 40134925950981) (lf 3211609) (lf 8560118002699601379364) (lf 40134925950981)) (node (lf 11745468587) (lf 100065759117336) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 738675560569667598) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 91268994875406) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046286980775231620) (lf 774708756306296856) (lf 8707908129171172032550) (lf 7527046286980775231620)) (node (lf 105564995944592) (lf 819749693805658152) (lf 105564995944592) (lf 105564995944592)) (node (lf 130306155323533) (lf 882796796832153638) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260479568) (lf 7231862348601457147924) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117110136316053) (lf 12214362166) (lf 8707908139066776682552) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 7896107278036934131756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 7674521149379438624776) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753864720572) (lf 828759098526203926) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 872488965) (lf 3522869) (lf 127556637229126) (lf 872488965)) (node (lf 417827) (lf 7822320286348798918672) (lf 417827) (lf 417827)) (node (lf 106115691389105) (lf 117660629778496) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556769360) (lf 9003074032256896827400) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 110511187370117) (lf 3514795) (lf 1071946878650351652) (lf 110511187370117)) (node (lf 130304007577771) (lf 123155503644696) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259970569) (lf 747682760227078164) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 792724803412082702) (lf 16040927463) (lf 16040927463))) (node (node (lf 95667109314694) (lf 810737553593761820) (lf 107763951403076) (lf 95667109314694)) (node (lf 31339638464533) (lf 900819985864507432) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 107760394633284) (lf 5436448841) (lf 5436448841)) (node (lf 2007283) (lf 936845489449074708) (lf 2007283) (lf 2007283))) (node (node (lf 5838675991) (lf 13423370312) (lf 1153035866970128452) (lf 5838675991)) (node (lf 106115288719541) (lf 8264961095818015064110) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104419557713788950) (lf 134149546344456) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3350935) (lf 7674737329858134196246) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 2097240) (lf 13221601413)) (node (lf 810742502000967812) (lf 85772107743256) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1728707) (lf 698136016694919176) (lf 1728707) (lf 1728707)) (node (lf 942147) (lf 108861046964236) (lf 942147) (lf 942147))) (node (node (lf 1155085) (lf 3539315) (lf 1044931881714122790) (lf 1155085)) (node (lf 8707709974640019669132) (lf 6715398554930970476572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936859236700815496) (lf 1107970730551590934) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 128108541542600) (lf 936826793724870670) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114910844559501) (lf 98966985670696) (lf 127555160834136) (lf 114910844559501)) (node (lf 134702591025301) (lf 13690830888) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223433) (lf 17181139032) (lf 6510223433) (lf 6510223433)) (node (lf 1684411689229664310) (lf 891794095985967124) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 7896026202252887867526) (lf 15033172003) (lf 1044943972181147718) (lf 7896026202252887867526)) (node (lf 417835) (lf 8265105211006091182126) (lf 417835) (lf 417835)) (node (lf 48934106505241) (lf 747672310840082440) (lf 48934106505241) (lf 48934106505241)) (node (lf 3522833) (lf 11006574628) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3457357) (lf 7305658340891777351716) (lf 10134560903)) (node (lf 1035927981531652258) (lf 7895981166252251250712) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670170696942895236) (lf 140747891343368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 8707745985290935238668) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093899) (lf 734170311808974864) (lf 882796792335859750) (lf 112710479093899)) (node (lf 131403384938639) (lf 7896071240443822080028) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 16375832692) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 90169885884436) (lf 15906676909) (lf 15906676909))) (node (node (lf 29139004497941) (lf 11543273516) (lf 1153029269094957112) (lf 29139004497941)) (node (lf 93694038668630720082395158) (lf 7896017206044386557996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295916691) (lf 7231790284410349322248) (lf 14295916691) (lf 14295916691)) (node (lf 17249001657) (lf 114359276273686) (lf 17249001657) (lf 17249001657))) (node (node (lf 10330573028832560971784) (lf 6641530507245635469328) (lf 1153055658985029712) (lf 10330573028832560971784)) (node (lf 4362575901) (lf 7896107282434980642868) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 828737104132898824) (lf 1810635) (lf 1810635)) (node (lf 3473693) (lf 17181229094) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 17181376568) (lf 1597573)) (node (lf 990878240020267148) (lf 7895990169053459496976) (lf 9076897093423981297774) (lf 990878240020267148)) (node (lf 516143) (lf 123157516910646) (lf 516143) (lf 516143)) (node (lf 14832804045) (lf 8707800026287440527368) (lf 14832804045) (lf 14832804045))) (node (node (lf 40134926082057) (lf 3359067) (lf 7305793448880598712356) (lf 40134926082057)) (node (lf 15772016811) (lf 8265006119719660945432) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 882790748645785614) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 114358739402766) (lf 15369543845) (lf 15369543845))) (node (node (lf 139279) (lf 900809545872900120) (lf 9076897053841562697766) (lf 139279)) (node (lf 7717953587) (lf 963864884028997672) (lf 7717953587) (lf 7717953587)) (node (lf 8707800064226900869260) (lf 1071947981182058534) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986913395) (lf 9002749779680795328532) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283269) (lf 954870336271843392) (lf 9003083065844430651448) (lf 117110136283269)) (node (lf 1515577) (lf 8265060173910305767468) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364884) (lf 1153003977105915912) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105537) (lf 96767090294806) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1409392645) (lf 3211577) (lf 135253218738246) (lf 1409392645)) (node (lf 1466531) (lf 116557896908816) (lf 1466531) (lf 1466531)) (node (lf 9445602264933595545776) (lf 117661166649416) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123709958095056) (lf 1153055654153191432) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 900799099506311300) (lf 3309923) (lf 8707908128071660404772) (lf 900799099506311300)) (node (lf 103915728511141) (lf 954848888546983964) (lf 103915728511141) (lf 103915728511141)) (node (lf 57730333745161) (lf 1044920335634071572) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 1044931880103510030) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898505) (lf 918823944650850332) (lf 1107993272284790852) (lf 44531361898505)) (node (lf 93089501971846011145191444) (lf 12214255656) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223433) (lf 1107993270875504708) (lf 6510223433) (lf 6510223433)) (node (lf 16443662517) (lf 140749300727828) (lf 16443662517) (lf 16443662517))) (node (node (lf 5838921751) (lf 13690830915) (lf 1107993268392230980) (lf 5838921751)) (node (lf 12953526455) (lf 7822284274044454305838) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 792723703497785352) (lf 135804116066455) (lf 135804116066455)) (node (lf 3547567) (lf 936831191771381782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3227973) (lf 17181769832) (lf 1105927)) (node (lf 8412526040113556504708) (lf 864774695634141208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 738675560167014408) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 130851279847436) (lf 1990885) (lf 1990885))) (node (node (lf 42333143965709) (lf 3309941) (lf 140749300875302) (lf 42333143965709)) (node (lf 61026049777679) (lf 7527082315773431414812) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 12349300792) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1044913185855569934) (lf 15906726059) (lf 15906726059))) (node (node (lf 936845489248256136) (lf 109962102112296) (lf 135251742343256) (lf 936845489248256136)) (node (lf 9002857885867424759972) (lf 1008923970718318632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114912724066449) (lf 1108016360619688046) (lf 114912724066449) (lf 114912724066449)) (node (lf 13798700558169410289718) (lf 1062930883168370708) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13745439023113) (lf 5756068777307456864272) (lf 1153052359779008582) (lf 13745439023113)) (node (lf 1548459) (lf 7822239241346715402292) (lf 1548459) (lf 1548459)) (node (lf 53332287234073) (lf 1153012773199069192) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195157) (lf 17181212708) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 9002758795676143108132) (lf 11208351879)) (node (lf 31338833174565) (lf 7379481339386699038744) (lf 31338833174565) (lf 31338833174565)) (node (lf 6912925767) (lf 96767426265100) (lf 6912925767) (lf 6912925767)) (node (lf 7047258149) (lf 140746884317196) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787525) (lf 878300893047848976) (lf 8560181054193896308774) (lf 112709673787525)) (node (lf 8781442908838841073806) (lf 7822338307344378200092) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 2097307) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 107762072190996) (lf 1957999) (lf 1957999))) (node (node (lf 83418980732527781374738436) (lf 1008901984982138926) (lf 8781541992974418231352) (lf 83418980732527781374738436)) (node (lf 105015777091735) (lf 7527091331768779194412) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972369477) (lf 8559955857719852957704) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443580601) (lf 135249997512726) (lf 16443580601) (lf 16443580601))) (node (node (lf 101715094446217) (lf 774698303698042896) (lf 140753058463832) (lf 101715094446217)) (node (lf 12953559221) (lf 112162266251316) (lf 12953559221) (lf 12953559221)) (node (lf 1826971) (lf 9002839845076273135624) (lf 1826971) (lf 1826971)) (node (lf 3408159) (lf 13960085584) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 548869) (lf 3178789) (lf 16376004724) (lf 548869)) (node (lf 101165338624136) (lf 954842291477217296) (lf 1108019656671527000) (lf 101165338624136)) (node (lf 12685058205) (lf 117659824472116) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 8560172030501967134728) (lf 1810525) (lf 1810525))) (node (node (lf 7305658333200028598407) (lf 3424597) (lf 1044931881579905060) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 7527082313574408159256) (lf 57727112241161) (lf 57727112241161)) (node (lf 127007083520135) (lf 1071941932861472780) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852564517) (lf 6124985643284297842702) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479093893) (lf 1008895936393117712) (lf 8781587019075087368230) (lf 112710479093893)) (node (lf 97318524526737) (lf 8265096193911231774748) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724082885) (lf 891802896575283236) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407344877742) (lf 130851816718356) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108525670547) (lf 954870335466537012) (lf 1153035866164822072) (lf 117108525670547)) (node (lf 135801968418983) (lf 7379562415175108132908) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 82472499068936) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753999036600) (lf 738672808166719510) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 1204363) (lf 3522861) (lf 129755526299716) (lf 1204363)) (node (lf 19193315342) (lf 7822230214356251344912) (lf 19193315342) (lf 19193315342)) (node (lf 1581121) (lf 7896125303430559924288) (lf 1581121) (lf 1581121)) (node (lf 1810589) (lf 1098953083654438920) (lf 1810589) (lf 1810589))) (node (node (lf 79791760605869320014209030) (lf 3539291) (lf 891802892078989348) (lf 79791760605869320014209030)) (node (lf 59926403915789) (lf 8265060162915189489688) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964745) (lf 1071934784895041550) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 135249460641806) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387275) (lf 963877532842246168) (lf 1044936280431722552) (lf 96216999387275)) (node (lf 12282388627) (lf 11677319208) (lf 12282388627) (lf 12282388627)) (node (lf 5436399631) (lf 127555161251944) (lf 5436399631) (lf 5436399631)) (node (lf 2007157) (lf 7231871355800711905300) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957683957892) (lf 12885450816) (lf 891820484265033796) (lf 7822230220957683957892)) (node (lf 35737953558553) (lf 117659287601196) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426915254343) (lf 107761266884616) (lf 65426915254343) (lf 65426915254343)) (node (lf 3195139) (lf 828744800714293270) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 134154378182736) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 6420169582758764707864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 8265105227498765598796) (lf 565315) (lf 565315)) (node (lf 843877) (lf 6051198665889813790732) (lf 843877) (lf 843877))) (node (node (lf 1006739467) (lf 3342697) (lf 9076897052742051069988) (lf 1006739467)) (node (lf 130304007577741) (lf 6641602571436743295004) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455614601) (lf 738675561106538518) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 828740402667782158) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 963859940924637212) (lf 1107994371796418630) (lf 79724190736521)) (node (lf 101716973740181) (lf 12885426216) (lf 101716973740181) (lf 101716973740181)) (node (lf 663569) (lf 1107994370387132486) (lf 663569) (lf 663569)) (node (lf 16443547829) (lf 8781478922788425629716) (lf 16443547829) (lf 16443547829))) (node (node (lf 118207768879239) (lf 14228414548) (lf 9003074065242245660740) (lf 118207768879239)) (node (lf 12953526425) (lf 109962840309806) (lf 12953526425) (lf 12953526425)) (node (lf 1108007568553853078) (lf 8707601867903835865096) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326217) (lf 8707908120375079010326) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543626759) (lf 3211591) (lf 135255903092846) (lf 1543626759)) (node (lf 88859811084653856798556166) (lf 1008889885857480728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840344261) (lf 891797947497889800) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 8707601870102859120652) (lf 1892547) (lf 1892547))) (node (node (lf 80999653353768227677749252) (lf 3309943) (lf 8560118003799113007142) (lf 80999653353768227677749252)) (node (lf 131403519221927) (lf 7084369465202851627036) (lf 131403519221927) (lf 131403519221927)) (node (lf 614411) (lf 13288562758) (lf 614411) (lf 614411)) (node (lf 59930564993069) (lf 9076897040647423164430) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 12013707411) (lf 1597480) (lf 140753327489132) (lf 12013707411)) (node (lf 1499191) (lf 8264925065921484406828) (lf 1499191) (lf 1499191)) (node (lf 123159329734800) (lf 78074452492296) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577650871) (lf 9076870022348193775636) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846103) (lf 7379382255796850196496) (lf 1107999865461997648) (lf 48932092846103)) (node (lf 1466539) (lf 7527136372163099492404) (lf 1466539) (lf 1466539)) (node (lf 761931) (lf 96766150770696) (lf 761931) (lf 761931)) (node (lf 3326231) (lf 114360350015526) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286739) (lf 3326245) (lf 108863999754296) (lf 286739)) (node (lf 1286173) (lf 7822194185559232315408) (lf 9003074085033454960744) (lf 1286173)) (node (lf 1548445) (lf 8265006136212335362102) (lf 1548445) (lf 1548445)) (node (lf 6241820749) (lf 7674737322161552801800) (lf 6241820749) (lf 6241820749))) (node (node (lf 40133315338247) (lf 3424599) (lf 7231952429390097743908) (lf 40133315338247)) (node (lf 57728185999369) (lf 7822239225953552613400) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035937878814244998) (lf 698139315632504846) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241477) (lf 792716007318929422) (lf 15638241477) (lf 15638241477))) (node (node (lf 7526974222789667537028) (lf 13087408144) (lf 1098969576328855590) (lf 7526974222789667537028)) (node (lf 97318457409680) (lf 123155772080156) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510062301381) (lf 140748495478820) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976913) (lf 6125057704176870785044) (lf 7449976913) (lf 7449976913))) (node (node (lf 117108525703317) (lf 13087703092) (lf 1098979471933505592) (lf 117108525703317)) (node (lf 135801968320663) (lf 8265006130714777223212) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319301) (lf 6789077433839769534472) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248919773) (lf 6789149499130388987926) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 1597587) (lf 3522863) (lf 17181474884) (lf 1597587)) (node (lf 303139) (lf 7822284257551779889168) (lf 303139) (lf 303139)) (node (lf 175926223028284) (lf 8265096213702441074752) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401323098192) (lf 8781695088973470040072) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 110511187370119) (lf 3440993) (lf 1153030367264423972) (lf 110511187370119)) (node (lf 11068532865973856059404) (lf 116558433779736) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535120437257) (lf 698140415546802196) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 738668410120208398) (lf 7986798663) (lf 7986798663))) (node (node (lf 783705509597364358) (lf 89620666974236) (lf 140749837828152) (lf 783705509597364358)) (node (lf 31339638579237) (lf 963869282075574312) (lf 31339638579237) (lf 31339638579237)) (node (lf 1504262754050588686) (lf 1071957876786708536) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 13724904574675183108148) (lf 9002758786880050085908) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47830433718291) (lf 963880284506996808) (lf 936856480538820676) (lf 47830433718291)) (node (lf 31339638497305) (lf 98967723868206) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426780905495) (lf 127552476479496) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 882787996242837526) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 15838576728) (lf 13221568645)) (node (lf 125906229502117) (lf 7822122132363240767512) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 123159530176596) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 90169349013516) (lf 942183) (lf 942183))) (node (node (lf 13624270987) (lf 3457393) (lf 891809494383247398) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 7822194192156302082076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595131529) (lf 1044920335768289302) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282128667113555558440) (lf 7674737325460087685134) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114910844559503) (lf 94568939094056) (lf 1062963873080770640) (lf 114910844559503)) (node (lf 103916265447573) (lf 13422362664) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223437) (lf 127553751547992) (lf 6510223437) (lf 6510223437)) (node (lf 16443416757) (lf 882786896731209748) (lf 16443416757) (lf 16443416757))) (node (node (lf 819738705199775878) (lf 14362632278) (lf 8560226107782356140102) (lf 819738705199775878)) (node (lf 1007677) (lf 7896161322331974303790) (lf 1007677) (lf 1007677)) (node (lf 48934106603545) (lf 6789149491433807593480) (lf 48934106603545) (lf 48934106603545)) (node (lf 3375377) (lf 101166076067876) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764917767) (lf 3375437) (lf 792724804888477732) (lf 4764917767)) (node (lf 127005875364007) (lf 6715389545532692463640) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 1071941932593037320) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 1044931879969292300) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743115) (lf 3219847) (lf 9076626837863919976486) (lf 95117487743115)) (node (lf 96218744414351) (lf 100066027552796) (lf 96218744414351) (lf 96218744414351)) (node (lf 1053954476615417994) (lf 15570526312) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726061) (lf 7674521155976508391444) (lf 15906726061) (lf 15906726061))) (node (node (lf 1220629) (lf 918841537910636588) (lf 7674728341350577111096) (lf 1220629)) (node (lf 65424767508519) (lf 7379508371979579588652) (lf 65424767508519) (lf 65424767508519)) (node (lf 5704933395) (lf 6124985639985762959368) (lf 5704933395) (lf 5704933395)) (node (lf 16577896681) (lf 11812388886) (lf 16577896681) (lf 16577896681))) (node (node (lf 48932092846089) (lf 83572547584016) (lf 1153049061915164752) (lf 48932092846089)) (node (lf 1548349) (lf 105565196386356) (lf 1548349) (lf 1548349)) (node (lf 1558312547454173258) (lf 140749300629512) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 3375389) (lf 130853024677926) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 129754720993336) (lf 1138821)) (node (lf 1279072875734867980) (lf 7084333429808762830864) (lf 1153056760107286632) (lf 1279072875734867980)) (node (lf 532543) (lf 112162400469046) (lf 532543) (lf 532543)) (node (lf 15101305037) (lf 1153030365385375752) (lf 15101305037) (lf 15101305037))) (node (node (lf 22541666230281) (lf 3277145) (lf 8781478931584518651940) (lf 22541666230281)) (node (lf 11611234443) (lf 7379562404179991855128) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 747682759824424974) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 11812323342) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980976582788) (lf 878296495538143256) (lf 9076843010646034153510) (lf 7527046286980976582788)) (node (lf 1466419) (lf 864785690750451752) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 891803996086911014) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317522370640) (lf 7305649324896429572116) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 99516339626117) (lf 13087719478) (lf 8781695115361749106744) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 109962706092076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 675614716802023432) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753327849660) (lf 882802294054748182) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 129755660517446) (lf 1409359877)) (node (lf 1351843) (lf 109960827043856) (lf 1351843) (lf 1351843)) (node (lf 141300197744817) (lf 123158187999296) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490641) (lf 1153051256106614792) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 110511187435657) (lf 3539297) (lf 1098968476817227812) (lf 110511187435657)) (node (lf 95119232770189) (lf 810733698323644444) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333810761) (lf 96767426330644) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 6789149494732342476814) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 819744752848519196) (lf 1044942877501489220) (lf 1187857)) (node (lf 64325255864357) (lf 954863182198259752) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 1044942876092203076) (lf 6510223437) (lf 6510223437)) (node (lf 16443662549) (lf 96766956077076) (lf 16443662549) (lf 16443662549))) (node (node (lf 47832447000599) (lf 954875276826345539) (lf 1044942872669519940) (lf 47832447000599)) (node (lf 101717107974297) (lf 100067235512366) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116164807) (lf 135249057988616) (lf 135804116164807) (lf 135804116164807)) (node (lf 3449251) (lf 891795195497594902) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 130857453863016) (lf 11074183301)) (node (lf 1026919682631049378) (lf 774702701744554008) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613893) (lf 698139315229851656) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 114358605185036) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957888523) (lf 3178869) (lf 1062946280223637542) (lf 24740957888523)) (node (lf 8707709976289488437388) (lf 7084333436405832597532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044945627757707400) (lf 11007123492) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 8560226076996030562318) (lf 7449976939) (lf 7449976939))) (node (node (lf 114910844559497) (lf 100059182333987) (lf 129754184122456) (lf 114910844559497)) (node (lf 103915996881045) (lf 963886874261880872) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436416017) (lf 1071984265065775208) (lf 5436416017) (lf 5436416017)) (node (lf 1684411689229533238) (lf 8560181044298291658772) (lf 1684411689229533238) (lf 1684411689229533238))) (node (node (lf 963870386017198214) (lf 15033720928) (lf 140750776631366) (lf 963870386017198214)) (node (lf 11585104751533025017898) (lf 117659421818926) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 53332287332425) (lf 8560036922513145774088) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391763) (lf 127554355527716) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208302727) (lf 3539277) (lf 747687704002871332) (lf 11208302727)) (node (lf 1035923583015338118) (lf 8264916047727113371672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172895966150788) (lf 698139315498287116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 936825694213242892) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552835723) (lf 878285499884830736) (lf 8707745999584586399782) (lf 112711552835723)) (node (lf 131404458745999) (lf 8265006121918684200988) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388872717) (lf 16375570548) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 91269397528596) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46731190542357) (lf 13087637548) (lf 7674737348549831868472) (lf 46731190542357)) (node (lf 101717107957927) (lf 8264952087519248678956) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309215443) (lf 7305577260705321746440) (lf 16309215443) (lf 16309215443)) (node (lf 16577798329) (lf 10067050518) (lf 16577798329) (lf 16577798329))) (node (node (lf 84122774184073) (lf 7084252365015470014480) (lf 1062977062656868440) (lf 84122774184073)) (node (lf 4094074925) (lf 109963242962996) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 8560117987306438590472) (lf 1810587) (lf 1810587)) (node (lf 3490077) (lf 12349472824) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 108864805060676) (lf 1138823)) (node (lf 990895282651873428) (lf 8264925050528321617936) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575607) (lf 7527172407557188288576) (lf 12953575607) (lf 12953575607)) (node (lf 1810645) (lf 1153035862943596552) (lf 1810645) (lf 1810645))) (node (node (lf 79790579942186610048679940) (lf 3391835) (lf 882795692824231972) (lf 79790579942186610048679940)) (node (lf 8633859947400709554314) (lf 105563317338136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852103) (lf 891797947900542990) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 9530179598) (lf 1892455) (lf 1892455))) (node (node (lf 3154255887) (lf 900827138058944536) (lf 882806693846089784) (lf 3154255887)) (node (lf 7717937171) (lf 1008900880973791272) (lf 7717937171) (lf 7717937171)) (node (lf 8707854109071898132620) (lf 140748629696550) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111830139851395719213236274) (lf 9076536755975767752724) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 6641530511650192507012) (lf 963875879145463872) (lf 9076870042139403075640) (lf 6641530511650192507012)) (node (lf 35737953558581) (lf 112161729380396) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098995421161226388) (lf 90169080578056) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248821441) (lf 1062946279149895702) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483134469) (lf 3277113) (lf 17181491270) (lf 2483134469)) (node (lf 1351717) (lf 117657408552976) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 123158724870216) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668572) (lf 1153056753664835592) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 900803497552822404) (lf 3178857) (lf 9076843009546522525732) (lf 900803497552822404)) (node (lf 97318390243469) (lf 963856087935942684) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614661) (lf 1071941933398343700) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 1062946278613024782) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361882121) (lf 918841536836894748) (lf 140750643134532) (lf 44531361882121)) (node (lf 93091568025198314593337380) (lf 900825483422728232) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 663625) (lf 108862053744710) (lf 663625) (lf 663625)) (node (lf 2007269) (lf 7231952420594004721684) (lf 2007269) (lf 2007269))) (node (node (lf 84023517546404981246148614) (lf 13691805772) (lf 140750642413636) (lf 84023517546404981246148614)) (node (lf 12416639129) (lf 7896071250339426730030) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951430) (lf 6789140484234552836104) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178761) (lf 9076734915458884042774) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3260741) (lf 130857722298476) (lf 1006706695)) (node (lf 1368103) (lf 900803493189976088) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 747682759421771784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 134149814779916) (lf 1876163) (lf 1876163))) (node (node (lf 42334217707533) (lf 3342709) (lf 7231952430489609371686) (lf 42334217707533)) (node (lf 11142328850567594852366) (lf 7822230220953321111580) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 630859) (lf 12349038648) (lf 630859) (lf 630859)) (node (lf 16040943819) (lf 1062927584633487374) (lf 16040943819) (lf 16040943819))) (node (node (lf 936845489248239752) (lf 109955995164712) (lf 17181311064) (lf 936845489248239752)) (node (lf 9002857885867424759956) (lf 14362001448) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556881) (lf 76974940848136) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880279) (lf 1071938082557329428) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759301653) (lf 684626310882066448) (lf 1153055658313941062) (lf 31337759301653)) (node (lf 1548443) (lf 7896026217641687826484) (lf 1548443) (lf 1548443)) (node (lf 12691792317210438565912) (lf 828759097586679816) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3277077) (lf 11812519974) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 1153012775078117412) (lf 13355835527)) (node (lf 22542605918217) (lf 7822203197156533583896) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839052807) (lf 96766419492876) (lf 5839052807) (lf 5839052807)) (node (lf 7852630117) (lf 8707908114877520871436) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293082253) (lf 900799095143686160) (lf 8781541983078813581350) (lf 95118293082253)) (node (lf 8781505959783715651726) (lf 7896125283639350624284) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 2097275) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909419) (lf 108861583835156) (lf 909419) (lf 909419))) (node (node (lf 83418980840614172431630340) (lf 11678277678) (lf 9002902921859335503928) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 7822239236948668891180) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 8707529810309797806088) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248886969) (lf 17181098006) (lf 17248886969) (lf 17248886969))) (node (node (lf 84122707067016) (lf 783705503087001616) (lf 1071986461069115480) (lf 84122707067016)) (node (lf 12953559213) (lf 7896161325630509187124) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 1153022668803866632) (lf 1728715) (lf 1728715)) (node (lf 3440927) (lf 1441880) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 16510222454) (lf 155655)) (node (lf 1286299) (lf 1008885487810969616) (lf 140753863868504) (lf 1286299)) (node (lf 1548469) (lf 123157382692916) (lf 1548469) (lf 1548469)) (node (lf 6510321749) (lf 8707745983091911983112) (lf 6510321749) (lf 6510321749))) (node (node (lf 1122313) (lf 3539285) (lf 1062946280089419812) (lf 1122313)) (node (lf 31338833158153) (lf 8264952076524132401176) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023044231) (lf 1098963530625744908) (lf 127008023044231) (lf 127008023044231)) (node (lf 6778560549) (lf 6789068429939049660430) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 1008885487811190800) (lf 1044926379995103270) (lf 112711552835717)) (node (lf 106114751783057) (lf 116558702215196) (lf 106114751783057) (lf 106114751783057)) (node (lf 114912724082829) (lf 90170356072484) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040935598) (lf 134150351650836) (lf 16040935598) (lf 16040935598))) (node (node (lf 117110136283283) (lf 1008905283517022260) (lf 1044936275599753272) (lf 117110136283283)) (node (lf 105015642742935) (lf 7527136367765052981292) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632900) (lf 6051207670890045292552) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753864818872) (lf 8560027923010472411158) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 1335435) (lf 3359023) (lf 130855037943876) (lf 1335435)) (node (lf 19193643030) (lf 98965710602256) (lf 19193643030) (lf 19193643030)) (node (lf 1441187619047702584) (lf 8265060184905422045248) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321431) (lf 1107960283043397640) (lf 15101321431) (lf 15101321431))) (node (node (lf 79791760605869320014209028) (lf 3318163) (lf 8560181053094384680996) (lf 79791760605869320014209028)) (node (lf 11068316684945203691532) (lf 112160387203096) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259986953) (lf 1098963530759962638) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 17181032462) (lf 7986864231) (lf 7986864231))) (node (node (lf 96216999387271) (lf 10939990040) (lf 1062950678941237304) (lf 96216999387271)) (node (lf 16308953267) (lf 864790088797028392) (lf 16308953267) (lf 16308953267)) (node (lf 7449747471) (lf 891813891691561016) (lf 7449747471) (lf 7449747471)) (node (lf 1675403390463279188) (lf 7305658332095684329492) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 7822230220957885309060) (lf 13087801408) (lf 8560181070686570725444) (lf 7822230220957885309060)) (node (lf 31339772715033) (lf 123156845821996) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106488855) (lf 108860778528776) (lf 48934106488855) (lf 48934106488855)) (node (lf 3219847) (lf 8560117995003019984918) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 135253889826896) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 6715317487938654404632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 117661435084876) (lf 581699) (lf 581699)) (node (lf 942181) (lf 792714907673067532) (lf 942181) (lf 942181))) (node (node (lf 9597722763) (lf 3244397) (lf 1153056755543883812) (lf 9597722763)) (node (lf 130304812884133) (lf 6715389547731715719196) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147913) (lf 882790749182656534) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 9002839848374808018958) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97316511015053) (lf 10940022812) (lf 140750777352262) (lf 97316511015053)) (node (lf 99517816152213) (lf 918844280247222312) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 140750777180230) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443416757) (lf 9002839851673342902292) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782161559) (lf 14227767363) (lf 1153051260133146692) (lf 118209782161559)) (node (lf 864792845495992472) (lf 7896125293534955274286) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798001593970114710) (lf 9076536749378697986056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 9076843001849941131286) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3260743) (lf 17181818990) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 10200875032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713432342661) (lf 936833943771676680) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 792724803277864972) (lf 1892515) (lf 1892515))) (node (node (lf 81000833945388945089052676) (lf 3342711) (lf 8707691956389057855526) (lf 81000833945388945089052676)) (node (lf 105015240155279) (lf 7822239228152575868956) (lf 105015240155279) (lf 105015240155279)) (node (lf 15772262603) (lf 13959913552) (lf 15772262603) (lf 15772262603)) (node (lf 7315497005) (lf 82473304375316) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 810742494416699427) (lf 1108019660563857524) (lf 12013723795)) (node (lf 31339772796967) (lf 95669054717996) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159329702032) (lf 792711608869699592) (lf 123159329702032) (lf 123159329702032)) (node (lf 135805189939383) (lf 9076897043945958047764) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 31337759285257) (lf 7526956208386795044880) (lf 140751447720016) (lf 31337759285257)) (node (lf 1466523) (lf 7822284277342989189172) (lf 1466523) (lf 1466523)) (node (lf 1007709) (lf 1044931879700856840) (lf 1007709) (lf 1007709)) (node (lf 3408153) (lf 11140792358) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 114361557975096) (lf 548883)) (node (lf 1279055281468375052) (lf 94567664025616) (lf 1153051262549065832) (lf 1279055281468375052)) (node (lf 1564735) (lf 105565330604086) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 891787498916200456) (lf 6241820701) (lf 6241820701))) (node (node (lf 40133852209159) (lf 3473751) (lf 7305739405685070168100) (lf 40133852209159)) (node (lf 10920940896786378440740) (lf 7896026202248525037592) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8486466154191170060422) (lf 698140415144149006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 6789077437138304417806) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046280383705464964) (lf 734172511369134104) (lf 1107976775717814310) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 783720896249823272) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306155323589) (lf 96768164585510) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449944145) (lf 792723704303091732) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516071190661) (lf 918834390481076278) (lf 1107986671322464312) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 105564659515436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 117112149942421) (lf 7231799291609604079624) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753864851676) (lf 7305658333195195957270) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 114362497499206) (lf 7158066364012550996100)) (node (lf 319523) (lf 105562780467216) (lf 319523) (lf 319523)) (node (lf 175926223028280) (lf 116561118134336) (lf 175926223028280) (lf 175926223028280)) (node (lf 193520556802136) (lf 9076842994153359736840) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 84122371432581) (lf 3473761) (lf 1044925280483475492) (lf 84122371432581)) (node (lf 11068532865973856010252) (lf 8265105198911463276568) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333745221) (lf 10403086356) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 8560027918612425900046) (lf 7986798631) (lf 7986798631))) (node (node (lf 95667176464522) (lf 774708756574732316) (lf 891820490170613828) (lf 95667176464522)) (node (lf 64324987412517) (lf 12080021544) (lf 64324987412517) (lf 64324987412517)) (node (lf 1504262754050555918) (lf 936856482887630916) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 13724904574675183108148) (lf 9076545763175022510100) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1677910023) (lf 13423108168) (lf 8560226106682844512324) (lf 1677910023)) (node (lf 35737953443865) (lf 7084369475098456277038) (lf 35737953443865) (lf 35737953443865)) (node (lf 12618104419557713788998) (lf 129751499767816) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3318163) (lf 8707745990788493377558) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 15972810840) (lf 10000375941)) (node (lf 125905692565637) (lf 7895909108658213191704) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 123159664394326) (lf 1630403) (lf 1630403)) (node (lf 843843) (lf 11812306956) (lf 843843) (lf 843843))) (node (node (lf 13624500363) (lf 3482023) (lf 936845490657034278) (lf 13624500363)) (node (lf 8707655931444491223180) (lf 8264916049926136627228) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035209) (lf 1071941933532561430) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 891790797451083790) (lf 15638257865) (lf 15638257865))) (node (node (lf 97316510998665) (lf 95668450738216) (lf 1071971072335528016) (lf 97316510998665)) (node (lf 101716973625493) (lf 954875276826345512) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 130852286480472) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 8560172037099036901396) (lf 2023543) (lf 2023543))) (node (node (lf 963853893275631750) (lf 14362001475) (lf 9076734941847163109446) (lf 963853893275631750)) (node (lf 516139) (lf 8265096203806836424750) (lf 516139) (lf 516139)) (node (lf 53332287348809) (lf 7305658325498614562824) (lf 53332287348809) (lf 53332287348809)) (node (lf 3408145) (lf 108862657576996) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3391821) (lf 6789149506826970382372) (lf 4765048839)) (node (lf 127005875298439) (lf 7527046284777389129752) (lf 127005875298439) (lf 127005875298439)) (node (lf 7822338331541218279556) (lf 1098963530357309448) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 1107982274752593932) (lf 1990819) (lf 1990819))) (node (node (lf 112709673787531) (lf 3416479) (lf 1153022670817132582) (lf 112709673787531)) (node (lf 131403384971431) (lf 7379562406379015110684) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 15838961772) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 675621313871790100) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46730922074131) (lf 954870334929666092) (lf 882806687940509752) (lf 46730922074131)) (node (lf 65424767508503) (lf 7527082324569524437036) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430150867) (lf 792714907404632072) (lf 14430150867) (lf 14430150867)) (node (lf 16577896633) (lf 101165136543766) (lf 16577896633) (lf 16577896633))) (node (node (lf 10330573028832560988180) (lf 6346382602065745772560) (lf 1153051260938453072) (lf 10330573028832560988180)) (node (lf 4362575925) (lf 7527172400960118521908) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 7305739390291907379208) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 134151559610406) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 130854232637496) (lf 1204357)) (node (lf 103914386137229) (lf 7379481334988652527632) (lf 1153052362329145452) (lf 103914386137229)) (node (lf 4228309039) (lf 116560447045686) (lf 4228309039) (lf 4228309039)) (node (lf 1843421) (lf 936823495189987336) (lf 1843421) (lf 1843421))) (node (node (lf 40133852274697) (lf 3293529) (lf 9002839860469435924516) (lf 40133852274697)) (node (lf 15772000427) (lf 7822284261949826400280) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964805) (lf 96767426281486) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 107761669537806) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 878300893584719896) (lf 1153049059096592422) (lf 1171471)) (node (lf 3691421747) (lf 900814488306286632) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 91269867700262) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 202317522337872) (lf 738671708655091732) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 117108525670533) (lf 918839888039215168) (lf 1153049060304551992) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 7822338316140471222316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364932) (lf 8559964864919107715080) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134156258083004) (lf 891809493309505558) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 130855172161606) (lf 2483101701)) (node (lf 1368227) (lf 7822338300747308433424) (lf 1368227) (lf 1368227)) (node (lf 141300197695665) (lf 112163608428616) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345474257) (lf 1153052355618258952) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 684626317392527492) (lf 3162467) (lf 1107975676206186532) (lf 684626317392527492)) (node (lf 130303739125925) (lf 864776894657396764) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852041) (lf 882790749048438804) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 7305658328797149446158) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 864780749122306076) (lf 1062957276011003972) (lf 9346855575561)) (node (lf 64325255864341) (lf 963870381587218472) (lf 64325255864341) (lf 64325255864341)) (node (lf 663629) (lf 1071964473856475204) (lf 663629) (lf 663629)) (node (lf 16443662517) (lf 1044931880506163220) (lf 16443662517) (lf 16443662517))) (node (node (lf 3691175955) (lf 954875284275494988) (lf 1062957271447437380) (lf 3691175955)) (node (lf 12416639157) (lf 7379562416274619760686) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 17180983304) (lf 118211661586583) (lf 118211661586583)) (node (lf 3482023) (lf 8560181045397803286550) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 134155988795496) (lf 13221666949)) (node (lf 1026915284114751620) (lf 810731499300388888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 698140414741495816) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 9395961868) (lf 1892581) (lf 1892581))) (node (node (lf 42333143932939) (lf 3195253) (lf 1098975077242667046) (lf 42333143932939)) (node (lf 1433647) (lf 7822203199355556839452) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747592) (lf 11141341222) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 8781587005880947834894) (lf 16040960235) (lf 16040960235))) (node (node (lf 792713258540826760) (lf 100066497314856) (lf 130853695766616) (lf 792713258540826760)) (node (lf 134702322458773) (lf 1008922871206674472) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223377) (lf 1108013062084804712) (lf 6510223377) (lf 6510223377)) (node (lf 13798700558169410289718) (lf 936830092259754004) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 963870385950048390) (lf 15033172035) (lf 9076843028238220197958) (lf 963870385950048390)) (node (lf 1564861) (lf 123156980039726) (lf 1564861) (lf 1564861)) (node (lf 53332287332377) (lf 8707610875103090622472) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522835) (lf 130852890460196) (lf 3522835) (lf 3522835)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 8560036937906308562980) (lf 13355786375)) (node (lf 1035927981061849222) (lf 94568200896536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 10403020812) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1153035863212032012) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720901) (lf 89619861667856) (lf 1153029267886997542) (lf 86321394720901)) (node (lf 7010555477762724118670) (lf 105563585773596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 16510050422) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906480301) (lf 11812372500) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801155093) (lf 864786796906020910) (lf 891813887195267128) (lf 46732801155093)) (node (lf 101717107957911) (lf 98967589650476) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134419) (lf 7674512142180183867400) (lf 14430134419) (lf 14430134419)) (node (lf 17248985321) (lf 127553416003606) (lf 17248985321) (lf 17248985321))) (node (node (lf 101715094462613) (lf 7822122127965194256400) (lf 1071984262045827160) (lf 101715094462613)) (node (lf 4094074909) (lf 7822338320538517733428) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 8707691939896383438856) (lf 1827027) (lf 1827027)) (node (lf 3522845) (lf 13154779204) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3440941) (lf 114362363281476) (lf 1204359)) (node (lf 990895282651873420) (lf 95667175669776) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575599) (lf 7822320312737077985344) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 1044909887320686600) (lf 14832803997) (lf 14832803997))) (node (node (lf 79791760533807327459983364) (lf 3440987) (lf 8560172045895129923620) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 109961363914776) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 85221681332238) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 127552879132686) (lf 7449944167) (lf 7449944167))) (node (node (lf 122891) (lf 918841536568459288) (lf 891813893100847160) (lf 122891)) (node (lf 12282405043) (lf 11543085096) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 101166882185272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 1153011674492731412) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822122132367603810436) (lf 1008911880586788928) (lf 9076897063737167347768) (lf 7822122132367603810436)) (node (lf 31339772813353) (lf 7896161321232462676012) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002017000365523092) (lf 91268592222216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248821441) (lf 1107982275423682582) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 13959364688) (lf 4630618117)) (node (lf 29140078370853) (lf 123154966773776) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151792) (lf 7896161338824648720460) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564942032) (lf 5460875833932270125068) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900803498022609030) (lf 3211625) (lf 1153049058962374692) (lf 900803498022609030)) (node (lf 130304007577765) (lf 1008892084880736284) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147973) (lf 1098963531162615828) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 1071953477867782158) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225023080250851340) (lf 954852741669879836) (lf 936857585956028486) (lf 1225023080250851340)) (node (lf 93091568025198314593337364) (lf 918839882200645672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436416017) (lf 108859906261062) (lf 5436416017) (lf 5436416017)) (node (lf 2007253) (lf 7305739396888977145876) (lf 2007253) (lf 2007253))) (node (node (lf 100615582834835) (lf 963886874261880867) (lf 8707908145663846449220) (lf 100615582834835)) (node (lf 106115288703129) (lf 8265006131814288850990) (lf 106115288703129) (lf 106115288703129)) (node (lf 999917328870719638) (lf 7305649318299359805448) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211529) (lf 1153035863883120662) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 135255768875116) (lf 1543577607)) (node (lf 30239724216359) (lf 918817891967893528) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 96767426232328) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 135249326424076) (lf 1876131) (lf 1876131))) (node (node (lf 24740957888517) (lf 3211639) (lf 7305739406784581795878) (lf 24740957888517)) (node (lf 97318524510375) (lf 7896017197248293535772) (lf 97318524510375) (lf 97318524510375)) (node (lf 7181279307) (lf 13154607172) (lf 7181279307) (lf 7181279307)) (node (lf 15772246187) (lf 140747018534926) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675923) (lf 112161125400616) (lf 1062977067220303976) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 15033172008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085524113) (lf 792710509358055432) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880247) (lf 140747421188116) (lf 16577880247) (lf 16577880247))) (node (node (lf 48929945346069) (lf 6346364587667236257808) (lf 1153056757825585222) (lf 48929945346069)) (node (lf 1564851) (lf 8264961099116549947444) (lf 1564851) (lf 1564851)) (node (lf 12691760790363645214744) (lf 882802293115224072) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326229) (lf 101166210285606) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 828759099465728036) (lf 11208417415)) (node (lf 57727112241189) (lf 7895990173451506008088) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217821732469624815622) (lf 882790748511567884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 1153049057351761932) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479126669) (lf 954842291477438480) (lf 9002902911963730853926) (lf 112710479126669)) (node (lf 8781505959783715618958) (lf 8265060165114212745244) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827885064449117683724) (lf 747687708499165220) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909359) (lf 9932832788) (lf 909359) (lf 909359))) (node (node (lf 86321931657363) (lf 13087653934) (lf 9076689898154307928120) (lf 86321931657363)) (node (lf 135802102669479) (lf 7896026213243641315372) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610181) (lf 9002677715489687502856) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753999134952) (lf 6125057705276382412822) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 101165338640532) (lf 810727101253877776) (lf 1099008059235991640) (lf 101165338640532)) (node (lf 12953559197) (lf 8265096207105371308084) (lf 12953559197) (lf 12953559197)) (node (lf 1728667) (lf 7305793433487435923464) (lf 1728667) (lf 1728667)) (node (lf 3473695) (lf 15570698344) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 286727) (lf 3260709) (lf 2097328) (lf 286727)) (node (lf 1269907) (lf 9664004112) (lf 140753998102616) (lf 1269907)) (node (lf 12684992669) (lf 7379562420672666271798) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 9076680864566774104072) (lf 6510321741) (lf 6510321741))) (node (node (lf 13745036271623) (lf 3359063) (lf 1107982276363206692) (lf 13745036271623)) (node (lf 57728185999397) (lf 98966247473176) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575462789314) (lf 1107970729880502284) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906709733) (lf 9076464695083194810382) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552966797) (lf 10939924496) (lf 1062940778773020710) (lf 112711552966797)) (node (lf 106114751766673) (lf 8265105201110486532124) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886871749) (lf 1044925283906158628) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040902830) (lf 135249863294996) (lf 16040902830) (lf 16040902830))) (node (node (lf 86321931657349) (lf 12080930868) (lf 1062950674377670712) (lf 86321931657349)) (node (lf 135802505322663) (lf 7822284272944942678060) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762089264516544363790356) (lf 6124994647185017716744) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1007731) (lf 9076536757075279380502) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1597579) (lf 3408175) (lf 134153572876356) (lf 1597579)) (node (lf 19193643022) (lf 100065222246416) (lf 19193643022) (lf 19193643022)) (node (lf 1441187619047702584) (lf 112163071557696) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 140746615881736) (lf 1843297) (lf 1843297))) (node (node (lf 84122371432583) (lf 3375457) (lf 9002902910864219226148) (lf 84122371432583)) (node (lf 11068532865973856059428) (lf 7896161310237346398232) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933703852101) (lf 1107970730014720014) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 792723703900438542) (lf 7449927751) (lf 7449927751))) (node (node (lf 783705509597364358) (lf 10201096216) (lf 1098979475960266808) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 918833285130780712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449665551) (lf 936849887965347896) (lf 7449665551) (lf 7449665551)) (node (lf 1675403390463279156) (lf 747678907909849108) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1237015) (lf 954873085252239432) (lf 9076689904751377694788) (lf 1237015)) (node (lf 35737953542185) (lf 7896017207143898185774) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426915254295) (lf 114358336749576) (lf 65426915254295) (lf 65426915254295)) (node (lf 3260675) (lf 8781478923887937257494) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 17181573200) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 7084252369413516525592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 123158993305676) (lf 614467) (lf 614467)) (node (lf 827459) (lf 666609716570521612) (lf 827459) (lf 827459))) (node (node (lf 11476770955) (lf 3285391) (lf 828759099599945766) (lf 11476770955)) (node (lf 130303739076749) (lf 7084324429206577840156) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035269) (lf 891797948437413910) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 9076626824669780443150) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015049) (lf 10469531676) (lf 114361021169744) (lf 97316511015049)) (node (lf 134702322573461) (lf 954873077803057192) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448841) (lf 1044949473161969744) (lf 5436448841) (lf 5436448841)) (node (lf 16443547861) (lf 9076626827968315326484) (lf 16443547861) (lf 16443547861))) (node (node (lf 118209782145171) (lf 14228676692) (lf 1153055658179723332) (lf 118209782145171)) (node (lf 516157) (lf 8265060175009817395246) (lf 516157) (lf 516157)) (node (lf 53332287348821) (lf 1153011673687425032) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 91270471270436) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 135256305746036) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 6420241640352802766872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 85221278679048) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 747674509863337996) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 8781478932684030279718) (lf 81000834017446539126980612)) (node (lf 131404458762415) (lf 7896026204447548293148) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758980235) (lf 1269848) (lf 13758980235) (lf 13758980235)) (node (lf 13429720636300764741676) (lf 792716007721582612) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14161207443) (lf 864785697394393132) (lf 140753998577782) (lf 14161207443)) (node (lf 34638441930791) (lf 6715425585324827770924) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008921229187940496) (lf 5534689829625983565832) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1112522164304265398) (lf 90170020102166) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48929945329673) (lf 7822104113566684741648) (lf 8707908152260916215888) (lf 48929945329673)) (node (lf 1400987) (lf 7896071253637961613364) (lf 1400987) (lf 1400987)) (node (lf 680011) (lf 1098975075229401096) (lf 680011) (lf 680011)) (node (lf 3424537) (lf 127554489745446) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 12348751928) (lf 77978150488493595035746308)) (node (lf 1279072873654419468) (lf 6641611572038928285712) (lf 1153052362060709992) (lf 1279072873654419468)) (node (lf 4362592311) (lf 109963377180726) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 8560181037701221892104) (lf 6241755165) (lf 6241755165))) (node (node (lf 40133852209157) (lf 3539287) (lf 828752497295687716) (lf 40133852209157)) (node (lf 3154485291) (lf 8264961083723387158552) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 10403037198) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 90169483231246) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046286980976582794) (lf 878287699444989976) (lf 140748629147686) (lf 7527046286980976582794)) (node (lf 105564995960976) (lf 810742494416699432) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912724033677) (lf 828753601303609382) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726417) (lf 6789140490831622602772) (lf 7315726417) (lf 7315726417))) (node (node (lf 117108257235077) (lf 12215148598) (lf 140749837107256) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 7527172396562072010796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 7305586267904576503816) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753864851644) (lf 8560036930209727168534) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 1089541) (lf 3424565) (lf 13288276038) (lf 1089541)) (node (lf 352291) (lf 7527172381168909221904) (lf 352291) (lf 352291)) (node (lf 175926223011896) (lf 8265105220901695832128) (lf 175926223011896) (lf 175926223011896)) (node (lf 193520556802128) (lf 1153049057083326472) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 110510650499205) (lf 3490145) (lf 1062939679261392932) (lf 110510650499205)) (node (lf 97318390292645) (lf 117657945423896) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166948361) (lf 738675560972320788) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 8781388847497343172622) (lf 6912794663) (lf 6912794663))) (node (node (lf 95667176464518) (lf 783715955829489692) (lf 936856486444400708) (lf 95667176464518)) (node (lf 33538930286629) (lf 864791188308672552) (lf 33538930286629) (lf 33538930286629)) (node (lf 1712209) (lf 107762542116932) (lf 1712209) (lf 1712209)) (node (lf 1675403389523623988) (lf 828759098391986196) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 3691192343) (lf 13422362691) (lf 8707800059272789360708) (lf 3691192343)) (node (lf 11511025036863824265240) (lf 7896026214343152943150) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12617969311018801217558) (lf 130851011411976) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3326211) (lf 1153029266813255702) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 16509747288) (lf 11074117765)) (node (lf 125906229436549) (lf 8264843990133075312664) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663171) (lf 698134917183275016) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 101164465455116) (lf 942187) (lf 942187))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 96768164036646) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 94568469331996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044949476249747652) (lf 1098963531296833558) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241481) (lf 8560181040999756775438) (lf 15638241481) (lf 15638241481))) (node (node (lf 114908697043081) (lf 107214061027368) (lf 140751448440912) (lf 114908697043081)) (node (lf 134702591025317) (lf 1008918473160097832) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448785) (lf 134150821412952) (lf 5436448785) (lf 5436448785)) (node (lf 1684411689229664342) (lf 9076680871163843870740) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 963870386017198226) (lf 14362894422) (lf 1153035867104346182) (lf 963870386017198226)) (node (lf 1007679) (lf 116559910174766) (lf 1007679) (lf 1007679)) (node (lf 53332287348761) (lf 7674593206973476683784) (lf 53332287348761) (lf 53332287348761)) (node (lf 3457297) (lf 114360215797796) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3440973) (lf 7231871364596804927524) (lf 9597689991)) (node (lf 819750800901554310) (lf 7822194189957278826520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412634141899923931268) (lf 1107970729612066824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 1153022669072302092) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049483) (lf 3383707) (lf 7305793449980110340134) (lf 95118293049483)) (node (lf 131404458746023) (lf 7822284264148849655836) (lf 131404458746023) (lf 131404458746023)) (node (lf 42336231399437) (lf 15973179502) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 1153003977911222292) (lf 15906676941) (lf 15906676941))) (node (node (lf 46731190509587) (lf 11544059948) (lf 9002893914660080746552) (lf 46731190509587)) (node (lf 65424633159703) (lf 7822230229749414133804) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309199059) (lf 6789068426640514777096) (lf 16309199059) (lf 16309199059)) (node (lf 17249001705) (lf 108861718052886) (lf 17249001705) (lf 17249001705))) (node (node (lf 10330573028832560988168) (lf 6420169578360718196752) (lf 1153052360450097232) (lf 10330573028832560988168)) (node (lf 4362575917) (lf 7822320306140008218676) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 7674674271766769500168) (lf 1810643) (lf 1810643)) (node (lf 3440925) (lf 135251071254566) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3457321) (lf 135252279214136) (lf 1335429)) (node (lf 846763051944411276) (lf 7822203192758487072784) (lf 1153055660864077932) (lf 846763051944411276)) (node (lf 516151) (lf 117659958689846) (lf 516151) (lf 516151)) (node (lf 15101304989) (lf 8560226073697495678984) (lf 15101304989) (lf 15101304989))) (node (node (lf 40134926016521) (lf 3342681) (lf 1153022670682914852) (lf 40134926016521)) (node (lf 11745452171) (lf 7896071238244798824472) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 828747553117241358) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 108861181181966) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154255887) (lf 878307490654584856) (lf 1153052357631524902) (lf 3154255887)) (node (lf 3557187603) (lf 918828887084204072) (lf 3557187603) (lf 3557187603)) (node (lf 8117504253868195217548) (lf 1044926383417786406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 202317388120144) (lf 8707601874500905631764) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 117110136348821) (lf 954868679756505152) (lf 1153051259327840312) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 7896125292435443646508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990909030104334484) (lf 8707538817509052563464) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105569) (lf 936845489583292438) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630585349) (lf 3178809) (lf 134153707094086) (lf 4630585349)) (node (lf 1400995) (lf 112159850332176) (lf 1400995) (lf 1400995)) (node (lf 869299194305118384) (lf 116561655005256) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564942032) (lf 9076897037348888281096) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7379382255801213173892) (lf 3260771) (lf 140748494929956) (lf 7379382255801213173892)) (node (lf 130303739125901) (lf 918820090991149084) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874249) (lf 85222083985428) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 747675609374965774) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898509) (lf 864776894858919964) (lf 1098986073030033476) (lf 44531361898509)) (node (lf 64324987297813) (lf 1008906378532012072) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448785) (lf 1098986071620747332) (lf 5436448785) (lf 5436448785)) (node (lf 16443662549) (lf 1107982275289464852) (lf 16443662549) (lf 16443662549))) (node (node (lf 3691175943) (lf 1008918473160097859) (lf 1098986069003272260) (lf 3691175943)) (node (lf 106115288719513) (lf 7527136368864564609070) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804653068487) (lf 6125057697579801018376) (lf 135804653068487) (lf 135804653068487)) (node (lf 3514795) (lf 1153030366324899862) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 135255500439656) (lf 13221798021)) (node (lf 1026919682161262724) (lf 819738698689347608) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 55531042086981) (lf 10402988040) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925349) (lf 129751768203276) (lf 1925349) (lf 1925349))) (node (node (lf 24740957921293) (lf 3277173) (lf 1107982276497424422) (lf 24740957921293)) (node (lf 34637770711055) (lf 95667980976156) (lf 34637770711055) (lf 34637770711055)) (node (lf 1044949476249731208) (lf 1441947) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726091) (lf 1153035863346249742) (lf 15906726091) (lf 15906726091))) (node (node (lf 936828446616682632) (lf 105564055535656) (lf 134152230699096) (lf 936828446616682632)) (node (lf 6936804533563976614036) (lf 14227767336) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 140753058881640) (lf 123709085556937) (lf 123709085556937)) (node (lf 1684411688424226870) (lf 1044916484390453268) (lf 1684411688424226870) (lf 1684411688424226870))) (node (node (lf 1253401) (lf 15033983072) (lf 1153049061244076102) (lf 1253401)) (node (lf 1548467) (lf 7084369478396991160372) (lf 1548467) (lf 1548467)) (node (lf 48933972287513) (lf 9076545756577952743432) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178773) (lf 135250937036836) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134610055) (lf 3408207) (lf 8707610890496253411364) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 7084333434206809341976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839069255) (lf 738675560435449868) (lf 5839069255) (lf 5839069255)) (node (lf 7047258181) (lf 1062926485121859596) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743109) (lf 878296495001272336) (lf 7674737338654227218470) (lf 95117487743109)) (node (lf 8781505959783715651750) (lf 109961632350236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 16509788278) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 101165002326036) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46732801187861) (lf 918829992434565166) (lf 8560181064089500958776) (lf 46732801187861)) (node (lf 105015777091751) (lf 7084369473998944649260) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 666607517547266056) (lf 1744981) (lf 1744981)) (node (lf 17248985273) (lf 130851950936086) (lf 17248985273) (lf 17248985273))) (node (node (lf 101715094462601) (lf 85771570872336) (lf 1108013059601662040) (lf 101715094462601)) (node (lf 4094009373) (lf 8265060178308352278580) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 8781478916191355863048) (lf 1827019) (lf 1827019)) (node (lf 3359007) (lf 13288996934) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 13154058308) (lf 1335431)) (node (lf 8117414155484147122316) (lf 7084360451406527102992) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 109964048269376) (lf 12819292335) (lf 12819292335)) (node (lf 1810637) (lf 1062924286098604040) (lf 1810637) (lf 1810637))) (node (node (lf 79791760605864921497911300) (lf 3473755) (lf 8707745998485074772004) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 7822338305145354944536) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453641) (lf 1044920335231418382) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 129751902421006) (lf 7986815079) (lf 7986815079))) (node (node (lf 3154239499) (lf 954870333587488792) (lf 936849889374634040) (lf 3154239499)) (node (lf 12148170899) (lf 963865983540641832) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 108863463579718) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662515) (lf 792724803814735892) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230220957885309074) (lf 12885426211) (lf 1153055657374416952) (lf 7822230220957885309074)) (node (lf 31339772813337) (lf 8265096202707324796972) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653250196) (lf 11812274184) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3162371) (lf 7305739397988488773654) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 127557308317776) (lf 2483200005)) (node (lf 29139809902597) (lf 702645107438092312) (lf 29139809902597) (lf 29139809902597)) (node (lf 1153027620231119024) (lf 8265096220299510841420) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589668560) (lf 78074720927756) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 900803498022609028) (lf 3260777) (lf 1153051257985663012) (lf 900803498022609028)) (node (lf 103915728511117) (lf 10469310492) (lf 103915728511117) (lf 103915728511117)) (node (lf 110514274869385) (lf 1107970730417373204) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 1107982274886811662) (lf 16577781959) (lf 16577781959))) (node (node (lf 1225023080250851336) (lf 954848888547205148) (lf 108863463030854) (lf 1225023080250851336)) (node (lf 93091568025198314593222676) (lf 954868679756480552) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 794705) (lf 1044943975603830854) (lf 794705) (lf 794705)) (node (lf 2007221) (lf 828743701202665492) (lf 2007221) (lf 2007221))) (node (node (lf 118207768879251) (lf 963886881576763476) (lf 9076843027138708570180) (lf 118207768879251)) (node (lf 12953526453) (lf 105564793733166) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553951382) (lf 738665111585325064) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260681) (lf 1062931982679998486) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 17181802604) (lf 2617319431)) (node (lf 88858040197222780681601030) (lf 954846689523728408) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943859833552900) (lf 828747552714588168) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 17181016076) (lf 1925351) (lf 1925351))) (node (node (lf 42333143932933) (lf 3252619) (lf 7674674288259443916838) (lf 42333143932933)) (node (lf 105015240155303) (lf 8264952078723155656732) (lf 105015240155303) (lf 105015240155303)) (node (lf 5167996939) (lf 13154345028) (lf 5167996939) (lf 5167996939)) (node (lf 1071986469458493610) (lf 8707908115977032499214) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10109185075051545919507) (lf 123156241842216) (lf 1071984266475061352) (lf 10109185075051545919507)) (node (lf 9002857884217955877012) (lf 6715398563727063498796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734856) (lf 630578720528236552) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577781975) (lf 8707908119275567382548) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759301641) (lf 6420151563962208682000) (lf 1044949469739286608) (lf 31337759301641)) (node (lf 1564843) (lf 100067638165556) (lf 1564843) (lf 1564843)) (node (lf 12691792317210438467608) (lf 891809492369981448) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162391) (lf 107763280150566) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355901063) (lf 3375445) (lf 891809494249029668) (lf 13355901063)) (node (lf 31338833174537) (lf 95667712540696) (lf 31338833174537) (lf 31338833174537)) (node (lf 127008023060679) (lf 85221547114508) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 1153051256375050252) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552868493) (lf 954870333050617872) (lf 9076689888258703278118) (lf 112711552868493)) (node (lf 8781505959233624260750) (lf 112160655638556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 828752501791981604) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040935654) (lf 127553281785876) (lf 16040935654) (lf 16040935654))) (node (node (lf 99516071190675) (lf 819754099167117364) (lf 1153030368606601272) (lf 99516071190675)) (node (lf 135802102669463) (lf 8264961094718503436332) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972254741) (lf 9076464691784659927048) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753999134904) (lf 6789140491931134230550) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 828746454143238280) (lf 864770297587630096) (lf 140753326932056) (lf 828746454143238280)) (node (lf 1581245) (lf 116560312827956) (lf 1581245) (lf 1581245)) (node (lf 1663131) (lf 7674728314962298044424) (lf 1663131) (lf 1663131)) (node (lf 3490079) (lf 15839133804) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p32726 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2a973c3af101a23a441b52e38e961e42964c1610339044e26d860709f5043e087801302254b1e944862ca57318642308516a553105c0d782248e8f106409082268e6f1d1c39b866ea53718bc944c42b0a0322bc458884e89fb13f42f18500a4ff18142e98628a4d7186c39e879488831ecc3fd41a58c3e1e4a0cfc19f002a069221fc23300921a5c1a78256817f11041ea843e817b02fc00880bc9fcb01c405e4fdf80aa11b23d2c023003a04a23d1c00f0f4a1e8a74fc6db09d53a0603f8e809d3b0c049354e9191561f9e47387e69d13002400092c69d0311342dc86bf091d22fe345846a8b1f1a34368408ba58a1efa003c05f00c2016c09980071d2e3fdc7f08059011504be33c8242800f04cc02e805f00b601640038e891ed23dac045c2e1025d022611a8fe4800f04ec099805f00b6016400380891ff23a64740812e8113001c0448087011604cc02f805b00b2163c7408e911fd61aec45f92b709763f7a748c0590d864bc494f812f07163a747508ea30d3e4adc38184bb0daa3a5493f8e9e9d033a0474882e91fd53a0617182e11d41163e7498fdb20020bc409740078276017c02d8059000e3fe474c8fe305c205e611a86c304e5001e0448087011604cc02f805b00b205e40038e810b1e4bc40978e9c9d034b3c7f3458f846a1b0c1708e9d0982163c973400782f20224045813300be016c02c8e81000e04bc748400782660164361812f000d3a060bc8089010e022c099805f00b63a0445f92b89fcb0dec13a4e8185c21b0c02c8007800e4ada2c7cfe504e9001e11a84bb1d363a54003929b25123a3c27b8e811d3e014c15e869304a905e62268089010e022c02f806100b23f6c36192cf091e4adc7fe8ffb0b4212ec34e8ff5000e4b240bc8fc90aee15f477a900302c2014c1aa81a125c60714954458b8b16163c30052f1846a1adc13952ef81ae2c72964c00900024b22976c32507d14bae30c851aa5d31d143c052e7889a130435a848ca5cb0c741c752dba5a620e2449c8e911751ea63d488930bb94aee0b081d09fcb071452d483b918e20ea137c23504dd22fe02c8fe5259e3f9c226813325763fac35d848f0b7222fc34f8feea5734ae425d92db0e123fa295dc059259e3f9c34e844d026622fc24786550cbe1afc7f792bb09da13dc0038fe91f8e0af437b48bf80b24b3c7f386770b4216e445f8feea5c71b0c2268089010e022c099805b00b23a4c17892cf091e40047fe85a10b7219dc34e8ffb200a22fe95d84ed117e1b2a970c44b0466015c01652df8ada180296ec4bd25994b6e2868560a5074b6c36548d985220b22002c00500024a0a3ecc8eb0fb11eb63d688d89943328430052dba5a622f296cc69900ae11ba96bc8a510b905e62bf8005000205e2941c17b2506177296ac89125a723ac40252d18b42177245fc8bf0f52158c44986270bbd4b3e26092cd8d6a4ada405c16307d1001e34e8677000e000494d86cb01b6230c12187b18f62202a3eec7b10fb9033e10480cea51315fc94452cb85be0b741f452898012000433b869d25114b2633b92898d9649ec22e41798bba4a2444888eb01b21f640bc52c78bba4a1422e527f89ee49fa962c8c711254b0e06581288913113424452b7889a122a956c44d256d1ee6400862f0f7222ca3fbd2ad0fed4b0629492bf8f6a1ff295ec6d50dfd4aee34f927ea5733a547fa82e11fbd4ade361848aa56b1b0413a4277846a09da959c16103954ac62ab8638a453185c91452af880e086a956c8ef114d4aae0ca818300594aa67fb929f1fb5086e30e821aa54f18642cb52a58d7e4a8e226848ea5431134361848ea5270814949529f846a1b0c13b529d87fa10f246fc6130aae145a3e4c8df0f914a6e34e927ea53319dc33e8716a5230814948487591de21d294bc85b0fb7231c3ed48c591be2312941d2830fb120c63dc8830a52b23ac42b488b8d8609d2443c8ef110d21e63f688a88f6b1ed443c481b91da206a3d9c7b3111549de1029276a5271884948c3fd04394a3e42e88a510114a3630f851ca5170fec93052898012000422c92878bba4a1642b928391d62242915c62124554a0641788e70fdd49de3119276a4ff0024000867708b649f6365927b90ae23ac45e5279841204a293bc40b043949d635c86fea4e70a4417b5271847a3f2a937c6610cce1bfa936c6550cae1bfa465c7b5119549ae1fd8436a4d30ef49165267872e49961f182fea4c708dc11c83e8a4c30a44167525f87b20bfa92ec4090dea1e5292dc06f0172004c094525980ee04a292bc7b50f9e04f292ac84b0fdb23b43f65253909620b6476882ca4a30c74927c291249b10041f4524b880606242175249843a086420181a0a48f064410152458d2a11c2921c803248323a44064707824248fa382c7050cbe1c1a91fc6fd1d4122d608b8e92825b04b400d812e90a31ee4428482b8f7220aa3d0c7a1116a194a91ec1c1040120964778824a477058401652398ada166291bc06f025148d6209842b2467089c918c849245f23bc3fb47ff91621ffa916c3f9086d48ae10281072453101c10e47f388220fc421580d7109e084c3dbc7b70fe5489e06b8213027a48963f688ed0f99488e29f862e843708140c5821a885f081410d442d885e0f1c21652218c120fc4108521f8826089290ec4e50a29486e1d1840f0859) (ReplayFast.packedGroup 6 0xe1a1b0c44d06c14cf6119933c848719fc1214e9f889e3a7a97ac28725e93f7e2258fde9d3b107474e48bf889622fa9fdc6b70b1d48a6102922882d3081c0b4429b846e0a6a139c23504e509c611a827089d7113c2754217840a085a10cc2050431087e102821e84b308cc12c42578466095a129c23304a50956119825488db112c2364473889611ca246c44d09190c9e11c832684a308cc128446f889611ba235c44b08d50e2e03e838a8b731afc2dc408980fa02229cfc079273d4a7e040929ea5b3112c96c525d8c3e49729fcc5770bc14fde287846ea7eb0f8c1ef838ea7e715b42dd4fe5828e3f929f8c14701714fbe0a680b491cb12b4472471d8e3a1d9a132c6a3045a4c34132537782c24dda169c073046a0b8413942cd859a0f6416953ed897e4ada9e4c5c3250a17829afc1470169210e2f583d3108622829aec069045a4f249ae935ea6d712b49b5448f889a123a9f5c04126d54fa603a88938d764ada406c6a1101a224c9a053938d224e4a928c41f24a1210e4588842a7cf0ca40d053e580e64e3240ac84710294e66140939890c317bc2dd480d845a1114406886104ca11f41b185a103a14f8e273851aa4f70dcc1f4445b807a036c22d48e580824bcc93d936a8fc723943f1530da61a1b2a95ac0b5002604aa1c5c23507164ad29f0c7a310c50df611a837d0d8209c213ac23504ea09cc1b992caa68f18849a3538d846a4e329efc8a9110323b4440536b888619dc9b548c380be1b2c46193d4a7bb495421253d3888a4f4a9edc2c306214cee04092a08b23164499d445d888611729ecc22d04c94e6611686a327314f5e09a809e911708d444553d58066079c05053d38b4a11f2445c37b11154f4603d92a2a79f22a431453cd8cea4d029c6c6c12719230e46187c2a7974c3c05053c982ba07740dd53c183f24f022d9c5b70b6516e6226807f0b7212329e3c6190b314f1635a848b889a01d424553c38d621b42973c6810b061caa052c27f06d64b9c05253c1808e02ea41ec8ef107a0f4a9dfc15d03ba15fc020817aa77b079c2c085dca75316949d453bb8e320d2a9dcc68701454ea6222827f0d5e4ea49dbc3692701215e22181e910ad4ed62218856a767113435a84c509154ec611a888aa75f1d544728814912b1d8c1c9459f83e602ea2cdc59b0bde167a42bc57f00821774448889511d6229442b88e308ba19143aa53ad8f5a1caa44bc15d0afe06ec2ee87e3108e225a9d5c7630b8111c62258470a7534dd423e53a78bf617dc2dd53a587b20bd23efc0410afe057422e81bb10aa23a43ef46438c92190c9ccc36904c94e4e225805127310d2e43393930ea90d0e1a5834307d1029611680a4a747215c2bf88eb112217829d0c15d03754e7e17092f0a73b198c332802ca7370b540955375a6ea219a9ccc51308dd16ce2d98600a72f0714100438780c24dfa1c1c383070e0fa29cac4bd0da1239642388e485630b041585393914a238a42ec23504e91eb63d6885c891f1d8c2475391a61e02729c7c0c5028a04aa991c02302210296356932281471b5437b400181460004052538d86fa09d29c5c443006e117295dc1f525754e263f687f8a70f0a641f4530fa61e215a3abc21503451d4e3ab864b0ea54e1601b85c2a70708b4356836f04c94e0611686af04c9022635b8088a6ff111435585a308f94df617192f0a6f7230436553658d460da49b2930d26dd4de694a8862a6ef0d440d05375914a204a9b9c5f70a294dc6161851302194dbe33986ca8b87110c340857d08b917062e085f50b854ab604092aca6db15b42df536b8afe1172922c44b24894da69a0806126cf23043e0c0a1072b22943e0439387260f741ca52f584564bd29b2c22d26bd4d8e00a801103954d8600881cca6bf1a8c0348264890f1134243535d90221f8646387e086c301ec245435d86c20f5c1ae535b8c224d663128638911702044455357831618742cc41d383a63bdc0f3900e83a707940f58efc839f074c00e81cea6ab4d549ab8fd3050a40429abc28905163f2a9aacdab1b420a1c6cd53538466013c128535188264b1a9a7c3ab073a0e9c544534da69a3bf480781db1ee54d369a68ef703c63b929a6c1e903ba3db29a5c16103354d263088638a68f008c0789248a68b155c309851e903f233440f534384320584924482390a6208a9a0c6a10d954cfe14782daa67b1a6412c533b8b1a1802380c6d50e014ce620f838ca66f05840e64ed58a86046c37e8ed4a66b036c57e48c3908e230a121c22b00760a8c121533382c206828a6c0c50219452e8a5914d0e124522997c183265d4cc63ce863e8c83112c308861308e518fe32085ed0c7d21161e98853108920d64738834a65f1874217421d840a0872996c209040a042a995c56f0e414ca643188d591d62352993c0c502514c9611b829300594c8e1b58264a643107421b531f85ce1c0298ec44500da11f2396c72d2637201c46bc8c711ad4c6618e83e8a62f01540ce5315846a1af43375313a4821eea988c09f100b2014987c8eb0f794c3692088baa617218447487baa6130a4417a488391ce220a983c22b251e091a982c8a90c594c0e221845aa60323a443052ff9f923ff413e8fdaa5fb08ac12152fb80e202da97cc4430cee12a422d52f785220fa2158c2b107d14bd61988679007e0912979c677095a)) (q (ReplayFast.packedGroup 6 0x7a42bf8041250e1172a7fc68d29fb012412a54fba81613140e280baa8171314a0553958d164e52a7cd4bf06664b6a8e1c6890d16470a402c1e52936201400054f7808652fc94785c2a47701dc91d42638d5e098aa79c679006a1ef43dd92d3248204bc122944107e60a3ca7940078142001c00054f38d46017ca2093d9062a1054a7954f587e60c5420a828f29e71f4c41382daa9e30b5409654ef80f6224a9e5c03703d64f2c2e1536b80664f54987936aa84f160ca1354ed8b42075244cc7b5113123be03c88eea9d71a8c36549df8242277aa74c033095e51f2a73c04f04a95396424842aa9ab1a64a6a54e3900a0912a64c05329914f9e34293e68e3f1c7c1934757809a1d5aa3cc69900ae51e2a70c0530d2e0d5412b54df80a211b2a6ec69900ae11caa6dc03701414f5e018805b27ad53660b0834d0341535e1a78256a9ab015c23854d385c24e3a9bdc39526f5534625d88b6a99f1a2c26388b6a99b015ca3d540f80aa503a45bc051116d532e27f88711131529634594a4a9931a34a63c34d04ad531604092dca97f0ccca5f54c380fe4b32a60c685260552be35a94aea97f1a0c12254018d0a5002a5ec4c70da152ee27286dea9730c741c852dba5b60ebaa5bc6a904c52cc61c98369166152d60408274a9671aa402f813905b2027c9898262a963054418854af89820d82a56c6b50da152ae03e947aa953529c13a865504ae09541a082af25960fa41bb826ea94f0ae41a48250a94b12f423754a3855e0fa2a50c2e508620c3aa4fd30b0139527603980baa93701041988244a93301a41b493d8a92f1a5c12b5467a8ce22f2a4ac31d083e0e42a49c5ed0b7d524632a92b6a91f1004930548d832248e2a45c1bf02d1522603881f70175521e024807328f552163468254a90717d431c548180861a14a3e833128ff217c3d88244a8fb15fc22e547b8d6e1a34a3cc85d04e6095c9288254a8ef1a6412b54758d320952a39c2bb04a951c60ee946fa7a616943d4c7a910c94f860ae80c300724f82a36c07103ee02d29f0c44527c24f4aa35c04904a14a0e97a8679250523b6020844302ba23b49df546980e602d2a33d2d30489519603a84c50171518e03a93b2a8c313b42b0545f8096132c05c545d8312100c310842ea8b701bc99353e780861174122857727cd5106351828304c5147e02f828327a9146628c85f10a3d50be9208f872702008ca17539b808251027c3c6af00da49049cd826291df0bc44774f839f0616947c352f9917a4a5429b92f8a7a701ac9e954598e6219baa2bc7190b861d5444f885aa8ab0edc21b4f7f8b4a3dfa063c3e9056e1b6406354538c5a1f544545451863a0d5a995c3252655513e14c866ea89b1a3c3c2544b8b4e1d52a24c7450e8611caa23c59308e5031e063829aa8231dbc31f4f81a8223e02a22c6b10e01510e2fa8596a85316947be4ead80ea02d2747ce8f28523ab2a20c57f08b14fbe19483c49d5b4fbc75684c51f9950fe16a829d061550f621a830ea87710d41884ead9d5a3a3a2efd37f0b46177aa1cd26f0ecd50de30a878c9fa31fb49104ead9fa201d47e794371d5a1c34a198eaea73301a49cc543780ea3f3c29292a30d763f52a1ac3510b294e8e9d18852a8671aec95154318cee1b2a979d295117a4bcaa17c36303a150b60c28168a85719d436553f1807a4fc2a14c5231f9d509e340845ca84b0f541cb542380965086345846ea83f0c741ac541d87fa10ba9f7d3ef1d1d3e1e2d590b49f073e0c2d18f868bbf219496285de9ecf3d9c7e65419a8320bfaa0dc073017150661f1838ca82f0c8c0b45249a49241f2a0ac5f70c71504e0399226a82316942d390a8a7df50347e8d3ef1f9d3d9e7e885a51ecd503e2c99244a81b01d4244540b80ea23a2a04c5391409501e27380cea80b340c3005267883e499aa01c36906d63e1aa00c4f326054ffe34386d0a7ef01c40e64e9f8192142474f53f189e64be29f7c5231f994fae348846ea79b107c1c753b78d6249b436853a981d200b29b4c79d017d4d9635892bca6bf185c10c53438bea1662924d083050241aa913c2e311df1af413948ed8fb6003a475c6c3091923a635a848c8fbf07743ef489783ba225a473c4a526d12386102934291a3081492448cd87ee489a22dc44308b5029602f80a4918f01b49d448b985024d9245bc44b27ed22c603c93f0915f01149f748a580de4d7a451c4a12799190e0348642914301b49db412f845604ba089c5330225091e1158246848b08ac12244598886116222fc44308bd099e116826684bf08b412f447d888a11f2131c22d04c50986116826090a712b49f5415f90a6057a400c85310011fd642987f48fa3214c3e8483f916220fa43dc8b1115d211e458887a8fd322c43f447af908e1eba3e1c8470f851eae45287aa90cf22944334871919a21c240bc8cd102d1f3e46687ce905f239c41747d591da1f523e9c8ed0fa51e9e47687a690db23b4436484191de2102419c8ef1065227e46388e08f8f23ac3e3479f91d21e7a38dc8d10e35194e45c8652913b22dc32945eb914617aa44dc89d0bd5226644f85ea908322642f5483f914217aa3eac89b0bd50f4e42083d28fa720fc1e9415f8faa057a3d3c7d302bd003e3d3800e8f3f1e7c00747ab8f56003a3d7c7af001d4ff635d8486a70301b49c043878946) (q (ReplayFast.packedGroup 6 0x335413e8cea996334643bd96511a9132be6888cd698f331e40a98cd6992b1dec3c84aa7995a2a9c66e4c79ac42069c2fc85f30bfa02f405a8491099a130c02c806f00e616f4a1a8597196232bc3498d1104aa0b1c63c8d33197234fc5538d4a98f308b43518c9518f2348468f93e1196532be2fe85f30b2e17e40d385bd195e34046818aa71a0a09f46a54d039a7e09f46814d019a0209f46994caf997209f46574d11857a5692658c5fd0be6165c2fc81a70b7a34546898d1119622a9e2d2857f03ba2a9ab39c1f72c2a51b2a6bc69729ad58b62c9962ca72b1ad49ca567182a61582510ca0901c22882921d24325f959be0268108acdb053c02280b8acd7081c1048235010200b2b34c68500864c4698892fcacc30b84b30566784f6027ab32c3370b062fd2b2dc0890d6e17e42fe80812cb5598e0088130acc3082403c8130acbf48c42144179810205e2b2ec81f1099596e951938d0b7d354e68482891aa5591e68682831a45346600f80210d623462277c4ef10814c5636a86bd07c20f943439647262a1d741c848c78946231ab2cc1e10b4a540ab2bc65b0cba00b2b10c69100961324b10561bac363372b2ac7990879594e35b93feaca333842908ceeac9f081c104844b009600b2b26c089199905be94a87a302de1162b25c7310f2159263988720ac8f08d468c56458ee616fa68cc68707ca17f436a866f0ef21dcc3904c939a32344c2938c92ac87140491156418afe1ea2b1fd427270a32dab09c3db07ca543cb09805306b558f61ed83e50d6e543cb09885d0e7e014cb1dc3b506b558e63bd87790f2131de01a803118ed574e02995d2ac6f168423e49019202171c47f56358ede31c2b19c4b9096234baa18c395118250c2b18c055269511f6030847cac5f081c1028053033958b61aa81a2ac571b5498a56298afe2502a1ac207040a17cc2fe819d286a066ab13c6912c41589632f86f6ac47092416456218a1a11bab0ec061050a5872b0fc27f2c3b07ac050539d840e08249ce5619ac32090ab0dcce1092e33aab0cc809072a001ab0bd61700ae012c62c561798c20124680561586f64d8a9d0c05d03b24e82b09c20704120954119865b005958462098428ac1f052493c560d8362088a971c61b080a4b8a3d4c5a30f524dfab05c6c3010251e2b04c34f04a5581e0708212aa3f14cc30380e10426547c3a456058d221a3c2ca56038db61802b00c237046a0bd2affc6090db957f693b804d2b8d57ee2b68596aba70d54ae955f9852e0bea3a4c6072b051ce639c87490cdd57de0498140911b14a43da888cabeb1824af9d5df2be321e431655ef8a8257b630495df2bd721e431755e98fee18c2af3c7d11165579634a940f08e2040c10f55e38bf617dc2df55e1844e0ab63fb862c85530ab41e482a8abbf0fdc06b8212abbb18743cb873d2bb1576e30b863aabb3102c3c855d78ad2172c2c4558b8c46562aae3c6232b8d42e60c4835ca0ef370c85c828320ed57563638780aba71a5c12c42fd8c46492a17cc2fd07be0be2ad3c4032b4d57462b488408af315e442055cf83860802ae6c6172495572e07e9276ab931e5c31f55c7881610baae2c40b24ee14440d255a18c2a5682ae1c6c104e1570605f95bf883a0c2aadec3c32b771e6421d55b987fe1e6ca8355b7883a0ff4adac3c30f3a10eaad9c3ff0f2556c611e8338ab5f17bc2df55ad87f20ef421d42db851e048416d55ab8ab618faad4c41d060a10daad3c189042d5696349825490570b6c415852aa4d3107493455a382a218faad0c79b0f25567e1bd807d2565567639f8358ab371ffc16d55218832048437e84db0a6a5482accc07d04dd20761f98315073a08f419c881d0559565e3498252ab2b1bf416d47ff8ffe20a2ac9c6112a4956461fe843aa52703f4949558f87fe1e64a955269860a49a2ac6c28f0555562e2058792ab13102c10d481d905e2072ac3c55f1f9d56160b58586ab07136c27f463d8c4a18f2ac0c7972a5d55fe34780a2a67309a499c5455883651529b4c3c326d155f61fd955b2a8d55ee3cc80beaaf3156c309863881d703dc0755577874e109a075c0eb005955d618e835aaae71cf4ab655718bee146aab7c69108e122164188884aadb10243cb86150f2155ae26d84f8aad306442cc55678c2e48a4217804d01de05f40164835906a1feaab2c6bd04e1557e203955eaac709ec86855618fea2212aafc6172a3155763498256aab749dc31182c30f2555660c4835aaa530fec1809528aaaf15b42de555581f649daaa9c6152a49554626d852aaa9f505428d554d82d60d72aa5c19106b5552603c802caa8f0f0c05f55458ac218faaa1c0ff059d550695f852aa8731ae4a1c553f883654f61dc8436aa77106c1dc843aaa730ffca9555378d7e121aa9ac1b908ee4b041145521aa4214aa36ec1710421033616780cd0dba13aaa99c56d0b2954c60cb842eaa5f1cfc3c8552d8e7a1e42a95c3052a53107421e55278c2e5072a92c6250c75548e308863aaa434afc114482b905621f2a8fc8710fe1547634b8252aa3713ac300551981f608723f2c7ed0fc9545e2cc95158b2a544e02a93eaa45b106c1d8922caa23014c128550f8d1a094aa86c6172521542e30b821caa1301fc244550788360edc21d55058f9e1ff2a81c05f09461abc050930b08f954060f99336a50f) (ReplayFast.packedGroup 6 0x32a24e4c20504120b0c4e4815109a201442898110939308141618aa7021e014428884d091db0f941428c910f5f149ca0243e5992e149c69243979a12356414287731a55022e35288ed0116594c352966118a217e42fe839718aa01f41c5937d18d60f942dd84c10a4a31921f2cc510d6e4a8c9be8c6b0a4e318a1cbc08b0d6e1a94b308c51072e4ec41388cad18c50e5e35281a707c20f94b1a839081171a9463383e10be60f942fe8c5b011631543d78c5303ba0e5c62f8cc7071a07fc13c83691a22215cb0b85970afe2a2a1cbcc5518a6319c0ee8c5b0bf20f841f285fd0ee616fc1cb8c6f06de169c0fd8a8c8f5f1a940458c5518b6319c2fc83e107ca17f44de8cc70ee616fc1cb8c6f06de169c60b408b8d4a316c3d7808b198e26f60298d1081171a9463382070ee653240fa8c6f18b21ab44de836313923184a1a808b008600440e685a10ef2515c63649c9840e081402a83b5033526f62fc85fd2566073c03f85ba8f5f1a943d78857198e23b63bd8c7090af015c68847af8d4a314c6338c6101161ebc3bc8cc71a2200443b58c5f18b6081c1f083e5071e31bc0ea836b0d5a168442b47af81161a946338c530afe010463686810b86216c46b869f0ee631bc38c87248d3f1a941ed83e5198e0d6c1c3c2bd2a1d022e3528c67092212546808c62805f33b43528207191a0e1c11d86931a220af40299609002200bc129832901161a7cb0b8c6918ce314c6368677095a51f42bf885b0fb64b1446b93bf25ce315438c8c6f06fe072c0ea81d725a11a7e675828319a9022e67683870d260af41298329191a5824688805700a6166c0178011009e08ec35285f90bfa3304b30938d0b7e26f43d7808b193e32746458ca5193258cc34f93848f5f332c6628cab19923344667867729d215fc38c93ac8117016c0458d4b1a5e31fc65b8d4f2c6604d40ec93912c7d022e04585a71aaa34e465f867729d21a7e94b93be8117272434f8cbf0116321a34fc05b11da32e465e8cb518e658cc34f938528ae110c061885f036a1eba476c08b1902321463e9633270a1c643d6408b83c2016c09a80c311da34cc69b9633277a022c04e49bd8bf217f42df802f2c2e319c6298c4f18aa31446378443277e15fc0ae80c300c6169c3eb89bd0f3d0e1e3528c570d4a329c6498387010234fc03c8ccc870f32343528ca7198232c46498d07006a352c0f0805d0bf217f49c68d550b7e31e41c387bb013a124425188eb1a7d0e1e9808387254234fa63cc6a5194e324c102813318f2330c09a81391902351c1618511021d330610385f90bfa01f41c5837b111616ec0ea4c938512334a646c6a519ba324c6468cc09927317c6498c6899bb1a4c68882bd00a6094c1ed83e50e7e0d6a64dcc9b18d2316c1408c5e99b30af4b1e4cc7998e316462d827918bd2a9e1028209154d32ce685827b1a35329e6598ca718d11eb63d692e6999b1c046a985271987327c1448c908e031af417187009963332c1448cc2995b0b8c6564c9b993632c2663ccc7050a09fc67e4cc79a1e09ec67f4cc19a520a2467f4c8d85163232659ccb31a2e09ec6834cb385060a2467e4cb19a520a0c6874cad8a4e31aa653cc5b04fa316264dc28b04fe345a649c28705163162646cc69050a341a63cc20905c2049a5d7c1f301692a9e1618108912f1a4c16382548d4b335c63c889700e2081c5d7823507161adca09964f19ea21749ff8cef19ba1a941b18491098a32c46738ce1039a54042d181d7276a32b244bcc7919ae2a9c44b8c8d175f2ebc66a4c8d99e2011c10383db040a0f842f983e50bfa08d403986b72c9e21741c8876b06b216540d14aa7912e31e46608baf19aa08d403986b72c9e4ffc26281fd154d2ebe44b8cd904f22eba63cc89719b233ac1438baf99a633c466b48978bf217f463c81d703f207dc6498baf046a4e34b2785bf191a225c475961b198233846738cad19ba33d40359640912f08d4b2781f703f2081c104849101624e74016885d089a0d8c6608ce1195a01ac66e8ce70b4a225a646c6b7077621725d7cc7903ee17e42fe8baf19365914a054baf99262ebc93c814719ad2ebe6498c7903ee0f9c1f08c9b194e02cc058939d1a062ebc1e1830f0dfe0bfa5d7cd03273a17e42fe85bd07ce0f841f282f50e061dcc1cb8c8d0ef62ebc68d4ca7994e02b49ce93fe994f1a1c1f383e119ae4f0c17f83c3061d324e63c81f700de01cc03a8c931937335c6598cf119a5324e2fc85fd0b7a0f9c1f083e51a321dcc17f8397191a324c5d7cca71936350c6a08d3b05b20dbc2d38bae994f33bc2938c9d194e16941b78c16991b32346668cc698f331e466b4ccd8a4e333263cccf118f2081c6608071039a072c1bf837b19a633946594cf180923442672c5f90bfa32c468085ba996317e42fe84c50b7531e663c804519ae011c024804b196217fc2f9851707b60f942fe8c7519a633746568ce509e633e43c4835f0b3a59946784cb182a632c405e4d018d0e52b2658c4c3154f17e42fe81a70b7a17cc2cb8ce1154e339a657c73f06bd31e60d385ff07b617cc63c8caf19ae229465880bb115e02d46818d050a2e344c37b83032c724e741398d009a27081c10496569a0b17e42fe84cb2c9e12fc2de823519663a3a681c207041219a4335802c996301d40398caf18f232c4680ccd31967)))) (q (q (ReplayFast.packedGroup 6 0x587617e937d0e7e10145858bd52c3a2e9414780d707e210ac3f9884b0c06206c3ca86e10555587658583f10e7e4974b078c46ac33150cb0c561b8a9e310ab0ccd592c2f046492b56158a9e3202b09c02f18ea2af406c8b4eac1f52d463c5607a71231e25cfc16b03220844106860d01ae2e7a6a9c3f1188e354cb0356098ac6150c8065607a7ba31e2adec61f0c3656f269ac79506ba1b8469a55fb8a8604f2af2c1191c7d57661ef82d0ab7b0fc49b88c79195a2e62ad2c5ef0b79568614b83e8ab3f070c24085c0ab3717bc2fd851caae308ec1ae5435847250d2ab4c8492acf48bc9ce555b81a21b84a4755598bda55c2aa4c40104961d0c1ac553580de02e29f3c10727cd495e92b87fcaa6304b4749551fa4620892a8cc20303fa01c405c53578ada4d5aa80c207063e493aa74c249031a0d72a69c1170832089aa60c81f0fe130465748c79182152f623095faa9771c643d6427380fa09ca0c0c181032600b2a5ad255085552b69178746a93f0d6c1ac962f07d1526e1f183d907ce4ed2a3ec12905fd51e626a850d09a551d619087208f5b1eb466e547386b20d6ca2bc05304a91fa60f687e9109d29ce5bf83a314e5513e2159447909251069178d58a86b0c7c01654278232323aa11c61908c2352c2ca54058e8e1064acd540190e214da9f3c621043d4e4617b939105f53f8e81f8fcf04fa3f8a9dad263289e0fa264bc119192d4eb69548a4ea747013ca42537d88224df29cec4131ab14e4603c885ca70b4954216537d881e2ec29bac117044d4dc65818c79187d4dae09681191d254d1eb2f92a8a67b10041a094a2a647014423953158c42411c288821ca5cf158c82352d18a22158a8e1c7cf23854ace310821d0a223fe2950c07304dd4a5e1a083e8913b1cac46b889ca51f065c10f51c38a86046409f45378a6e560a7cbc2952975359608c92349ab304641134d5590a210aa36fc2950dbd354e208840f17aa494460c4d4f809e51ca668c40319a135360dc82249a9717ec28a4d498802065c083821e9a8f06442cd4d4588c2166a6a1c3ad08593506337876104d60e3a69fc34505a134ee4288d39882610aa69bc2cd05a20a441874d3584760aa23b0c75d0ec219ba699c085028134be06d95f69a57105ca9a4757807e1d5a62fc6af18bd34a61fb951e9a4f017cb0f4d258946587268fc03b2c313476256936a9a331b0ca5a4d17895a4e8a68ac013268d32de3a28cb699631a546584c518d063142689c3ff2b791d2629987489a1f100caac4d0d8812556a36ec3f50db9001e01880068a3f12e428f4d0b8d1652f2684c03b2801341e020947c9a0b01449b8471b8f0e1c6a67fc3f71981321e2028c8699fb01e4a694ceb80865302131c06d04c5339e037960e99cb1a1c8e14ce1895e4e1266ec041284d33660fa959e99ab01c4a804cd3880e5462668c61d2a6131de1fe821a8e3f1a4c63b4347868e1c7a634c69518d1333e226966a999b015ca3a4ccb87fe5682664c6232bb1331e265942291d702044754cc580ae4cf2661c6070a9618ba660c60f2c0d32fe307842924aa581a65ed2d927260b2265dc21d2bfa043265cc195043d32de18e81972c7532d62028cb383221d2c1ad4cb188d61884af24cad8c1a577a63cc60f18f132ae8a381e11f2d32962039566994303ecad34c9f914e18b264ec6090c5932661d0842c992f089ca82813e992b06c41124c9389b6182c2f54c918bda17d4646c7452ad1321e39f878e990b0bdc17d80c52a91320e2a7813c990304f43e5922f044d31fe310821c98fb1bd40d24c7981b2084a63bc04f058e0962446c569111a16ba637c0350cf2239a3abc581066e05ea10ac04d042a4c8c3ab471f82c61c7a636c05f288131ae94a92d327cd31a602a944698cf012c05d4c6589964f12631c0430d0a1172630c07102c207cc0e84c5fa7a64dd4a4c4c5b80e61b04a3c4c599aca3ae41418eb098ab1aec37f4c5398ea04d46474c51866e0912627c011256d2a9e23084d6951b0a740974a8b86d20992476c68511d928560908a1491db010c47649c980861a1497e494f840e08244a6894f005923b6981928f25f9225e26396268f831ebc0f287c11011201634288048f5f1a14a4d46a58d4a27840b989f08d4b05dc0ba89d88d3f19dc981448f8976589a017c02f19ad0f961da83c1039d0e5e686827f1a39022e0278896805f33b4017808b072e0f943528cc70ef632ca1f2c39707b617cc688805307ca325434f43e58d0e0af439f8252872f022c1f288ed072e123c040965b1a560a1466c8d08872f23b41f2808b0e9a1dcc3b583971a220af40089612891f0f944768d410d4a594c4e48d4d0bfe59842f985f90bfa3284248808b091e31dc68487af050a0784b268d2a91db1adc91382e3004201f498a82708f5f016c6418d59026a527c9bf448f8d0e1adcb2984912cc217fc2fc85f30bfa344415e805310ae0044129937d10ba0ed46508d4d1a82356465d8d351a56016c0f5964087cb0f94688801119b10f9635b966101160f943b987af0102123c9d847af8bfe17e42f985fd11d90f96b2996610bfe17e42f985fd07ca32443d78c91098214947e743e58bf21adcb299661011617f414283e5089a02049d884c1254659ac2df81c52c2a325c2928d2687cb022c142966107ca1dec6a2808b2cc20a141f2877b0a4e) (ReplayFast.packedGroup 6 0x186c3ca567988ee40baa23d4470849594606b957aac8b01d405c563985023762b11c68d0d120d72b0ac56d049f118495341938326093c1ae42f7846e08d417b4835906a0dc23a1c3570d2e095239ac31d0e861cd46a056138ada582630c95fb88c21652abdc1190a86495cab15571a5be01f417a5563882e356299ac61924714b7e17d82f51b3b1af442e4d9b8c324b7a63dcdab1b3a09f46cd42a582660a9415b8c7a959b4cd456680d91731539e00980b4951f2a3c6645473ac5e011400d8108854b0efc152533581ae4cd2a00c7ed2bbd4dae2ba860094e729cc5c542a5856e04cc1528c7aa44b0fbc21542a58f320a92835c7fb0fce07b23f9c7450c3a1fca75dc69729ce0d5a656c4331d2531ee186813326d51a5e1ab869706b51f463e88140854b0a9439f8cc8978f0a3c9b8482182d6571a3f9c19724711ede1ac869328e5105675d82a31d4d0a961528b0a87a7011c0ce42a5880a1cfc15b8133178e2f541868cad07ee035c14782a520d60c4c3f987950dc20aac410881f0f6e577c2f2841508220f4a3f9c28f01ae0fdc09986030c3e1fcc0878c7b082932b615b8ba4978f1e6415b8bc7080a1cfc971878f0f221b8430f922517492f3608b9614978f1e6415b8b6301ae101439f92e30f1e1e445e686e10c06187c6569401178d48961fb80d7051e4894a6082aaa93f01dc0e542a587ee1fac40c820d293e0a92835c3f706b20d6c11d816b20d60832a4fc16b2ae120f603780b4882b0c4c18e883d082a302aa02c4f119d54eb630c8514a6e31bf4a02522587ee32b49b85083823257ea835d4c10549374e14390d09b732c2c06b8ba49b6f372c6db82871ba530463f8881f05512d06b288da11fba0a0c8084aa39a1a401a547c3512b8d1f363708536856f55ec0998a8f07320adc841906b0dc21bd4161830f2c2649441e0873f0f9a10b4424884b245e1fb460893ad07e231e49548aa28f9b04cc5a08a9915e63094049854f0c1e03640a08d5b1b72394c3e680bd0992166c3f6816b2cf5420e20095c706a24ad2835ca8f073255ec20083c10e7e0ed4935925d0f2a180ca4f8db996822a645798c2b184a024c0b9854f01b259ec91281408fcb1f940f84d538c1a588a15bca8f08020ca46dc86f10dea354cae38cd124ee0d44801829d056e0b1cb3e8fc91fea1a0c0218247100e235c397857d1ff5354eabd96851b721bd48358a8f0732335c6a9506b82662d0454c8af3184a024c06c8d9f1c9a58bc02296389b733ffc54781330e7e321c92e877b1ffa1c3c6994cb5996a420cab18de4996b36e4141828920d52a3eabd8cb52c8a5a1454781330e7e4974b04549fa4d61e54301842d1092212c91787ed18224eb41f89371042231e40b98aa2a56b188c93b82c30f292a3ea4f8a8f256a2d02a4fc73f0522100418e841f06b2527c15e926aa56b2a64b3c8b41080249442f992b5005d5a16abd8b9f1865591665a957b2c895a0630683f12c4705cc108553184fa3f726a9cd53161532d6a988cb52c3f335c92852b58dc21cfc3ca4cb5826654c465a96812c4655ecb0f8b4115324ad460556238522588cb41c06f00e60bd2b40d57b173e1cfc92e8c250266153c699c5631ff132d6a9883dd083e32d4699961f951e3fca699d57b02662d0454c961f181532d620683dd2af610045cf82fd196a30ac579860d0e7e49741ad8c2502d6036410787eb0fe248bc3e78225034e55ec5cf82fd15e60364100854f1a654ce60e09338aa6355ec7f9953118662ac4b3fc3ad16b954c6abd8133173e2ef408b9530aaf70efcabd50d99bd6436413d9088acd710041a0966a9b7336e413e8dc8abaf05ccaeb567d88e6537402882c8aaf71e64abd840108760f74200873f190e0af41ac567b81b2083ab0fc093035e0e947b6961f1b4159e61d28c0aa8eb15cc3ad873528e9470e20b8d5923861ff2b11c4012c5e588c05a5677863a0e32b3ac1dd1b0159ae15a83e8accb046c7515661816a58bc0238216acb73f6c74982d9200158be02280b49a9358bc6ec4ca98c3a3522644cca918e204d464452b581260e946d04ec99d924ad46fd5657acae0a1413f8fc6acaf367413c8d9aaca35944140827f1b5559467f3828b1b39593e825904d0e124122b26c34507d14ad603792b4ac8b04cc187561f880201c4b0f80b4ac8343b46ec828520f558fe1438fc6ac3f0924b0f563da31e3f040ef8e26ac7701f4913515580e621728a9d15522a21c248a956398036042ab1ac57d22e158ce3708716a51f187494755c3ab864a7c137807d0b8158be6e3827d1c5d589e7f892a11b6953a60b594e8ac3f011c1ab4a8f951e0eb41d18b36951f2a3c1d08a62aad355a4216561d885a10ac1f88ae9949e0e8c57455bd87e20fbc56654e981a20832608cae907e2304269ac74503220d72687c6b90ecd2e7e68782fd174a0fbc202873f07822c2c06b8d35109653a460c831d06b60d645cf823b0fe2207c15283cd085553a61e0873f174a2c2c69a884b07de5872a00d4010fe134d606b83ef080a1fb440d95bd173e34d2687c4050e7e0f0468781890c4642e410f82c70f29343e687873f24ba311c1e094e902662c2c06c961f183249449968c74ac3f1cfc92e8c4707e231e43f6884b2c3b103c2154d0f8782587418e873f080a32d4687835b02d62c2c5ea8c4b07e2104430694b50421)) (q (ReplayFast.packedGroup 6 0x394e348846a9ac71a449914d5b9ac6356c72981351b4d356e09b81391ab5438e03a9091809202e271fc7f70449358e74c8e3f0276358a83ace932d323fe2156c2ad044937ce20992329b830124a9a4dbb86924a5a6dbcdc11be636ec13e82891b6d37ce6e0828b050236da6ddcdbb050641b26e0cdc11be609e41428db69be7438c13d8df29b83424483a827f1b815c36b86970f04fa0a246e8570f9b7e0a0c839570da15a387413d910486bf0f8c1ec835ea1a35c3486390d105163722b86d70d1bca0a046ed570d850609fc891570b87320802b84c2791f915c1e03a8158ae0b01dc03781fe98ff03f463f570388265c0631787f7044d5bfe20c95e0adfb104caf04f33adee378c0f28f32adf73e646f181d91e655be643d8630995732ac6f056f7a242376c0f38f2e9463175451856f5aa5e4e246a656f3803a00440d14229837208a292accff24aa4892660c61b1981304607086e5182233fa419c0e10dca20caabfccc92afe562a786c23d1e195a562f99695005d422611e9088ad9f1c8cb674ebd8dfa3af2b78c3ed1ac92fa611e8be8addf07041348392adcb062c10f47c1806e1f02b68c61d0439565e03b81ccaa7b01f413b549f8256527a10bc101030e085aa73c06f29ce04a2a23ce4d1b3e04d474953e7802600440945375809202d2968c2791f9d3b260b98bfc9b73104ca234c838de21cec3c74bcdaa3a565c3c648359c9a08f49a98fc884db07041dd964b0ec219bc13683928f97186c2ca4221854a30145ae822118660fb420983a7288d153e08b96e319050c4e20393e684434b441fe8db918fa311c110952924ee541c5ea80d12da22f32110cc7d188e153c664862307fa08145ae82a5180a2ac404983ab106a0a44180841d07d25bbc18980d102821f2c110953d183108860d78220906b0a946028b5d15620eac049813317aa106408b883507723b2241ac2a5180a0eac60c9375062a06bc12e8834a5a30a946028b0b07ea36e463e8c470a9e31e406c87f10f9e046409e4db99b720a946028b5d174a08f409983fd0a86562cb73927725a23f3a6dccb5d174a0a94602823d1b725b9265cc61d080e040465c56ef843e538416456ed84fa385ab75c3fb2a752c0e0b88b02add308f47ec55bfab7e10eab73d51d2b2e1e3ab72ce5f26a63f62b71c0d124ed5b8611e8fc8ad4f106cb5356dfa6a63f2aa9fc3ff2a7d5b7618a8b9eadb70ffca9656d987da0cf2b6bc3ed07de2dcab6ac2c3061957e693b95fd19764534afc56d39bc637942508dde8a9315240a056d1882e3062b67c16b06795b361cf833cad97004c01181a0ad93571cafe81a0865b206c3e9832d054d5b1e1f88d6498fb102463e56c5a46610a2b03d6071ab1592e204964aad8748c4a1d56c188120fa25cfc3f5173e54bab5fc117191d049e012801f024d04ae011801d02554a0694086dcad7b01340cd56bb88121bd4394925cad7305ac19c433b862a0cea38ec7830e3a1e123a0c5970b321d0423756b78aca411ab5ac6650cd61bfab59c023002a042ab58c419289d5abe1f8842aac1f0fc4b0756ad8e7a4972581c17516055aae1d493dd0db95aa69788782ad4f0ee421c552d8c3654b2b52c6fd17a92e7e0bb8b9ead470c8c1c856a1881e30620f6c1b103d9516630f9458ad3f05dc720569d82325832b4dc73d0efd5a5e3078536ad2b1b84ad954598dde1cec3c641a58c3e06943c886e90dde5162b46c6fd0a55330639e878c90675634a608cc086e3104cb0c4221882e20cc91783710442096c08a82f4ad170e6c60c567785925946349954cac3b0c8c1f4557b8d1a095a9fac2dd27e955360248256aa631d8c0e2889502f21702a97c3f50c1a05dc108543b881e10a26a6c4171a994c5e3f68210a023015ca3b47fb905e1fea75dc0d10a312e7e940833c95e7005400e80b48e530b3c165804f292d0ade012801702150a9639483b5056e0a94311872915d30c7439f968c959b54c480842a58e520ed41524a738bee145a3b2c451089616523a1c4052a5d0a9609982b7054a1014394831d083e2bcc3a183111c9a2b3439f861f2d191d0e5398133056e0a942028729063a107c579922d08762ba430f968d0e961e243a182070bfe1474666931706ad1d0e18e861f2d1a1d2c202841f24c64e1c965838f2cee1d0c00a80112d161d940e64ae9880a0a94394841f02660adc18e8af315d129ce09982b7054a1014394831d083e2bcc39782b702660c445cf8a731c992bce579810904123aea579c04f009a0d5a574c2b702662b342b185431ca51ca639f957b24ee101415b81332d36187c3c8872915d250ec6dc8e4c95d30adcabd92771b72393a539cb8b01ae2bca394c4050c3e1e5437082b72d2a55ec93b8729073229ccb2895bd08262ba4b0e969701ae212c15487ed047655341065651856e5a543948a732af649dc579965118155a6e15b96952af649dc0998acd06223932b4cc1391b3d55ee068957b18315a5e40c881b245e212cb0e8a992552302ab4ac2a52b771074397c405077e56ea394d695173e302c15b8b9f17160bf4b288af28c8b1cbc3228728ad2b0a94ad0c41d1a253aeead08ebaad270fbc153569187de0aaab47c01103395a3620287b70f291d0e9648742ad17101400c87392cdf0d6c02983589d7759bc75d56898036004408656878f6e1e3ab42c4050e96) (q (ReplayFast.packedGroup 6 0x47c2123c03f0d06091a41bc27918bd167e03880470b3d192e5a28b471c25190e1b483af106e192c92086428c9720e441b88d52482192a2dbc5b72a6d191646b8644970704cc2b04b69ac8209fc13c8dc6968f46a425791d2968b2d14713849923752d1624a84a31c112c56272851a95db25544ab839b12a1231601a9666900f0aec66646e783c216942ee46a785764e8a338c4cd0da11546357931c847f1dbc3b99018842b19c42a8823f042a1a2c34687730ed61dbc855902b092a45fc37391da8c971cac32594988ce31acc2dc86cf091515462dc85510ce21dbc8e946718ede1dcc8c7876f0ed61a2c10a85b92376124c8ad86a70ce24812353c15323c919c63b7868d2ee608fc2dc82150d661b3c34591bb092619c4401924122b642dc02180bd061e075c16a94f904c60d8c8aa910e8ce31dbc3b587730d1a1a2c11f91bb0ce242dc021912b297e455a338c5b9047e1a1c346867102a605347e791e1048639ca338c76f0d1a1a2cbb9823f23760c4414e89c9216d16e6345876f0b7246ec3b785b91c4e1dbc3b986cf042a16e48c7823f0d1a1dac01b8499216e47fc90294f906c65e122dcc23f042a1a2c34686cf0ce21dcc3b5876f0b721a9c71c8dc71bf61b9e021857d06664c6ca5f46a78ede1dac3b986710d9e1a343458215047e38242dcc4a3095e42848e3917103d600d4199824529f2200c40383632482235c393864b235216e49d890f529323eba327c6a70f41157e7e58fdd04f636822a8c6cf278908fe10a97730d161a1c34686cf0ee61dac3b7958b190e330464194590f1a185411f855f0c9e154437383a721151b9e56f8bf701c2151c22a86e51ce246bca5891348aa315442e991c523ca456c85b9779054652c42b381531abd193e3278adb17ea03842a386e51cfe47b4a5891628c9f0e9c11e90968abf157c5b783a72031157e2af8b9916da174c1d3918e8abf11542af83a716e6174c8dd455f88aa151c2af916a847f08fc5b48b8717162e142e98455236e45b4199909a847f08fc5f28c21047a1b9485f423f847e1b945f18c25047a1544ac3423f847e11545f18c25047a174c857423fa36a427c2e98be8842b5dcc343868d0d9e1dac3b7823f1676562c6438cc119061e3ca2c8aed17c230745c18c1b02ee08f407086e51e2e0854731423f8d161a1c367876b0ede08fc6608c8328b22d1c58a978b168908fe3b7876b0ee61b3c343868b17da0e9cb1a876f0ed61dcc367868d0d0e1a2c5f683a7212e1dbc3b586cf0d0e1a2c5f683a7047e08f4bb9868b0d0e1a3433887730ed61dbc8cf9171232e44ac22e885910b6231446b87250c9e1b9c27b84f11cde460c64194b0a11708f484a908b0afa423a5f6cc871982320ca2c8bef16d62fb4bc5c6e5238952d6a5a9220ac6b58d48c757898fda5e1e4549222af0b474c2dc93b11f820da48875635ac6a467abc1c2791b9d5e066ee84951bbd5dfe2fd85f10b295df63129556a42f17d431b51c5a38a485abbdc1771e194c1e30c8594a3e34c1c22f4a2f8aa2155451751839f9e47c41999182a79315f49e45779a16e0a148c7568f803a5a3a8ffc49903be474c2dc8fc0a38b47fc2be91c4aee71dac343876f2ee556b6b9b95acaa671844a9957758c225dd298dd31b0c895dde10788790c555dd62ca85f50c7542ae855849521415dce1ff878eaee306bc20b82acaedf1e5c664576d8f361e42bb5c617043d5da63089238aecf4e2411257658dba4e2464a443d87fe1e6c21e554b863a0eccaa557638f3256cab9dc73f2e755d8638988cb11595d7e30489f6aebb140431856db8f325b6ab3dc6b5090d55060909540a6e304849b855ff87ea0842a79c07925e14ad620492b4a85f183cb3d4c6f851231ba692c0351a4934561028d14990710246414229882e08a265bc403196d314601f8c50a7c30fd4aff4c85850653ca406c06d101905be221816e952b01dca1742f785ee3212033c06727c11f7e22187de95272a5460e85d515252a562ec85d315295d4e1f89752aeb71d8c2dd57599c0212a470e5757838a4eaabaac40d07d126aebaa89ab0b8e269a69ac3c11a695d562e685d3137d5d4e9ee8212943305fc50c57519bba432413f911aae9f1a54239574d88263252ba5c07d266d5d2603f848cae8f006c0088108ae3f38fc3174d638a26358a518d71f14615d161c585baa2030a2413d9100969b181c3028b4cae87169c61e5741ae822d1c2e38b48ae83174c2e68b52ae7f17ec2f88598ae7b0fdc108573b880a1e52b9ccc1f0ba630b2b9bc3dd07aa0d62b9ac6310a0210b2b99c023002a0432b98c6230f294c861fc9320a51f100c947542d8ae250b2b97cd9f1ffa0a0c7ed572d896246aa65fc3f7197d28c651889e2ae570b1c85c5729839616f2b93c1eb14b506060c0842eae4b0fc410957238c0e18146105721a242378c1429080ae3f17642e989e6943315d450c571d8c0e181451a571b8c4649dc0628cbaae331a2c2385717a4624892b8acaf5184e03645165713960a17545284a97952e2a542e78c28952f17542e38a9695f31824303860515f15c46303860513691ce620287390f295c3e84090cf04f6378a28ac61f0a29522e3dc822281f303e4016542d863e50b250cc31f291528465088d4d14312b365668fcaad3310041ad532386ba0d6c2008254a52f47248ef84a51c29) (ReplayFast.packedGroup 6 0x408e62989d729f25e94227852f022252c42ac891b0c5622a43f6896d92da25224ddc3052a7d25b66a983f712e524761fb8d5292374c7448d4111a9f252c462989d713764e8c00c8027022219a432d86f7005606742259641123a3c04b149022923b19a432d86f72c823c0472b891d01c225b2b20d6410baa1b944b656418dca244a4ddcc5313ae53e4bd2844f0a5e18ac45487ed137557063cc8c86ab7f0ec4a5c491fa7c254bc48f54f98cd2196c31197290c465d8ca7c844eab5b352413d828922295006b208fd8a49350044544dd3a4925f1413c8dd2a9630f0ca5883ff0f32551eadf80bea9631e64227892302a60544aa383c324ee52c410155478786006432d82550e7e56b2a2acb692031248e3cc9546889f11342259635089e248c227896b9a260f0c3cc95c0889f314c4eb853f12d6113cb1a9455089a0084225962f09a151564b5844f2f7a113481690410a4e3a640a28ff8889f113c22585172f82146273ac3fd28a925aeb1a844b089a133cbe5844b089a1344a7f8fcf0cd2196c37b87990032112c013958b23da0444b8f896b1ce926ee4a489bb19fe25cabe5cc530a7e275a4b5c2a312d55f262929034af8f03fc28b57c5a18e09f489149a798a6275a48dc9a70baa246a1dbc3b71d3949e62ea9278af23113c2259790af87104c91257c18cd2196c30f86f6aec35d8431857bf879a0f1c155483387ee20ca694c6e51a515ef633486630dfd4c261809308af771e64a9d57b9a05a40f42d28f70af6f187c28b57918c425e423b2c61d0ec95ed620996ae9ddb079477656c387360fb4b618d4caf671824bce57b1ae9a48c4b0857af8a7e5e6abd6c1b91ef55eae30497a987e22e6269dcd3b11655e9e1f6860717315e963048605128128be2a58a2e8fcb354c0b987e4af4721c4456579b8b9e5e6cba657a18b9e06c4156579f882614062808428968b05d45a2579d8c5621e49f0579b8fee18aabccc5552f2f562c2059314af2b1cfc3cc8cc8af271bdcb9d4d478e8a351aab0d52f2ac21622bc8c0fd0a2d5e3eaaa86f6ab0714d4ac157298dee5d8aac3c0fd251d52c601580192b0d1146226802b00421144a589728af1b188407e821eaf171cfcbc2c40506b5167622584510e96186c2ce5779893236aabbbc44f08961bd407f928caee702cc101576d88961144badc61b0b2d5c7e8d884f71ce926d6454886d0e910e3618e83b108360e3248ec91d02e60384489491d936a05cc48e5667915221b4ab556419b6a09ec7f854278aaa18ba996c8a72445157eb2b855e93570e9c2164901a65a1134225862d0c5e14bc268890113554cb64d5862ca6531534317527982e65dda673c1211dc1314e3cb863f284e242cae48ce72c6a1334ae496350aae314cae496350aae4ca4010802724ee26ec4a4812924f14ca630a8ce7089a00642278451004e4cb4086810b0c02343466486251fee3fec4e7876b0b464012629c02100324ca49968c52abcb16ac7d154278aba58d293cc0d92bc9314e93c8c5318ad4a2e180928a919f211c467538b8c4a16ea673d31d1362112c22684cf09a65904485938b19ce509ab20c44d089658d42ae84ceac6b4c744d852f3a5e644fab16c6250b7958961de9320a61310749845587aa96068a98ed5872c5a1284b12844b263a4082b16c44b2c4a113480d5625ab0e1254256844d263a40c275bc5271d6d561e226902f0922198c32d86d10896412424b901e9d57149c7555581a262126489f554b8e7a1f2a41cc043107153e628892768f97112c22887caa9b71444161810ca9b3407c81784991b51531e20b971ea9631134228975aa74726d42ea891ca71719a433186ff0aba11340108027265240ec832852702523a92994c44f08a218cc31a8600a63b1244331865b0da11aae44f86aaa63722a4318422f845e08c43e949bf8af62102491c0b309a1240698d89bf0baa15544808922a637171c2e7891f0aaa24060598900a6231fd464952f3a2b216ac7cc527b86ee49ea594c6552c492ace0ba8171157129565948ab302e629528ffc073278147c609a809aa3b7016c09c84b7013d471602e91c4a38f018401a9310a38b00d40ef82850141467e3a5954a9cdf19f47375027a33e412481e849d205d3c167828f6f0b4e40e2782c5a50b463de277cd0271df215f478250278b0215fc81351b78a463a8a8d4c73d19e5467e8cf903f094240b28cfc4b3093640c28cbd149050e447a8c1c4cb0d164f0a8bfc04308b9308630a8c20999f015c667960aa2e353542bb87a8a2d712fca0651638e324dfc994872aa2af10fc8a640a583d602928a6d0a1278d2ebe0388baea2570b5463645c3a5e6170a87ac4c302a6438a737c03d1cdd00160f485a3000a1ea2744c5a31d121ea285fc1e328dd31861b185a118c142ae57981a0a143014ca63508b82a602f25f6c71917d93f761aa871e9f97014ca6c4fc78cee12c49c54faf828a453278bc67311cd39fe02b962c9ce71c2482e4e71806204ec04f4e6f89ee4c0a731c4b129b5357e0f485dc98bf53542ab94dc98430ffcbb64c1d80e642425fac6952ed11d5633b849726811aae2d186ab0ea92fb619a87ac97d310d41844be398f60a241418fc6978f18b4280943a9733104c94d4b8782422f1a5c2c1190a825c0a5a3c4050c2a56025a2c1af25520e7c83548d7806e19f422e48398d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x32729efd3df0b11244eb71874892170a44489830305ea498448582c8a7e70f040fe53ed8b3258c42ca53b5a45e487a9d4c4db274718bcbd184f8a7231b84bb1506b882641ac1125361aa821d1a992c60d26494d0e2ae863ea64b05dcab0531d86f64a82921c03504f6017c92193d8858b0ad416283e8a61f0db41b490d69f133e741b58f88a5cb02c4055802ca5c300f422e52ab818a013400c523b880a1cfcb4351f18cbe0ed418e86610caa2a628c1d3852bbd45fe204964b19061e4c375866ea29b1a142bf917ea17301ec24450278daa1aec337502380b600c48f84fd1a08a3a8c09c8db29f5f14646628fce9df718143164e518c4a4fca71fc3ff2ca935069a19522994b38fc31546bd8d7a0b8c93d8270991b01446b18473190b1a543ca4019803248ea0c0c01903011ce600c873898d70064a1a426d803209b20d2c01903491cd600c873498a700649da4c2b8032526a17bc01905ed2d0600c962a956700646524a99803235023b0c0190ec12a5e00c92aa81d700640754a1580324c9239bc0190e6d19be00c866e805b00640164a0589565012327c4450c9d278e351805f0cf20a1401a89e327b22814050839f28ce53aa502c67926f5278e3518679050a4c3245cc2c31f5d141e95b865f09d50d3e02f8c85118906162fd92d929aa40442838185248e06441a793c6830b1a640c28c6b205e141c6d288b925b214247288503205a04ec25a8a5b13c62a640ad8157273e3f8245cc1e703d63bec850900a830b141c96c84e70a0614242ff805729aa33348088699117242840c8818525c228148178da5204e2854b93900a940b17dca6a92d90a064d2428485ff2c1601ec5a081571ab6276c5008a050bb2502481e48b9a9aa4b642fd90110e8a4f1a283c01925b2139c28185070bf6535480880570d3208cc55988b9017600b4a168a192a1240b4819870f206122e60398071152e01d47f08f6f2066409c45c903095674b642fd94d50c32015c8088c2b18ca140c816806f1d2e14948c19034942b40b47288da520620a2c09d8283096e3fdc8058fe129524cf403c82df1d2e055c50a4a9984b64b6428185fb00ae535480886991566314c54c8c6b1b4a09fc80594c929ae4f1a635c01925b21394808869904661ad43379475090d314e30c8c2b00ea01bc81690311d2e4f0cbe44c2b991a02ea559c01904b6139c2fd82330d8e0a0454c8a97017600b4a168a1903ee54248054a999682535c8a64a9780ea455c8054a61829254d252ac07527d9275e029947a939f273c6d284951b45273e25784a32035271e025846c936300d402e80a0934f05840f9804718d52696286951293330e6ca1d49938d6e45524c5cd09261e39c22efc0610946177a462c05f1189260e37e8bd292fb1bf45e14973808e01c40f980b692db0ea4bd8496382e6083a1abc3e307b20d5a4a4c057199a523ca3b45b98d6616e43684941847a0aa207cc01901da03e207ac01901ea4ea249dcf6d1b42076477b492995662952487c90f12522d542e78b52925317542e58b58921f297c53185c714c11f2e54b87ca92170064349962a920300549b047cb985630bc2e58a988cd31824911465b8e7e42e2226c3ed2aed006632d8c5313ae0064485954b138e112e3028b848033552cb1a865b18a6275c33487cb12920fc4b1a80190166314c4eb865b089a112c268852f17311f2eb1a8c5313ae19a400c82fd1316196c1f68c5313ae258c1d389008ecb0fc430484518a824a6a015d5852b8d0086441886e8033269c01084510032243c2ea87cb1281006622880190eca24ea00cc73f00560064aa581a12b8d247e2aa973488a3196c228890b1252155431888b310a210b41d68962922f213c43d891a8f9700ac00c976d0f961d2c0cd40218042082c01580192a96067448f8917133205cc2ea8efc923f552c48f893b925217544e3491f87e2552c228890b1252271c6a987ed1152246e2aa8630922b3f44454491385220c0c17d4901ac86584247fc3ed075210a2228d31d134e114432dc021134911464d8954b0cd223fc22885ed0cb619a491148ff9202229c91789292e9a273a32dd54b138e24a445487ed11fe196cb40894891ff22a43f6977711fe25b232dc02b19a6196cb644669ae2223fcbd2465b8cd2196cbc948ff8ab25e423e0c5212089044614287c080430444010830712460444010955512925f2c47f8c5313ae18bc45487ed114e48bc0888021060e24a495493e1132648b44c548ff8042044462989d70c0618243038cd32eee24ea010c021121516762e795e8827f1e6463e40218222008418087990b3900864be802118a6275c20c8117044e48bc45385550c5e18244a44027812604fa010d7bd0222009c010812918a6275c29f844d2456158c74c90410a4e40b247cc41b2b7d23de1d892e491e73fbc83182d91d45198e0d794c68b3b04441fd96a72f7a198c20e82912721113eaf3862a822353e44a48c5313ae52c4a7c811111e6182422788a90fda4f8448988f911ee0fdc1088d5302d6167447f491398a6275c304844f11521fb4aef8972889f314c4eb844f0a5e18ba479c913121e57bc4794111adb6314c4eb94f92f4a52c4227852f0222156448d89152046250430f87992f3a1d0c4c1491598a6275ca7c97a5089e14bca58891b0c5622a43f6890f123e187c3cc87431229) (ReplayFast.packedGroup 6 0x2d44302893516ad062e0c58312926b04cc3048555126a24cc55f4935adb61cf492e8311147e102c959926a92671cf4205818b24d635142cd93931ab924c652c97c314a524be42488fe925b15c42cb452b8822178c295882b10fa0f246aa492b9a6a33346a345018a0218b2483d4ad114d1fde20486f52a851c4e3bd90148cd7183cba94431a00e57a411a82330ef64bfa11bc79907fe08dc11c843119f20fa2218c235046625847f88fd904f2401c2189018802f005c48343eb87360c54b6c4017802e254420682b7a4ee0344b0c4109876a0d62014c7ed1152509a00bc017056e0fac014866b1ac900a606881090aaa00a411b8233128a24e4204860719860b44b8188ad11661b8408a88cb10a21c4c49586f919321c1c499466b802e0fb449883ef125a10ce39f925c87d70dc400b42b7802e042430483f1056e5e2410942b7802e04241f884132f5610ac09b9232802f042400b8237046624d42aa95ed12ce102415b80d101b2257416842b7802e04242aa89352bda259c20486090c5e22a43f682390466084c10783f502d632bc4c040298212005c0148975126a1824093c7f729a500a60848029002e0adc0998127046e08e408b96b1191e3a4c75283eb07d210cc18642b792aa24ba084c02913a5005e014801713a615541ff879924ee04cc335865d056e2a8c98a86f6802f253c4ce8133002e009408483ff083a498c63a95850f325a524cec41d0602272a4a7c94f12f604cc0938117195a3a924a7c79907fe498c0998127002e007cb4a96bf129d26561f894b4856f562c15b498d8c0e25fe1f6845092ef1814317496987ea31e24a2c9691289240e209960e80532d1c0144707846a08dcadf44338e0e10cc481841f061d25562aa97aa920710cc383890307aa241c4d08017003e25dc4aa93250aaa02d4bd5893324560bf44c6897f130b0fb4a1a4977847208ccab48399074256745764903881a267448182a5130a257e1f6944e92bb1bd44ca4957a9a6045c92b470788660f5411b82330e0e0b4407d814d01fe1e5c99289571256257ca58895c8e0f4f34181866b0cca4c7c219840d2aaa1e5caa789770e0e25d2aa7c707125d25de1f8842b109248bc3a386f512ed54c629f97aaaa3f0eeca9854d987e2183c10849798b8e0ab24bbc979125e25dca58c54b2f554f36181801f004a04c2992c23504664c3e48c877b0abd428e2099540a0fb1fb44548ddaa0d756bc31b496981ae03644b44f898dfa40527c1c56926493e062ad893c9ebb0e8c9a34ebfac8610b272bc40105a13936b158e4d1cad3a2e42897c29c9b58a47264e6187e24f74b404e3d9c4e3f040ec8f5c9bb7175477d4d5d8c460862645cc8b1aba3e247c84d5d86de4c3c8634c8ba2524c3c7ce4c7b9d623afc1b78e8a97c739946ae827b1cc1273e83e8ddb04f6431a4e5c23704720fec66b83e8938708d4119855e93530ee40e5494d8aba4cc24a1c9cf29b124f6309954e92431dec48ccbe318f63f9c13d8fd29223168c81d490d846a08e49e648f19e4e3cac2be8f228cdb0fb44b64389836241aa014c7970c2a007c01280290816562c31f821d0a220e243cb958b0cd61974bc74389825232ec68682352d6a0be4b2d897a8053261c00b80290712066c336890d13861e5c0bb891911e2248477e48f1856e05dc00f802511e254bc3f5922f025224f408c8409122238f2490c5cb124124f611b823902323564645975492431e5c30a9525139524663cb8615127a24642eb85cb2a4a18fc2ae89a8923324f43cb86152a4a18fc490855d0b92246249ec1771df919b63cb86150e7a16643369216921b0e244868029002e066c4c387970c2a590449e81751dfa172ca928942928b24b406d89388cdb1e5c4a2866c9297155c31b466d8f2e19b24a2ccc10e7a14342cd42b7802e00940848c7d056d19b6335865d2a5a330420486f687130e2433683bb2a3d19b630a87972a4a272c3cb86152a4a199433687670052007c0ea92a311eb3c14817904f0b563dca45acf831f02428a1c4c399071252c43cb8615046e08e431d863f1a2617e41f48409002e00940848235046622d4b2b894d11ea25144a548b5803e0094094866b0cca08d400b8237046602e426686ff06224bfc17f88b511e952c63cb86650cba08d400b8029046618fc2ae855b2962068c10181530da2374c4b0438987321e5c30a8665002e007c01483d52a5a1e4c0d195530c7e07f410181d507121e0c26693feacbf071444a56418f2e185400b80290e7a57740cd8d40aaa71e5caa956178e7a48e2a8fc79720314bd61fa96aaa5b712fc2dd4e5b8aae18fa725c4132a3e5f0a720c33125ea07a496d4951847208dc102840b07d125361198e4b002e00a44a883330662396cb0b8e40916b25340998127116957a6af48ff2ac6b04d46da4df39be610b2b18c1e31b5158ae7ff962985463f224a2d6e301ae2512b0bc73d034557a611a82332e123f6aadfc41f05fd56164a580d71255244648680d71221554629a9550a91b1d2ca4653d18d6a4f42abbc0db01b22b3aab0c2fb16820bd2aa5c67b22c5042e00d801102155506b2f8224a9f3351c96c8d34a963184439e87970f1a3504a899774a9370c741d9835aa8ef13ec2f38586a8cf52b43f5543b9ab21504b0b54358c0e15345cc542d8c4a50263cb863a8fef1fdca1354058b9e)) (q (ReplayFast.packedGroup 6 0x4ec445e94eb1fdd467e0419057094212cc81c90452c4224c4739905c80cf413c802808320ae019c25084b3207243d48224067a09e4014033903921ea12fc8cf4067a00a33c482e808320ae019c919c70f2089467e8028cf100961a6412b8d4f29aa4b6430c851b0e8a5cfa033c08320ae1a8434c90051a9e39740258f070992054c5308c1d01723a8c7f78071045a019c7bc4e71a0ce4174685c78920d1314625d836082774ab481c4083a00a04ec751868b010636cc63284cb2786342a4accea318ca40e434584cb12b1020e09d80831d461a2c62884c727864e54685d06319f3149c81c4c519d4641142918c50810704ec75180831ef201fc81c89e985d21a2c2638959a7861486293906281073c1c82781e7027602140d381fb010a413c0c28fd70a423fbc041827b0d6a12f452d8d0b096a4112290cea30d6e020468584f5a0720ba62919044830b0044042904f1d461a9c72e8135030a020c2e08f050d6e27a46858156830b1a9c68884750d6a12f4a528d0b29aa0614975413b9e0e04ec008807700de01ec03c8f791b6640e47f781d9006639c47eb9005290a55ec8278cf9094648cc98585508277413c67a89591fae4b7481c94cd1fde015c783919f1b6600cc0f384a3200a344435394852af6417472e829d24661ef43df87c7258a498c822813b0a4213d483180e705d2030409852638296131c2b294d50c4e4fe2919c05f19ea349c04e90170266528499e519f80ae132ca9a8c652072132c345919f2786418a4accf0712b23fbc7c3d39f200925664ac9039097a53bca579063208a1c2c680905c92b340146828db3007e0514822814b299e39744ac923304f6017c0508d1f0f7641747c38013112d25660f3904e828b40146828db304f6256424f8133028a23142908e5d0f7a418c96982e9288a090c82e4e71a00a34146d9827b006a01dc03d8f79207259648274c51a5ba40e254ac1eb209d2566802834f20ae34146d9827b00be498c4ac84bd20722a542d0855110d220543e182631ce20b549c78e5c952b40141a790571a0a36cc13d803512b212f481c904f2cb23de49318c511e0e017c54a87bb0142075c99b4a95a00a0d3c82b8d051b6609ec01a8959097a40e482796591ef2498c9208f87152a098c06281d705aa148472e90631a3e511482e4c51a00a0d3c82b8d051b6609ec01a904f2cb23de402f816b27aa079c3de87bb2a064b4c2d08c51152a419c3bc820292b30d3c82b90051a0a36cc13d92631402256409d8e5d00a203143d2802c9a0b01bc0a3945e869f40141a78e5d018a05146828f96869f045467b92b31b6612dc09d870d069d4ace802814700964c7481c852120c60ba4452904f2072127480292b3202e50f483452b384fa1a8c41b928325654c760259005028e01bc98ac4bf01714ace78381f31ef1498e25a904ea4af12bc82752338946413a8cfc5210a4e41140a48ea298c3520482749a78d5e01b44d3880f10c64f646308550a32f17047828b489f97504c739c70920c50b4e82786c7092240a41699039099e054c1a68fef2826418c7e59017050e3f5c6788e729f97504c83186a11f96011c783885310aa4c049e985271ef23a8c170931c9f9751a4a3681d703f23de4a37857f1e0d0d36350827d05023f5c80b804919e210fca36905d20ce3de42be93d328de218c0ee92951e0e39bc1a68e5d057651aa169c4c3208a0b4c7f7827d1fae33c47cbc70f20b90b4ea0986c320c60b4c2928ea29aab1a843aa88e511763c1c980899d27a63de269ac98b022239749558f0699f301dc03d8f04996717dc2fa92b929d2093a657c40b2e6132b634486870f19323e25793ca83a3005400881d098eb05741b681db037530ae024949c975f0dec1b9816896a72cb455f8b5d16b629945a6d3e110f2501259ec41f0606580459e4b3fa32e3f3a485c41f07ae0c8c19280eb12152cf620f829105ea09a42048b3d01d6081cb0e4b3d8812107c1488cd7164f4bb44854aedaf1254ba55dc3f1258d2ade0598200953314fc5cc437187e22124425922f0fda487c0ee8210832f065c3038b50832f0dc43028609032e2ae4ae58a02832f108c0cb47b180d21ec239ac3b50e69258e30689629517184431e49d38776597a4e5c61b2c2d26760238bae91ef106c47b4981880a467a4bac1f51f9525b61f88c78848f0cdc12343df87be30aa4b3c68d2a9924d63768f969263130c9f4432d87e60cb2136c01f04d9201620f8a9882df01040b747b185022a2a39ac41f0e69060620181808c070a14402445f878232ca0cbc7b10816104c1b8873d24ba24cc22f8849126223fcbe189f9161e065cbc6445f8f6224cc39e925d0826180c9178b1d14ca5f0c64a884f16b621ec22f8b4b0a7224be2ec86308f63182455f445f8ada57ea1b8c92f126a04cc30486070c0a180c4b383710aaa117c55a8abb0b3b1674ba6445f881648ac93b95c706223fe49598fff0a1e1e547fa94e10cfa3f24021845f10be1ec412289c907e649ac59f896d16a50dc64b3892f0c1218141b88abf0ada180c20592770e7a49ac289859486e32ae459f837124ed259e302895dadb62d5a4a8c3250e4124be5a686070c122adc49a8951167a104c6688d59164e48bc4974951adb62d324a7c73d26ad0dc60688370928b0fbc6b249398816497437a81070626538469b49358c0e) (q (ReplayFast.packedGroup 6 0x493a03bc52720c60b8c8024031846a01cc02392f10062167c0b0899d099a13140168123208a46dc81c403180e64bc435b9155083e52541c88031099a1314822819d207100ce7c38ea28063011c11a80730d6e4554191802d25e233d4a438fd7209e0004814941b0246242c09d8475092a17045a48bf1047a2e42000c03120ae00046d990051a0a2562018c0011b6609942649045200a00c47f79413045500c6132803110ce230403b8fd70cf2124413e94ea806300046d98265099241148278491006240e4350803327a6148c7bc8ea3133a051c802407784ca00046d984c9208a1c3c82e8857200900c60008db318ca12fc13290568003000482b81851ef200c481c807f25b900c6019800120ae05147eb94c9202e33d402a81851ef252ac7f7827f02c2413c0f5823309460d3c75180772556397401880072a061eec2d0924127020d8c0ea434f800227a482b41858066000482b904f028a3f5ca64901703d6021467a81a704020d3c81c88c71fde275c03c818520090d3e019800120ae05147eb94c9010a069c100904f202e07ac3458055097a4b74a6294a5281e11c400e8fef20ce15dc13f864306523314915819a828b000482b8145272a40e20a2c00120ae051413d834e828b000482b8145069f3fbc7c389e91d4506767c391b6828b00cc0009057209e128c01a80552cb21abc7bc8145208a533c44b8e5d20ba19fc12182a31a3e200c92191c703ae49041b18133026a098c75182d5293d051601a800120ae413cb2c8f790a463a8c03b814481431a0c01a8d2506660a14a7140018066099424880011fde148481c86a1014231a4833904f033a3f5c1448c6f114607ac0f088bb202e3de4980807d06f658dc95d419d80660284132904f00023fbc29090390d42124434c88c32142537403e90170aee42fc7bc40a1814241140008fef0a4240e42918ea300f2230a050c265092200cc287850d209e397482e80a11fae0a2468f81d703c226c47bc40a18a16143c132846308c200047f780850066015446190a1003a01f410088d103390006132849100661a8c141800101421ef43dd92d3260219d4230834f0976143c286904f2072397482e93d304863de44ba8fd6869f099433a8463000200cc1a790a11fad0d3e822867501421eec9208c6d05aa1ef496980010506021401a812f069e401414e870f20d2417421a851302ae0c3233ac0a1072a23041418265092200cc63490670cea53aa050c05f05060994248808500661ec47eb8679006a231405081d712b612ec827903903c23de40b089b118d2419c45188bb101a490403b966518d926c60b0805508c2143c28588d12591256e822834f1fa11ec60008673006500061418265092200cc80b89e3200a3f5c11989b112b6397415d8cc52ba6419c33a87b11ef24aac000850f02a25374668810e800312440428fd1152a00024d8c6a304ca124401987bb072a4904460939928563de4833816118d2574c9158e7e92b700c424888e79a4e413a461d0050066015467a88c305160a2480b94a91fad230e29090390d420994248803300aa33d482788c3202e52a47eb88e71ef207849e9930b1361239e66c8032918700cc0f58c6f1fae1a646a789bd1cba41740188f168a43099425d90450a4208aa380d2ab1cb91af691390048a43099425d9045200a1c047cb42e98102224a132c26507321b1c019940f0f010996019901704ca19cc7eb4265a02e09947f782e91b66230c2908033209e1af466c8f789187075c63783bb276240e2132c2e91b6600d42908033281e419c33a805f04ca075c82784b926ce53aa132d00505d236cc02f80350a4200cca0790670cea1b1c82784b929d6099445e83630efa4b4c21a93ef04891af625c81e114b50ba601993c103f201bc03a8ea32072401484582e88a4300cc29090170ce63f5c144827d1b6647fc7f746738d324282290c03300aa0a2c14382811b663f5c7f78c2b0d3253540c8825684571c3483140838d7a1482033c07509e900ce802808320ae3c1c67a904f00ce36cc25c8033207208ac80b851f0ce63f5c02b94d72c16419c7f786750506230a339c08320ae401401990390a3e413c0338db309723c1c33c82890ce6230c7f746738106415c0338db30512401401990390456405c783904f03ce12e4445808103f6489c52d906309761c34822451f8d461a747f790630102489a115c0332072020c82b904f00ce36cc25c90051e0e0a2c1158fd713c64a0c7208fef0d3a0d8c83182e3253d08ae0419057209e019c6d9828b006640e425c8f0719ea582c7f786a30a3e0e54460942b26de39c2019cf07209e019c6d981e70106415c25c8033200a1a84115901705164a0c4738fd70ce6215c82e422b8106415c3508f07209e019c6d981e7097200cc8028cf504563f5c02b94d720ce19d42c088e728e20a0c7bc8fef00fa52a2115c1e718dd019e82780671fae08ac81c808320ae1a848cf8679200a3c1c4ad9017263a219c46086cb04fa3fbca0990630e1a1c24822962120b94c7604190570d42012c80293d31ef25224a3684c9028e4ace8db904492b70a1c941422ba09e019c7eb8f070106415c802804b233e12fc1159017050e4a0c34d8a54845701d405c814d1cba051c75180c3017619e401f822b29123de40ae806312b609f4931d2ad1fdd256e4ad83bb0f46) (ReplayFast.packedGroup 6 0x1ac7eb8033000240a409d901704f23182035d04f003236cca31903929fe08cc01980311fde0004814806b1e0e5324a70807720ce16842e086810afa15440388161133a218c075929501c901ae0ce806b0d62418c00c8db328c640e40198001205215fc0188fef0d5e51c47bc80a3202e01c40b594ff12ce1004833835b0d020c7c18e94ed250d028e00c8db328c640e40249489099a1f02035c0191b66259c1948033000240a403594c9087e3c1c8338ef919ba191442d406b8b1e01ac00c8db328c640e4a7f8233006600c47f780012052405c05185a10b8215444318865252a4b140608f0729c205844ce906701d61a042be80e5a5c23972060c57f1abd028e80b80191b6613348228033000240a403b8f07008207a40ce90670a7e4f2203bd01700623fbc00c8db328c640e43578033000240a4a7090670afa42fc66a8f7880d700646d984cd208a518c81c806f236d00ce00c8db3000240a4248904f092a4f1481c4019828a00c47f78001205200dc019801910260e54473401980623fbc0009029006e0064051885e803301ac7eb8001205200dc00c903901823de403f904f259e3384822906701ca19f482e807706aa3c1c802939b0d4e13cc72e40e5800240a49818d0709e213cc783905d1fba3972060c06b1fae00c47f7827f00be000481483692932097c35482d520c6511482e8e6f1cba1a9c802401980623fbc0009029006e006443480a38f86239a00cc0311fde09fc9c0836504c60b54450806b1fae154400c905d288a1bf4831401980be00048148037045a33dc33e88d7260615a430584db0032226c3de87b31a4e16c203bc3872009006626d8f7904660004814844319ee15a422b860b11361ecc2d88d071e0e039402987a30182047c00c8ea280d700c47f7827f00be0004814803719ee1a1401981111e0e01ac3de87bb252a4b4c920930119d6318c4e48245297e182c14e832b065e01dc82280a3295e40e413193810aa20a3c1b3856909b6210a051d0670d120a74000902919d613b46319301248200c47f790050d0a08b42218cf71d460274051905d1cde0a843718e5d02a25a2496790390d5e098c2a887a105ae15a4422871a81cb15ac0af8c92813b3fbc83188f3296d01de000902919d613b40188fef200a017c01b898b140a397482e804d277222e483194b31d4501ae0188fef000240a4019803711cd017640492d728c233aa019c00124ae40a2018c001205200c478380331b6601747eb9005273e3a8c02d806b202e495c088406b80ba3f5c03580331b6600c47838089068a1de47bc885b209e419c0ae87db0ead0176802805d006636cc9cf86a71d4604d472e405d80ba01ac0198db3000240a40188f0700821adc802939f1d46016c03b87bd0f7e4a5496992c5068a405c04e8fd70b1e1244260904f207215fc37385271ef258ec831409d850a1eba03bc0012052495c04e405da00a00c47838001205200cc6d99045095601dc02e90170c063f5c0358041273e1a9c7518e5d00b6030c279809d0f7a4a543e3930301ca19240b740779f0e3f4202ec0331b6602247bc805d000240a4255806b00623c1c020809d0f7a4a5466e818480d700cc6d980311e0e07940ec901701123de2019c001205200c478380410d6e33d4a4391551fae00cc72e8f871d46030c035904509e604dc802941320c601dc07382a320ba594c2628cf880ef1f2442c870b1a124174248965280d7000481484cd27fe417427b82a3200a13340009029211619c41dd8689202e419c1988583107100ce000902919ea521c7eb868500e64bc435b9155083e0d8c0188f07008a04e4019939f11de0bac0a182f728ca506c05a9039092206f48278f7900d601da09cc4cd2cd900ce7518073208a00cc09c93b3207104e67bc8063000240a467a94871fae1a1435b915506c600c478384750926413c03bcf050fbd00ce02286b722aa01cca7d9039200a149ca099062806300c42d080331b66502c8278cd51e0900ce03b9045000240a467a8085006e12ac09c8f7900ba00cc7eb94c913ae538480b807920ce077c7e88681013a1ef494a930309e213cc82e808b1cb900ce09c8f7900ee411401981458276405a019c00120521a142558037050a47143de929525a6281498192fd20ba13b414e93b920c6149401941398062168435b807d02724a8c81c413999ea01f44eb8fd70112405c35b8273028a00048148077208a12ac042823508ea018469a8ea309a204e203bc0310d6e0004814834f1b6601dc260904f20723c14030808904e6405c0a28c8f04c901de827834f1b66000481480310b4223ac81c84990d6e4ffc82e823519ea3c14044807d04e6405c4eb8077028a07ac7eb8ea31a3e1c021a7c0310b421334a05904f0b3e3c121a2c00120521de48278ce120cd06163bc9066806300c409dc77b20d104e68228139022a000481484ab010a28040ac965305c64174385906280633e1c7518185006236cc80b86b700ee05e4139827120723de40ef813b050a163c7eb413b800240a424c8b492a3e296a03bc077027506160188db3202e33d42488185207202040bc904f13ae05147eb8001205253dc132d067033b1dd48344185806236cc80b86b708ea0614a7982731d463de40ef82010b82048453e41859f0e01dc751414599ea0a147eb900500a65214abd82df068a)))) (q (q (ReplayFast.packedGroup 6 0x7740f38d888277185c9ac4131a0ee04c4888827b1c5104c6144827d1ba9005e11b8016822314fc37e81210a565c0a060d30f2801009695492312435007e30394c6802f007c0128961002e08d4119891902a602cc7f1853b135900964d096b5004a2492051c73d2c250096209802512f61d1c9b8922f07925392012c413002e0c0c4b0896f075a0fbcaa08df3035e028a00fc9a12d6a005c332865d046a007c4bd830312c21b444b7841307de00940608925075a08fcaa08df3034e06bc08a9267131d03061f78017046a08cc059945501820e641e083bb084e261c4c78849047a48bc90f907b06de4312012c017060625bc1f7841312c21dbc3bd890d131e0e842138849245e4aa449280b31385007e4d096b5002e199432e82d50dfa0c244b086d1003e00940a98147098a04448ec91ef0a463b82088c65d0cca1b44b5a896113420c2400f8712804b08d411981110ef6424c6fb827b21cd007e00b823904660e641d383ad130e24942008359016604ec4bd801f004a04c46734145878248ea09dc23504661ddc3ba8db6818308cc11a80c10ee62da411f413984f24452097d19521da09f484b411fa21e42dc13d8e26822308d41199117218209ec71a40e59ac20a8c71940c1ab5a352483d82832179028e4c781150e0d02762a090468107078c0ef8da880ef3a94b1a8e5e80d7187454b923880cf4ec4ba2405d8f320ffc0d2405b8c3e1e52019c797286d00661c2838107d1001e3c387588003006482b80012052001c256904e800f0064000805d0062135c02e8007000200642698030800f401400c90570a3e000481480330032415c33b930d209e006482b803300ba36cc802805b1d46052c03d806700d6397400381eb03c2405c7bc888b1fde53c4636406ba00a01746d9801920ae33f49c7912b1fdd019e000902900660064a18905680b7413c00c905700660004814805d1b6600dc2e190670cee019c7e3857726f601746d980330032415c000902900b6347478393d71cc639740eb81eb03c2013480b93771ef1019e019801920ae0004814867724f90196b9996c880bb401400c905700ca417491980330062006482b800100ba40a2032ccf11fae019483194131fde006482b86a3000240a402180331a16419c2e1904e80cb006482b8001205200cc018870d208a01760a984c3209e355481c40338066417402e80671b6501760328fef0032415c67a828b0512401480b805d1fad019e018801920ae0004169900480cb006482b828304fa36cc0338fd68067401401880010032415c0198fef05060b4c6d940338032415c0198fd705123f2c6d940338032415c01992271ce500ce00c905719ea006c008807900e602047518db320720a2c80b94a700660abc0414033a94e094412a83410caa195c9658271053649ea018c0311b6600cc67a801920ae4014145901705063fbc1448fd700ba4174384906920c61af4171956500222fa41b98377294e528a02ec693057a3444129801300220d241a082752596197c14d927b04dd00ce02e80332072000481480311b6600dc00c905711820e540358065208901ae0358e5d0032415c0009029006236cc01b88bd252a1a7c276900502a21582035c01920ae000481480311b6600dc45e92950d3e13b44608395006640e49f893d7208a3a8c1b086c31fde017c5c1809e8067000481480311b6600dc00c905700c21d5445e88c1252a0e5434f809f09da04cc97c803280cb476c75194ef0455017600090290032415c33b93410d9640e400c90570d46498a018d04f0062006482b805d20721a840009029232e167c4728f068063413c0188fef0032415c0328fd7050e405c8ff8f07200a504c831805d20721a84000902910a6215498093d30a4e3de475181f71fc9019602e903900623fbc8028c1d009222c4035405da4c600c600c905700623f5c8028cf120ba017481c90f524650176000902900623f5c00c905700ba4014678905d00ca3974737885526020124140901729123de435193d3209d01ae0a992b280cb00c47eb801920ae01748028001205201940a69039069a413a02ec0311fae017482e806799e24012032d0e3029a401202ec0311fae012400c9057000240a43879005208a43d40a9908b14c240e450080b91d46017494a8e6f1cba0aecb44974728ba094202ec80f0236098a018c01920ae09f401888bd00b900c6018903900ea401400090290086006482b827d252a4b4c34f812f09da0a7403388bb248201ac82e8b2900ca41149f88e5d008a053405c406584b624c41b08ea300ca0272035c01920ae09f4000902900864b4c09792950dca1a7a033c01920ae017600090290cee53aa019c561208900c680280012052010c00c905704fa021467b8031208a054c50080330aa2019c407826305aa0c2c02e8a8c80cf010c33b929525a61a7c631812f09b6182c2b4845b0fa217aa019c04304fa218c43492d3102a04bca1f82628063401400c905704fa150c5008147236d006600c8db3200a01dc7838047006207e44528ea300664f0484580668067401400c8db300ee3c1c023803103f2229475184cd098a13d2018c0771e0e01ac7eb8033003236cc0188fef000240a480b8279209e028c2629039106e269c7bc40a380d63f5c0188fef202e09e403b8f07006600646d9859f16623de203bc0311fde) (ReplayFast.packedGroup 6 0xbac711400586ca0cac1a087750ef60cdc36686b30d6e1ac432a869b000a0d2c1c990e9233a466403685a326fe218c4329295113e115c84a914d06ee45bc02584710aee51c4218445780da115c6fc81e70f5215dc2bf94d522dd115e024834f08ad0e4e002836506821dd419b86cd0d661adc35883932232486413c827f218638dc024834f0a4e3b8a1c9c775000a0d0435b83931fd900c6808803119990e4e2d1836b072615421a5c6b30d6e3d147958f6504f209fc1b58f191afa0bae197896729fe00c615c9574800b0d9419583410ef60cdc36686b30d6e1ac434d800500620bac1a58f211e8e35bc036827b1e1e404442b94d506523d042bb954a86970d2c796827f1afd0d2e1a58d6b00c20a140f591711e150bae68282eb08b63ca42938e8288b70d2c7b185271d0d0d2e03685a30e320dac1a542eb9e86149c7424031800a0d9419583410eea1dec19b86b30d6e1a6c2cd80311de601b41758f470b461c6422d937e85d71acc13c82eb0afa3c447a7896729fe0dac15c9575065d0bae13c806d0d9a1acc1758bef12ce0eac3d48f1a806300c479088f11e5a3c8c6b5868103d63a22018c06d08fa15f4018850b1e8e35bc9bf937919c1142e036827f07561ea46bf447d9ae209fc79d403180da11f413f8d7f006235c223ecf471e7600c63409162800b0d04002803085d70d7436686b70d6253fc02482af05720d3caba835b065e0f7412e82ff178100c61a0803100da1a6c2c0947106ca0cac3ba877b0d9a1acc35882eb086210dc3d481e71b4110de3598000886301b4682804b08621ea4290443183ae02ec0388f6c85d716042cd8c36806316041b283410ef61b3435986b7006243ac38c843121b61a043d682eb1d120ca483681e712ce372a218c6b70d6643ac2d1869b0b0251c47c5843110ca4b149de85dd1b96075c0388c6688631ac435b90e70d3611f42938dcb1a0a3aca018c341000b001436686b300610d9619583410eea1dec35986b706ca435c86a90cf218e001478f436586560d043ba877b066e1b3435986b70d621a6c1b28f37225245648b2858104f209fca3890871bd23e744b394ff009201c420080bb06b6526c1ee832f086e49cc12e83a117690d961a0832b0eea1dec36686b30d6e0d9421844578a4e3b12218c06d1e5e4484893858126fe10c43d488631916075cb7b929500e2337405d804b22350d9619583410eea1dec19b827904fe0dac1978365086242044b394ff063a5a62218c06d0b464dfc1c9c865113e1d4a1b2cde71bc635b4002c581066a0012195c3410eea1dec19b86cd0d661adc34d8365086201b422b850b04fe0dac19783930b3e379c1958de286970d2c9bf450b86ca1dec7f9445788620d943bd83370d6644a436686b30d6e09fc22b8de888630d9435986b721ae0d941a087750ef60cdc36686b30d6e1954863843108af167c1c98c8b065d10c66e480610862435486781eb0f5215dc2be94d52ea110c6142907303d610c21bbc27b1bf21c643a7436586821dec19b86cd0d661adc358865506ca515c1bb84570b3e011c1c9834f065e142c28f8521a336149c763451f86de3e9c2938e8c8a1709e4a0143c9879237c413d908e879309e413f8dbe86ef19541b2945706821dd43bd83770792115a27ad073050a438222bc77b08ae0cda22dc865113e1d3a22bc6b70abd10c603082850f5241e42bb857d20de015423843c98d9a1acc35b859f008e0e4c1a7832f00620f242938eb287930db47b443778d661adc3588376870f462413c90b086ef00047f5904d20c24054036937f0e320dac355886486cf00b40cd81a101de5b421b2c16b0eea1b343cc836506060d9a1b9c0532af50d9e92e92b5183e28cc57b890318690d963ba86cd0f2e4ad460f8bc318762bdc208899486ab101c10e43418d6e1ad47f083410d6a0cdc3bd827f20150d0635a83411b490d2614882fe868b0f7493243418ef60cdc35986b70d6a0d041a2834907260cbc80583691edd0d3e0a39534869b0bfc0fe934d14f10d263ba877b0d9a1acc35a859f00e20d241ae94ff0d4e0abc1248401017202ec1ad81472936059463580cf274e07521a4c0710d9a167c3ba877b0d661ac435a865512ce0d346638d0528be012c23886192472054c1a78e8f069209e48bc434fa5a245ca1a6c34d04f242a48538f1317da42621a6d17b22fa3cf484682eb22d10d261a485251d810d2613c85251d510d1619b86b50d621adc359877b0eea0d0436690dd21fa43ec87f83450b3e01c47928bed21de3414a2f8eb502a6149487b43458d6a1acc35b90ff21ba3e341c9836d065d0d063ba877b0d9a1acc35b86b5223a432c8a1827906d641fc197896729fe0e4c18e84010b3e0d6a19bc6cd16950cc6aaa95cb1652562a197c6cd181d0cae2d193bb26fd0bde35982150ce10bae19b94ba85a70cdc16942d78e32512a169c72d04890b160a1962e80d71a3c36b81e4802f005c035405d802e0172150c01725550a6e00b92e484eb005c8134265802e45fa131c01723e103d600b80f481f3005c07c4181802e060212fc0170e71094600b87348473005c4024237802e1d8211ac017152d03ae00b80ea8467005c559422b802e1cda0f2c0170cdd00b600b802c834b0b1412a419d98c61a14a3f406980d24e0a0c2c05729ad005e4b08017086105be2d1914482bf)) (q (ReplayFast.packedGroup 6 0x16b43a888dd11aa1c948d44003804214843048553079618b445487ed04220f3c44088a7110e1944224864d088a2734bd086430b5a1d4446e87d911aa000ca9789c48007008429086090ca2110c00680030892191c0bd87270b091abe3a296128d0314fc2904325864a592233cc75f0eb60792285c16b13950b6e1f881b92a81087e378879483771bf420c82da81e31f8c0dd402180421482015c40701f6087a010c9470d5e00ac2218445138a17542e985c7124e26bc4e6802101e22424ae5851f203503c693b8443088a1554816901b0a1e147a010c4810a7e271430280210886112422395c724ee05f419780d101e219e428f856310d634b4420410388161a04658850b1ab903c6078810300591abe015840b0e7a49ac3709589124e17642e789af139a584c4dc86ab8886111c303854b2745145e23085592efe145a354c449088e210499646a1939a171c4e2469f83122864ad380f50386029c0fd468180aa503cab78cae8a17358c6574451af3e18c2015c9470a1600ac34085af1372273401089d50816104c22889c512661fcc49389890a7e5d7447f44518042275420984430892181477d855311520f2c44084510b0e24240b5978c8d0300ac205802108861124664952d0e4627544dc89c50c0a161444088a90042275448d95cb121116be3cc89a28057102c0108443088e2754303854b0056271493586e109f221b498d402b8c0e110c223802b2dc613ea015c443089221bc441802a8a17251c28595890b5d19f60de81c101e919e62218113137116be2d786790cfa181430389b28cfb16bc33c867b993e11242238ce9108119e601084430892111c4e089b72b8e147c305816b0b0e21fc66f88408b5f572c2d74643889211143214675a882229a2d7c50b0b5e31dcae3816b0cea110c22489c50c0a161c44093048ceb008448285b18f3208822d7c02113aa268c28595890826242422484470aaa18c445388b310a210ac1e588410c0a2712285c50b124d154e224844728a5142e0d8850b0aa614822b7c53f0c61154e22284490b5e223c40085b1044a0f3c2b786070aa624fcb6d89368aa7088c2a9899713664a4c08c88fc8aa75b6c2b545218042275228fc40b0c4632346ae805518d211cc3488cae86ef0ed41bb450b8042112422381b10a3e223c3d98801044a0f3c44d860513a9008633a86810a1619f433d85530cf214842228447135e251c30b950d283a0ff4068816b004226e463f8909023234ac44689910362541c49340218886112422380208d0319e429086810ce9142e28586758cea2732285c69f0a161a840d889268d43154c34f850b037256e44c8450b8cf218342a98443089211142d788891102142c2c2469f8cf21484340c5c9135d19f63ce85528cf7154c3ce845a8cf319e42a9c553134519e6b6d89c48cef0c1c91640218c1613ec01085868ceb154c33789a28ce31e74aed466f8c4a193a332c36f26b9197627281e48c9f18543cd863a8adf1124222856e8c9318949b6458f8e9649722a9c5530b1e5722322c7970c6d190e0dc8d4d088311042d7458f8b1e156c4dc459f8f2e31f22a9c5210aa623ec2a1859e8aa724242a9859e8c07121c2448655002211ba2eec46f2a65167e209859e8b8711b423580112921167e08c859e816f012c03a80b68b1f163c2e185350f2e5774bb7958b0e461b8430b89c50bba54944e645dd88861124223860b0b9213e401085848b8714844d745b18a3e1104ba6458f928e1e5c67d860f07e2104c2248447107e213c215458388c252f4b09816b0f123aec106456f869a22242d74521ab92155c297858f0b62242430a84430b06268c4dc83cf1996148437088770ade21b44a384fd01a24a422d8c58f0aba4cc44d1459f888a111c96082268b07111422385828b1f104c22284472b92160e297855d121204649608d588adf1124223860f01b2532a2b5c2250826268a2a8c613129514ae30992b08a4f112422385eb10021fd411381370425149605981fe8a43111422385290232242228fc449088a06c42d7450b8e46308223ec87d10021d1a22dc52f0c7d07c604983ab03e10fe61fc931888af1afc52a443186de490a1c9c6312bce57da1c3d1951c5e09fc88a4377863a5e12175c2eb06cb21e44b4434f90a2486a1a6c44708921f521a5c3ed02e24f7410643418c321cf4bbf8595275a15bc37481e4866f102c31195f8866b18543ca432f82fa03d2195c50d1ca50676021819c85d7181c994406d88165c6a018c3bf2db6067a005c1d12911001619b86cd0d661adc358869b0ef61dd41a0844506560d94002806d001643848c68f3f231208b438c82eb22da00c41e48d050a4e3b0a175c22d0d02337442a86fb0c9d00c6808885729aa0ca48c385770cf61b4c44e400b8ef61dd403686cd0d661adc358803122124434793871917da0cd487882eb0d4e4044666885729aa399c15c91070aee00e4aba867b0da61cac19788d311b60e9432787dd001605ea175d10920e60a146e88d051d6d00c63bd877500da1acc358827900620f2485a8f15070e2fb484d8d051d5500c613f877b0eea01b435982eb1c4a35dc5f6836b1c0200c419742eb8eea1dec36686b70d62259ca7f8049055e0ae41a7957506b60cbc1ee825d07420d3417f8bb500e20c1c05c406d8d661adc885918b240609e413f836b2166) (q (ReplayFast.packedGroup 6 0x406080879f808e35723c7c1a1005a03bc6ae4787862632ba390c5730e411d8601185752a351cde1f689988ad7070c3c342ab81de0aaa2b3c6050f3d0d9e19196c082c7159c1b3841302c618741aa80d12875058e2b383672456189c0b194750c4649dc39f973b01de15aa0b1c4132456571cb6481630ec21e3c6ed879f0e6d1e3e2098407040a229c459922f10a2534c95488ff17be2eac20f92f68ec32a944c68a868e6f376c317854d18810d9e9158407040a2a6c613854d0c0e18bc453922f10ea534c9548bbf181a0a443b1841f24a21cdc30e932f197210bc1b381c90232136c29484750b811cde10295c70e6e5b222b5c181256a1bc437581e50ebe12142e0856b00e21e8a2b3c217080e086c91586272b8e49dc3c7851f02fa03bc01687610ace2a8a3d1c56320e919d633a862e8acf3fe43a885668f431db4664479f8c0e31022bcc3bd0e5e1cfcae08923057a5cda27cc87109b615e427c4751805a567c3b887508f1f085c93b80ef2b8e05f401681c31a1a4ad43bb8769040201d42e04787837e00b23b0c52f145e0a6c3acc48109a11d5e2998a368eab1e64abe4751805a0a6cae7474f81de033c2f883548da71c7c51d862718fa1b4c2b1871f001e28eca94874b823204b474c412b8256003c38f89231a1a0f0c1ff95468e3f1e64007412b801e5e54b6d96c90c465d8c948812b2e6614443cc8a3b2f3218fc110412b801e0ffc3cc953b039e188c94897632f2a1c7cae396db0e725b246648a3b2a520b0c09580bf0ef21db4b30826f196a2c7c59a811718f51ce600e801103411cde0b196c08af7011c85544498baa31220f8ce9103e10ade366844882373304b4d86e9046d003e618811b056e2d1c2bd800e8e5b155c23084d0856f30c420982b714751bee204952c8c87175496345eb8c0a181c61e434f936a18ba08dc11b18990aae080802c8237046c51d855505560d3c396457b87e20fb456e42ab823628ec57886092bda18bc5c488a908121fb41558c230dea4974935873f185254bc5f342ab82362bc42bd8a3a823728ec08d85eb186215541558933174631241f786fa85572e8c1558c448bd724e461886430bd51cd631181890e7e0f04b9d972b1ab915ee3049427114e22a43f6886d0c12036463c8969285e1d2408984db07962f9c37088412d0a15ec614411b82363132395c1750b11046e51d811b0e561cb65d195ef16111cae51d8541023630c4557927701a2104c51d8ba3244a2124426884f245e1f3c43d81411236078490f44438ae2110a155ccc307de22a4459881b10a20aac1e692248557036c37282aa823728ec08d872b185e5b1c583472b823628ec618834f8aaa1cac3048605069e5ab4580472b88264a6c1f88b088e4f0ed4a4a434f8c12181c57d411b947624e408d8aad185e0a9460086d3075210b442687cf24ee03440a0809316b1046e08d8939147630c45578205069e190ca1388b310a210b41d48c02869f49441a786438c0e31121a7d427182e0d3c459454f875607ba189c6f10dd6079208dca3b06262ab46178bd1054a300420883a911fe2124425884d104a20b43e7811b1886153c51d4313947615043218a3b24ee48ac95a80d10e7e31342a08c3112ae2f144c28ba68237104418983d102365652189d25d06261c8c0b596d88e37046c389c6fd2aa11c1e1fa82128e031ee4a6946fb8c0a2e62373c07103a90bde3bf878505ee16e227dc45509f51b8e25284b9205d085e20382168daf0c04b1246538d02194a28ed0110a390ae61459638855f0abc15c83e88da71554b0d46cb835e392a35ec40f182d1aae0b4802c801f359451d40038006003a354c0030f3d194e00186528d43000c3d0468180061eaa33dc0030f4519460b8817317f5152604a85488c9b07847bd4647a9be3f7c9af4643a45634ca2f5cb85147516be0d78ca48b5b23e4ba588f68ad7571c15092768aa7107471f45278dfa04843a392bf2aa1148692a86e501c233fc1e694c12d21115e208929a8893120c269444788265c5c3a34445914e330a221c183049d0db63cd952881e30c04010c3bf2641001e3ce953a8007149c00380030a42008430480f1139605ac10886812bd503c61b68020800f008429380f1000e0db61f885ae81e3149c20985ae800f149c2d78007243e003691788491a71001e29385530b5e14840108609088611242228447034e001c006839903c6249c0fe820102d608443f5884119be115c671400d8a4200843048449088e10a442488410ee2336a004c0b3256d001e29385530b5e000c2d08521004218242248447000200242148849109621043f6800704210026328800d001219340f1836d01e21d3a003c0010a4e154c00185a1000e336c3bb89c50b0233ca2a9c5210042182433d4007801219341b68c750fc6001a293ccfb0042148430486a88a4b102463e846b1ca61a543c7434d8d2a11aa001c003069a1a84290434d8006148401086090892111cb6d85530bd60d3440088510fea22a431789a3139a15ac1f884132e9a10a491085cd034e149c493839902d626bc29289088aa7000c29085530b9a0f2c1e7873d2db6148401089a3135e16b44dc8d4502d652d22d6c5210d561b943708971081249aa2a9d6db0a420084a98899a8007273400185770042148430485530c5a229c44386510892193432384450c86) (ReplayFast.packedGroup 6 0xdf4ae1489d87ea22721a9c3532c991bce20086f292cf171c77d43f988360fe2018c3c30061196e1e0865a8da7027436943258eba0c9205bc4bf016d0b1603782c492c30c049904263883e098a482ce9d052210741808cd707f62412136cc8304d9256e3088d409253075c49449598a821d5a4abc54113c9252e30483f10a0114e6299853918351f6e29f87da928f33fc5c647db928e1f6c4a586071791252e53f862f116621446a18b22928f2efc3edc1110fb524fe1f8922103b658423edc1990c0e309a3e2c293052a13aa071c7c501c5000e3ed8002926f181c0ccc4190331249e3038605153d249620892249183299c67f8a4284b31d0cb9981a0809f0964029804f1ab91e7e022879e91131dc42e0406580ca49da080c7710b7d0276080809d118254a243ec121143908ae4f59771144d027608083fb04562304a83809d025a1c1450e8ea520ca0b64ae18ff090d3547cae1422b90fa230408089270e0a2494434875f045521f6460810107f654ec38295c3013a21f4434875f24562114a3a86ed111116be2ea85ae86fb05e41be837b0b81249e0bc95c327561d8c1dc807d2d5124264848fce8ebf11fc366875e924b1c1431380bd0a7e1594820903d1b4e25f425184b9095e40b481f93952039241e29f89070c612436b6d971c8ebf1d7c36242cba5b232f416544318d5a10c2485cea71d7209f47584909a19a09f48a4478b8f161baca8d49059b760b22481c60924f123f62b6975a91f7077c7dc48f78bda4dca1f1c3e302d22852479caa52ee2304a478c293019d1f8e3c487e291cf012c023859691cb01c403a955691b7378c890827f219d22ee89091510502433a444c88920bd02764608627013913d67e784f51bde09ec86f44f5850a5e0a1e4c8bb079213d246bc75f042a1b421c3cacd070e0a04b1f43879fa609e47f3413980965d3a097c12f02720a04143907a85730e1c15c8dfb050643b2115d613126a08aa09cc139217916eea6185ba83a7074c6b48da103d236a2469cf332dee07ac0f48d6c918f196433086d0918b378c0f18d889187403481e81eb1b4d202e103880a91831e6408048bd94f6174c53c48bb8792374245ccf551c2a07647dc48b18cf21e0a44ac269039222523a5c6270a82158c3a548a5805a0aac067474f85261d3a451c1790d6e09cc9d548a1a53e1dbc35b953d0b81227618a81712d9907c60ba85d503e218aa42dc4b9095a37fa418c5d502ea18ac19c883111651e5642d90588897189c973419982425c02080c795033228b4225843302022be40cc85550c5e229c45487ed10da30b457a8113184d226e09095e0912f241c911488f8c365232446c4cf00961352444d065126a1ec43849058833304040cc853f2f5627da443c3132e75220e2f78d4a90ff14fcb7c487d8c4e14fcb5b4877a6c64b22437c313190d21a631385630a7e411a432c6bf0d661352431c56d0b7601fc9b641998c4e066443247958c4e066622581990866112a0ccd47525c65a14431861b13960c4c3ca81990ebe11fc97485630b8251b426a4865889610cc0808af91709097e30f825e88970404225975f10ca287c4f98aed244622a43f695ff02d6272c515486590ca040422583ed08264a24baf922290cb2894225c44b02022194434886f15ea1824a1388a90fda25a4aff816b2c2a309a437c86910ca040457a8609284e22a43f6952f185921a64328bea8227182463c80d909b650bc1e589bf02252196b78886490cf103c97a4865820225545c286070c0a2b64b568ada88970404225975f10ca28a450f89f30a7218bc45487ed2a5e218c51548658a7e0404225975f0c5e229c917921f1166214445487ed10ca0fb45cc4865834e27c41f892212c2205ac1cc81db03fa2782225c44b10c715b430d84090e7a272c935925d2a29112e2a081010c4e159481e844b2e71217e304860515dd112e22589551609216e24b903a90ab30b45f5952f15e9214e6138beb12d22bd2422c19f10123c22380c54d0e01210e02593ea907f47ac38491ec907320e441f84972ef120fe81884b11b4920e680d9021094a368a41bc20726d52056025805503f5087e204873b043d1e5620486cd0eea0c4c3ca47a38f4603cc016480d8f62133a404c6a513ea279c0b88a22900b5354ab782d088af0fb422b4801820e1bd428c47e3859e0b340298a148fbf134426a86cf08e51f76203842e813b31f42b1809c86ab1c2482041bf838606fc3ea41638392071c0164101880e058c9158623146e181c080856d0e7a49ac2ca86e10a96114c9d4410182c648ac51b8607145a147c1aa8101144a0fb43ecc54b17310d560b1922b146e181c516854b0c6222cc428841306aa28942268a0686ab188c203973b0e7e1cd44f5977106aa289c16383b5283d1f5615592768f5f188c3af87af04c91f46427887b19850406311973b0e7e1cd4a3a86f10dd628c418986790d9a11fc3c084d30b820404a3647c7aeae4ab44e947c38bde524a379c3e31a7d1bb637986ed03c91e8e3d1802c8a3b557428e47c1aaf6404426942b985720e1a1adc7690ee20d6a274c0cf2bc613a433c47bf942a033a3ddc6b50f011ee63d487b395220e6c54347b18d9a1b3c0f247af8eb61da43c347ada31e3ea40f08dfa8f5715cc2df47a987460ea45ef47a3942a501a390ccaf0de21bac33c872103c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ac454881b04262c72115c6070b9e153431588a910362dd4109c9372f41024e0b980932f2a2892049c01702e604ac2e786070c5a22a444083b08033005c0b9812b00325e542e786070c5a22ac3f382130456024c0f78bdf0362153a00cc607002e05cc09585cf0c5a22a444083b1003228921d8c5cf0c0e1e64b6d8cc914721c8c2b4872a84575dc459c41ef836607ba0b9c017045615340b9897107622c242e78393157d0ec62a695ed12065b6c5d041738456153430386d30b9e18ac45388a9115a21d43f687cf076203c40b9871b15ad05ce06c942f02e657dc4ae43b1915a1f3c00b862716a61534303809307622b840f896db16090ec606c81408457181c00b89f7147650142e788a711521fb444087572db628e4489856902e6354c2c383cb09dd00662e7822b00320ec450e4065883a0192224d5c10e7e1eda222c3ff2f7509461dc8e9c8307005c0c182511862173c303854b0c5222a44369555133509461fe8607002e084c2a58251088a56a41cc86070b9e18a445587e703db20840f644458c0e084c2a582510b9e006448a42518cc6305a0f6c5cf03d9084e1fe97ba838f0fcc1d5823d12820a9c06883d10e91060e30380170306173c31681c7114e22a407a922f0fda5834bb88947022a2cf460641c7838e181c2e7862d11521fb4bd08019125225d44b083c7122a241410941c78c0e173c31688a90fda229c91780192c1a04540e389bb15ad071e3038d290dba25ec1828b3d245a2dd20c1c60718622c246618d29114e22a45d1922f0fda0c1c95486dd182e48b460140e38892038a07acbbf003230c2071d771182d006620c97a0802f038c5528017013a26b445180e30032060c51b8c4118260e8c07a41838fe626cc0e3411d881e304a00cc017013a228c4c88019088903d62ea891e8033102c3118193083e0814036927719765ccc14b96c925da15b493596050622558200bc9b5088a228c4d680e3002e2e6c1f781c6802f104c0c989b3002e159c3218c40802f102c311841f040a15b439e89cb24d60c940c18b292c0a1bdc1ef86d5023a0bfc1348019002e03d427441c788263d7460941938ec6107c1028403076a098c18e94750e4e22549c381e5038e094434b8193005a0d6414b8352936b555445149b387de0fb45b649b188263d724d7d78927c1228e4d680e315fe0dc61f8860908260dc4316850111460ab24d6c0e3184e26460718991154907be04983a503dd26863cc874293232644222841d01c628dc2aa96db0e5e159c6208bf903e22d424c8c445083a038c1828991130a0c1491188a7245e4aa4a9f8c1293231e6494e4953a49218c249fc23d054d244e4fb89031471112e1f783ed141109665bd96811589038e071860704b2112c04e854b0c5e22cc4288a9b0a6f5f0c53a444b84b2038c30384451536152c66197031166045442897c314ea2cf45488c9914c909662a580e304b21e642254259998622a43f6886d04b229d467f86e51226294212cccc311521fb422280f1150e5554b6d8a512a5e2aaa0cac40b0c4649dcafe95c72a5a0962032d6db0e5e0192071c53f01c602740ca86070a6e18ba0cac6070c5e22cc42888a910361fb450697c30dca33fc51689f72db65e5451c8a25032a281a29bc54d0c0e22a4436893f01b61b9429b493f915a1f3c08c8027163920c620f93188e935ae46ae419587e608f41d582a707a220c208ec1950306048c092802c81c7330c4d0893f0c0e111445388b3245e2144954854b1322487cbe197031a862e040d481ad114e48bc954854b115221b41058133080e03ec18192610dc2254c303811d0e9255ac01e86a901c5268666189a1082624fc22288a7116648bc428921f044e23fc0d3811513461d8c39392251a862c3a4d1c41f040a101c14880fb164d26866618991915221b449f95551322266e5c686e51225266622a956a927f2644222899b1346330c20988a7115222cc91787ed10a24aa490f88ff034e24fc4cc89a1134f5f0c56249a18ec62684a4a49a3998622a43f6894693430e641da961107de2b0a4cdc991088a2684661437187e2266c1b896110fd6078c9da49a1914e22a4459922f0fda214495489a10826487c113893f022a2cf457549a1914e48bc9548607181a22a43f6830315ea1b74b0f8bea933748841f8837103d258424ccc41311fe265ebe18ac2928f251c57a4991ab1e11124c7c23d1e39263611e8c1092eb229c454922f0fda4aa44ba4961914e22a491787ed25521b745ef43b187622582482c0d11209262e41b802c9313176460747db81ae1f6a2a4c5d51689113e2ec844f0a911f6e11e8e42888b11145e487db112e261eb6d8566930b5b6c57c497b96ca19dc5d5492995d65dc452848bd87ba1eda189c9291e110a5645e85d90baa2f02126c0eb06260b3c1668295142a09340f2497595d633fc5c0496f953a115455549378dca036cbdf44458a661f6c3cc8445025a189c2b1887d1dad11163cc8445208e49dc0a89006888b111449b896e888b1e64b6d83ff060e5a9c303844503322f3c2ea891492e355dc4fb80e1141925be56b8d2916c91d1e37e8a7e888b1d1c2224915aee22eca3a3d22f0e8e29fa451c1db122921f608c887c9143228c45048a5942a229216dc41705b5145e30c851686970ea41a5400b83ee002a0d2c69303490dc6304837086fb) (ReplayFast.packedGroup 6 0x223c625860d042206560b593f282370a3421180d509fe56f45858ab1180a065408d8c18832b104c18a839b084a212c3f684790419046e60284ff1616104c30f95bd032a312c5ae844d10961fb43e3811b0ab2160a146c4130846035430f828d244a21249178ab1189a353460c83b315d10a36196829f0826108c06a8ab1051a0454b8b8226851b3014209833d083e0eec9128339109221342978559245e205c4658c3b044a069c5ae83a7047a1b24146871504b61be4a0c4195882606545ae4339867a104c912884b109a1fb4465952f18962d7411e83bb0e7a0ce428b8c3b0a761b24b198fae867b313460296c318310ce611e83a72dbd0cb627f8b0a853f2e1c5ea411b8776516408d420d905a1fb4108820d06720cf42f282a3053e0cb22a7c1210dfa08a43ff933e8a632e1c59044ff881631fc0c98c4689fb2e1c5d844fb970e2ea212fc6ef04bd10a614789252cba5a4a0c9cba503260fbc21184ed01aa5a847ae8c18832710a427d841308161b94912884b103613f418e873f076a064c1ac823b2d260a3c5ea44fd88264894425882d10361b9421184ed01aa2d740e38c0489f7104c9128849245e108c27680d509d3325462644298a422c2a1d0d2a9183103865ea80e11895035606a8c4685b71e243db41b5877619f4100419587e2065206ac0d5186505fe053802c81ab05fcaaa804f161606d420981b701aa30620dbc41306062cf4b0f8115180a089c917884909f506d62938bd4831b0484389417f809e05fc03b8ba482ff2e9429a84db0dca2c2c3119277249656240688c051896182c27f8873104625045ae40df82fe063401640d580ee2e9416d8c05078210242938bd506060e8403b8ba50a4e2f5429a89d107e2183c214866b2146212c06880df01aa06dc0da87ed10da498435494d90dc21f5cab593bf22410e861d08b5c85b70e6c16d84e9189913ee2268b5c89df5a2c60244e98e6e212c3f694d908f354bc0b589cb18950f2e31286708493092401643c78c16136c29884fa87630fd4b0343a38c22166213bc569262254ba0cad52f074e4f72070d4672a5d01de30786e5076101961819260809f2ac403b804f06da1e6c23c404f80ca013c5528a75170e0382027c0652db62d1c6658c210d1e2ca43cd83ff0c2a5434a93804f0a3e013439c97bb2a4a065413b92a3129a02ec9ff891907950196b6d8b471842332c34783a304a601940cf810f078e29b45248a83153e29744f281770fb50f1e1d18065021e2d1cb6d83c714a22a1c4c68a64878f0f1c0cf8a4114d25a7c537406580ca0e8e3cd953880ef01dc1d140e18dca290c07088c087471e5c23c8a9b154a0e8c2908a74874729443cb958b16525dbc39d873107be102caee8797168e1854ae395fd2a4a5b24999873910164a8c20f876700023dec274903a81c31fc430780e1074501de552879700ed13a62d58aae89bf46b48ef84af1c2d137695b83612e0d01de551807688f71e943c743678522107c1b3407788f21024a968b47033e1854b2587930dd61e44347829108f6137431f87b109d20b0c0cf884509be132423993e700ed13a6b3e84df9e1240ac82c8d1720a11376aa2847b85221854204952d0f261e4434783032cfa4d0c4b7902a88f31c143a39064889f1aec95682f887a3135c35a84d0879720e452d43c7878e036c06c8a40878f276407089dc876333fc07087f1074721c4ac14377855648a218dc3ed21450b4e34182d2848b21fc427422bae665a240e641b388f211ec329411d8032005c62285cf0456309c1228c13023a06cc1d1894b15fe102c311842f085a05ac3f442458032005c622822b184e104c33683712f422fe457f8cb70acd08ae00b8019188a11142e7898711e5084e9c4891c83df14fcbd941ed87fa54aa0d5c6070fb106761e38c788333194456e81751601060e299819882e70484b7f40e3852e20c200cc01901c6005c2118133001e1534303979a8283104c47f40e382820064303801702e6038cbd78c1717460e8c1f786bd268e305a07dc3ef07da2dd2071c6070306104c21180e3001e173c31688b310a2350c50340e3af4203ec94780e28307104c3d486070306173c28083ed2aaa28920c1d555147505ce0a080190c0e005c0c181732f5e2e8cbe1884f10f632dc6ed8c4882e7005c00c86072f5e300c20981728307181cbd78a3b01f6104c0b98c03251e31246ed88b310a2350c5ad41738fa223fa0a0c017028200620b6cb091a522e8a0a0c6072f5e050207ac8a90fda03d20a0c371161103d6910808782d6024a021c3ed047a5a4c1e883388033181c00b81830032003c2e78a2d133e153431588a9115a206c43687cf119607b419481ab01ea2e3406d8d2f0dca13fc27e87172ec20aa40a0844f2532179c26e84df0d3a06740218245010e200c35086a902da0c6c0b940f5840a181c00785cf145a153431588ab0fce03d460681ef168503d692880f48357060c00c8017001e07b430385cf145a153431588a910da1fb4b8a81ab185a1f34b4241ed8306006400b800f0c0e173c516854d0c5622a43f6885317d6181c00785cf145a153431588ab0fce003c0f683ab168506ae57a971512c505ce0d587a681271cfc1bb40198306005c0b9812b0032024c30385cf0a9a18ac45687cf2f2a5b6c11582130a9a181c69781f11741084e30385cf0a9a)) (q (ReplayFast.packedGroup 6 0x5b200cc4ed00322aba2c3c1ad0a4208346224479841a11e22c1c609112d15e60d38ab68a43148407a82fd0af2225c4478af88af308340d645218a4206b20c4d22f03111486106801682ff02b40bf45118542080223cc11d1541117e30285ae889f18243028b048807047455741ad835a03d40888c30835b03d408881ac86fb0fbc56741ad81ea06b400b888f2e46225a0d6c0f508061c141be869f111e06b21bec37d112e182457a437d880a1cfc02d86ef28ea1ba40f286790fe6241c54987b10ebe0df43c04403813a0c34096887d1d2506b642f88968313229c2b7418181c21b4a07acbab010f060404385790359021e0c0808701ea2efc650843315ae52c45e440f5830224ac0c08189177e03d45e98ad708062d942908bc888071cfc202805b0dde1ba420140f58a22113c07a8bce855305ac4ca40f58826259c07a82a88807104c1e094750cf21e040f286b50b82069c90f922f10925abc2f342a98b8e259c15688b3037211e2002c0050f01062617e8180810f06041e081890802027404381910e8a117ca4d831f03fa1b9c923408783120aa436980870826100c50b89ef0b8e1122201c0870a222e12043c4330a221b4c5098bb915a62edc4b380d9114e22a491787ed0bca021c10742a983121cd40c04189830224ac0c4830d0a221cfc80184030aaa0aa45b097a91581100e50989ef0826100c4ca8581142d0aa631788b310a25f0c2c18a12831306045b281890e7e196c6ae8093195e08ec06886e10552206c4258587082e48945df45e58da6353404e8ad1142225545d645118c12181456a444f8bce113c56a44e98a9618a223cc8510b0d100e209844908f2245c2f341819756060453f8295841a04720c0ca7f03020474219840315ae18241b882950b9e17645dd86af1769100e2f2837115ad060608e81812b0e2f3c30285d5052b10cc31688b310a22efcbe18b6483031884201922b19a2345410e830d03025cec37485110a263fec14a84e928ea120440645878b0e2eb2314c1b9298d179653b8bb920fa17922f3d7c31581179653b8b61177224745694587af862d7a2c1d5ed15a5154e06c80d716d90ae6a2a950f057114c65bb891d181113fe432876689fb171c52544fb8b9e171c55544ef95862dc4ac485c716dd13a627485cf0baa2f2a274ca7b0b8e29f2227c44f109d0a4e149940688f35d7c22492c707de27b2239c3ef0c0a4a6a227c87b12cd11363a293348893182455d44278c3e1d0a026c04d008e05521eec0ad03f21aaa1dec1bd2d450e8628c92eb08ce1972126c34704990d2e1eb9424865b005400881d485170cb41a58281051637521a5d11104fe38a21a3c34710b6137a1a3c4a7096612d47014339a09636b40f38f00865b46446fa828321c90c1e2508da4853f3bf477281e11ad10a6670b92970942382a126d7591c2908c602a846e83a3387c8f98283220d03ae03f81cc81ab004cb3140af8caa121a015c0af015200b2010c02101d61bd430f925d01aa075cb9d873d03a20084075925d18fa03543bb840901fe1bd4032861f2d4a1cf4382973b005608c482681e91e050746aaa819e82bf5bec0af8ee703c235b2075c02103a203540758c19004a30ca075c0eb004219dc01080eb0e7e102418e83b506b25524b3780d505320934b3f8c32849b3fcc20482bd057649ac8098e4f08e6402427b8afd184a104c19640eb804203ac0e8c3070aa60ce2092c1d1269503ae6198c0501aa0a6419c80eb2d420a7a075c02106060a442048b3d083e048c0928cd706ce4bb4075802d049a0b24024826b24e61ac4b978b5c819b18043c580cc867b1f14300429f853e311a19ccbd50a4e311a14fc29f16150cb67308c3e8463075c0cf82311dee3b2456f429f8c1e4bd20dbc07d0401035606a8021156230cc070c30712450356010840901c2555406a843301fe1bd492e806524d61c8c9be8c4b18322c2c2778c0502ee0fc41f59253084d038614f80210812035421986f524d630140db80e081ab108c06a429f96160a66aaa8020818f0d1c063428d889e4ada118c19f16063bda0d6c3bf07fe06b20c9c6e5103905161dd939681a715b49f6402181a600840a28b8b07fe064c1de81ad8e7e570445e872e8327034c0a28b8b07fe00845b987992f760f0ca9c8b7f0e0a2c6c5b1839d1f1105160108193035a1e6439783dd0289064e0108193035a0c1449141938042034c0c983ff0f320f0cbdd96e709f613f4298839d24e1084e2ac9422804300845d241ed877e0c741464021835a07b410983050041084e0f681ad0f325e543a1861f17aa2c2c4198c46841b187c4d041ed841a06b41ff829f060a107414c96db0f3207b421c96e7033e0e64118861f0f221c8c1968bdd15be2ff410992a8865b0cb455e8b372dba2d52118c231065a2fdc03b8ade865b2c0c7864299860a0ffc0278a852526293cb6d87991552067c53196e72ef50a361ff844884632d3c03b8abc841b11140d6c0d31865064e5c38bbc81a7034c5d2411b853249d2069c11b01a6104c9128849245e0e82069c11b09fe56f40c980d3188e187c06ec3b515d1034e20992251092212c91784e90ec6000406983a91809034e5858363192a30140b8834b041a089406980dd04620c5c0d6868111c61d4a08dc41302364894424922f044a069c42587ed051a13fcade8b0b1562) (q (ReplayFast.packedGroup 6 0x112c9444297928a000c4998211052e28e2122c39d06750846ae58002841b10645df4197840205ee0b081a281bb181c380405b8a9a0832001c00300b62bd45c695ef1459016e0019531159e25144fb400380b6000c06e8ac70b062d8206ec05b00062e1c5df405b82f6000c02d8b8d1a52309a02dc003171a03740bd8003064a016c39e81971862173460f41978c32182491c853f02d618bc43c821081bb05ec304862d11521fb400180dd064a000c0bd8b8d0c12048c31688a90fda229c108816b245e1cf44e58093278e15c401680a7032e30346a68c30832f0eec0e081fe82f72bd4001c0032a6200140bd8ac91586018e0318cc282f75f0c427887b0073330c57f4003aa622b3c1928003007200145708b092f86212c41683ef1532016c1f789cb0f8e05ac5758315073656c40cb4039864a173402d8af680070c940018609007215bc031c3ed1a7500e60028245132d000e2bb862d1166214445487ed08260ab4b7e81d72f860ef40318005132e25949109725007205740bd80c300050c961928c2d064a217c57a80052f0e1fb4a978bea8307060c07a4325aa620c9456743f79d1622ca1dec3ed26a10d961dd96ef083e0ef40164341ab364a9a109c9f70a9a2bfa106c3650c5d06561ce901882e73eec8f185a52399024e0c784690b35016e39e80b3042611842ac83d10dde0d02002c02505fa001430486050125001602d8329000a006404381730b8e024e012892b1609016e19480050032021c106819502e6171c012805b1302024c0b5973d0fda212c4928c2c80b7065419480050032021c10681730b8e0094495844700b630220cac3f7065200940028019125616840ca43f7865200140b98086841b0ca401283c1000a00642d089a10be608343cc95c10e7e1dfc3c2821516521bdc33386d907f21d9a002c02512560012190cc0d00b7105c0dc89791859001601282fd00b62b3c1fb805b000a06565d085c7174500161fb805b06422e340ca802507822e842e9800519862e6a0cac413004a229c454922f0fda089491081a703290fde02d8acf0c1218b445988512f6a009402d8b8d24d21e64106810f1cf225c45cd4321ab42009202dc05b06420c9614b8b04864354c402dc05b004a568457a405b80b6009469495ef064249a461643219456083451a425f8f621e0202dc3210ba6171c0128d292bde0fdc1924005a8ea1cfc202842704be016c37481e50cf200121fbd2690e7e10146138c31183e097c091805b143251d437481e50f620fda190c02507821824afa862d11521fb4b9e8cff02d65e2c0498321004a0c94934862d11521fb4453922f0e7e00941e0840501ba303412f805b082e353437482ad1862079433c81a70f761702192ca37041a28b214ac5410ce9098e9d8885d0d6e13520b6c31d2672037c071c20901c503c642e82f881bb251c6134025804a0ca40b682630606587c012832902da098c18182910fee03c429880dd19a20a54555844912cd0376290829503022a6c27480dc852b005c55740f1804a0ca4078816c84c70094194816d052a494413185fd0be60c9444342958a6211cc14a832902da009407886d30a6e3344493862f089311244534537852a148431781811536229c9178d4d01b914c608e847388660092226c4e50f610a5e1f78605153109662ea9350804b0ca40b695bb004a047454d8181198622cc42885368303047455240dda9622912012c20d004a03746688a9b082629d4555853f08e503761068025153654c452840258c3e0374106818119a209640128c151bb622cc42897c31701096660692a9245e229c6ed8c2c8303187c06e820d030209641b8802515ce2b14ba692312f8509666068af5255248bc45386688303187c06e820d04b211340b5829706e2060214bc2970bce4aa42988b8c8bcf19a457145318ff21fb41088af4852f229c45488b3245e1fb442892a9052e0dc44d3429795c608445bb425984b2376c616837115ca1b2c5654259914e22a4459922f0fda214495482972f86096214bc53115c5083e30495f1041d065e30481971569048e14b812309ce03b406745e58ab24ae212fc6550cae097a2d7d21d0dfd161e3d2959688bf105c22f452784f63f6a290c6090c0e2922276d317115111e68f28fbd0b4a473a215c49f23a110a67128d930b5638321fbc02b08fe51e21accfb90b564722108c3f70c1208420b7d15b02de459a14ac54b12ad07b68dc85ab1f5506b632c86550ecd05b607a801902da06b410697950f325b6c4c282952dd607b214acaab0b8e0a5216dc11913bd0a5620c82ad03722a4211dceed1b2506b614a816d81ea00640b68111035a160c52341ad99a204442d086270f96241a0b6c16d086604720b6c01901ea10140b6873f083206b4215831d076a024c1ac816b04760b6c2e38aab15365a144ca86e10852290216dc2db14a110ae20c8a5115360fc42158849089348bc6a68a9085b7112454d41ad88321cfc202811d0b9e06c430f805b055a1d0c30481ad063a0ed416d41ad95ea06060128aea82db006407a8181196e05b4555841912ce22cc4288a9b244a29d20c0c0f5083200640b6818119a22aaa0c0c6050b8e06020b6c0190b9e05b407a41818c5a0ab445981b910a22a24be18a6a82db10640c48c94803303d40d68521003206042938478803314842c3801905fa) (ReplayFast.packedGroup 6 0x3d418e8533179e04f43698b6507e621f491a8536827b14c40b6831d0a662f3c2aa813d0c122b5c0c58a7f0b3a14deb6d8bbe827b14c418e8533179e5b6c09e453381ea181409e85370da6000c53f85d5168a14ca29bc5550c0a18bc453922f027a3534299c445176514c618e94d30ffa1ed408b81270aaa178cb4644578c62173c22b84e924ee2942274d6ad0005115e55584ef16090c7618e8a1c8317062c001431d82da0c743698b8714190ece39187990f210c7618e84e913d50c7600188970c0a5d7c0c58a3882db1d2c0b6413d81ea08344bf8bbe81bb534c3fe87cf022e037408e8aa5024e155400186090ace04f4204853115fd05b650e809d147610640b68a2d121a5b6c51c85c7055a06e4124c445144d05b651b8607144a1d5c22b40e388020ecc071816d063a514499c82488a6303441fc45298b8e0652290c60512ce15a42e393de8a230ea475f45018752247a277d22b0005110e2d48528846b17942738234813b005c04e8002846b5854230844300561d6411a44ed8c1226ba274c5cf120d11ce949806288d30a741948311106a2d0a225c3ff06520a7411e96e71de11126209943a888f558c9ce8c0c884f5c342d38d851f0a0a0c7be442193122a42202d5df2a5e2e82201c3bb046e1e0a1fcc61d2dc90fde08c8223827a541411143efa6a6544410c433f8e460fcc11e83ab067d0fae60f80a318590f4618a839d173d031e21080c6878f105c2a7417b865a05ea0aad40d091201ec0aa436787d61fec6a641bd837a505a1a7c4db2ba221ac4cc432fab960472165d6db15e9019607f86f508120192154d6db1555060e1548d448303572c031c063023a038416596db065e060c0c084e915210b2e00b840283071114031c0e1023a00945528a9b00c62a1a070c00301c2000c1f7830303060a443fb4183869e060c30483d10a7e18bc45487ed0596000c1f7830304162154b0f83c1181a15e4a63434f830618241e8853f0c5e22a443687ed0596000c1f783030416307c6168367184e2154aad834e8597000c16583f701fe0f1a1fbc1830c120f4429f862f115221b43f68003081249ac39e86e1184e55ac2298d4707ee166a165c00307de0a4418187f7030618241e885390c5e22a43f6800307de0c0ca7c82910c120b2c1fbc16b2bfe2faa1f7c3d1030618241de43d18a7e5eac0c143c78166156423085170bca14641e8873300d50b2e204873d0596166a1dec897177d0d9e61383c718590d3e2a2927f08aa599a0c1c00301c2000caaa81828677178c9b0418395ea060c19d80030c0e2bfc92e873d089d0cee1f68a9883070cec0c1833b0c0e152c66188b310a2000cb818115167a2afc64c8aea8677000c57f840901fe1bd4032811101e905b61d9816c86631834aeb420d88260832197c927009d0c9e1038366864b075c298401986520062149c0f30525021e1948086823b075c08e41f18c0a07c2169c2070ec100fe01f82d286431bf456b4009853648f4016400380065b6c00442718a9a57aa0cac3f504e10026004832100060f0c1ff97bb0f322e040ca8b1c864300145ba42979f920a5c5ff4009801225ac00142718c0a05dc10841ab864e314a0c9c51104050026004819300060ff41e195a92526001449187992b8e49dc28f83312f760cbc0a6815104e2080415c81c300fe1344ba0400983560024001800507fe1e64b738fd9052f08f45ab41ab8326174c0d5800900060f0c00283ff1a261e64ad4840d2dce21a414b80b3156e51540d38abf2ece54ba14bcfd9047a2d2a0d5c00900060ffc0c980050f325eecb7381ab2dd25d02004c193052e000c00483c3000a0ffc3cc95a92dce570c80c8fd91fe209e4596429780060f0c00283ff0f325eecad496e703565d0480c8fd904f20a14b13407980f2098a108c4ed0c5907561e1820083570f0cbb980b32de608040b081d48327000c3cc9050800706ac5c682110dca06ac00181930422181cb718a2d0a9a0d3a0c9c005000608440d595892b8e57f493b816b01a203a419780a7064215ac0a28201052e064c1928c2c83272f8459d8193180d0c8600195c724ee0cbcac480a70006181c0d581b5064230c2004c9d32eae0514039886904d60022122c3f3047a0912108c1ab0422309a0d5c1ab00c60cea0d5c1ab04222e6a19dc33b035608440028b6d1412181c5c2433b800606ac10880052b12571c93b816b065e034407480a7077a070c0da820107320a5c1f783f707da0cea1fbc00516de0c945b543ef93662e545bc8b8f0c0a174c5e343bd877a14cc00181ab08260ef41f783ed0c0e49dcae3832f014e18bc45388b3245e214490f9611034e5c2a1f7c60724ee571c19780a7041600142778b71055a06e40da8b66877b000cac48005082606ac10889b316da2e545cb86050b8e14041d38b1686771f44b0843258c0e151422a85d3279e21b44409476852f571c0be95fd2b3e1d443d041ab8356000c4a7821107de159c54c41838c0e060a021c3a7008506ae0d59589000506ae1f78211035617ac3ec8c4483570fbc0d583f712ce3102108c211052e000c19289330aaa18bc3028c2c864b084400188ad0f9e5b8c8414211852e08445164297800624cc14b8325067600141de922f109234e41f68b6f0aaa25da1ded39d06490cee1929567114d0c9614b8211141618149118413000a)))) (q (q (ReplayFast.packedGroup 6 0x182407a93e10fda212c454942701b503d600f81150222182407a82350da62a6c4f587b901f903d600f81150222171c07a40fda30629d207ac609010e03f400181272d5a03d44aa8270824f021c093838d185904460438aeb13ee2bd418a83ed0e6e103c1cd884b105a0444b898a51023a173c2ec8b0905522bda088c087000608d42e38b052d5a04444bf4115803e016c08a8b4d0baa1764007811d06e20faa08ac01f00b603f400182350b8e04544aa8a392d5a09c208ac08701ea5ab461640fd953625544f5405b810e016cb898a51023a173c2ec8b0901462bda02dc087000608d420485c70b9a2c1457b83bb0e7a49ac37886eb046e4cac12f401f803e016c07080fd0c120fd40ca82110c5a05ac0b888a715222aac9178d4d027903f6070808714a22bac0c492a8803f03f4304816d003e016c07e811507ea18240708aaf0a16084200fc05b01fa0454031801900ca03845a68c9d14ea22cc42897c3003d0456304811502db57c49f0411581c2065455540fd80b6021c07e82cb010e00640318065159e0fcc0708a51075214fc22840fd810e006402d80fd13762bd207ec087089e03842888a5081b728b439b8a2680b7036cb6d80db02da016c08a8609031603f43dc8181230629d44338b80830318244f58867144d04560018c9d115222cc3f688512db6021cb5680f50e6e304c4b68a2680b705b406d8181038e016c0f7860913d657cc53a405b810e00643698115169a016a0e3c18b01fa25541b889ea8317021c3698b4d2d5a016a0c0c01902da036c00183b70006327445487ed1166214404396ad01ea06044b4891f074e2d420c0c08701ea26ac503416d81b65b6c043816d14a2062c4fb416d810e27dc48d88b302da21445758737059505b60018409010e186c45688cb09d21cf493583bb043e084c37086eb0e2e08dcaea411585220c04b5d40db81b60fb4043844f26a103f60438af5145a57d45c640db810e113caf880db01fa08d408a86d3046a021c22793e1080a27aa08ac08713ee2c14528855503e22afa07ec087089e18b445487ed10aa05b407e8a510a522aaa07ec13f000503761ff8019083a000c180965481b7021c57c811d00b608d4093862d1166214406d80dd0e6e03f40438aeb0a52305207ec087023a016c11a80dd0c4e25642b183bb046a46041d38087157e14a45ab40db823a021c02d800300320c0457c82350c5a22a43f688a7245e353406d953f15d5036e08e808700b608d429489691881021e06d832f010e036c08e80fd022a102c93b85410b3a1cf4095926b0ada0ab2043c0db010e0c94512411581fa021c06d83252db62faa07ec08701b6047419280fd24562ffc07d860504b103f604380db064a04740eb8019144a2fac5ff855504a2175422f8bdf165a0e4c068879900ba0ee46ae826b0af60ae2043c11501b606041d483ed2c22213c43d90a3034e26c4336811d03ae071c07e8297010e0cfc210856e867f021c07e86210ec64eac956834b04390a5e08e853f0c62176461c873d0a2d071e08a80db03020ea41f69611109e21ec424922f2146069c4d8866d08461b4c095853f0c6207840e38447144d071e2b680db03ae108c08e862127560c446cf88e71d59045606d818107520fb4b08884f10f6376c425882d1036104cb628115136219b4211811d003230545ab829701fa268c5d081c71aba1b840b5833f195d0a5e06d811d0c420c94369831107de0a5c5d0431d905a0aa6b0a96cf2c2506060c082a90a82036c08e87992f2d0aa61548180855b144c98342a98266036c08e8939171a49dc06884688303036c08e95cb0302036c5168a270a920a56b6d8a38830306042228a2c81b7036c310831d055a102c14a8a9b0766087214ac31d052a18141544295855a0c7400c813301b6094453a8555004a2a1c1f986210c5e22a440d8295079a299411e9391054d094608389390dea4a2a06dc31d055a04cc04e812b154a181c2a6862f114e48bc6a68a911152206c012801904a229d40128a8701b61b944a08a6484a3181c5438251071a2a6a18ec4ef055a0c743038003080e159c63b83f9184e0ece0688448863b2e1418e438d882625fa19dcc27181a1534314431d846a000c00c82950a820464a1383cf082e522c453831d09b6309c60983011ce90c7643a844310810ab60c089eb00060ab439a8a24855b000c3aa893904e328b43ab97a7146d08d600180e10da5083e3bb93ec82db04745a68b050c3e0ffc1d9816c8317140457a416d82ea148207ac06301ea28b209ec9cb155d049e51c852913ed016e088806314a22a9402d89ea822318243038afe81eb018c57a9715184e1824138870681bb018c57a8c2d2e2a05dc2e3820e803f5b6c54d40198032038400f8a7f01ea03742768ad681bb007c00c80e114fe03d40318473177e19b40a08bd3109e21ec6ed8bcf010e14fc4978bc2803f160c00f801901ba018cb568b87159d03760708419089e5c4c44d401f803211cc088801e810f03f42ac8234803f1bf41de853f0675006609e80870832006400f94d3022e049c2aa922f1902182430280dd114e034422b401f82da006401280051302163c5138a370eae06e400f416d947205b4219800482db1d5c00c8605010e10642e382ad0372289c0d38025000a0bf44fb97ab145a0e3447c86c10f321d74437413d8a62) (ReplayFast.packedGroup 6 0x79c82641898996012c238418783d204f20c1c581048e4b54093418183d6078480a80891eed05b62919034809f41242d290308007000c02741418006177a09ec0031a2d049e00185da823b000c2f041178006302a08ac0031561044e0018b1a8223000c51e40fd81fa0444089827d1f4a16948bb4113a1ba16947c54111a30a09f487040fda11e3dfc84640fba3f246ec24b91d281eb36d4326905081e3185c925803881df189429540d187be0bea063c6150c89018e30a806280ef01d4246402180060082032c0030042028c30a87970c7e18ec297855b0aba17d406380dd01a201dc6228c4100ca30d2068cb0915ee2bfc58284770dca182c2e48d3d069d028e05180d10c2a1e5c31f863b0a5e156c2ae85f5018e2e8c6018c451872312420485250c1e1154a97879319be407c3f587f10dc213e2068c0a30c2a1e5c31f863b0ab615742fa80c701ba0342070cbf3186e5bd460740d181c203bc07880d1174103c6204852505220c0c3c980db0c9503be5f98c35186e33ec13b40e18e0a40ec832847712f90376a848489281a5bcc0fd40db829e59da068c5c920a1031e39e95171981028e58486150f2e18fc297855b0aba2b3c57f8af708121bec3c98525160a1b8430585c908aa34c41a7409d8c265f1a01cc039000a04ac311942d004900e6002812b0072189430b9408807300242098039289d021e6d89055094a40da03dc50f29bd01b6126834700da137c25591b280db12dcb96403980065b5a00fc00318750026002812b0f5e0014095801f007206fcae392770b82578c0be82ab00da002201cc217080e1d8c0e283650f8603bc10e401f800a04ac3d7812d000a04ac10b84070e9e15acaf187c3085e00e4acf8005025648ac2b09359042e101c10d922b08da007a036c1c300f6170201cc18702fa2292004c623043e0074242808104ca00e41a280090e4100e63118291043e101c102926f257a1e1c0d582e70e51007e2b28801003d002639887890dbe0792002c2fd00720014adb800880cb1724b3c40098072019431f95c500120194043800524ee562cabf806d2d122ca418880f0810f019401c954504664abc055861700c6147c15b40098072019431f95c5007201941dd95450012001420f957f06220cda004c2332452085c077801d001101963cb80398006301401c95a10009016e00182208073009400196f1147900960018c32800b001401c95cd1756009402d40638f2e099202dc063007257340028beb2d621e5c02d80fa80c700e4ae680051449016e01c922901a2104408b845b190100e600282fd0053000c602401980060a92002c005003200a4205950b08461e5cac596d5200d00a600183ed1aca286a00cc00500320fb4b5895c70816542c211820500521e5c66480c72b1500a6205950b01a20fb43cb958b0dc200a4506958d103220940dd4029ab16188c11986eb04d90066002800307da5ac451e4005803200a4002879b2b8a4cc2014c019245628b45df8117061a04b43828ebc80330064012c75512d5007e00187050ac628f476a8bd4803356240968bbf185a309c43e87050dfa15a430584db0e26328c44c4005800616c451e400380060014219801f0c12000c012823501c2001400c86d7002e00a419d8a2c8053000c01280e112aa52c451b401f8006009411a8005010e006400b8aeb1a9a48bc45384330071005e19380e28007007c00b800301c22a1c02d85d500522ffa02dc05b002e006400180e1150e0c1430497712a7e2f7a00fc0170006038402d8beb06e22a1a001c0032db6007a001c01f002e01940018029950e04742ec85cf17e6028c60140038006016c304801f002e2894014806280cb016c00f801700ca18245128a870aaa04744a996ad16e9019602d801f002e000c64e88a90fda018e5128beb12da5ab45fc405b810e005c570401f802e28942aa8087089e2b845ff801f150e04742ea863112a622a45ba88810da649743918330803f021c227801715c22ffc5128003046a171c64e856911521fb4440801f24ba1bd4391858508a6016c09f8bea80b71d94b9283cf01a2514c26c928c803f021c00b8ae1046a171c64e88a910da1fb44538a2502262fe200bc01f010e006402d841d07fe005c070806300ca0c1430f87992db654fc21c87912dce067c1cc8723013a175406d81711e71036e55c908915950276043809d0222422452f96dd14ad027651f90891481005e02d879907fe007c06d96db013a037436996e7088a021c0cf80f5002e187c3c8872301fa4f840b885d50fde20bc44e8b7b08962cca07ec08701fa57bc088ca6b14a60f4453740fd833e27744ed8809131d03d606e86d30c4e243c51d80f502e217542258b9c81eb57bc53840dd8b9e171c4f382eb153e31f42e785c714de57bc4f3409d80b61e64b6d80db003e021c06e809d28b21b4c12980f50baa2b2cb748ab881eb28fcb748a4081bb173c27e409d823a027452640db81ba016e00f80db01c2018c02d80fd01ea04549f085d50bb21fb4088884b0281045607e860915362a44557873710961fb4aff952f02d6272c55540fd810e2bac57a971314a20c5439b839b07da173c2ec884b16120c7457b405b80b618244d780fc822330b460f80a3186103f602d80e12a622a6a07ac06301c2173c2e684fb15362a7439e84130305036e00f81150222)) (q (ReplayFast.packedGroup 6 0x57740218af700722a7461c8c370b96007c5a38bf302ea2d1460f8007181d010e01c8a9d1872007c5a38bf302e20fd40708c370b96354c7c187f10fde1c8c40f882f184255b40198c1f17261b840218b4a81c30b0400f403981c2307c61c801f007209dcbb792772b8e0bf439180e902d605f45f9817f06ce06d46074039800a28cc57b8413003e00e4b0c80d70b3e2e4a070cc39003e4cc49b4832515ee56e4b6d8b4701c10c9600281512a1900e601c8c34863b17bc90b431b8c4a41aa189c5531441019e2358e5300cd0c1e6eb85a71b0d0c0e14f800285f7280c4fe817513fd0b4e1d28bd685a317dc31d403988260b4400180392c1e2bda168c01f168e108c0998bf30cda055c0074039884604cc07880190071055e2b0815685831e5c39e8cc112b65dd44d2863e82cf557c004d5cd0011019e39d80328017002c0b3808906f601f4445826300c2007c312816300cd072e2378bf508d9059e005837b02ce019c31280212ce5059e1bd807d03ee059c0e5400ba676022416084d500160dec0d38399039e0f941e18bf30636307a160c37b03ee073a005c08906f612440058060857302d405e8075099d06fe940889c828f44742d28f90813b0ae40014087814e06fa030c061013a021c0a38e0c8573067c0e9411b85ea046c17c42b1a2ba1c2c8af42af8c2a008214cc90101750a5e8929085050e4572136c26d0bb909c67348e4503ba3922136d53300aa5da2126ce330e1238d20c0c1811e923d4c2568f50830306047ab84951e9906062508180843711ac7298c84831709b441f870b0e1a48320c0c4971e9505e6430863a82db05b47d9917503be38320b6c16d1f3e07846f6416d83c607ac6c741578c4a031a0a6cfa11bde07848c04147813a127470e409f9f9e4404b768dce813b018404384b30936383a043c4b7096a10aa030c299252e12e425191ca806f00843cb8303006e0184043863f02a615744be86150812018c3c989430d6a0af40bc891880c355cc17d955f052e2d1c3cb819f062500f68c9827d21cd00de04382fb06061c1401b85f7013e00f404e8147029a41042ae8259049a018461a414d810e00dc0a3809f007a0c0c38282fb0c4a36bc14e852f095605347ea82bb057a055c82d82b920a6062c9e884d11695053625588ed03020a248294147813e0c0c3828147208213c4279905b058639620a3c2fb006e189401e809f0bf20c0c382829702a2396412c824d09ee073c1ba905b06f20ac2073c2c107d102762ad809c807b027c1818705053a054c01e9040813f0c0c382808720490186030877b043501861388e21096247d201bc3030e0a021c17d902501ce051c01b904102a6093201bd01519de0c0c14e8133007a36bc25580371fd605e4acc807d07020e149789035055e4d5403096691fa900de01b829d00be09fc04f96690f7a3f5494a82bb057a3964737905a807b04cc01e414781ce021c1818705204a0becaaf8297053a04cc168904102da00f60a68147007905b61818705052e557c17d808702da039a168c70502a605b66d7904d03ce3c0c0b6934b033e2404a9187772a6505b61f283b506a254cc43b40e7810e0c0c382902505f60a747bb80e705a24052073c13303be36bc0a9814d028e410401ece591d4200f427980c301ce1f2442c93f120a6518c0b642d186061c1417d82d102a60962168c3030e0a021c81282fb20823ddc31f81632af24d2412c904d029a1ddc3b881011cb2418400084f30afa5d0a12cd04d1b5e07847bb424da09a40540f58dae83933ddc82681e32029058e2f79482821355bc7c04087ab92156c2ae92d902a2054c17d955f052e021c14f80551fbe544c2c6846f0c22195c07a8633049a0b441ed84010c02066c01184ea810f156c2ae92d902a2054c17d955f052e0c0c12c93eb08da11bc3088695010e18ecac985f5039e16649f686f308020422043c46f0d2a1a2c32b865508da18449f592d90c6607240439769039d021e0e982730aee0b2c0b1974906fe24640008b4b010e1c6416986e3060e36a2169cfd3007e3bfa0e4c58d2696093472b41638c220b4c0b1856d2ed2072450a820927da1bcc926425980aa24040e9825908d6195403143159e0a4634af29174861b1ecc9a78a8085f70a5c0019579052e000c2ad80ff0dea5562175d04905d647542d38fb485d7168c2d28fc485970f54aec42b98e1e0d5215bc77f0b721e12156c1eb1ee50a7e14f82ad03b2079c7b942ad9b5207746c142ab8aba572214bc29700410aa696694c3003a004410081fb0782068a152c69506690a5eaaf82778c2a2d1ca16806484e312b42578e2a84db4854907870f23dd099637e8bbe84bf57240104259aed21ddcac9424d87ce0cf2123c5f1282908ee3098a732af108de05380ad029e05243df817e846b1e5ca9641f18c2e00140f8400787fa001a0d0c56d0aea0682119c2332f02378a119d581095e128c8964221ada6088489f84b92281088625184a522a108765a395dd034105d62e581748437530c3254175875205d41c442178e1a3dda109c05b022108463cc805a83e3549451d41ef83de08ec0f581e91acd07be6c58fa303ce3ba20e3d2bd0b5d0716b238c5c838701941e241bf83ee0f720cac4cd2ce1062e0c0818b1fa9060613d81811fd5062e0c0818b1fd506060c0904c831709fc80a94c91e06) (q (ReplayFast.packedGroup 6 0x45c0fc81c3029e271c23792d9076a1a542fd857102fe033c1af806487d300e41e6940d022e07dc2b0800f0c2623d43b8863a87cf100469b43e387c60f3404381f728160f043b988f500ca003a1f1c3cd007250341d243df8622393497f8b132ad227e21eed2ff16190e961d2903120920c3481043db87b60dd41c2903c87b7407c15a901c87a308d481f43cfa0a240ac1c29058879b554c08b43cb836a40ba1d2c3a506a20e1480d43a5a05e0c3c80f42259d363a5c1868e948073021c1d28af5010a045c04380b307960f3c0fb8413079a104c1cc863f1be610b4424922f007208921e6c52f192d0e961e8808701660f2c1e78399079900e600783a50e9a169c47a8ffb207a1314188813707ae3954387803887a302cc1e5800f022e07dc1e888f5098657221ebd0490b4e3dd21e8c0b30796003c0fb83bb0ee25eb460643cf801e27dc51683f108260e642128849245e35341dd8a26879b0fc46dc43cb822e07dc1dfc3bf0c4a08ec08084c302c506760ce8d58877f189431f863b098656921dec7710c7d08ee312823a876f012c23683b58c221d02168d0ad214a0c3484e42cf835a1db40198b290dee199c3b3423b8b7a17bc444952483e3100416741ed8be20b420e1c1172af2189404383bb0782070a084c1090475059e8999141061a4542078d13106a244b2074c1ed2345021e08b81f703f203c49af8045010e00140b381f1001e03bcb228888810f07e430b842f07ae4d7c0a780e902c6021a0b3c11703f24d7c022816701e207dc002968903e2003c05c8889098604ea027c04f1ee9045e1dd81170767008408841178266045c04291c2874b1dc40004117874a0f0c08b43a582220e64ab4439b8922117208ec49108b1023e248811c803f023c00f4393895e007a1c6c6c9003d0e26258801e870b12b400f4097812e007a048c091003d0e0629d801e86f712ac00f43758952007a046c08d003d0dc625a801e86cf174400f43658b92007a1abc4a5003d0d56251801e86a3128400f434f893e007a1a3c49d003d0cd624d801e8663126400f430f892e007a186c495003d0c26249801e859312e400f42c7896e007a15ac4b3003d0ac61f9893e8477156c11d4007929a001a157c15129b503c609980f084a3013412841898d16062214ec7b3061a2962023c61726be011c46842998cbe195402686f684675b6c0074221803e08cc45f8220846b129c00f414d866a053210dd36d0ada16ea0fec309006e0c3a0f7cb47003106662eb801e832f1c7cad9800e83031d6c3d54125a5e616942d18f9c81a73e5497985a72285033630982cd18be146a003c0cd133a001c06984d300c2155c63440d38f3a0584740807f0f060f0c4d440078f3a1e141e183b9077e001c06940cd819a1dac61040078796001c0e740cd819a0f0c1dc83bf0ef2034c1e5818081a7067c092861101a503360cb841d1a261e740cb841d2b2206040668a8b098239420c0c9010301065e366879d017e018c18541798c4a05e20c0c161039e001c2d6819a812b025400f41498a7a007a06fd14b01be0ac207dc64126b1037e8a5870d0e1e458206dc6c30102189495140a38c4a20da04ec2c70ded014e37e8a1c807b00f4849404d8042097c2ae804d00a6554ca0640538042102411a8053009a0274010825f0292053caaf829d068e17dc47880db014e037c05140db8042014caaf80cd968e067a04ec04d00a6011c12f8149029e00842ae955f0c4a0274066968f0175033602380a703e60cc42de409d8042097c02682af0c4a18ec204855b0aba02740a7803711ca54cc06687e280a70084aa9802104be0134204955f055e0a741a587930f2218ec2fa805301f607dc06d82b506ae028a06dc04d04be0084157834b08121e4c01b8b4701b503ee05380ad03fa0f8c16440538302008412f855b00060134157834b08121e44029855d013a007caaf934d0ef22d1c07d41818042097c026855d032d03ee0c081990ba203ea0cbc0710531014e010825f009a10242ad855d013a053c157803700a6166c2cb892d11fa1e242fd8237059a000c9fb843f2699027602582a480a71e4c31d9621288501362048021046a014c010825f0ab6557c20481db009a2d1c0cb809c83b7080c0e9800281ab24ec0ed81ee80a70084ab68021081208d410d404d806e014c06a804c84370abc010825f0aba10242ad821b2abe0d1c312801f168e1de441c84892a120374181d68f06050d2e3cb8020868f00841579408859300dc0a7843f059105ae0b58ffc819b00dc66b82af0812008c2b880cc867f23140f581df1f310cd619a81eb11f5077645c833f03ba079c6c840f78362260a06ac03701ee236406a41938326056a19fcf551dd607846ba406d80da135c00f433d8a8e007a0edc1db03c6077c6bb433b9ffe0cde7fe870f1ff10cd670a81e31b210a969f582a508dd00660108018866317ec2ba88f100590cbe96c94d50a06366a192d553172d0bf62ad95c883d340640f4905084ef007c3ca902a83d307a40f58f0919aa36d20dac477003d026604c801e80c31354030801e82fb01fca1941759072007a00cc019022105c622a801e82d73fe4386900081b30364b4b40e1ad665af201ccffb0586412a00fc039003d010e3cb93690786332c61095b92a8a00dc594873b0da21c7201cc7970c2a549400f804315ee) (ReplayFast.packedGroup 6 0x882019cffb1ff20cd47fb400d801a0f3c0a8803b006e104c019806703f100ce01d8033001a0f3c1d481ef180500ee00683cf007630c2118c2310b22076e32a83bd00364ada0a9c5b90435052e03f933703a505167d98fb9069e364a057d68f00fe0a7a006c1ef02a200340578021007600dc5c68af51686263417e8c26815f00ec5f5400d82a200cc01b974d06fa0032019c03300cf0bf401040338042000c057803304be15740a9814b028a076c01d81fd00420a94475806702e90a9620f82a702ea11bc1e382a4854f54dc9fe950924cd076e008848902ea01541dd81da8067097c010803b0aba054c0a585b903fa107c1dd93b727ea0bfc13596530da21a2401942079f0a365413d8f8e83f32e8c5848cbf188902be057815184be054493b40af8042554c057417ba626408a089c625040e564c2b681f502010376b3d83d8815f0aac01080af00cf0b0403340af804200dc001817b055602bc0a980dd0c2a1e5c16783db03f20f7c1878113054e3832187c35106ae0c3c70043df87be0f8c70e830d1c050f8e0a0833123650f7e8d291d10726383a1edc779195a1b4414c878c83f307e48ea8e110712469a06ec3c105820372057c0210c7e033c1ed877b00da0184057846e85570aac01043db865a20543bd806c87b336d4815833120750f561e88e1f1c0a0e1471443d187a246d416491bc87a30e241c991f2879f554c01043cd86f60dc48da417b8042554c0bd8002878f0f6493682fe82f700843cb81ef0c7e4d0c0a98151058208040ed927702f5070e1d681c2877b195c23384ea86fb0fc41be43b99b520d446d243b5a3f20b1c8f2439f873e46ec8f2837b1c4d0e7e1cf91b106e238221cfc2350726386a147cdab051e36a21bad4df138e056a090c3cf0c6a0f6c090435986b20dd4810830920610dd61ba834720350d7e89d9145066237aa1acd02d203a0c3c81f4325836a40ea168cde3066244c20b3c355061a3772078c16701e20c3c1c2913e84a706d47fb416f82de003a11ec3d5274904560f78a8714ca04543cb81ef0006187c2cf8bcd04a60c946658c2107fe00ecb4a83590aae143405e954707721de43b69553039e246468c838d05a20bac11e8a7086b3572408a4325822a1e5c00182530b3e56ac1884253822a000c0f787970b3e51641298a65150e000c2cf96e114e90c667fd85a31fed01661b38058862f1dcc47a417382e60d642d385a31f610b4e14e82d3165e0e7c59242d3a69e0b4a182c2912d761bd4a4742b19c5e0e1470442a79bfa0e14707428f870a368a12ec77b00c10916122825d1da60cd4767425d856a0d4476542459da23b341a38ed88483389c71783511c2508be6d2830d1b45032606780452a310016002812a8137032404d41f983f20d4418691be83f347dc18791b883470d4c0d141359b4a168c6d441279c2638ec2d18e2682270e2480d4059836a383201ac22f2cf608bc7e4803500b21ad495b80112e32377434292ad1b92530c6c487731bd2044c3bc8de6822715f41b786ad0e320b5c46e88d50e49016635a92b700225c6495694c307261dcc02c409b8a0a13aa02ccf93219244e413d836f0d5a01a4408889f05ae1de489b4035845e1ad495b8059255a530c0fc94af048a15b412087730f8600d4a6787790b2900d632485770b423f241668127006a149c08940359f9200d4151841521a641747cd813504f6078404d931300d1049e5f18e651cda392403481e1024e20420fcc77b03f10916680822f845e0d54120c77b1bd508be3bd9144845308a46f08355227908a619a83711bbd07e66f58371229d049e9628126823b023c942811c83772bcc9fb41b38c4a366a0c6c06906de4eba0bbd35b207a412402e8347205d048681083d120910176a0690b902b100ee01b817700422534aa983050e0a07bc66586e105821114122803b03661bf41c08121037611f40c6968d0bd253d458c8325071a09742ad805d22061adc8f441bb86ca15a40dc81b5088208a20d9cb7507021bf40dd83c7104a2cac464838d0e2100ee37e803b17b62d9c0908381036a07e40dd403b8702048401d8b1116fa0e340da8711119e14b201dc12108320a3c1f981bb1056209c41485e909c2138c40d822f0fa6211cac682b1054e0c6418b852d00762cd412081b2848b00dc0108c212a3a0c143828177048a1bf45bd8b3317b20e04090823d1d5e052c7e7424598920f1c5d0417786be00844a68305006e2c8c5b28ad7058230840f79553088a2f3c3918bab17a62ecc306817706ca15a412288850b110d7e010879d07fa568ca8542078c4a184431d856d2ed2165c34a87770ed2076c96d820685730d9c214429b90c64ada125cda1201e07847b64209857201b20dbd2a1036e09ba103c46f281e239c0ed41f78c2e07da0fcc829108e14b20fbc0052a4a04aa0e1c19901321f920bfd3852d01045e1418d82819f0f0c01c40cd8f865492043d43905f101961048207053500e608b81f907c600e43bc81890ef6256a01cc1f700720f341f1940d03f2045c0328163076e070c00783bd11e9019601c83cd07c65034025811703ee0e64b108a6100ca1584a0d800f07d2143c28188f50bea021c067817f03fa0b3406690110496455a0bfc04b05220bfc1ea841f059620140d69156819f0eeca1c4087999a0f7a032c03907c6012c53083cd010e))))) (q (q (q (ReplayFast.packedGroup 6 0x170200dc013003602e21fec1191445029688e8ddf2196450c052913e833b392c51640d981b221ac439922f0fea06721fcc5350a8628da1f9c26906bd03c63bd82aa818b003418840bb859e162a059d01f205e0c2481e40ad855a0aaa053c25f001a02cc05380bb059e122414682b9015a0314a1081f8818b033c05d828d015a02cc15c80a7059e122400680f108de1a543c24019818a00620f6c1ed003103ee07d801887df504400c4037806e00621f5d5ab0031044e0898018877f0efc00c41f783ee006211dc23b00310fa6bbe8018819b033400c43b7876e00620bbc177003106ce0d9801881b7036c00c4007800e0062077c0ef0031011e023801887470e8c00c4109821200621f1c551003105e60bc8018863b0c7400c41cb8396006209dc13b003109b6136801885830b0400c431b863600621efd57300310f7631e801887b7167c00c43cf8cde00620b1c1630031091e1238018818f031c00c43c7aaa60062031c06300310f16abc8018877b14ac00c43b3927a00621d4ca8b00310e764ad80188707396c00c437daa6600621bbd76900310dd6610801886e7317c00c436daeea00621b1d76f00310d7e9ac8018867b55b400c4331aa1a0062193d52500310c4ea918018861f551400c430da6b6006217fc64100310bf69a2801885a74cc400c42d191be0062167c62500310b3630880188573156c00c42b18aae0062156c79700310aae31f8018854f18ec00c42a58c72006214ec63700310a6631a8018851b18cc00c426f8c2e0062134c615003109463098018817702ec11ac00d1ff502ee00c80bb2af200347fb80b3001a08ba090c121205a0c3480e4121866a08d480d40bba8c60064abc80b3015a029c00680bb269218e41ba8120817700640068a61029e24c4956848b051a0a6405d965b1c9a0b341ee424b840a092681682b52061081619a8351207d07ae0f591310712378a0f5c2c9070a37720f3c01905fa000a0f1c0190c4a2a2c3b7821a839b0a5c00590d2838f006430986b1288a487438141a18032184c35881c682cf1e7400c40e9a7160062040c65508e1002600c8617080e10bc0d0808100de059c074938d0032557c0049337001e4cec47a40e98032557c00481a1080e059c14881cd01d2107c40587d4839b0064040955f0012068499b840702ce003c0378291040a4cec18a86c1070621720d0d22b0032557c00480030032557c004816700de09a41e2807300fa0272040c019080e185c217801900de557c00481cd0022020403e81a12c59073600c837700de00742ba8161039a21743b180190c4a16fa0e6c0190c4a1b0436185c4837f58f43d681eb03c636620abce3d02ae59d46cc415783ce078477740e9839a0a72043c075286501be124806f0032018c35f86b50f2e059caaf8009078a1e0a037c01900c6197c12895dd0a3e185c3cb964b2ada557c00480030492059c03780cb0ef21acc3d8808702ae073a043c5c102da003c1b382b9066203a2037c01900c6197c3cb958b2bba09240b3955f0012101c03783c5017a15ec36681bf2ed61e0c161808680df00643cf95dd2abe0024037847a84930064aaf8009064e5774b64417593fe19b44fe414982920cf451b40cb89a605d204ec09d019508a607e828704f23e3a105c72d0031059e1b6801880cf019c1058167225908760068213a1b21dec0efcfc903be273a108c35f0ef65d44105c06702ce0e4c6ef41df84f20a146e441bfa89a22c20dcc00d0d6a13720dbc2291bc60d3c89f41ab9bc2451c16482292cf64522088d01106e601b200cc0190765043eb8c8051801a012c028402985924502012d3b11231006610880250826257c00c80288197360cb18824a817f1dc447a409d810a092c0ef82ac80b71e6409982130f3204cc0fb805b2b8e57f493b863f2b8a5ccc10e405b8f32562c31183fd0f2204cc02d86f50dd65434a93800900060db4686809d017e10f4547841b0c9e189409595dd0ef21ce42bd826f1ff632d42e58b56818b032c06288de81470b241c991c080d70ac47134053a4da037a021c371066a08d46fe403d84925b6c0f7803d082e044451b860f14460ffcaa98a3b2eca06e400195b5083a548450b403d83de0d8c0888a3700d64da41e186152ec6344c3378043083a28ec3828053036e0c2c03182bd0d9a043c01e839d0146283a087c9fb014706e4a90406b854a082c2bb819f0d4a000c1b18111146e183c30a976318420ffc34787230e620a9c20e836d021e2ca403581bf1c8e31cc2e581ab014628ea0dfc1bf06250a9e08880531eb6172caa98a3a854b044430a976318421b5434786f706da1c120adcfb70b4e4772028c05102b505168fc967b23a500d601a970e810705b40a2814d069e020c6f84237836a44fa092d1310c0644fa069c12501a507363d482d2813b1a4c04e410b82165acc0e6422f86aa0d441868d9f1ffa331c7fa41ed8c264f8a010c55d004103eea06848b0caa03ea05dc48b0caa503403a804929fa095c05d8797143207b411b4221801a056a0fcd13b228a0c348ad418d831a36a480f8331205d0636117839306aa406a0b8c6ad031905460a891ab1bfe0d548d0415182a20e4c19891c882a3382c1868e1480cf0b4489f403b8b6654da01bd5c90ab6157430b8cd3001a2e8c62286e52bba191c6248171226a2ca493b8487029e) (ReplayFast.packedGroup 6 0x3ee29780ac80ef012c019807704a20aac1af871f01f60e04816903d040a168c1f7800080ef00cc02589c708de0b4c32a830d00ee003c0198163076e05244b997b8821b1f740868d5c8213003405e40cd9aee35e41a88d728187364c6c683851b2902ee27284e703ca121401640b9859e054a048c1670705017e188834903f9014e0958b088027004c825403f8626109415340139b5a0d54819801f0026114c1ea401f878e59ea009c013003e014c95680b9007e4444116805f01760244098828b22ba53540c28673100e0ddc7af8e7b090e542485c93fd2a6e1a6c7e18edf082a41741b7815d0186102a05dd2ad22220944676803323e60dc48f385030076417405d9509032e169c7e140bb8d5a33b42d082cf0c0216d47e1836f00d220443f0889f27420b5c7af940f241500fe05c803f002502e600f91bd0d6a530c7d6967b0b42014c95690f30026094467680b90b664174368868d19ca427c38c827b02e102e6167818109ca578c10a81e48027014c676801301460f348d740a380421582009c603059e04240e5801300224adc283865508d6162c136408d84021dcc3bd80cc80a7007c7028e290d161ad401f8c4f08dd00fe3458ced2cf64b3400884710366140c0f1401f99da1b1c00f8e050066387c15a8e19007e38c4a078d7b011a0944281803b255a41746ea80530b420b3c1978601026216d43328d96811b1a541a6846f002600443018507017500fe70f82b51c3233b401f905d010316dc01d86bf2a6e042495b8011039500ee1288503007500fe70f82b51c3200cc3638ced0e3200fc1288503255a375402985a1059e0cbc30081310b6a053c6cb4053832e54242d38d96807f1b1c67692d91b86170c2bb92ad026200fc6bd8603059e042200fc05305920204046801f058e478405182cf19da4ab488380b9067204261188fde81730b3c2d082c9058e478404c8ced04a2140c30085b30b6a41747df817103b21c647ac940f23f9028e47591070d46542430190b927fa3efc2878edb23f639dc16c80c30171020616382c90d8e478404088eb03a223ac88395092a6e180c85c8fbf20ba143c76d806902f639da040c2c9058e478467682cf065e42bc1448081059a15b4300850303b611bc00980110a0d02062e192ad220e01ec73b82cf0b4233b412885030c0216cc2da905d1f7e0dbc034881110261f841ca93a120463d6476d805501020d82029c6c707a1014615a83711c5900ce01080a302120144421804b08de00cc006805282130144087940d006600841258051021e5034006913f00660084028810f281a04240a1824502da148c8ef416d804200341a3914682c341241a3903c8213003401980210146014402581770211056620f811a80670144010810f001a502c019410f80a2028c167810f078a271a087c02106190146010800d00a20562059c1b70355020e04180b31c260cd470d40b386e20d548e74083a3ca389c1a791d280bb139437f4051814600840288221016601740309421021e058c155800d0ef61dd40c993c703ce0a840b6814d066a020a059c2cd04a2537a051c021016600840dc802101460d620aac0210555053e38c8170824b02243b9877b063502e60d4822d0d02204c0d782668137094495388e702c200b202ec021001a0a94167805c805300a40c440218136008400680b9078e055206ec1c911ea260a05cc021057200347fb822f0469028e00680b9078e5032014c0a306aa00a2051cddf06a2379204dc021029e026c05182cf051a037411c40a3824a0a64166826f0136053c15c802101460f6496694c305520c0a051c2990136053c010806b80d6028c8fc8389237508e6010814f013602820f5c2ad054d04961a582a68137533c01082b929be003445b8657013619540a78124832b36ac82483552061049616681251a4637948a88355032a4502092c2cd08a604946f18c5d06a2377c0cad2b70c0601fc16785b326d9049616682c906ae3484092913f059e16cc14d4189a2a2378c1ab913e82a3240497d40b983d644cc8a883931bc9028614780a105920e2480f40a1a0920e4c810409387720b241ab902e80870544021815106f638041848e0c80370034050856104a2065435b86b10d66197c32a866103fa0c440498179054e003c2fa88f500360634211842b03ea1de41d1401b8036033c91b80b9068a08e2049c00d032a024c090c3c7001d024e3bd87750d6600340508561032a10dc35b86550d3606d404988f51fc2402c13c827f1f9a36940389090812700340fe82d503ae3f84805902f206e0dac1b2826116ae2044049883b2a320ebc0c8833304ae3f32050c195001a0aac3ba877b0d66058c074800f0242058c47a80b3031216640c881f302220e04821900d1b4e40f481680a11f9d0626b8c818900aa080a090c655059a094423580b3824202ca0cac2f705a60f0c0b386b70d6200340ca925b027e108205cc071065a02e217bc18d05a6059c1e182f708570adc214d40f04050bde006804b019e5464a0782f6884b094423544238522533c35b86b106565c64a6a801300220b2ca3e4421801a0c2caa3841d24bd0dee0a8834f06f6468a20cc2cf02ce0a9a20ad1111dbe0b6490444119fd23f9c3848fea83db3334a6e80f303d9103e02580752629102e33d880f04cd101e16785fb0db631542de44058ede)) (q (ReplayFast.packedGroup 6 0x2be0038177078e003c175808d82ca039c1d94039803e00bc08980cf02920e92017c0610562032c2868177000e00a406284091a6d007e00f802f00720234061811d015e1b0c48c40af815e001c00f80c308c6047401c808d005e0ac405080c7020902be00f80c308c6118408e8039011a00bc15880f3014202ec19883bd059e4a8c057811481e7007c01c808d01860474361802f1231030e00f80390562091c168408d897a11341684039803e02340178039018603ca05dc0bb020b031465a40f3818a0ef406d92fe8187024400f408d803e0ac4169801f007200bc062808d0177036c1de408da8c60ac407881de8073007c01c808d0d6a1bb405d408d807203fc017801f0562023403a962f019e0f1c99d8dd3058623dc1de408d8072044400f4039823a00bc00f84bd04a20414079850900724cec48c4039859e12044c5402f805e00e4403801f011a0474667972e814309440f286ed162900e6017801f011a047466782b10766215cb97402f803e023401c82b10142195423f8483214202ec370808b005e0b442fd84e700da033c02480b529fa00acb28831f02d259ac1bc81ce81770ac40bd40a1803e0ac4028825103ca1a4c09d405184a20142046c2b104a21ad425e868d03ca0146272921d01165eda01cc177003e0ac40468075097e01249ba83c72546195412a80510071023600f82b100da333c231846521a2353c68883b280a30af415d82fc8063079449a8254803f00cc018801f003a438c0504031803e00749568033078e5034a9b95091b6e014401b800f0062001c14f811480a3030cb86808d0b4e0e141648e06803b4e54019801d00a21aec09080bb027a0614128851b112601fc20393fc830b047474f92ad194e4ff4167825102c6180209ec69929aa353c1d040bb912600449fe82cf023a4ab405d8373065e326ca6b867306ed02ee281889300224ff408e92ad194e06cc936847080a3007408e92ad04a2014428680bb2e1a04f4a9b9509032e0234164830704fa109c6e2413da55a04746538db70a1e14342818251059e061c165818500be314432a813c830f0c440c2c435054d02ee02883730d32015c808858f04a9014600e80bb00a21a640afcd4f0765014605d811d255a027c128970d00a2037e128835e8177047495688570702027a00ec01d0d22057c02b901104aa163ca6a401d803a02ec06f4051aa6e54240288196817702ec08e92ad21a20944a68815f06e6015ca6b867312920ddc85c9509032e31648a9836703f60b6a0afc11d255a32d209ec2cf1b364f9c23840bba55a047434c8cb4803b007432b8c54803b224c008801d27fa0b3c956811d08e202ec0e28d9a82431a4413a411d82ee103a021c4d10085045e1ef86f68017057c00588d2818f036c0634111856201b207dc5a7029d023e07d808f0226045c0c480cf011e044c08b81d70222448208bc11709923fe208bc3c7281a05dc003800f046e023c1e3940d0309023e0bb80070242023c2d0940b04a5023e26685a128160aac3b7807786320002020c4cb00ed00e6003806d099e00e408983c7011e01047978f3505024cec78f408f800e0f1c01c933b11750106003806d0072044c0eb8111000e01b401c8113022e133c0eb813d226601042bf811d011e13c4279889122ba39ac94a808b07361a147e4413d878e061c140933b2191045e8a3912f2292447c0c38f30822707cc0a94111a236448c09e8f2e80bb017428d408dae1a081c2d38e2d222609ec85d40258322054c003820103f604440ca838d0ce60094007808d0ee64e5447a408d923223ac027402582a608041dd808d004a08ea088c1530402044408b818f01de044a0c7c15304020eec003800f031e1dec0d582aa831f24649d88f6711ea013c14487711b69045e0a981fb031e08041dd83c1000e5324a709011214255743e0837d24da06b499d800f2c9e104400083d70b4e045a088c3c702a608041dd83c103f6001c00780052de6044415881a9035606bc48c94e129ba1df495280ca835f4e349d888f48357130418b41a98ee223d4951933b0caa42840604111855604441318920832b054c10083c103f602840c6877b0ef2023447481f706da5bca0c9c15304020b3c080c163020106460a98201000e0e640adcb432ad2281a0aac8f5001d054e15680a7878e055415580a70986001c042800e814f001c1e38155001e5034042d051207616947bd403d82b6474a003c2d3007a001c06780850a5e059c1ff843b081a325a01ec167079e001c0538923000a344c20e89f7007a31f418540078786059c0c88007079e054a0c8c3c30321001e0ca819302ce0f0c3bf82030402001ca07818c83270f0c3b582030402001c0c94195832a130416941958d6a0f3cba481d48327059c15b41918406001c10041899ff63bd47fe81871fe906060c082cd078232446a3924709920a920c2cff706a23ff2049c093032906066a3819107820522095c91120a100de01b812a80b30164007417b848e14520bbc02104bd05c61d583ad046a2f9c2e58be482db04640ba41618686067a0aec69505fe525c42b8d4f0a3651220a9c7830f0a54dc21480ca81875c3406182c9040d01461b88051056a169c6ca41498066080c02595188287050c102816082870924817413b91ee0a92098c3c9066a0dc46f68dcd04f236f2087c13b0009) (q (ReplayFast.packedGroup 6 0xe604882510832006408a80990036059c713811500660d9c0cc8233189100ae128832680430ac400d801f05c609ac49a81e508c6010a00dc0190056006c00f803900822bcc9fb80210e0a0aac38f81150362013c10b8f7080830064010803900360034382816a80730064017801900ae008405d801b0032015c010802b003e09441528163055623dc3b7808b007202a40f380ed01f24bc402081cf19aa026c0b287750ef600341ae838f083605c47f940418032007c00d802b00ae00840e382ab0ede00e40f380dd00320084078403995e61c7c9fb88f480570b3c00c805080370064010825106be006400d800d017a008401c80570056012c28c80410189012e006825127b604ea015c01900ae00ac00d800d017a0084180841d048e0b44a3981672b2100e600c801b001a2bcc9fb802b017a008400f84cf111a51a40258301199a00e438f812e8097007c00d802b0032003457993f7004202f4267888d28d2118c007803919e2057a015c0190056008406f402b8032006c0068af327ee0084015800f0096007c05f404b80320084155402b886a0aaa00dc0710066006400d802102d601c466b812300560194231801f04a2012c16785752c0619e4074404b80e2048c015806508c6006400d80210096073c20f804d00e6096c5a08337039901ce0328071024600ac00c804b039e107c026801b25fd013680895011999012e00c802100e2335c091802b00ca012c00d804d058a0bc417983b325fe404418f81a4809b01c400c8065003e01cc06980370036008404782ef014a0134666408f80ca007c00c802100e202a466b81230056118400d808f05ea0a4466680a59f9224244858523228209f4865408f8042367417683230722058c0b08bae80e701942318019004201c466b81230056006c12886b91a1e079495e841f0646139428d9387058a03fc11e8ccd27ca3ff414b870f167d01c603980650096007c00c802128d202d441e82f900e2037c00780d302b2343a039d58f083a0194025801f0032006c0108251017a2bcca3480b5107a1184231930900e20954484890b0236170406981151476065c01b81370a260f4c1384065803e006400d8021099e0064017401b8042015c00d402180420ac405e4057899600ba00dc01b0342015c17c89930d6e107c0684057858a5edc2fb8051877a00be01980bc80371a1c47b8519058a006c03982f90d9e4eda00dc045078a02d200cc01f0032006c158802f099e01443d8402f80360ac400c801f0d32015c8088ccd080200bc14980a5014202c403080cf022602ac0328c6b2646023c0608c5b0d720d6c17c815d0bee0f8a060cccd20221004047924f060a0b9c96586c4811f001c0fe808e8163006434c8ccd0036029415886cd01410296052801b0562007c00c86991a9e023c03080570e0a030a052c019199a0acc34c8d4f005e4044128801b056205dc003801f002e029496f96832ae201e403040a580321a646a7801b0562007c052808f00c102961f080192022333400b802f05260ca402b825100360ac40bb800703ae007c2658079295615ac17c800f28720f0446d80a5011a0504894827f21ad01e603b800f09fe034a03bc40507b900be00d84610032333480880570d320ac40bb801f0f4a04b40718291005e018403c807703da04a492c80b10d4e030417980c38d9a00c2060c177021e0f040ff81a3072e3172058c29104a2146c0f885ff05ca0d4c6dd970480ef006c1588019199a00bc00f806100831b34376402f82ee094400d82b1003202aca2d92c30a36215c047401b803205dc00f802f1b820104065868d27f61b44108801b019500be00c802f008340440c094d4805f006400f802f00ee0104065868d27f61b4400d82f8808305dc0204077803e00640bb93b70196010602480cf02265462017c00703fa023c033401982ee001c00f802f00ee0f1c0678113001e010403986b728be0064a0d86d127fe496c0229623042a0d041e58177000e0d9400082250b460ff461683a72015006603b802f0082264c0bb807328be1adc0898007056202c400c80c1018a1bb43d18883037903060478076808301dc020808e8033006491b404180ee00bc00f80410562030400d93fe81830ac40bb925b05624edc00380c502ee044c02f80c9059501060208007018a05ec16180bb848e5eda057cfc92e42051c1428ddf0b4a3622046cddf0b4637a203bc08d055600bc04680af0f6203040bb80bb003e1dbc00383f300ee003a05dc00703fa03141718934815f00bc00f808d00861a2c36886b705561dec09884f4811b00bc158801f031a0ac42dc8177000e1a2c36886b7011a170400788b5015e0f2418a84370b4e168c13c8f8c815f05dc15885b9011a1704003800f0d161b4435b877b086e047c2d1803c811b0ac4128808d0ef60eec3bc81f5064e0e741969718811b0ac434586d10d6e006c0ef402f803e00bc04680610a1e032a046c02f02ee001c02280cf0226054c03880c900ca516c04781fd018a0afc3d1816525960e1a01cc0fd015e0232017c01f005e033c01c8386815f0a1c1409073285241c2046c08d045209e488285a521f1023685690a50b4a3e1201cc01f005e023c01c801f0562133c231802f00ca02ac446800702ee0f1c00780cf03fa031416e82df05c21e8c0508e8f0d8202bc143808d0629) (ReplayFast.packedGroup 6 0xac400c8011059e16dcb3d87828027131c45f400d82ee06ea004c17707f2006c0018013001207bc01480b7004208cc09c800c805305dc00d94e700260044267820901b6007402481670e3e3f8c0b68e98804305cc3b88478801305dc1fc801b0006004c036806103ba036c339809f03de05dc036800307f20774634800d00aa0b4c0ba80211956031400481fc804305dc0cd80e10f4a356a00dc3bb019e0f041cc806d00c24ec4808891902ee001c0ad401382ee004400980ef07f1004e00883bf0026064c155401380220b3c08091e51ef6006c70d81e1000500460088177019e02f2008c0110026024a008c3c72a120ab4008401f82ee281a009c1770ee61dec00980cf005259ec9ca8021003d00a60bb87730ef61de40bc800d11ea1dcc3bd801302f2033c1dd877903ea0e7419697190319004e0bb877b0ef21dcc0178013005202e4006967b0056049a014c1770ef6231c07885610016004c01787790022530c1ec971900aa00a4015c095022900a67138e391b0216045ab401f863a0b3c2dd831a802705dc3bc8013001a1dec463801f06ce1b1c0da8144802700bc3bd801301461dec015401f82ee000c00589da803b004426182aa802300a400f801d0022054c0018251054e09dc167940c80530aac00881d72116401a00fc01128c600740088153021207e200ec033055600440538011016e58841878251054e0b3c01840118022004e041839f0026007400f91eb06e238ba00fc2c9056a386a00ec083073e004c1da8e26802759ec16783a9053a094445f40119ef6007c03580290022354471391f906ae474c00e92070146140c286850f255a004c73c910f050601a4407881325a60e541219023216e3b741b981b321710076713835723a635440404011803e004400e824105920d548eb401d803a0204035401d98e20b246ab40118052007c03580331ef600ec2d3802d059e17042df936d0ae60dcc195807b002600749228011255a224c01b824d1c5d00de16490bd1cfa445433f82a30861007601d85a700d6007401b403b9c760b249094037806e0b2471c8dc71b0203940c14037a42242f473e8f610546060a00ecfdf003a4ab401b82c9222a053c90840379c7203ec6ec4029803e01ac7bd8157281e015401481e1048231c4040877c805301ac0198d511c4e48148fc83570132474c24780130e124804174856127fa443c01d85a1029e481a00fc033005211d41ec803702ae06fca0780552e320fa40068367003e1dcc9034037805211d41ec8033006e00f4016801f0b72481a01ec68b059e00fa01bc02908ea00cc7bd85a5006e00b601c800e805300cc7bd802d0052384c0f080370072003c2dc803c8073001c08a403791ae1702014c02900224b3a016c02900224b3c8e9402980525c6434582ff284214340198f7b005a0fa4018c085032d00b6a1097190a06533c01994af298a59ec167821b036608fc3b18c891a360da45134029806600862b083d904a20c9cb3d401f8b56168c7e04015802a0114023401b859e0f8a00cc033064a003a006c375001d002e00581330036007c01482b100c2010c345803904a21b34006801901420e0c3b7877b06be157c000800f0d4e0c6200cc061008603146668212801b00a4005813300720034077800e801b007c01c802900360ac40308043001600343d8846500320e2c03e8d0328f600840629721011a3f241428ff2804300a4158801b00fa098c00f80610d9a09cc00587b1126a008447790748033007c01c802900360ac40308043001600343d8813304a2006449a870505c6018402180af00f2587c8084019818a3334057400d82660ac43b9812501120552005c0290036007c158804308ca018401887b109ca012c006800b0ef60faa006c2b104a20b3c1ee8077106e228403e81230059002e025801b003e00a4158804300c21a2c01886cd0082333400c81e7001a082c00581d300c208fcba581bf062a1dd401b819f2d1e5cdca5c82628017002cba5833e8097006c00f80290562010c030868b00621b340208ccd0439010607f80a08063006c00f80290562018410580390032094408a8a2d14720eb4366803126ca017402080c5020e05fc4fb404180520ac400d801f00c2006408a8039145a0eb47f982b104a21dcc3bd83dd02dd00c600d801f00520ac403086cd0f6200e402184650d1624d401880c5141a5b8401ac1ef144900a601c801b0032007c01a80290082012c08a8033145a27dc1f881c3147202e402c404b81320452020c019022a025c01980390036007c1e380588053006408a8033071a00e400f8019003600d403080cb0a1a143c01480410a06026462b8e1d03660d9c0074029818a00a2020c0cb00c20dcc0198d370802010404b838d1b5501060cf803310120e340668f5706aa3d4a01ac0330072006c00f8041006a032c286850f00960dcc02681fd018a0f9c004404d8036007c01a80288097006c00f80350072013c0144035808200cc01c801b0032007c12885b9009602e4119804f009a1adc0698067039e24042878503196e147401a404f83fa03146548008809700e4025922b0189012e00d8041003e012c026c6d10d16019a025c6b704221adc1b98035806a077a020c01b003e010c081801b003e0184021868b0da21adc01c80b9008207f40628ca900dd010600d801f0165)))) (q (q (ReplayFast.packedGroup 5 0x46491a83ed03de2b82004c2b11965000e1328ea080030b3c2f685f50002002c00a80190022000c03f80eb02fa4cdc951892d0b32093c32a865f09761ddc08b818a8007000400580150032004c001800d00222a9c0044013859e17b42fa916b002616543bb801c8033002c00082cf0bda17d400c916b0e7a165200cc0150016000400182cf029605dc16780190f0a1e041469537154e0fe40a6401981aa164c036828d037d0056005800100060b3c2f685f50d6a518cb3d84bd2546165403f87790139003614680f4801707bc0008003059e002c006819f002a0a7c9a6940d09861ddc155401582ee0034005800101b6000c167800f1202073c2c3807f1d0205f4a8492a30d9a0ab415583830f06130c0858379292e017c48c944705f5003600580030bda00343ee8219002a074c14f80110eee0e0c016401582ee000403a8015016900360bb800101b6000c16787392d964cdca19848902520ab4ac595fd24ee0aac15784c305f2096407b8f6a80170d8c0bb800101b6000c167800f033e002c48081cf0b0e01fc740817d2a124a8c00686550d9a074c12b877d06f22464146805f20ea05d2005c2cf0bee0a7c9a6940d28c6021c8b584c300ea0024bdb88af02d500060bb8001059e003c00581770032000400182cf001e006c15588f50ee21dbc9a684cf111a05dc03082cf001e5ee41fc85ed016a2bccb4788d12456358c062833a803705dc00082cf001e0aac47a876f028500660bb8001059e003c00c81770bea23d4bdc82ab0ed21dbc1fc9609028500660bb8001059e003c005c28d0109000616781cf000214bc00d828d0046000a000c0190016000c155801f00021dd40098060800305dc167800f0bea0e8c66a88c300c20fe41f7960900020d9c0108134803f0b3c2f685f507ca083a00cc00b059e240400192c900320aac009825d03a5006600582cf12024b240e780030a5e00ac009c2cf0019002e167800d003200a416781cf120200bc00987df00c205dc1678587039e17d415583ef24561dd44a880c5001641d400f4013851a0ac4009974f0efa0dfc3c2402f803200a41678901000617b4268828d0562238401687dd26660f94011402d82ee0b3c115402982ee0b3c4808151031a5c64049401980320044001802902ee0b3c00c81510006004400783671b52230c010c34f205d006616785f50042335412780188057006c0e9402182ee082c1fc82cf039e000c01088c300530a34011c2cf03d100860bb820b07f2006e1bf8177059e003c00080210b46006c81e402182ee0b3c007902d00370a34095401982ee0b3c2f6890119aa4fdc011810c800702b416782ad0006) (ReplayFast.packedGroup 3 0x21f41678001000a1c14096800306423a82001c1770012000c106887d044e48bc42497b4800705dc43e8705025a000a004c177059e00040028009082628b457a854300162e3406b801107ed002e0048413082e30341568177000228b408c82cf000a009475281c1264e397c1ed97148013003400581ef02ee0b3c0008005145a35643fc87ed17d621541fa83b1184e0024160400d82ee002c167800f001a004c00a8a272d8600d200ac177059e000400785ed002e2894156821f07be018c19e8a390cbe1c8c2018f830d9a0d92009c177001a28340ce8011834e05dc0128000801b5b1c005c177059e000400289f715ea)) (q (ReplayFast.packedGroup 2 0x4642a182cf000600145d18233119a18346244005800604642a1800100725a740d887fd0f9e009c9778222800705dc08c8543000200e41fd80032d3a1ff43e78027000a0c040968705247e2c8a002c2cf000200e40d88167000e5a9c0e78f7a800705dc00082cf0bda065c09f86e101b23112000c1770012) (q (ReplayFast.packedGroup 1 0xc1678001007228ec0d88007000a073c7b985cb052900162228000800705dc0008543059e00e408c800300a65a743fe87cf004e016c55f400382ee) (ReplayFast.packedGroup 0 0x209a40f5400182ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32726 : (runProg 6 (evenMask 217) (s32726,get4 s32726 0) p32726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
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
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h15 h16 h24 h39 h56 h63 h64 h79 h80 h84 h103 h108 h120 h124 h126 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s32726 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,(R (R (R Z7430 u16 16) u24 24) u80 80),(R u1 Z3 1)⟩,⟨(R (R Z616 u80 80) u108 108),(R Z4789 u84 84),(R (R Z7829 u64 64) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z5638,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6841 u108 108),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u65 Z130 65),Z3708,(R (R Z7505 u24 24) u108 108),(R u65 Z130 65)⟩,⟨Z998,Z4980,Z998,Z998⟩,⟨Z1800,Z6078,Z1800,Z1800⟩,⟨(R u49 Z2530 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z290,Z4028,Z7606,Z290⟩,⟨Z1229,Z5172,Z1229,Z1229⟩,⟨Z1950,Z6362,Z1950,Z1950⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7197 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z491,Z4426,(R Z7705 u108 108),Z491⟩,⟨Z1400,(R (R Z5453 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2152,(R Z6763 u64 64),Z2152,Z2152⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7311,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3533,(R (R Z7447 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4829,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5718,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u109 Z2364 109),(R Z6865 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z165,Z3739,(R Z7530 u64 64),Z165⟩,⟨Z1102,Z5023,Z1102,Z1102⟩,⟨Z1826,Z6154,Z1826,Z1826⟩,⟨(R u49 Z2578 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4098,(R (R Z7636 u24 24) u108 108),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u93 Z1287 93),(R Z5335 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1983 39),(R (R Z6466 u24 24) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2942 u125 125),Z7216,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z509,(R (R Z4550 u63 63) u127 127),Z7733,Z509⟩,⟨Z1418,(R (R Z5493 u63 63) u127 127),Z1418,Z1418⟩,⟨Z2189,(R (R Z6782 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3318,Z7345,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,(R (R Z7464 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z901,Z4906,Z901,Z901⟩,⟨(R Z1658 u80 80),(R (R Z5801 u63 63) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6902 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z194,Z3799,(R Z7563 u64 64),Z194⟩,⟨Z1136,Z5088,Z1136,Z1136⟩,⟨Z1850,(R (R Z6234 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z7119,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4164,(R Z7654 u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1335,(R Z5368 u84 84),Z1335,Z1335⟩,⟨(R u39 Z2039 39),Z6586,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z2986 124),Z7243,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z546,Z4655,(R Z7758 u64 64),Z546⟩,⟨(R u124 Z1455 124),Z5544,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2239 u108 108),Z6800,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3357,(R (R Z7382 u64 64) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R (R Z7483 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z958,(R Z4946 u84 84),Z958,Z958⟩,⟨Z1749,Z5990,Z1749,Z1749⟩,⟨(R u113 Z2512 113),(R Z6947 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z267,Z3855,(R Z7581 u108 108),Z267⟩,⟨Z1180,(R (R Z5126 u63 63) u127 127),Z1180,Z1180⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6314 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2734,(R Z7169 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4310 u63 63) u84 84) u127 127),(R Z7678 u24 24),(R u65 Z434 65)⟩,⟨Z1359,Z5420,Z1359,Z1359⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6730 u64 64),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3034 124),(R Z7282 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z574,Z4738,(R Z7798 u108 108),Z574⟩,⟨(R u93 Z1491 93),Z5598,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2268 u60 60),(R Z6821 u24 24),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3427,(R (R Z7414 u16 16) u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R (R Z7434 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4800,Z7833,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5656,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2333 45),(R Z6847 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z147,Z3718,(R (R Z7511 u24 24) u64 64),Z147⟩,⟨Z1005,Z4991,Z1005,Z1005⟩,⟨(R Z1813 u103 103),(R Z6098 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2550 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z294,(R (R Z4047 u63 63) u127 127),(R Z7614 u108 108),Z294⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5182 u63 63) u127 127),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1957,Z6386,Z1957,Z1957⟩,⟨(R u56 Z2841 56),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z497,(R (R Z4467 u63 63) u127 127),(R Z7714 u108 108),Z497⟩,⟨Z1405,Z5458,Z1405,Z1405⟩,⟨Z2159,(R Z6767 u24 24),Z2159,Z2159⟩,⟨(R u126 Z3195 126),(R Z7320 u24 24),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3542,(R (R Z7451 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4849,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5732,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6869,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨Z174,Z3759,Z7537,Z174⟩,⟨(R Z1118 u24 24),Z5037,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1830,(R Z6166 u64 64),Z1830,Z1830⟩,⟨(R u49 Z2588 49),Z7086,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4120 u63 63) u127 127),(R Z7641 u24 24),(R (R Z348 u79 79) u103 103)⟩,⟨Z1307,(R Z5345 u84 84),Z1307,Z1307⟩,⟨(R (R u39 Z1999 39) u47 47),Z6510,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R (R Z2969 u60 60) u62 62),Z7223,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R u15 Z513 15),Z4566,(R Z7740 u64 64),(R u15 Z513 15)⟩,⟨Z1425,Z5516,Z1425,Z1425⟩,⟨Z2204,(R (R (R Z6786 u16 16) u80 80) u108 108),Z2204,Z2204⟩,⟨Z3324,(R Z7352 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R (R (R Z7468 u16 16) u80 80) u108 108),(R u65 Z64 65)⟩,⟨Z926,Z4912,Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5842 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2494 49),(R Z6920 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3826,(R Z7568 u24 24),(R u65 Z227 65)⟩,⟨Z1142,Z5093,Z1142,Z1142⟩,⟨Z1857,(R Z6266 u108 108),Z1857,Z1857⟩,⟨(R u56 Z2647 56),(R Z7127 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z386,(R (R Z4188 u63 63) u127 127),(R Z7661 u24 24),Z386⟩,⟨Z1344,(R Z5376 u84 84),Z1344,Z1344⟩,⟨Z2043,(R Z6626 u64 64),Z2043,Z2043⟩,⟨(R u126 Z2990 126),Z7248,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z558,(R (R Z4689 u63 63) u127 127),(R Z7769 u108 108),Z558⟩,⟨(R u29 Z1470 29),(R (R Z5558 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2244,(R Z6806 u24 24),Z2244,Z2244⟩,⟨Z3375,(R (R (R Z7399 u16 16) u24 24) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z102 1)⟩,⟨Z979,Z4953,Z979,Z979⟩,⟨Z1756,Z6006,Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R (R Z6975 u24 24) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z275,Z3866,Z7585,Z275⟩,⟨Z1184,Z5133,Z1184,Z1184⟩,⟨(R u109 Z1917 109),(R (R (R Z6323 u16 16) u80 80) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u126 Z2768 126),Z7177,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z455,Z4334,Z7688,Z455⟩,⟨Z1368,Z5432,Z1368,Z1368⟩,⟨(R u45 Z2084 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3079 124),(R (R Z7294 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z581,Z4745,Z7804,Z581⟩,⟨(R (R u93 Z1499 93) u125 125),Z5603,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2309 45),(R Z6827 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3437,(R (R Z7418 u16 16) u80 80),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R (R Z7438 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R (R Z694 u13 13) u16 16),Z4814,(R Z7841 u64 64),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),Z5675,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),Z6854,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z157,Z3726,Z7516,Z157⟩,⟨(R u93 Z1070 93),(R (R Z5001 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,Z6114,Z1818,Z1818⟩,⟨(R u113 Z2554 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z298,Z4062,Z7618,Z298⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5315 u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1966,Z6410,Z1966,Z1966⟩,⟨(R u56 (R Z2863 u24 24) 56),Z7205,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨Z501,(R (R Z4511 u63 63) u127 127),Z7718,Z501⟩,⟨Z1409,Z5467,Z1409,Z1409⟩,⟨Z2180,Z6771,Z2180,Z2180⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7332 u24 24),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,(R (R Z7455 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4861,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1637,(R (R Z5742 u63 63) u127 127),Z1637,Z1637⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6875,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z182,Z3763,(R Z7548 u108 108),Z182⟩,⟨Z1125,(R (R Z5050 u63 63) u127 127),Z1125,Z1125⟩,⟨Z1834,Z6182,Z1834,Z1834⟩,⟨(R u113 Z2602 113),(R Z7095 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4138,(R (R Z7645 u24 24) u108 108),(R (R Z352 u79 79) u103 103)⟩,⟨Z1321,(R Z5353 u84 84),Z1321,Z1321⟩,⟨(R u39 Z2031 39),(R Z6543 u108 108),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z7230 u24 24),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4588 u63 63) u127 127),(R Z7747 u64 64),(R u15 Z519 15)⟩,⟨Z1440,Z5527,Z1440,Z1440⟩,⟨(R Z2212 u47 47),(R (R Z6790 u16 16) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3328,Z7362,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u65 Z68 65)⟩,⟨(R Z930 u84 84),(R (R Z4920 u63 63) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5958,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2502 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z247,Z3841,(R Z7572 u24 24),Z247⟩,⟨Z1146,Z5103,Z1146,Z1146⟩,⟨(R Z1866 u108 108),Z6286,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7145 u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z395,(R Z4262 u84 84),(R (R Z7667 u24 24) u108 108),Z395⟩,⟨Z1349,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1349,Z1349⟩,⟨(R u56 Z2047 56),(R (R Z6650 u64 64) u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3021 u60 60) u63 63),(R Z7258 u108 108),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z562,(R (R Z4705 u63 63) u127 127),(R Z7776 u108 108),Z562⟩,⟨(R u29 Z1477 29),Z5572,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2251,(R Z6811 u108 108),Z2251,Z2251⟩,⟨Z3399,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,Z7492,(R u65 Z116 65)⟩,⟨(R Z984 u84 84),Z4960,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1762,(R Z6026 u64 64),Z1762,Z1762⟩,⟨Z2522,Z6996,Z2522,Z2522⟩⟩,⟨⟨Z282,Z3974,(R Z7590 u108 108),Z282⟩,⟨Z1193,Z5142,Z1193,Z1193⟩,⟨Z1936,(R (R Z6338 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u126 Z2778 126),(R (R Z7188 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z471,(R (R Z4367 u63 63) u127 127),(R Z7696 u64 64),Z471⟩,⟨Z1381,Z5437,Z1381,Z1381⟩,⟨(R u109 Z2116 109),Z6754,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3085 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4755,(R Z7816 u64 64),(R Z591 u16 16)⟩,⟨(R u29 Z1503 29),Z5611,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),(R Z6832 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3455,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z23 65)⟩,⟨(R Z719 u80 80),Z4820,Z7849,(R Z719 u80 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5701 u63 63) u127 127),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2360 109),Z6858,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z161,Z3733,Z7522,Z161⟩,⟨(R u93 Z1083 93),Z5007,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,Z6130,Z1822,Z1822⟩,⟨(R u113 Z2558 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4082,Z7630,(R u39 (R u15 Z309 15) 39)⟩,⟨(R u29 Z1261 29),(R Z5321 u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1973,Z6434,Z1973,Z1973⟩,⟨(R u49 Z2895 49),Z7212,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z505,Z4528,Z7727,Z505⟩,⟨Z1413,Z5476,Z1413,Z1413⟩,⟨(R Z2185 u108 108),(R Z6778 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R u124 Z3303 124) 126),(R (R Z7336 u24 24) u108 108),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3582,(R (R Z7459 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4888 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1654,(R (R Z5778 u63 63) u127 127),Z1654,Z1654⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6882 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z190 u84 84),Z3773,Z7552,(R Z190 u84 84)⟩,⟨Z1132,(R Z5081 u84 84),Z1132,Z1132⟩,⟨Z1838,Z6210,Z1838,Z1838⟩,⟨(R u113 Z2612 113),(R Z7112 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z360,Z4154,(R Z7650 u24 24),Z360⟩,⟨Z1328,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1328,Z1328⟩,⟨(R u39 Z2035 39),Z6562,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u126 Z2979 126),(R (R Z7237 u24 24) u64 64),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4619 u63 63) u127 127),(R Z7752 u108 108),(R u15 Z531 15)⟩,⟨(R u124 Z1446 124),Z5535,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2235,(R Z6794 u24 24),Z2235,Z2235⟩,⟨Z3339,(R Z7370 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3635,(R (R (R Z7478 u16 16) u64 64) u80 80),Z88⟩,⟨Z934,(R Z4941 u84 84),Z934,Z934⟩,⟨Z1734,Z5974,Z1734,Z1734⟩,⟨(R u113 Z2508 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z262,Z3848,(R (R Z7577 u24 24) u64 64),Z262⟩,⟨Z1167,Z5118,Z1167,Z1167⟩,⟨Z1871,(R (R Z6306 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u113 Z2714 113),(R Z7152 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4274 u84 84),(R (R Z7671 u24 24) u108 108),(R Z404 u80 80)⟩,⟨Z1355,(R Z5403 u84 84),Z1355,Z1355⟩,⟨Z2069,Z6694,Z2069,Z2069⟩,⟨(R Z3025 u63 63),(R Z7273 u108 108),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z567,Z4733,(R Z7793 u64 64),Z567⟩,⟨(R u93 Z1486 93),Z5591,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2260,(R Z6817 u64 64),Z2260,Z2260⟩,⟨Z3413,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,Z7498,(R u65 Z126 65)⟩,⟨Z991,Z4969,Z991,Z991⟩,⟨(R u39 Z1782 39),(R Z6054 u24 24),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2526 49),(R (R Z7021 u64 64) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z286,Z4000,Z7599,Z286⟩,⟨Z1197,Z5158,Z1197,Z1197⟩,⟨Z1945,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1945,Z1945⟩,⟨Z2787,(R (R Z7192 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z481,Z4402,Z7701,Z481⟩,⟨Z1392,Z5445,Z1392,Z1392⟩,⟨Z2138,Z6758,Z2138,Z2138⟩,⟨(R u124 Z3093 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z605,(R Z4784 u84 84),(R (R Z7822 u64 64) u108 108),Z605⟩,⟨(R u93 Z1527 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2321 109),Z6836,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3462,(R (R (R Z7426 u16 16) u24 24) u80 80),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3488,(R (R (R Z7431 u16 16) u24 24) u80 80),(R u1 Z7 1)⟩,⟨(R (R Z617 u80 80) u108 108),(R Z4792 u84 84),(R Z7830 u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,Z6842,Z2329,Z2329⟩⟩,⟨⟨Z139,Z3710,(R Z7506 u24 24),Z139⟩,⟨Z999,Z4982,Z999,Z999⟩,⟨Z1801,Z6086,Z1801,Z1801⟩,⟨(R u49 Z2531 49),Z7040,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z291,Z4030,Z7608,Z291⟩,⟨Z1230,Z5173,Z1230,Z1230⟩,⟨Z1951,Z6366,Z1951,Z1951⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7198 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z492,Z4444,(R Z7711 u64 64),Z492⟩,⟨Z1401,Z5454,Z1401,Z1401⟩,⟨Z2156,(R (R Z6764 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7313 u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3534,(R (R Z7448 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4831,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1606,Z5719,Z1606,Z1606⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z6866 u108 108),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z166,Z3741,(R Z7532 u108 108),Z166⟩,⟨Z1114,Z5024,Z1114,Z1114⟩,⟨Z1827,Z6155,Z1827,Z1827⟩,⟨(R u49 Z2579 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z329,Z4100,(R Z7637 u24 24),Z329⟩,⟨(R u93 Z1292 93),(R (R (R Z5339 u63 63) u84 84) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1984 39),(R Z6470 u24 24),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2946,Z7217,Z2946,Z2946⟩⟩,⟨⟨Z510,(R (R Z4551 u63 63) u127 127),(R Z7734 u108 108),Z510⟩,⟨Z1419,(R (R Z5498 u63 63) u127 127),Z1419,Z1419⟩,⟨Z2197,(R (R Z6783 u16 16) u80 80),Z2197,Z2197⟩,⟨Z3319,(R Z7346 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R (R Z7465 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z906,Z4907,Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5802,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),Z6903,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3800,Z7564,(R u1 Z195 1)⟩,⟨Z1137,Z5089,Z1137,Z1137⟩,⟨Z1851,Z6238,Z1851,Z1851⟩,⟨(R u113 Z2617 113),(R Z7121 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z380,Z4166,(R Z7658 u24 24),Z380⟩,⟨Z1336,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1336,Z1336⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6594,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z2987 124),Z7244,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z547,(R (R Z4670 u63 63) u127 127),Z7760,Z547⟩,⟨(R u124 Z1458 124),(R (R Z5550 u63 63) u127 127),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2240 u108 108),Z6801,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3359,Z7383,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,(R (R Z7484 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z959,(R Z4947 u84 84),Z959,Z959⟩,⟨Z1750,Z5994,Z1750,Z1750⟩,⟨(R u113 Z2513 113),Z6954,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z268,Z3856,Z7582,Z268⟩,⟨Z1181,Z5127,Z1181,Z1181⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6315 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2744,Z7170,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4312 u63 63) u84 84) u127 127),(R (R Z7681 u24 24) u64 64),(R u65 Z440 65)⟩,⟨Z1360,Z5426,Z1360,Z1360⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6733 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z3035 124),Z7288,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z575,Z4741,(R Z7801 u108 108),Z575⟩,⟨(R u93 Z1493 93),Z5599,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2299 45),(R (R Z6822 u24 24) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3430,(R (R Z7415 u16 16) u80 80),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3496,(R (R Z7435 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z671,Z4806,Z7834,Z671⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5658,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2334 45),Z6848,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z148,Z3719,Z7512,Z148⟩,⟨Z1009,Z4995,Z1009,Z1009⟩,⟨(R Z1814 u103 103),Z6102,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2551 113),(R Z7056 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z295,(R (R Z4048 u63 63) u127 127),(R Z7615 u108 108),Z295⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z5186 u63 63) u127 127),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1961,(R Z6398 u64 64),Z1961,Z1961⟩,⟨(R u56 Z2843 56),Z7202,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z498,(R (R Z4468 u63 63) u127 127),(R Z7715 u108 108),Z498⟩,⟨Z1406,Z5459,Z1406,Z1406⟩,⟨Z2170,Z6768,Z2170,Z2170⟩,⟨(R u126 Z3198 126),Z7321,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4852,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5733,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6870,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨Z176,Z3760,(R Z7538 u64 64),Z176⟩,⟨(R Z1119 u24 24),(R (R Z5041 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1831,Z6170,Z1831,Z1831⟩,⟨(R u49 Z2589 49),(R Z7088 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4126 u84 84),(R (R Z7642 u24 24) u64 64),(R Z349 u103 103)⟩,⟨Z1309,(R Z5346 u84 84),Z1309,Z1309⟩,⟨(R (R u39 Z2001 39) u47 47),Z6518,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R Z2970 u60 60),Z7224,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z516,Z4568,(R Z7741 u108 108),Z516⟩,⟨Z1427,(R (R Z5520 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2209,(R (R Z6787 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3325,(R Z7355 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R (R (R Z7469 u16 16) u80 80) u108 108),(R u65 Z65 65)⟩,⟨Z927,Z4914,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5846 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2496 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3829,(R Z7569 u24 24),(R u65 Z233 65)⟩,⟨Z1143,Z5095,Z1143,Z1143⟩,⟨Z1860,Z6270,Z1860,Z1860⟩,⟨(R Z2652 u60 60),Z7137,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z389,(R Z4254 u84 84),(R Z7662 u24 24),Z389⟩,⟨Z1345,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1345,Z1345⟩,⟨(R u56 Z2044 56),(R Z6630 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z2991 126),(R Z7250 u108 108),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4690 u63 63) u127 127),Z7770,(R Z559 u79 79)⟩,⟨(R u29 Z1472 29),Z5566,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2246,Z6807,Z2246,Z2246⟩,⟨Z3392,(R (R Z7400 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3671,(R Z7489 u24 24),(R u1 Z103 1)⟩,⟨Z980,Z4954,Z980,Z980⟩,⟨Z1759,Z6014,Z1759,Z1759⟩,⟨(R u113 Z2517 113),(R Z6976 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z276,Z3868,Z7586,Z276⟩,⟨Z1186,(R (R Z5137 u63 63) u127 127),Z1186,Z1186⟩,⟨(R Z1920 u103 103),(R (R Z6326 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u126 Z2769 126),Z7180,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z459,Z4336,Z7689,Z459⟩,⟨Z1369,Z5433,Z1369,Z1369⟩,⟨(R u45 Z2090 45),Z6751,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z3080 124),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z585,(R (R Z4750 u63 63) u127 127),(R Z7807 u64 64),Z585⟩,⟨Z1500,(R (R Z5607 u63 63) u127 127),Z1500,Z1500⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R Z6828 u24 24) u64 64),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3451,(R (R Z7419 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R (R Z7439 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z695 u13 13) u16 16),Z4815,(R Z7842 u64 64),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5679 u63 63) u127 127),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2357 109),(R Z6855 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z158,Z3729,Z7518,Z158⟩,⟨(R u93 Z1076 93),Z5002,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,Z6118,Z1819,Z1819⟩,⟨(R u113 Z2555 113),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z299,Z4064,Z7621,Z299⟩,⟨Z1254,(R Z5316 u84 84),Z1254,Z1254⟩,⟨Z1969,Z6414,Z1969,Z1969⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7206,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z502,(R (R Z4512 u63 63) u127 127),Z7719,Z502⟩,⟨Z1410,(R (R Z5472 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2182,(R Z6772 u108 108),Z2182,Z2182⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7333 u24 24),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R (R Z7456 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4867 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1641,(R (R Z5746 u63 63) u127 127),Z1641,Z1641⟩,⟨Z2469,(R Z6877 u64 64),Z2469,Z2469⟩⟩,⟨⟨Z185,Z3764,(R Z7549 u108 108),Z185⟩,⟨Z1127,(R Z5075 u84 84),Z1127,Z1127⟩,⟨Z1835,(R Z6186 u24 24),Z1835,Z1835⟩,⟨(R u113 Z2603 113),Z7096,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z4142,(R Z7646 u24 24),Z353⟩,⟨Z1322,(R Z5356 u84 84),Z1322,Z1322⟩,⟨(R u39 Z2032 39),Z6546,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2975 124),(R (R Z7231 u24 24) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z522,Z4595,(R Z7748 u108 108),Z522⟩,⟨Z1442,(R (R Z5531 u63 63) u127 127),Z1442,Z1442⟩,⟨Z2229,(R (R Z6791 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3333,(R Z7363 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R (R Z7475 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z931 u84 84),(R Z4937 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1712,Z5962,Z1712,Z1712⟩,⟨(R u49 Z2505 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z255,Z3842,(R Z7573 u24 24),Z255⟩,⟨Z1147,Z5104,Z1147,Z1147⟩,⟨(R Z1868 u108 108),(R (R Z6294 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2682 49),Z7146,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z398,(R Z4265 u84 84),(R (R Z7668 u24 24) u108 108),Z398⟩,⟨Z1350,(R Z5397 u84 84),Z1350,Z1350⟩,⟨(R u56 Z2049 56),Z6658,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R Z3022 u60 60) u63 63),Z7259,(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4706 u63 63) u127 127),(R (R Z7781 u64 64) u108 108),(R Z563 u79 79)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5576 u63 63) u127 127),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2253,Z6812,Z2253,Z2253⟩,⟨Z3403,(R (R Z7405 u16 16) u80 80),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3679,(R Z7494 u108 108),(R u65 Z117 65)⟩,⟨(R Z985 u84 84),Z4961,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1763,Z6034,Z1763,Z1763⟩,⟨(R u49 Z2523 49),(R Z7009 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z283,Z3976,Z7592,Z283⟩,⟨Z1194,Z5143,Z1194,Z1194⟩,⟨Z1937,(R (R Z6339 u16 16) u80 80),Z1937,Z1937⟩,⟨Z2779,(R (R Z7189 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z472,(R (R Z4368 u63 63) u127 127),Z7697,Z472⟩,⟨Z1388,Z5438,Z1388,Z1388⟩,⟨(R u109 Z2121 109),Z6755,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3087 124),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z593,Z4757,(R Z7818 u108 108),Z593⟩,⟨(R u29 Z1505 29),(R (R Z5616 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),Z6833,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3456,(R (R (R Z7423 u16 16) u24 24) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R (R Z7444 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z720 u80 80),Z4821,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1580 93),Z5708,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6862 u64 64),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z162,Z3735,(R Z7524 u108 108),Z162⟩,⟨Z1091,(R (R Z5011 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1823,Z6134,Z1823,Z1823⟩,⟨Z2575,(R (R (R Z7075 u16 16) u80 80) u108 108),Z2575,Z2575⟩⟩,⟨⟨(R u39 Z310 39),Z4084,(R Z7633 u24 24),(R u39 Z310 39)⟩,⟨(R u29 Z1273 29),(R Z5322 u84 84),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1974,(R Z6446 u64 64),Z1974,Z1974⟩,⟨Z2916,Z7213,Z2916,Z2916⟩⟩,⟨⟨Z506,Z4531,Z7728,Z506⟩,⟨Z1414,(R (R Z5480 u63 63) u127 127),Z1414,Z1414⟩,⟨(R Z2186 u108 108),(R (R Z6779 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3306 126),(R Z7338 u24 24),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3585,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z41 1)⟩,⟨Z883,(R (R Z4893 u63 63) u127 127),Z883,Z883⟩,⟨(R Z1655 u80 80),(R (R Z5782 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6883 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z191 u84 84),Z3793,Z7555,(R Z191 u84 84)⟩,⟨Z1133,(R Z5082 u84 84),Z1133,Z1133⟩,⟨Z1845,Z6218,Z1845,Z1845⟩,⟨(R u113 Z2613 113),(R Z7113 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z366,Z4156,(R (R Z7651 u24 24) u64 64),Z366⟩,⟨Z1329,(R Z5363 u84 84),Z1329,Z1329⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6574 u108 108),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7238,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z536,(R (R Z4620 u63 63) u127 127),(R (R Z7753 u64 64) u108 108),Z536⟩,⟨(R u124 Z1449 124),Z5536,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2236 u108 108),Z6795,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3351,Z7375,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R (R Z7479 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z936,(R Z4942 u84 84),Z936,Z936⟩,⟨Z1735,Z5978,Z1735,Z1735⟩,⟨(R u113 Z2509 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z263,Z3849,Z7578,Z263⟩,⟨(R Z1172 u24 24),Z5120,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6307 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2719 113),(R Z7153 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4275 u84 84),(R (R (R Z7672 u24 24) u64 64) u108 108),(R Z405 u80 80)⟩,⟨Z1356,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1356,Z1356⟩,⟨Z2071,(R (R Z6716 u16 16) u80 80),Z2071,Z2071⟩,⟨(R u124 Z3028 124),(R Z7274 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z568,(R Z4735 u84 84),(R Z7795 u64 64),Z568⟩,⟨(R u93 Z1487 93),Z5592,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2265 u60 60),(R Z6818 u24 24),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3417,(R (R (R Z7411 u16 16) u24 24) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R Z7500 u64 64),(R u65 Z127 65)⟩,⟨Z992,Z4972,Z992,Z992⟩,⟨(R u39 Z1783 39),(R Z6055 u24 24),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2527 49),Z7022,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z287,Z4011,Z7601,Z287⟩,⟨Z1198,Z5159,Z1198,Z1198⟩,⟨Z1946,(R (R (R Z6347 u16 16) u64 64) u80 80),Z1946,Z1946⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z7193 u16 16) u80 80),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z483,(R (R Z4418 u63 63) u127 127),Z7702,Z483⟩,⟨Z1394,Z5447,Z1394,Z1394⟩,⟨Z2145,Z6759,Z2145,Z2145⟩,⟨(R u124 Z3096 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4785 u84 84),(R Z7823 u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),Z5632,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2322 109),(R Z6838 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3463,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R (R (R Z7432 u16 16) u24 24) u80 80),(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4794 u84 84),(R (R Z7831 u64 64) u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5646 u63 63) u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2330 45),Z6843,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z141,Z3715,(R Z7507 u24 24),Z141⟩,⟨Z1003,Z4986,Z1003,Z1003⟩,⟨Z1811,Z6090,Z1811,Z1811⟩,⟨(R u49 Z2532 49),Z7042,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z292,Z4031,(R Z7612 u108 108),Z292⟩,⟨Z1235,(R (R Z5177 u63 63) u127 127),Z1235,Z1235⟩,⟨Z1954,(R Z6374 u108 108),Z1954,Z1954⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7199 u16 16) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z495,Z4450,(R Z7712 u108 108),Z495⟩,⟨Z1403,Z5455,Z1403,Z1403⟩,⟨Z2157,Z6765,Z2157,Z2157⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7314,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,(R (R Z7449 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R Z4837 u63 63) u127 127),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5720,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2409 109),(R Z6867 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z167,Z3756,Z7533,Z167⟩,⟨(R Z1116 u24 24),(R (R Z5028 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1828,Z6158,Z1828,Z1828⟩,⟨(R u49 Z2586 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z332,(R (R Z4118 u63 63) u127 127),(R Z7638 u24 24),Z332⟩,⟨(R u93 Z1293 93),(R Z5341 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1987 39),Z6498,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z2967 u60 60) u62 62),Z7218,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z511,(R (R Z4552 u63 63) u127 127),Z7735,Z511⟩,⟨Z1421,(R (R Z5502 u63 63) u127 127),Z1421,Z1421⟩,⟨Z2198,(R (R Z6784 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3320,Z7347,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R (R Z7466 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z907,Z4909,Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5806 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2492 49),(R Z6905 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R Z7566 u64 64),(R u65 Z221 65)⟩,⟨Z1139,Z5090,Z1139,Z1139⟩,⟨Z1854,Z6254,Z1854,Z1854⟩,⟨Z2626,Z7125,Z2626,Z2626⟩⟩,⟨⟨Z382,(R (R Z4186 u63 63) u127 127),(R (R Z7659 u24 24) u64 64),Z382⟩,⟨Z1341,(R Z5373 u84 84),Z1341,Z1341⟩,⟨Z2041,(R Z6598 u64 64),Z2041,Z2041⟩,⟨(R u124 Z2988 124),Z7245,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z548,(R (R Z4671 u63 63) u127 127),(R Z7762 u64 64),Z548⟩,⟨(R Z1460 u84 84),Z5553,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2241,Z6804,Z2241,Z2241⟩,⟨Z3372,Z7386,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3647,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨Z960,(R (R (R Z4951 u63 63) u84 84) u127 127),Z960,Z960⟩,⟨Z1751,Z5998,Z1751,Z1751⟩,⟨(R u113 Z2514 113),(R Z6959 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z269,Z3857,Z7583,Z269⟩,⟨Z1182,Z5131,Z1182,Z1182⟩,⟨(R u109 Z1905 109),(R (R Z6318 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2750 56),(R (R Z7173 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4317,(R Z7685 u24 24),(R u65 Z446 65)⟩,⟨Z1362,(R (R Z5430 u63 63) u127 127),Z1362,Z1362⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6736 u24 24),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3045,Z7290,Z3045,Z3045⟩⟩,⟨⟨Z579,Z4742,(R (R Z7802 u64 64) u108 108),Z579⟩,⟨(R u93 Z1494 93),Z5601,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2300 45),(R Z6823 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3433,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,(R (R Z7436 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R (R Z692 u13 13) u16 16),(R (R Z4812 u63 63) u127 127),(R Z7836 u64 64),(R (R Z692 u13 13) u16 16)⟩,⟨Z1553,(R (R Z5662 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u45 Z2336 45),(R Z6849 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z150,Z3721,Z7513,Z150⟩,⟨(R Z1011 u24 24),Z4996,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1815,Z6106,Z1815,Z1815⟩,⟨(R u113 Z2552 113),Z7057,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z296,Z4050,(R Z7616 u108 108),Z296⟩,⟨(R Z1251 u120 120),(R Z5313 u84 84),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1962,(R Z6402 u24 24),Z1962,Z1962⟩,⟨(R u56 Z2846 56),(R Z7203 u24 24),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z499,Z4478,(R Z7716 u108 108),Z499⟩,⟨Z1407,(R (R Z5463 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2171,Z6769,Z2171,Z2171⟩,⟨(R u126 (R Z3205 u125 125) 126),Z7323,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R (R Z7453 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4858 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5737 u63 63) u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6872,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z178,Z3761,(R Z7546 u108 108),Z178⟩,⟨(R Z1121 u24 24),Z5042,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1832,(R (R Z6174 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u49 Z2590 49),Z7089,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4130,(R Z7643 u24 24),(R (R Z350 u79 79) u103 103)⟩,⟨Z1316,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1316,Z1316⟩,⟨(R (R u39 Z2002 39) u47 47),Z6539,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R Z2971 u62 62),Z7225,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4586 u63 63) u127 127),Z7742,(R u15 Z517 15)⟩,⟨Z1430,Z5521,Z1430,Z1430⟩,⟨(R Z2210 u47 47),(R (R Z6788 u16 16) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3326,Z7357,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R (R (R Z7470 u16 16) u80 80) u108 108),(R u65 Z66 65)⟩,⟨Z928,Z4915,Z928,Z928⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5856 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2497 49),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R Z7570 u24 24),(R u65 Z239 65)⟩,⟨Z1144,Z5097,Z1144,Z1144⟩,⟨Z1863,Z6278,Z1863,Z1863⟩,⟨(R u124 Z2662 124),(R Z7138 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z391,(R Z4258 u84 84),(R Z7663 u24 24),Z391⟩,⟨Z1347,(R Z5383 u84 84),Z1347,Z1347⟩,⟨Z2045,(R Z6638 u108 108),Z2045,Z2045⟩,⟨Z2999,Z7251,Z2999,Z2999⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4691 u63 63) u127 127),Z7774,(R Z560 u79 79)⟩,⟨(R u29 Z1474 29),Z5567,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2247,Z6809,Z2247,Z2247⟩,⟨Z3393,(R (R Z7402 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,Z7490,(R u1 Z104 1)⟩,⟨Z982,Z4957,Z982,Z982⟩,⟨Z1760,Z6018,Z1760,Z1760⟩,⟨(R u113 Z2519 113),(R Z6980 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z277,Z3875,(R Z7587 u64 64),Z277⟩,⟨Z1187,Z5138,Z1187,Z1187⟩,⟨Z1924,(R (R Z6330 u16 16) u80 80),Z1924,Z1924⟩,⟨Z2770,(R Z7181 u108 108),Z2770,Z2770⟩⟩,⟨⟨Z463,Z4344,(R Z7690 u108 108),Z463⟩,⟨Z1370,Z5434,Z1370,Z1370⟩,⟨(R u109 Z2110 109),(R Z6752 u24 24),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3082 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4753,(R Z7811 u64 64),(R Z588 u16 16)⟩,⟨(R u29 Z1501 29),Z5608,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),Z6830,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3452,(R (R Z7420 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R (R Z7440 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z714,Z4816,(R Z7845 u64 64),Z714⟩,⟨(R u29 Z1564 29),(R (R Z5692 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6856 u108 108),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z159,Z3730,Z7519,Z159⟩,⟨(R u93 Z1077 93),Z5005,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1820,(R Z6122 u24 24),Z1820,Z1820⟩,⟨(R u113 Z2556 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z4072,(R Z7622 u64 64),Z300⟩,⟨(R u29 Z1255 29),(R Z5317 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,(R Z6422 u108 108),Z1971,Z1971⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7208 u108 108),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z503,Z4518,(R Z7722 u64 64),Z503⟩,⟨Z1411,Z5474,Z1411,Z1411⟩,⟨(R Z2183 u108 108),Z6773,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7334 u24 24),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R (R Z7457 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4869,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1650,(R (R Z5760 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2475,(R Z6880 u64 64),Z2475,Z2475⟩⟩,⟨⟨(R Z188 u84 84),Z3765,(R Z7550 u108 108),(R Z188 u84 84)⟩,⟨Z1128,(R Z5077 u84 84),Z1128,Z1128⟩,⟨Z1836,Z6194,Z1836,Z1836⟩,⟨(R u113 Z2604 113),Z7098,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z4146,(R Z7647 u24 24),Z354⟩,⟨Z1323,(R Z5357 u84 84),Z1323,Z1323⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6554,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z2976 124),(R Z7232 u24 24),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u15 Z524 15),Z4596,(R Z7749 u108 108),(R u15 Z524 15)⟩,⟨(R u124 Z1443 124),Z5532,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2230,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2230,Z2230⟩,⟨Z3335,Z7364,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R (R Z7476 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z932 u84 84),(R Z4939 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1723,Z5966,Z1723,Z1723⟩,⟨(R u113 Z2506 113),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z256,Z3843,(R Z7575 u24 24),Z256⟩,⟨Z1148,Z5108,Z1148,Z1148⟩,⟨(R Z1869 u108 108),(R (R Z6298 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2708 113),Z7148,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4266 u84 84),(R (R Z7669 u24 24) u108 108),(R Z400 u80 80)⟩,⟨Z1353,(R Z5398 u84 84),Z1353,Z1353⟩,⟨(R u56 Z2050 56),Z6666,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3023 u60 60),(R Z7265 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4707 u63 63) u127 127),Z7785,(R Z564 u79 79)⟩,⟨(R u93 Z1484 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2255,Z6813,Z2255,Z2255⟩,⟨Z3410,(R (R Z7407 u16 16) u80 80),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,Z7495,(R u65 Z118 65)⟩,⟨(R Z986 u84 84),(R (R Z4965 u63 63) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1765,(R (R Z6042 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u49 Z2524 49),(R Z7015 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z284,(R Z3986 u84 84),(R Z7596 u64 64),Z284⟩,⟨Z1195,(R (R Z5147 u63 63) u127 127),Z1195,Z1195⟩,⟨Z1940,(R (R Z6342 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u126 Z2780 126),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z475,Z4378,(R Z7698 u108 108),Z475⟩,⟨Z1389,(R (R Z5442 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u109 Z2122 109),Z6756,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3089 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z594,Z4761,(R Z7819 u108 108),Z594⟩,⟨(R u29 Z1506 29),Z5618,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),Z6834,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3458,(R (R (R Z7424 u16 16) u24 24) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3530,(R (R Z7445 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z721 u80 80),(R (R Z4825 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1581 93),Z5710,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2362 109),(R Z6863 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z163,Z3737,Z7525,Z163⟩,⟨Z1095,(R (R Z5020 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1824,(R Z6142 u108 108),Z1824,Z1824⟩,⟨(R u49 Z2576 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4088,(R Z7634 u24 24),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u93 Z1281 93),(R (R (R Z5326 u63 63) u84 84) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R Z6450 u24 24),Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R Z7214 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z507,Z4534,Z7730,Z507⟩,⟨Z1415,Z5488,Z1415,Z1415⟩,⟨Z2187,(R (R Z6780 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u124 Z3309 124),(R Z7341 u24 24),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u1 Z42 1)⟩,⟨Z894,(R (R Z4897 u63 63) u127 127),Z894,Z894⟩,⟨(R Z1656 u80 80),Z5796,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2485 u80 80),Z6884,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z192 u84 84),Z3794,(R Z7556 u64 64),(R Z192 u84 84)⟩,⟨Z1134,(R Z5083 u84 84),Z1134,Z1134⟩,⟨Z1847,Z6222,Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R Z7114 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4162,(R Z7652 u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1330,(R Z5364 u84 84),Z1330,Z1330⟩,⟨(R u39 Z2037 39),(R Z6575 u108 108),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7239,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z541,Z4649,Z7754,Z541⟩,⟨Z1451,Z5537,Z1451,Z1451⟩,⟨(R Z2237 u108 108),Z6797,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3352,(R Z7376 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R (R Z7481 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z941,(R Z4943 u84 84),Z941,Z941⟩,⟨Z1736,(R Z5982 u24 24),Z1736,Z1736⟩,⟨(R u113 Z2510 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z264,Z3852,Z7579,Z264⟩,⟨Z1175,Z5121,Z1175,Z1175⟩,⟨(R u45 Z1879 45),(R (R Z6310 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2726 113),(R (R Z7157 u64 64) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4278 u84 84),(R Z7673 u24 24),(R u1 Z408 1)⟩,⟨Z1357,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1357,Z1357⟩,⟨Z2074,(R Z6719 u24 24),Z2074,Z2074⟩,⟨(R u124 Z3029 124),(R (R Z7277 u64 64) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z569,Z4736,(R Z7796 u64 64),Z569⟩,⟨(R u93 Z1489 93),Z5593,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2266 u60 60),(R Z6819 u24 24),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3420,(R (R Z7412 u16 16) u80 80),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R Z7501 u24 24),(R u65 Z128 65)⟩,⟨Z993,Z4973,Z993,Z993⟩,⟨Z1789,Z6062,Z1789,Z1789⟩,⟨(R u49 Z2528 49),(R Z7026 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z288,Z4023,Z7602,Z288⟩,⟨Z1199,Z5160,Z1199,Z1199⟩,⟨Z1947,Z6350,Z1947,Z1947⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z486,(R (R Z4420 u63 63) u127 127),Z7703,Z486⟩,⟨Z1395,Z5448,Z1395,Z1395⟩,⟨Z2150,Z6761,Z2150,Z2150⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7307,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4786 u84 84),(R Z7824 u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1529 93),Z5633,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2324 109),Z6839,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3464,(R (R (R Z7428 u16 16) u24 24) u80 80),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3493,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u1 Z10 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4798 u63 63) u84 84) u127 127),(R (R Z7832 u64 64) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z5653,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),Z6846,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z146,Z3716,(R Z7510 u24 24),Z146⟩,⟨Z1004,(R (R Z4990 u63 63) u127 127),Z1004,Z1004⟩,⟨(R Z1812 u103 103),Z6094,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2549 113),Z7051,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z293,(R (R Z4046 u63 63) u127 127),(R Z7613 u108 108),Z293⟩,⟨Z1241,Z5178,Z1241,Z1241⟩,⟨Z1956,Z6378,Z1956,Z1956⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z7200 u16 16) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z496,(R (R Z4466 u63 63) u127 127),(R Z7713 u108 108),Z496⟩,⟨Z1404,Z5457,Z1404,Z1404⟩,⟨Z2158,Z6766,Z2158,Z2158⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7318,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,(R (R Z7450 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R Z4848 u63 63) u127 127),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5724 u63 63) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2435,(R (R Z6868 u64 64) u108 108),Z2435,Z2435⟩⟩,⟨⟨Z172,Z3758,Z7536,Z172⟩,⟨(R Z1117 u24 24),Z5036,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1829,Z6162,Z1829,Z1829⟩,⟨(R u49 Z2587 49),(R Z7083 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4119 u63 63) u127 127),(R Z7640 u24 24),(R Z347 u79 79)⟩,⟨Z1304,(R Z5343 u84 84),Z1304,Z1304⟩,⟨(R u39 Z1996 39),Z6502,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7220 u108 108),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z512,Z4564,Z7739,Z512⟩,⟨Z1424,Z5515,Z1424,Z1424⟩,⟨Z2199,(R (R Z6785 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3323,Z7349,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨Z908,Z4910,Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5810 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2493 49),(R Z6910 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R Z7567 u24 24),(R u65 Z226 65)⟩,⟨Z1140,Z5091,Z1140,Z1140⟩,⟨Z1856,Z6258,Z1856,Z1856⟩,⟨Z2628,Z7126,Z2628,Z2628⟩⟩,⟨⟨Z385,(R (R Z4187 u63 63) u127 127),(R (R Z7660 u24 24) u108 108),Z385⟩,⟨Z1343,(R Z5375 u84 84),Z1343,Z1343⟩,⟨(R u56 Z2042 56),Z6606,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z2989 126),Z7246,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z554,(R (R Z4672 u63 63) u127 127),(R Z7767 u64 64),Z554⟩,⟨(R u29 Z1468 29),Z5554,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2243,(R Z6805 u64 64),Z2243,Z2243⟩,⟨Z3373,(R (R Z7398 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R (R Z7486 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z962,Z4952,Z962,Z962⟩,⟨Z1755,(R Z6002 u108 108),Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R Z6964 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z270,Z3861,Z7584,Z270⟩,⟨Z1183,Z5132,Z1183,Z1183⟩,⟨(R u109 Z1906 109),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2759 u62 62),(R Z7176 u24 24),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4326,(R (R Z7687 u24 24) u64 64),(R u65 Z447 65)⟩,⟨Z1365,Z5431,Z1365,Z1365⟩,⟨(R Z2082 u120 120),Z6748,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3051 u127 127),(R (R Z7293 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z580,Z4744,Z7803,Z580⟩,⟨(R u93 Z1496 93),Z5602,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2306 45),(R Z6826 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3434,(R (R Z7417 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R (R (R Z7437 u16 16) u80 80) u108 108),(R u1 Z18 1)⟩,⟨(R (R Z693 u13 13) u16 16),Z4813,(R Z7839 u64 64),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5671 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),Z6850,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z156,Z3724,(R Z7515 u108 108),Z156⟩,⟨(R u29 Z1044 29),Z4997,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1817 u103 103),(R (R Z6110 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2553 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z297,Z4052,(R (R Z7617 u64 64) u108 108),Z297⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5314 u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1963,Z6406,Z1963,Z1963⟩,⟨(R u56 Z2852 56),Z7204,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z500,(R (R Z4510 u63 63) u127 127),(R (R Z7717 u64 64) u108 108),Z500⟩,⟨Z1408,Z5464,Z1408,Z1408⟩,⟨Z2179,Z6770,Z2179,Z2179⟩,⟨(R u126 (R Z3206 u125 125) 126),Z7326,(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R (R (R Z7454 u16 16) u80 80) u108 108),Z35⟩,⟨(R u49 (R u1 Z849 1) 49),Z4859,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5738,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6873 u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z180,Z3762,(R Z7547 u108 108),Z180⟩,⟨Z1122,(R (R Z5046 u63 63) u127 127),Z1122,Z1122⟩,⟨Z1833,Z6178,Z1833,Z1833⟩,⟨(R u49 Z2591 49),Z7091,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4134,(R Z7644 u24 24),(R (R Z351 u79 79) u103 103)⟩,⟨Z1318,(R Z5352 u84 84),Z1318,Z1318⟩,⟨Z2030,(R Z6542 u108 108),Z2030,Z2030⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7227 u24 24),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4587 u63 63) u127 127),Z7743,(R u15 Z518 15)⟩,⟨(R Z1437 u60 60),Z5526,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2211 u47 47),(R (R Z6789 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3327,(R Z7361 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R (R (R Z7472 u16 16) u80 80) u108 108),(R u65 Z67 65)⟩,⟨Z929,Z4916,Z929,Z929⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5954,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2499 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z244,Z3831,(R (R Z7571 u24 24) u108 108),Z244⟩,⟨Z1145,(R (R Z5101 u63 63) u127 127),Z1145,Z1145⟩,⟨(R Z1865 u108 108),Z6282,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2668 124),Z7139,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z392,(R Z4260 u84 84),(R (R Z7666 u24 24) u64 64),Z392⟩,⟨Z1348,(R Z5385 u84 84),Z1348,Z1348⟩,⟨(R u56 Z2046 56),(R Z6642 u108 108),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R Z3020 u60 60) u63 63),Z7255,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4692 u63 63) u127 127),(R Z7775 u64 64),(R Z561 u79 79)⟩,⟨(R u29 Z1476 29),(R (R Z5571 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2249,Z6810,Z2249,Z2249⟩,⟨Z3395,(R (R Z7403 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3674,Z7491,(R u65 Z115 65)⟩,⟨(R Z983 u84 84),Z4959,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1761,Z6022,Z1761,Z1761⟩,⟨(R u113 Z2521 113),(R Z6991 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z281,Z3881,Z7588,Z281⟩,⟨Z1192,Z5141,Z1192,Z1192⟩,⟨Z1931,(R (R Z6334 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u126 Z2777 126),(R Z7187 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z466,(R (R Z4366 u63 63) u127 127),Z7694,Z466⟩,⟨Z1380,Z5436,Z1380,Z1380⟩,⟨(R u109 Z2115 109),Z6753,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3083 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4754,(R Z7814 u64 64),(R Z590 u16 16)⟩,⟨(R u29 Z1502 29),Z5610,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z6831,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3454,(R (R Z7421 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3512,(R (R Z7442 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z718 u80 80),Z4819,(R Z7847 u64 64),(R Z718 u80 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5697 u63 63) u127 127),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2359 109),Z6857,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z160,Z3732,(R Z7521 u64 64),Z160⟩,⟨(R u93 Z1082 93),Z5006,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,Z6126,Z1821,Z1821⟩,⟨(R u113 Z2557 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4080,(R Z7629 u64 64),(R u15 Z308 15)⟩,⟨(R u29 Z1260 29),(R Z5318 u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1972,Z6426,Z1972,Z1972⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7210,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z504,Z4527,(R Z7726 u64 64),Z504⟩,⟨Z1412,Z5475,Z1412,Z1412⟩,⟨(R Z2184 u108 108),Z6774,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u126 (R u124 Z3302 124) 126),(R Z7335 u24 24),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3581,(R (R Z7458 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4875 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1653 u80 80),(R (R Z5773 u63 63) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2482 u108 108),Z6881,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z189,Z3771,(R (R Z7551 u64 64) u108 108),Z189⟩,⟨Z1131,(R Z5079 u84 84),Z1131,Z1131⟩,⟨Z1837,(R Z6206 u108 108),Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z7100 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z357,Z4147,(R Z7649 u24 24),Z357⟩,⟨Z1327,(R Z5358 u84 84),Z1327,Z1327⟩,⟨(R u39 Z2034 39),Z6558,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u126 Z2978 126),(R Z7236 u24 24),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u15 Z529 15),Z4603,(R Z7751 u108 108),(R u15 Z529 15)⟩,⟨Z1445,Z5533,Z1445,Z1445⟩,⟨Z2232,Z6793,Z2232,Z2232⟩,⟨Z3337,(R Z7369 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R (R Z7477 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z933 u84 84),(R Z4940 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1729,(R (R Z5970 u16 16) u80 80),Z1729,Z1729⟩,⟨(R u113 Z2507 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z261,Z3847,(R Z7576 u24 24),Z261⟩,⟨Z1165,(R (R Z5114 u63 63) u127 127),Z1165,Z1165⟩,⟨(R Z1870 u108 108),(R (R (R Z6302 u16 16) u24 24) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2713 113),(R Z7151 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4270 u84 84),(R (R Z7670 u24 24) u108 108),(R Z401 u80 80)⟩,⟨Z1354,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1354,Z1354⟩,⟨Z2067,(R Z6670 u64 64),Z2067,Z2067⟩,⟨(R (R Z3024 u60 60) u63 63),(R Z7272 u108 108),(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩,⟨⟨Z565,(R (R Z4708 u63 63) u127 127),(R Z7786 u64 64),Z565⟩,⟨(R u93 Z1485 93),Z5587,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2257,Z6816,Z2257,Z2257⟩,⟨Z3412,(R (R Z7409 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,Z7496,(R u65 Z125 65)⟩,⟨Z988,Z4968,Z988,Z988⟩,⟨(R u39 Z1770 39),Z6046,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2525 49),(R Z7017 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z285,Z3992,Z7597,Z285⟩,⟨Z1196,(R (R Z5156 u63 63) u127 127),Z1196,Z1196⟩,⟨Z1943,(R (R Z6343 u16 16) u80 80),Z1943,Z1943⟩,⟨(R Z2783 u120 120),(R (R Z7191 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z478,Z4386,Z7699,Z478⟩,⟨Z1391,Z5443,Z1391,Z1391⟩,⟨Z2136,(R Z6757 u108 108),Z2136,Z2136⟩,⟨(R u124 Z3091 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z599,(R (R Z4767 u63 63) u127 127),(R Z7821 u108 108),Z599⟩,⟨(R u29 Z1508 29),Z5620,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),Z6835,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3460,(R (R (R Z7425 u16 16) u24 24) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u65 Z26 65)⟩,⟨Z722,Z4827,Z722,Z722⟩,⟨(R u93 Z1590 93),(R (R Z5716 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6864 u108 108),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z164,Z3738,Z7526,Z164⟩,⟨Z1101,Z5022,Z1101,Z1101⟩,⟨Z1825,Z6146,Z1825,Z1825⟩,⟨(R u49 Z2577 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u39 Z316 39),Z4096,(R Z7635 u24 24),(R u39 Z316 39)⟩,⟨(R u93 Z1286 93),(R Z5334 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,(R Z6458 u24 24),Z1976,Z1976⟩,⟨(R u113 Z2928 113),(R Z7215 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z508,(R (R Z4549 u63 63) u127 127),(R Z7731 u64 64),Z508⟩,⟨Z1416,Z5489,Z1416,Z1416⟩,⟨(R Z2188 u108 108),(R (R (R Z6781 u16 16) u24 24) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3317,Z7344,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R (R Z7462 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z897,(R Z4905 u84 84),Z897,Z897⟩,⟨(R Z1657 u80 80),Z5797,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6886 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z193 u84 84),Z3797,(R Z7560 u64 64),(R Z193 u84 84)⟩,⟨Z1135,(R (R (R Z5087 u63 63) u84 84) u127 127),Z1135,Z1135⟩,⟨Z1848,Z6226,Z1848,Z1848⟩,⟨(R u113 Z2615 113),(R Z7116 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4163,(R (R Z7653 u24 24) u108 108),(R (R Z378 u16 16) u24 24)⟩,⟨Z1333,(R Z5366 u84 84),Z1333,Z1333⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6578,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z7241 u108 108),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z542,Z4652,Z7757,Z542⟩,⟨(R u124 Z1452 124),(R (R Z5541 u63 63) u127 127),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2238 u108 108),(R Z6799 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3355,(R Z7378 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨Z957,(R Z4945 u84 84),Z957,Z957⟩,⟨Z1737,Z5986,Z1737,Z1737⟩,⟨(R u113 Z2511 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z265,Z3854,Z7580,Z265⟩,⟨Z1179,Z5122,Z1179,Z1179⟩,⟨(R u45 Z1880 45),(R (R Z6311 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2731 u125 125),Z7158,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z429 u13 13),(R Z4294 u84 84),(R Z7674 u24 24),(R Z429 u13 13)⟩,⟨Z1358,Z5419,Z1358,Z1358⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6724 u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3033 124),Z7278,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z573,Z4737,(R Z7797 u108 108),Z573⟩,⟨(R u93 Z1490 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2267 u60 60),(R Z6820 u24 24),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3422,(R (R Z7413 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,(R Z7503 u24 24),(R u65 Z129 65)⟩,⟨Z997,(R (R Z4978 u63 63) u127 127),Z997,Z997⟩,⟨Z1799,(R Z6074 u108 108),Z1799,Z1799⟩,⟨(R u49 Z2529 49),(R Z7030 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z289,Z4024,Z7603,Z289⟩,⟨Z1200,(R (R Z5164 u63 63) u127 127),Z1200,Z1200⟩,⟨Z1948,Z6358,Z1948,Z1948⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7196 u16 16) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z488,Z4422,(R Z7704 u64 64),Z488⟩,⟨Z1396,Z5449,Z1396,Z1396⟩,⟨Z2151,Z6762,Z2151,Z2151⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7309,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4788 u84 84),(R (R Z7826 u64 64) u108 108),(R Z615 u108 108)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5637 u63 63) u127 127),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2326 109),Z6840,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3465,(R (R (R Z7429 u16 16) u24 24) u80 80),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32726 ok32726)
