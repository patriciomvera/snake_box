import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s33736 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 13960265798) (lf 57349)) (node (lf 253979) (lf 963877533244899358) (lf 253979) (lf 253979)) (node (lf 12953526453) (lf 7084306414808068325404) (lf 12953526453) (lf 12953526453)) (node (lf 1008925627905540248) (lf 13154607172) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 13745036271623) (lf 3260741) (lf 1062957276011003972) (lf 13745036271623)) (node (lf 96218610196615) (lf 1008905283517022260) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564831) (lf 810734799982854174) (lf 1564831) (lf 1564831)) (node (lf 1892515) (lf 9002677715489687502856) (lf 1892515) (lf 1892515))) (node (node (lf 25840603766799) (lf 3195253) (lf 25840603766799) (lf 25840603766799)) (node (lf 11068532857727317475340) (lf 7379400270195359711248) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333745221) (lf 8265006130714777223212) (lf 57730333745221) (lf 57730333745221)) (node (lf 1071986469458493610) (lf 129751768203276) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516071190661) (lf 89620398899224) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 8264843990133075312664) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 698134917183275016) (lf 15101206729) (lf 15101206729)) (node (lf 17248985305) (lf 134150485868566) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1335435) (lf 3440927) (lf 134154915053656) (lf 1335435)) (node (lf 990895282651873420) (lf 92369916166184) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526425) (lf 783712102706954268) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 882795697320525860) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187370119) (lf 3391821) (lf 1153029269094957112) (lf 110511187370119)) (node (lf 57728185999397) (lf 1008911876090232867) (lf 57728185999397) (lf 57728185999397)) (node (lf 1153027620231119024) (lf 1008893184392724510) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778560549) (lf 135249057988616) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671480967) (lf 3441023) (lf 10671480967) (lf 10671480967)) (node (lf 130303739076749) (lf 6641584550441164013584) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013061) (lf 864786791067549742) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911023) (lf 8707908114877520871436) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893331) (lf 783715955829489692) (lf 10268893331) (lf 10268893331)) (node (lf 64325255864341) (lf 8264898033328603856920) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 10403020812) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248985309) (lf 13959987236) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 9463472261) (lf 3457321) (lf 17181884534) (lf 9463472261)) (node (lf 417827) (lf 1008900885470511148) (lf 417827) (lf 417827)) (node (lf 1564827) (lf 7896107269240841109532) (lf 1564827) (lf 1564827)) (node (lf 193520556802136) (lf 1071957876786708536) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 9597722763) (lf 3391835) (lf 1153040265016705092) (lf 9597722763)) (node (lf 97318121808009) (lf 117653516156995) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681079912863791333380) (lf 8264952085320225423400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 936856483759947784) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697043081) (lf 864780748316999696) (lf 114908697043081) (lf 114908697043081)) (node (lf 97318524510375) (lf 7895990169053459496976) (lf 97318524510375) (lf 97318524510375)) (node (lf 7181279307) (lf 864790090139303988) (lf 7181279307) (lf 7181279307)) (node (lf 64329148440629) (lf 140749300678670) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1253401) (lf 107212853313564) (lf 1253401) (lf 1253401)) (node (lf 134702322458773) (lf 810731500911099928) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 882790748645785614) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 134151559610406) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3326265) (lf 8707836070477622345764) (lf 2617368583)) (node (lf 125906229469349) (lf 1008901984982138926) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685058205) (lf 6641602572536254922782) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564909264) (lf 1071975468972752984) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 86321394720907) (lf 3309923) (lf 8707908156658962727000) (lf 86321394720907)) (node (lf 3020251147) (lf 5829855753602429288464) (lf 3020251147) (lf 3020251147)) (node (lf 14430052551) (lf 7084333445201925619756) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266164902) (lf 8707908112678497615880) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46731190509587) (lf 878288798956634136) (lf 46731190509587) (lf 46731190509587)) (node (lf 97318524526761) (lf 79170474967056) (lf 97318524526761) (lf 97318524526761)) (node (lf 14966988999) (lf 8265042170506912530496) (lf 14966988999) (lf 14966988999)) (node (lf 16577880279) (lf 17181081620) (lf 16577880279) (lf 16577880279))) (node (node (lf 84122774184073) (lf 810737553727979550) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819161239) (lf 963853888913047576) (lf 12819161239) (lf 12819161239)) (node (lf 48934106505241) (lf 1098963531162615828) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211529) (lf 13960151096) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3408153) (lf 134153707094086) (lf 155659)) (node (lf 1269899) (lf 774711505823563816) (lf 1269899) (lf 1269899)) (node (lf 12953526441) (lf 8264898035527627112476) (lf 12953526441) (lf 12953526441)) (node (lf 1827037) (lf 14496235547) (lf 1827037) (lf 1827037))) (node (node (lf 40133852274697) (lf 3211591) (lf 1044953872617767000) (lf 40133852274697)) (node (lf 11745419399) (lf 900825483422752832) (lf 11745419399) (lf 11745419399)) (node (lf 1441187619047702584) (lf 864777994974527518) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 90169080578056) (lf 1990851) (lf 1990851))) (node (node (lf 96216999387275) (lf 3162487) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318390292621) (lf 6198817656675055681552) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101532535098123534404) (lf 963864884029259820) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7315693645) (lf 17181016076) (lf 7315693645) (lf 7315693645))) (node (node (lf 810733705035423890) (lf 963877532842246168) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16308936883) (lf 7084261376612771282968) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 10402988040) (lf 1728595) (lf 1728595)) (node (lf 16443449529) (lf 936856484699471894) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 130857453863016) (lf 7158066364012550996100)) (node (lf 1288046537603203086) (lf 1008913530189774888) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 499755) (lf 7379508363183486566428) (lf 499755) (lf 499755)) (node (lf 6241820701) (lf 1071946881670430756) (lf 6241820701) (lf 6241820701))) (node (node (lf 92919001391241) (lf 3375445) (lf 1153040264211398712) (lf 92919001391241)) (node (lf 10920940896786378440712) (lf 109956263641123) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 581699) (lf 7379472340983537303592) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 6789140484234552836104) (lf 15638241445) (lf 15638241445))) (node (node (lf 1187857) (lf 117660831105059) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486540) (lf 6420241635954756255760) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595131529) (lf 900815588086579246) (lf 128106595131529) (lf 128106595131529)) (node (lf 202317522370664) (lf 90169483231246) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 118208171548823) (lf 810737553593761820) (lf 118208171548823) (lf 118208171548823)) (node (lf 93091568025198314593337380) (lf 774702703892070424) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 882790748511567884) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753864851644) (lf 134151425392676) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 10000375941) (lf 3457325) (lf 828759099465728036) (lf 10000375941)) (node (lf 1466531) (lf 810743601377476654) (lf 1466531) (lf 1466531)) (node (lf 1548349) (lf 1008892084881031196) (lf 1548349) (lf 1548349)) (node (lf 23623114840) (lf 972885282054144068) (lf 23623114840) (lf 23623114840))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 972891882009591878) (lf 7453250302387237781643)) (node (lf 128104447385737) (lf 123151745384515) (lf 128104447385737) (lf 128104447385737)) (node (lf 109964384813188) (lf 7896071247040891846696) (lf 109964384813188) (lf 109964384813188)) (node (lf 7986798663) (lf 936857583271591944) (lf 7986798663) (lf 7986798663))) (node (node (lf 936828446616682632) (lf 79169938022416) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 97318524477583) (lf 810727102864588816) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663115) (lf 900818887158333492) (lf 1663115) (lf 1663115)) (node (lf 13724904574675183108148) (lf 90169885884436) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31337759301641) (lf 963856087935901724) (lf 31337759301641) (lf 31337759301641)) (node (lf 9002839869819446395028) (lf 7379562404179991855128) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 1098963530759962638) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 13154779204) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 1153049058962374692) (lf 4765048839)) (node (lf 125906229436549) (lf 864790095440904244) (lf 125906229436549) (lf 125906229436549)) (node (lf 1548445) (lf 774706002963824670) (lf 1548445) (lf 1548445)) (node (lf 827427) (lf 1108013062084804712) (lf 827427) (lf 827427))) (node (node (lf 95117487743109) (lf 3260777) (lf 9003074085033454960744) (lf 95117487743109)) (node (lf 11611234443) (lf 6641512492847125954576) (lf 11611234443) (lf 11611234443)) (node (lf 15503909063) (lf 7895990184446622285868) (lf 15503909063) (lf 15503909063)) (node (lf 15638257865) (lf 78074720927756) (lf 15638257865) (lf 15638257865))) (node (node (lf 29138736029701) (lf 878297595049787416) (lf 29138736029701) (lf 29138736029701)) (node (lf 97318524493969) (lf 1008885487811330064) (lf 97318524493969) (lf 97318524493969)) (node (lf 14966988943) (lf 963875879145603136) (lf 14966988943) (lf 14966988943)) (node (lf 2023639) (lf 1153022669609173012) (lf 2023639) (lf 2023639))) (node (node (lf 119307280507017) (lf 864777994370547742) (lf 119307280507017) (lf 119307280507017)) (node (lf 1107989974287270054) (lf 6346391615862070296604) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332287234073) (lf 882790749182656534) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 130854232637496) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 15570960488) (lf 1204357)) (node (lf 10478164998020038606868) (lf 810740302842593320) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1515689) (lf 7379472334386467536924) (lf 1515689) (lf 1515689)) (node (lf 1827027) (lf 15972810779) (lf 1827027) (lf 1827027))) (node (node (lf 79791760533807327459983364) (lf 3342663) (lf 140751985311832) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 107215269232704) (lf 1384489) (lf 1384489)) (node (lf 175926223011896) (lf 900806791993557022) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315726437) (lf 107761266884616) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731956871) (lf 3342711) (lf 9731956871) (lf 9731956871)) (node (lf 130303739125901) (lf 7084261372214724771856) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502125765) (lf 8265105209906579554348) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726061) (lf 1153022669072302092) (lf 15906726061) (lf 15906726061))) (node (node (lf 1237015) (lf 711654507528044572) (lf 1237015) (lf 1237015)) (node (lf 31339638579237) (lf 8264852997332330070040) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089988771729391762) (lf 882790748243132424) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 15638143161) (lf 8707836062781040951318) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 130857722298476) (lf 2483101701)) (node (lf 855771350710796430) (lf 878300894926897196) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 417835) (lf 8264952078723155656732) (lf 417835) (lf 417835)) (node (lf 1810589) (lf 972868789379727398) (lf 1810589) (lf 1810589))) (node (node (lf 7379382255801213173892) (lf 3539285) (lf 936857587298123844) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 109956800512067) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 8264916056523206393896) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1153011673687425032) (lf 16443547845) (lf 16443547845))) (node (node (lf 149534722342920) (lf 711647910458277904) (lf 149534722342920) (lf 149534722342920)) (node (lf 25841409253391) (lf 774698306382430224) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906121) (lf 95663149383726) (lf 128107668906121) (lf 128107668906121)) (node (lf 24696946792) (lf 108861181181966) (lf 24696946792) (lf 24696946792))) (node (node (lf 10671546515) (lf 864780749122306076) (lf 10671546515) (lf 10671546515)) (node (lf 101716973740197) (lf 7084333434206809341976) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 1071941932861472780) (lf 65426780905495) (lf 65426780905495)) (node (lf 25636552814) (lf 101166210285606) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 7969822192339821985828) (lf 13221666949)) (node (lf 55528894341157) (lf 878307492130979886) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094074925) (lf 6346436652957855711262) (lf 4094074925) (lf 4094074925)) (node (lf 123709890961617) (lf 1107993270875504708) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 42333143932939) (lf 3440993) (lf 1153040265150922822) (lf 42333143932939)) (node (lf 6789194545579406164104) (lf 117653516222531) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630279) (lf 7896107275837910876200) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1153030365385375752) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 963849490866135056) (lf 1543675923) (lf 1543675923)) (node (lf 131403519221903) (lf 7379562399781945344016) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551661581) (lf 963869282075770932) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662517) (lf 107762072190996) (lf 16443662517) (lf 16443662517))) (node (node (lf 48929945329673) (lf 1008895937198424092) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416606359) (lf 8265006119719660945432) (lf 12416606359) (lf 12416606359)) (node (lf 9076798002144061472918) (lf 738675560972320788) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3318163) (lf 15570698344) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 1153022670817132582) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 900818886352986164) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 532543) (lf 7084333437505344225310) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 7969624018563054534664) (lf 1892581) (lf 1892581))) (node (node (lf 702640716170477700) (lf 3244397) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8633859947400709554314) (lf 684626313834856464) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 810742496027377708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638012073) (lf 90169349013516) (lf 15638012073) (lf 15638012073))) (node (node (lf 46732801187861) (lf 864774695634100248) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766673) (lf 6346382606463792283672) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040648847) (lf 963880277192048712) (lf 16040648847) (lf 16040648847)) (node (lf 16577896665) (lf 11812388886) (lf 16577896665) (lf 16577896665))) (node (node (lf 828746454143238280) (lf 89620801486878) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1107989973884518550) (lf 7379409283991684235292) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123709622509721) (lf 1098963531296833558) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375377) (lf 108864805060676) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 16510484598) (lf 1204359)) (node (lf 121506572181645) (lf 900812295390167080) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416622761) (lf 8264916049926136627228) (lf 12416622761) (lf 12416622761)) (node (lf 1728667) (lf 16510050422) (lf 1728667) (lf 1728667))) (node (node (lf 79791760605869320014209028) (lf 3457353) (lf 140753864360052) (lf 79791760605869320014209028)) (node (lf 31338833174537) (lf 107215269298240) (lf 31338833174537) (lf 31338833174537)) (node (lf 869299194305118384) (lf 86867056361502) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693637) (lf 127552476479496) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911371) (lf 3416479) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915728511117) (lf 7895918111459421437968) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614601) (lf 810743596075876398) (lf 114912455614601) (lf 114912455614601)) (node (lf 909419) (lf 140751448145932) (lf 909419) (lf 909419))) (node (node (lf 47830836371475) (lf 774708756574732316) (lf 47830836371475) (lf 47830836371475)) (node (lf 64324987412501) (lf 7379454317788934766616) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610133) (lf 1044920334828765192) (lf 64327403610133) (lf 64327403610133)) (node (lf 1108019664322756792) (lf 11812503588) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 135255903092846) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 107213927120940) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548459) (lf 7896071240443822080028) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 130853695766555) (lf 1827031) (lf 1827031))) (node (node (lf 7379454317793767399556) (lf 3211609) (lf 1062963874422947908) (lf 7379454317793767399556)) (node (lf 128104984289447) (lf 1008916274136809539) (lf 128104984289447) (lf 128104984289447)) (node (lf 46734412161093) (lf 8264925063722461151272) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 972874285662797832) (lf 1892455) (lf 1892455))) (node (node (lf 97316511015049) (lf 783705503086960656) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142328850567594852390) (lf 7084333429808762830864) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560262138234951729288) (lf 1008901980485746734) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577880275) (lf 129751902421006) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532423) (lf 900805692213452828) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702591025317) (lf 7895990173451506008088) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 10403037198) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105569) (lf 118758396592166) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1543577607) (lf 3522869) (lf 7969876235535350530084) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 107214061338670) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 756691603917439006) (lf 12953559213) (lf 12953559213)) (node (lf 9445746397716005191888) (lf 1071965573368102982) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 24740957888517) (lf 3539297) (lf 140751985573976) (lf 24740957888517)) (node (lf 8560118009301034123400) (lf 123158389325908) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12027664485213765386246) (lf 963862685006069800) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911015) (lf 8707836055084459556872) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161207443) (lf 734172511369134104) (lf 14161207443) (lf 14161207443)) (node (lf 8781442908838841073806) (lf 8265006115321614434320) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249124504285601153036) (lf 8265105214304626065460) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2023543) (lf 127553281785876) (lf 2023543) (lf 2023543))) (node (node (lf 10330573011789929414664) (lf 774708756708950046) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16577405095) (lf 8265042148516679974936) (lf 16577405095) (lf 16577405095)) (node (lf 48934106603593) (lf 882790749048438804) (lf 48934106603593) (lf 48934106603593)) (node (lf 3482023) (lf 16510222454) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 114361558761528) (lf 11208417415)) (node (lf 88859811084653856798556166) (lf 107214463991860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581247) (lf 8264925058224903012382) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 7231790284410349322248) (lf 1876131) (lf 1876131))) (node (node (lf 774704907479523460) (lf 3457393) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 59927477723173) (lf 6346382602065745772560) (lf 59927477723173) (lf 59927477723173)) (node (lf 40136939708425) (lf 7379562415175108132908) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960523) (lf 108861046964236) (lf 7449960523) (lf 7449960523))) (node (node (lf 99516071190675) (lf 900803493190197272) (lf 99516071190675) (lf 99516071190675)) (node (lf 797232803100295312) (lf 7379400274593406222360) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071971074081079438) (lf 117653516222540) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17249001657) (lf 13959872534) (lf 17249001657) (lf 17249001657))) (node (node (lf 972878684850667656) (lf 86867056287774) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 31339638497305) (lf 8264852999531353325596) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101272265) (lf 1441819) (lf 15101272265) (lf 15101272265)) (node (lf 3490065) (lf 129755526299716) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 90119) (lf 3211543) (lf 118760544075846) (lf 90119)) (node (lf 1286299) (lf 1008895937332641822) (lf 1286299) (lf 1286299)) (node (lf 12416622761) (lf 7379454319987958022172) (lf 12416622761) (lf 12416622761)) (node (lf 761931) (lf 13288128539) (lf 761931) (lf 761931))) (node (node (lf 22541129293831) (lf 3293509) (lf 140750643134532) (lf 22541129293831)) (node (lf 127005338443943) (lf 1008905279020490804) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819226783) (lf 7896017198347805163550) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 82472499068936) (lf 1990891) (lf 1990891))) (node (node (lf 9961448974183116652550) (lf 3277173) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11068532865973856059404) (lf 702640712344371216) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166948361) (lf 900814488574951468) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 130851279847436) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626117) (lf 83568521404440) (lf 99516339626117) (lf 99516339626117)) (node (lf 7717953587) (lf 6346391613663047041048) (lf 7717953587) (lf 7717953587)) (node (lf 14027399313) (lf 698136016694919176) (lf 14027399313) (lf 14027399313)) (node (lf 17248985273) (lf 135249997512726) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1597579) (lf 3473695) (lf 135254426697816) (lf 1597579)) (node (lf 8117414155484147122316) (lf 963862690173468712) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416524441) (lf 7895990175650529263644) (lf 12416524441) (lf 12416524441)) (node (lf 6510321741) (lf 891802896575283236) (lf 6510321741) (lf 6510321741))) (node (node (lf 84122371432581) (lf 3440973) (lf 1153030368606601272) (lf 84122371432581)) (node (lf 57727112224777) (lf 1008911880586788928) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620096901296) (lf 8265105202209998159902) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906709733) (lf 17180983304) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745222791) (lf 3473791) (lf 11745222791) (lf 11745222791)) (node (lf 6936768500368374268044) (lf 756683907336044560) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035269) (lf 864786791604420654) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407344877742) (lf 1153051256375050252) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118207768879251) (lf 783712101566103580) (lf 118207768879251) (lf 118207768879251)) (node (lf 64325524299797) (lf 6420241640352802766872) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726246480931749908) (lf 738675560435449868) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248919773) (lf 118758262374436) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 10000343173) (lf 3309867) (lf 6789149506826970382372) (lf 10000343173)) (node (lf 1351843) (lf 1008900880973979692) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 8265042150715703230492) (lf 1466539) (lf 1466539)) (node (lf 193520556802136) (lf 891820488761327684) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 11476770955) (lf 3440987) (lf 1153049061109858372) (lf 11476770955)) (node (lf 128104984289445) (lf 117660831105100) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681115941660810297348) (lf 7379562412976084877352) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 7969876220142187741192) (lf 7986864231) (lf 7986864231))) (node (node (lf 114910844559501) (lf 878307490117713936) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524510351) (lf 8264925050528321617936) (lf 97318524510351) (lf 97318524510351)) (node (lf 5167996939) (lf 7896071253637961613364) (lf 5167996939) (lf 5167996939)) (node (lf 1675403390463279188) (lf 8707836058382994440206) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 13745439023113) (lf 89620667334684) (lf 13745439023113) (lf 13745439023113)) (node (lf 6936804533563976614036) (lf 810731501447970840) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 972862741193359374) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 135251071254566) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 9002983975657512042532) (lf 4764852231)) (node (lf 99517413499013) (lf 1008901980485607470) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548469) (lf 7084324430306089467934) (lf 1548469) (lf 1548469)) (node (lf 1153045214430691536) (lf 1098997066737025112) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 95117487743115) (lf 3342691) (lf 9003074076237361938520) (lf 95117487743115)) (node (lf 7181017131) (lf 6198790635077291409424) (lf 7181017131) (lf 7181017131)) (node (lf 13490512007) (lf 7379481350381815316524) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 1153049057083326472) (lf 1908841) (lf 1908841))) (node (node (lf 46732801122323) (lf 756694357796782104) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751783085) (lf 963849490866470928) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730823) (lf 105558754033728) (lf 16040730823) (lf 16040730823)) (node (lf 2023667) (lf 8707601874500905631764) (lf 2023667) (lf 2023667))) (node (node (lf 101715094462613) (lf 810734798842003486) (lf 101715094462613) (lf 101715094462613)) (node (lf 16577454247) (lf 1008889885857841176) (lf 16577454247) (lf 16577454247)) (node (lf 53332287332425) (lf 1107970730417373204) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 118759604551736) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 135253218738246) (lf 77978150488493595035746308)) (node (lf 1286173) (lf 878296496611885096) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 6420241642551826022428) (lf 12953526425) (lf 12953526425)) (node (lf 1810643) (lf 14496784472) (lf 1810643) (lf 1810643))) (node (node (lf 40134926016521) (lf 3227975) (lf 1062968271127281752) (lf 40134926016521)) (node (lf 15503581351) (lf 900827140743299136) (lf 15503581351) (lf 15503581351)) (node (lf 1441187619047702584) (lf 864777995511398430) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 91268592222216) (lf 1990819) (lf 1990819))) (node (node (lf 9731956875) (lf 3252619) (lf 9731956875) (lf 9731956875)) (node (lf 130304007577771) (lf 6346391609265000529936) (lf 130304007577771) (lf 130304007577771)) (node (lf 12101460469257547055112) (lf 1008900880974053420) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315693613) (lf 8707601870102859120652) (lf 7315693613) (lf 7315693613))) (node (node (lf 810731505810817156) (lf 1008889885857701912) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466515) (lf 711652309108768792) (lf 1466515) (lf 1466515)) (node (lf 5839167571) (lf 738675560167014408) (lf 5839167571) (lf 5839167571)) (node (lf 17248887001) (lf 972891878788366358) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1089541) (lf 3195173) (lf 134155988795496) (lf 1089541)) (node (lf 1288063580369010710) (lf 783720904101576748) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 499739) (lf 810733699934355484) (lf 499739) (lf 499739)) (node (lf 6241755165) (lf 828753601303609382) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187435657) (lf 3391829) (lf 1153049060304551992) (lf 110511187435657)) (node (lf 10920940896786378424328) (lf 109956263641155) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 614467) (lf 774711499985092648) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 7969732104954111623176) (lf 16443613413) (lf 16443613413))) (node (node (lf 9346855575561) (lf 878285499884830736) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707709974640019669132) (lf 6641602564839673528336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668971721) (lf 900815588623450158) (lf 128107668971721) (lf 128107668971721)) (node (lf 202317522370664) (lf 91268994875406) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 10268893319) (lf 810733699330375708) (lf 10268893319) (lf 10268893319)) (node (lf 93091568025198314593337364) (lf 7895981166252251250712) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 114359612309516) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753864720572) (lf 135250937036836) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 11074117765) (lf 3506477) (lf 972874287541846052) (lf 11074117765)) (node (lf 1351717) (lf 878300895061114926) (lf 1351717) (lf 1351717)) (node (lf 4362575925) (lf 963856087936303132) (lf 4362575925) (lf 4362575925)) (node (lf 123710025179345) (lf 1044942876092203076) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1155085) (lf 3318163) (lf 1044949476047650886) (lf 1155085)) (node (lf 101716705222793) (lf 123158389325900) (lf 101716705222793) (lf 101716705222793)) (node (lf 1026930679425286276) (lf 8265006128515753967656) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798631) (lf 7969885227341442498568) (lf 7986798631) (lf 7986798631))) (node (node (lf 936845489248256140) (lf 107212048007184) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 131403519221927) (lf 810727103401459728) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551710789) (lf 7896107282434980642868) (lf 59928551710789) (lf 59928551710789)) (node (lf 13724904574675183108148) (lf 91269397528596) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 48929945346057) (lf 963856087936163868) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857884217955877012) (lf 864774696439644184) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 698140415546802196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260675) (lf 13288996934) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 1153051257985663012) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 864790088998453300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 7895981169550786134046) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 1108016360619688046) (lf 942183) (lf 942183))) (node (node (lf 95118293082253) (lf 3309929) (lf 1153055660864077932) (lf 95118293082253)) (node (lf 15772000427) (lf 7084234350616960499728) (lf 15772000427) (lf 15772000427)) (node (lf 14430036103) (lf 8264925065921484406828) (lf 14430036103) (lf 14430036103)) (node (lf 15638257833) (lf 81373255860236) (lf 15638257833) (lf 15638257833))) (node (node (lf 46732801155093) (lf 810737553325326360) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783057) (lf 8265105194513416765456) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040730767) (lf 1008911876090396736) (lf 16040730767) (lf 16040730767)) (node (lf 16577781975) (lf 8707836061681529323540) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094446217) (lf 878307491057238046) (lf 101715094446217) (lf 101715094446217)) (node (lf 1107989974287270038) (lf 6420178592157042720796) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12691760790363645214744) (lf 972862741730230294) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211535) (lf 134152767569976) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 15839395948) (lf 1335429)) (node (lf 10478164998020038606860) (lf 878300894658461736) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1515673) (lf 774704902915325980) (lf 1515673) (lf 1515673)) (node (lf 1827019) (lf 15973179502) (lf 1827019) (lf 1827019))) (node (node (lf 79791760605864921497911300) (lf 3375433) (lf 140753059053672) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 105558753935395) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197744817) (lf 900806792530427934) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852597349) (lf 108860778528776) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938927759) (lf 3449251) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915728511141) (lf 7379409277394614468624) (lf 103915728511141) (lf 103915728511141)) (node (lf 110514274869385) (lf 7084360467899201519662) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676909) (lf 7969876222341210996748) (lf 15906676909) (lf 15906676909))) (node (node (lf 17044108140563) (lf 878288799225069596) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339638579221) (lf 6346436649659320827928) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158341) (lf 891797947497889800) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153056760913527000) (lf 1153040261929697302) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 135255768875116) (lf 4630585349)) (node (lf 999886538786652302) (lf 864785697394393132) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11584834534455200006170) (lf 7379562406379015110684) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321431) (lf 1044926383417786406) (lf 15101321431) (lf 15101321431))) (node (node (lf 7379454313395251101828) (lf 3359063) (lf 7969885260326791331908) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 109964249694280) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 6641611585233067819048) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 6789149491433807593480) (lf 16443547813) (lf 16443547813))) (node (node (lf 149534722326536) (lf 878288798419763216) (lf 149534722326536) (lf 149534722326536)) (node (lf 34637770711055) (lf 7895981161854204739600) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443769540) (lf 963865983540887598) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986913395) (lf 13959806990) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532435) (lf 864776894858919964) (lf 118208171532435) (lf 118208171532435)) (node (lf 99517816152213) (lf 7379481339386699038744) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788998) (lf 1098963530625744908) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 25636552766) (lf 107763280150566) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 13221798021) (lf 3506479) (lf 8560118002699601379364) (lf 13221798021)) (node (lf 88255274414894044227608610) (lf 900827139535339566) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094074909) (lf 6420223629252828135454) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474265) (lf 140750642249755) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 24740957921293) (lf 3473761) (lf 1153055658313941062) (lf 24740957921293)) (node (lf 8560118009301034123428) (lf 117660831105108) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 56630687899719) (lf 8265042157312772997160) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257863) (lf 972891877848842248) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 1008895936393117712) (lf 10134659219) (lf 10134659219)) (node (lf 131403384971431) (lf 864770298393133072) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285601153092) (lf 1008905279020564532) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2007269) (lf 108861583835156) (lf 2007269) (lf 2007269))) (node (node (lf 48932092846101) (lf 1008892084880957468) (lf 48932092846101) (lf 48932092846101)) (node (lf 16577405107) (lf 900803493458673688) (lf 16577405107) (lf 16577405107)) (node (lf 9076798001593970114710) (lf 747682760227078164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 15839133804) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3473729) (lf 1153029267886997542) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 900827139937992756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 783713201681711134) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 81372987424776) (lf 1925349) (lf 1925349))) (node (node (lf 774698310208405636) (lf 3285391) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 8264825971336519286800) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 810742496564248620) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 91268860657676) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46732801122309) (lf 864774695835664408) (lf 46732801122309) (lf 46732801122309)) (node (lf 106114751733905) (lf 6420169582758764707864) (lf 106114751733905) (lf 106114751733905)) (node (lf 16040845455) (lf 1008916274136842312) (lf 16040845455) (lf 16040845455)) (node (lf 16577896633) (lf 101165136543766) (lf 16577896633) (lf 16577896633))) (node (node (lf 972861642219094152) (lf 86866519416862) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1515577) (lf 711654508132024348) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 1107970730551590934) (lf 14564384969) (lf 14564384969)) (node (lf 3408145) (lf 13960249412) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 2097360) (lf 1335431)) (node (lf 846763051944411276) (lf 900812289283219496) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416622745) (lf 6641611578635998052380) (lf 12416622745) (lf 12416622745)) (node (lf 1663131) (lf 2097307) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432583) (lf 3539273) (lf 140753998577782) (lf 84122371432583)) (node (lf 57728185999399) (lf 963875879145439267) (lf 57728185999399) (lf 57728185999399)) (node (lf 9445602264933595545776) (lf 963857187447865374) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693605) (lf 129751499767816) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671480971) (lf 3359103) (lf 10671480971) (lf 10671480971)) (node (lf 130304812916909) (lf 8264852992934283558928) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107668906183) (lf 7896017207143898185774) (lf 128107668906183) (lf 128107668906183)) (node (lf 909415) (lf 8707836057283482812428) (lf 909415) (lf 909415))) (node (node (lf 47830836371463) (lf 774704902311346204) (lf 47830836371463) (lf 47830836371463)) (node (lf 33538930286629) (lf 756688305382555672) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135043605) (lf 1098963530357309448) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153056760108089528) (lf 101166076067876) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 2483200005) (lf 3260711) (lf 17181818990) (lf 2483200005)) (node (lf 303139) (lf 963864884028997667) (lf 303139) (lf 303139)) (node (lf 1548443) (lf 8265006121918684200988) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 882806692436803640) (lf 14967038111) (lf 14967038111))) (node (node (lf 1138699) (lf 3277145) (lf 140751448604740) (lf 1138699)) (node (lf 101716168335497) (lf 1008916280780783688) (lf 101716168335497) (lf 101716168335497)) (node (lf 55531042086981) (lf 7084360464600666636328) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449944167) (lf 140749300629512) (lf 7449944167) (lf 7449944167))) (node (node (lf 114908697059465) (lf 783715955024183312) (lf 114908697059465) (lf 114908697059465)) (node (lf 11142328850567594852366) (lf 7379481334988652527632) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262142083443769480) (lf 8265105211006091182126) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16309182643) (lf 130851414065166) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429708439) (lf 900827138327379996) (lf 14429708439) (lf 14429708439)) (node (lf 134702591025301) (lf 8264925054926368129048) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 738675560569667598) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105537) (lf 127554489745446) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2617319431) (lf 3178809) (lf 8707745998485074772004) (lf 2617319431)) (node (lf 99517413531813) (lf 963865983540641827) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559197) (lf 756691604454309918) (lf 12953559197) (lf 12953559197)) (node (lf 1013431976714764496) (lf 140750776483867) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 42333143932933) (lf 3162467) (lf 1062977069367787624) (lf 42333143932933)) (node (lf 8560118009301034107016) (lf 1008923970718318659) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12027736542807803314182) (lf 1008898681950863400) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 9002983960264349253640) (lf 16577781959) (lf 16577781959))) (node (node (lf 7748434236364146507923) (lf 702645109250031640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651726) (lf 900799095412162576) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249124504285601103884) (lf 900825483691229248) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7986896983) (lf 129752305074196) (lf 7986896983) (lf 7986896983))) (node (node (lf 10330573028832560988180) (lf 878296495940796446) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16577405079) (lf 83568521478168) (lf 16577405079) (lf 16577405079)) (node (lf 48934106603545) (lf 972862741596012564) (lf 48934106603545) (lf 48934106603545)) (node (lf 3514795) (lf 2097328) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 1062950678941237304) (lf 13355901063)) (node (lf 10847144904496058220550) (lf 963869287243235380) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12953575599) (lf 7084360459103108497438) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 7305577260705321746440) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 59926403915789) (lf 6420169578360718196752) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 864785691555921964) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 13959790604) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626131) (lf 900827138058944536) (lf 99516339626131) (lf 99516339626131)) (node (lf 864788446912544912) (lf 702645109854011416) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1071978771065159822) (lf 123151745450060) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577798361) (lf 118757322850326) (lf 16577798361) (lf 16577798361))) (node (node (lf 972878684850651272) (lf 107212987596830) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953443865) (lf 6346436651858344083484) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709622395033) (lf 1441947) (lf 123709622395033) (lf 123709622395033)) (node (lf 3522833) (lf 134153572876356) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 286727) (lf 3277079) (lf 127556637229126) (lf 286727)) (node (lf 1302683) (lf 1008893184392585246) (lf 1302683) (lf 1302683)) (node (lf 12416622745) (lf 756690504942682140) (lf 12416622745) (lf 12416622745)) (node (lf 680011) (lf 13288824902) (lf 680011) (lf 680011))) (node (node (lf 40133315338247) (lf 3342661) (lf 118761215885400) (lf 40133315338247)) (node (lf 11342766215) (lf 1008913530995081268) (lf 11342766215) (lf 11342766215)) (node (lf 1581121) (lf 8264952079822667284510) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 936831194992132104) (lf 1925315) (lf 1925315))) (node (node (lf 9961448981879698046982) (lf 3309941) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11068532865973856010252) (lf 7895909104260166680592) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259970569) (lf 8265042159511796252716) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742797) (lf 134149814779916) (lf 7315742797) (lf 7315742797))) (node (node (lf 6641530511650192507012) (lf 107212584943640) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482931) (lf 6420178589958019465240) (lf 1482931) (lf 1482931)) (node (lf 15101206673) (lf 698139315229851656) (lf 15101206673) (lf 15101206673)) (node (lf 16443580633) (lf 17181098006) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1335443) (lf 3490079) (lf 17181638744) (lf 1335443)) (node (lf 1302559) (lf 1008898681950502947) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 8264925057125391384604) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 972867689868099620) (lf 6510321693) (lf 6510321693))) (node (node (lf 92919001325701) (lf 3457357) (lf 972891881070067768) (lf 92919001325701)) (node (lf 57728185999369) (lf 1008911876090257472) (lf 57728185999369) (lf 57728185999369)) (node (lf 1597507) (lf 6641602578033813061672) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 6125057697579801018376) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745353871) (lf 3506559) (lf 11745353871) (lf 11745353871)) (node (lf 8707709976289488486564) (lf 7895963147455695224848) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455598217) (lf 7896071250339426730030) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976937) (lf 81373390077966) (lf 7449976937) (lf 7449976937))) (node (node (lf 87421443301511) (lf 878297595318222876) (lf 87421443301511) (lf 87421443301511)) (node (lf 64324987297813) (lf 6641602569237720039448) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 96767426265100) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17248919741) (lf 127554355527716) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 11074084997) (lf 3375405) (lf 8560036937906308562980) (lf 11074084997)) (node (lf 1368227) (lf 1008913530458210348) (lf 1368227) (lf 1368227)) (node (lf 1466523) (lf 85767544733724) (lf 1466523) (lf 1466523)) (node (lf 193520556802136) (lf 114362363895876) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 13624254603) (lf 3473755) (lf 1153051260133146692) (lf 13624254603)) (node (lf 101716168319113) (lf 123151745384483) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681115943859833552900) (lf 864783492532666408) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 8707745983091911983112) (lf 7449927751) (lf 7449927751))) (node (node (lf 114910844559497) (lf 900809545336029200) (lf 114910844559497) (lf 114910844559497)) (node (lf 131403519221931) (lf 7084360451406527102992) (lf 131403519221931) (lf 131403519221931)) (node (lf 12175328511995280900106) (lf 8265006135112823734324) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1675403390463279156) (lf 8707908115977032499214) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 31337759301653) (lf 85767544659996) (lf 31337759301653) (lf 31337759301653)) (node (lf 9002857885867424759972) (lf 7896017195049270280216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 1044920335231418382) (lf 135804116164759) (lf 135804116164759)) (node (lf 3195139) (lf 17181229094) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3391803) (lf 1153040262869221412) (lf 2617434119)) (node (lf 125906229502117) (lf 1008913530592428078) (lf 125906229502117) (lf 125906229502117)) (node (lf 12684992669) (lf 7379472335485979164702) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 140751984590875) (lf 843877) (lf 843877))) (node (node (lf 95118293049483) (lf 3178857) (lf 1153051261475323992) (lf 95118293049483)) (node (lf 90068884478223274941366282) (lf 6346364587667236257808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023060679) (lf 783720898263105580) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047028777) (lf 9003074032256896827400) (lf 7047028777) (lf 7047028777))) (node (node (lf 29139004497941) (lf 878296495538143256) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524526737) (lf 1008885487811264528) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027382927) (lf 963875879145537600) (lf 14027382927) (lf 14027382927)) (node (lf 16577781975) (lf 1153011674492731412) (lf 16577781975) (lf 16577781975))) (node (node (lf 119307280507029) (lf 878300893987373086) (lf 119307280507029) (lf 119307280507029)) (node (lf 16577257623) (lf 8265105198911463276568) (lf 16577257623) (lf 16577257623)) (node (lf 53332287332377) (lf 10403102742) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293449) (lf 127555697705016) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3473689) (lf 17181491270) (lf 1106053)) (node (lf 10478020865789331144716) (lf 783718705078321192) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1581241) (lf 6641602571436743295004) (lf 1581241) (lf 1581241)) (node (lf 1810635) (lf 15570526312) (lf 1810635) (lf 1810635))) (node (node (lf 40134926082057) (lf 3260743) (lf 1071975470382039128) (lf 40134926082057)) (node (lf 127005338427527) (lf 105564055633984) (lf 127005338427527) (lf 127005338427527)) (node (lf 175926223028284) (lf 7896071241543333707806) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 11812274184) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 87420906365063) (lf 3277175) (lf 87420906365063) (lf 87420906365063)) (node (lf 95119232770189) (lf 6420178585559972954128) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101532535098123534344) (lf 963864884029325356) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7315497005) (lf 972874285931233292) (lf 7315497005) (lf 7315497005))) (node (node (lf 810733704834072708) (lf 1008913529116033048) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1990835) (lf 711652309645639704) (lf 1990835) (lf 1990835)) (node (lf 16309215443) (lf 747682759421771784) (lf 16309215443) (lf 16309215443)) (node (lf 17248886969) (lf 1044949472826425366) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 872488965) (lf 3227941) (lf 135255500439656) (lf 872488965)) (node (lf 1288063580369010702) (lf 878297596391964716) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 516139) (lf 810733700471226396) (lf 516139) (lf 516139)) (node (lf 1843421) (lf 882796796832153638) (lf 1843421) (lf 1843421))) (node (node (lf 110512261243017) (lf 3424597) (lf 1153051259327840312) (lf 110512261243017)) (node (lf 97318121824421) (lf 109964249628744) (lf 97318121824421) (lf 97318121824421)) (node (lf 680003) (lf 774711500521963560) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 8560027915313891016712) (lf 15906676933) (lf 15906676933))) (node (node (lf 1224988445433233416) (lf 734172510832263184) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8707709976289488437388) (lf 7084324422609508073488) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311039013001) (lf 7896107279136445759534) (lf 119311039013001) (lf 119311039013001)) (node (lf 24696963180) (lf 11812323342) (lf 24696963180) (lf 24696963180))) (node (node (lf 118207768879239) (lf 878300893853155356) (lf 118207768879239) (lf 118207768879239)) (node (lf 93091568025196665124454420) (lf 8264916047727113371672) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426915254295) (lf 972862741059141644) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753327849660) (lf 17181212708) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 140749300858916) (lf 13221601413)) (node (lf 29140078370853) (lf 864786790262095907) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575917) (lf 1008892084881096732) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490649) (lf 1071964473856475204) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 24740152582155) (lf 3375457) (lf 140751448621126) (lf 24740152582155)) (node (lf 128104984289417) (lf 117653516222499) (lf 128104984289417) (lf 128104984289417)) (node (lf 1026930679425286276) (lf 900812289551695912) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 8560181037701221892104) (lf 6912794663) (lf 6912794663))) (node (node (lf 936845489248256136) (lf 89619862028304) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015240155279) (lf 7896017190651223769104) (lf 105015240155279) (lf 105015240155279)) (node (lf 42336231399437) (lf 8265042163909842763828) (lf 42336231399437) (lf 42336231399437)) (node (lf 1675403389523623988) (lf 11812372500) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 48932092846103) (lf 963877533110681628) (lf 48932092846103) (lf 48932092846103)) (node (lf 9002857885867424645268) (lf 864774696976515096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 9932333076) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3285391) (lf 1704112) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 140749300875302) (lf 10134560903)) (node (lf 8412526040113757855906) (lf 878307492533633076) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592303) (lf 8264916051025648255006) (lf 4362592303) (lf 4362592303)) (node (lf 942187) (lf 5460866824533992112136) (lf 942187) (lf 942187))) (node (node (lf 95118293049477) (lf 3342697) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452171) (lf 7379382255796850196496) (lf 11745452171) (lf 11745452171)) (node (lf 15503777927) (lf 7084360466799689891884) (lf 15503777927) (lf 15503777927)) (node (lf 15638241481) (lf 6124985642184786214924) (lf 15638241481) (lf 15638241481))) (node (node (lf 29139004465157) (lf 810731500307120152) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751766697) (lf 5829873772398985314328) (lf 106114751766697) (lf 106114751766697)) (node (lf 13624729743) (lf 8265105220901695832128) (lf 13624729743) (lf 13624729743)) (node (lf 17249001717) (lf 8707908119275567382548) (lf 17249001717) (lf 17249001717))) (node (node (lf 119307280490633) (lf 900806791725080606) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107986675349635222) (lf 6641539521041959993372) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123709622509769) (lf 1044920335768289302) (lf 123709622509769) (lf 123709622509769)) (node (lf 3244303) (lf 135252279214136) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 15973613678) (lf 1597573)) (node (lf 85837127663780156267462668) (lf 864783498371137576) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288703129) (lf 774704903452196892) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 16375832692) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605869319544422404) (lf 3408201) (lf 140753327489132) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 105564055699520) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557171377) (lf 7896107270340352737310) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258181) (lf 13959757832) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671497359) (lf 3187075) (lf 10671497359) (lf 10671497359)) (node (lf 97318390243469) (lf 711647911062257680) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013063) (lf 7379508373079091216430) (lf 119311039013063) (lf 119311039013063)) (node (lf 130307833233580) (lf 8707745985290935238668) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 17044108140551) (lf 756694358065217564) (lf 17044108140551) (lf 17044108140551)) (node (lf 29140480991253) (lf 6641584554839210524696) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610181) (lf 972852292208517128) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153056760913526968) (lf 8707908120375079010326) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 17181802604) (lf 1409392645)) (node (lf 999903581552459926) (lf 878307491996762156) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564861) (lf 864776895462899740) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 108863463579718) (lf 1843423) (lf 1843423))) (node (node (lf 7379454317793297612932) (lf 3408215) (lf 972891881875374148) (lf 7379454317793297612932)) (node (lf 101716705222823) (lf 963880277192015939) (lf 101716705222823) (lf 101716705222823)) (node (lf 1728707) (lf 7084333443002902364200) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 8560036922513145774088) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316511015053) (lf 756694357259911184) (lf 97316511015053) (lf 97316511015053)) (node (lf 61026049777679) (lf 8264916043329066860560) (lf 61026049777679) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 1008901980485681198) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13651122103080490516530) (lf 118756785979406) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 14429642899) (lf 878307490923020316) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 783709903146827800) (lf 103916265447589) (lf 103916265447589)) (node (lf 12617969311018801217558) (lf 1107970729880502284) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 25636487230) (lf 108862791794726) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 1105927) (lf 3391797) (lf 9002839860469435924516) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 95668450983982) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094009373) (lf 6641584558137745408030) (lf 4094009373) (lf 4094009373)) (node (lf 141302345474257) (lf 972886381565771846) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 42333143965709) (lf 3490145) (lf 1062968273274765400) (lf 42333143965709)) (node (lf 8560081976655523119240) (lf 123156241842260) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 47833655336967) (lf 92364614500392) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638257831) (lf 1044949471886901256) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 1008885487811190800) (lf 12013707411) (lf 12013707411)) (node (lf 7010555477762724118670) (lf 864770298930003984) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249052438445024641036) (lf 963869282075836468) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2007221) (lf 13959856148) (lf 2007221) (lf 2007221))) (node (node (lf 48932092846089) (lf 1008913529384468508) (lf 48932092846089) (lf 48932092846089)) (node (lf 12819308711) (lf 900803493995544600) (lf 12819308711) (lf 12819308711)) (node (lf 1777753) (lf 96767426330644) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 15973351534) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 1153040263003439142) (lf 11208351879)) (node (lf 1368103) (lf 107214463926324) (lf 1368103) (lf 1368103)) (node (lf 516143) (lf 783713202218582046) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 6051198663690790535176) (lf 1990885) (lf 1990885))) (node (node (lf 774704907479523466) (lf 3375473) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 24741897609229) (lf 5829873768000938803216) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964805) (lf 7896017206044386557996) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 11812306956) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840614172431630340) (lf 878307490654584856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7084346957107568115856) (lf 6641530511643681980440) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1071978771065159878) (lf 1008916274136907848) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17249001705) (lf 107762206408726) (lf 17249001705) (lf 17249001705))) (node (node (lf 972878684850667668) (lf 107212987531294) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953542185) (lf 711654508668895260) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441666201) (lf 11007123492) (lf 119311441666201) (lf 119311441666201)) (node (lf 3440913) (lf 118760409858116) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 127557845188696) (lf 1597575)) (node (lf 990878240020267148) (lf 900827139132686376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288604825) (lf 7084333436405832597532) (lf 106115288604825) (lf 106115288604825)) (node (lf 999920077649821850) (lf 747687708499165220) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 110510650499207) (lf 3293515) (lf 936856486981173304) (lf 110510650499207)) (node (lf 57727112241161) (lf 963875879145463872) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231151800) (lf 1008893184392658974) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 130851011411976) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745222795) (lf 3383707) (lf 11745222795) (lf 11745222795)) (node (lf 130304007577741) (lf 6346436645261274316816) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502125705) (lf 8264952088618760306734) (lf 119310502125705) (lf 119310502125705)) (node (lf 909359) (lf 9002983962463372509196) (lf 909359) (lf 909359))) (node (node (lf 10256777027746147745798) (lf 878296495806578716) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 31339638464533) (lf 756688305919426584) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 1107970729612066824) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153055660596461752) (lf 107763145932836) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 135256305746036) (lf 4630683653)) (node (lf 319523) (lf 963877534184423468) (lf 319523) (lf 319523)) (node (lf 1564851) (lf 900805692481929244) (lf 1564851) (lf 1564851)) (node (lf 1826975) (lf 972878684984377400) (lf 1826975) (lf 1826975))) (node (node (lf 1006739467) (lf 3293529) (lf 8707836088069808390212) (lf 1006739467)) (node (lf 128104447402121) (lf 5637767235) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734412128261) (lf 7379508369780556333096) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986815079) (lf 8560117987306438590472) (lf 7986815079) (lf 7986815079))) (node (node (lf 114910844559503) (lf 878297594512916496) (lf 114910844559503) (lf 114910844559503)) (node (lf 11142328850567594819598) (lf 783705505100316688) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560262142083443753096) (lf 7379562419573154644020) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1108019665060905138) (lf 135249460641806) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 14429642887) (lf 89620667269148) (lf 14429642887) (lf 14429642887)) (node (lf 103915996881045) (lf 7084360455804573614104) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881991) (lf 96767426281486) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248821441) (lf 129753513033766) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764803079) (lf 3211577) (lf 1153029267752779812) (lf 4764803079)) (node (lf 95119098552453) (lf 963877534318641198) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581245) (lf 8264898036627138740254) (lf 1581245) (lf 1581245)) (node (lf 1153045214564942040) (lf 17181573275) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42334217674757) (lf 3195235) (lf 140753327751276) (lf 42334217674757)) (node (lf 1400875) (lf 1008923977362178134) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 8265105207707556298792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 9076770936559321677832) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 878287699444989976) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715618958) (lf 900799095949033488) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027415751) (lf 900825484228100160) (lf 14027415751) (lf 14027415751)) (node (lf 7986798679) (lf 134150351650836) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330573028832560988168) (lf 783715955963707422) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12013854871) (lf 963853888912982040) (lf 12013854871) (lf 12013854871)) (node (lf 53332287348809) (lf 1044920335634071572) (lf 53332287348809) (lf 53332287348809)) (node (lf 3547567) (lf 107764488110136) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 140749837828152) (lf 13356032135)) (node (lf 10847144907794593103878) (lf 963869282075697204) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575583) (lf 7379508364282998194206) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 8559955857719852957704) (lf 1990887) (lf 1990887))) (node (node (lf 17043571204107) (lf 3539315) (lf 17043571204107) (lf 17043571204107)) (node (lf 11068316684945203691532) (lf 6641530507245635469328) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933166964745) (lf 864785692092792876) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 118756651761676) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321931657349) (lf 83567984533528) (lf 86321931657349) (lf 86321931657349)) (node (lf 864788446912512144) (lf 702645110390882328) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1071978771065127054) (lf 1008923970718318668) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16577798329) (lf 127553416003606) (lf 16577798329) (lf 16577798329))) (node (node (lf 1269787) (lf 963857187447529502) (lf 1269787) (lf 1269787)) (node (lf 1405154423310975000) (lf 6420223628153316507676) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101272217) (lf 12349300792) (lf 15101272217) (lf 15101272217)) (node (lf 3178773) (lf 135253084520516) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 548871) (lf 3375385) (lf 129755660517446) (lf 548871)) (node (lf 1269907) (lf 1008913529518686238) (lf 1269907) (lf 1269907)) (node (lf 1515701) (lf 7895963154052764991516) (lf 1515701) (lf 1515701)) (node (lf 1558296054108602394) (lf 1704091) (lf 1558296054108602394) (lf 1558296054108602394))) (node (node (lf 22541666230281) (lf 3162439) (lf 127557308907624) (lf 22541666230281)) (node (lf 15503532199) (lf 900825483422728227) (lf 15503532199) (lf 15503532199)) (node (lf 1441187619047702584) (lf 7379562407478526738462) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 1153003977105915912) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365067) (lf 3342709) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390292645) (lf 8264843985735028801552) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745161) (lf 94563637755948) (lf 57730333745161) (lf 57730333745161)) (node (lf 59930564993069) (lf 135249326424076) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 702645114753925252) (lf 963853888912908312) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12148170899) (lf 6641539518842936737816) (lf 12148170899) (lf 12148170899)) (node (lf 123159329702032) (lf 698140414741495816) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443580601) (lf 140749300744214) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1597587) (lf 3522847) (lf 129757942218856) (lf 1597587)) (node (lf 34636696838159) (lf 1008898686447255592) (lf 34636696838159) (lf 34636696838159)) (node (lf 499763) (lf 7084360458003596869660) (lf 499763) (lf 499763)) (node (lf 6241820749) (lf 1044925283906158628) (lf 6241820749) (lf 6241820749))) (node (node (lf 110511187370117) (lf 3539277) (lf 140751448506424) (lf 110511187370117)) (node (lf 10920940896786378440740) (lf 1008913531800387648) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 565315) (lf 7084324435803647606824) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 792723703497785352) (lf 15638241477) (lf 15638241477))) (node (node (lf 6420178585566483398790) (lf 3539327) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707655931444491223180) (lf 8264898028930557345808) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119310502109321) (lf 8265006131814288850990) (lf 119310502109321) (lf 119310502109321)) (node (lf 202317522370664) (lf 82472901722126) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 10671562903) (lf 810733698323603484) (lf 10671562903) (lf 10671562903)) (node (lf 93089501971846011145191444) (lf 7084324427007554584600) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 828747552983023628) (lf 1761367) (lf 1761367)) (node (lf 140753864851676) (lf 130852890460196) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 13221568645) (lf 3391789) (lf 1153012775078117412) (lf 13221568645)) (node (lf 1400995) (lf 810743593928343587) (lf 1400995) (lf 1400995)) (node (lf 855787295240175770) (lf 963856087936237596) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 23623114844) (lf 972885277557686299) (lf 23623114844) (lf 23623114844))) (node (node (lf 11476787339) (lf 3490139) (lf 1153055658179723332) (lf 11476787339)) (node (lf 128105521160357) (lf 123156241842252) (lf 128105521160357) (lf 128105521160357)) (node (lf 125357748953282) (lf 864783493069537320) (lf 125357748953282) (lf 125357748953282)) (node (lf 7449927719) (lf 1153029265873731592) (lf 7449927719) (lf 7449927719))) (node (node (lf 792713258540826760) (lf 900827137522073616) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015240155303) (lf 7379508356586416799760) (lf 105015240155303) (lf 105015240155303)) (node (lf 1925323) (lf 900818886621462580) (lf 1925323) (lf 1925323)) (node (lf 1675403390463148084) (lf 82473304375316) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 48929945346069) (lf 107212853379100) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002857885867424759956) (lf 8264952076524132401176) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 1071941932995690510) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 12349472824) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3473723) (lf 8707908128071660404772) (lf 4764917767)) (node (lf 125905692565637) (lf 864790088797028387) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548461) (lf 774706002426953758) (lf 1548461) (lf 1548461)) (node (lf 942181) (lf 1071984265065775208) (lf 942181) (lf 942181))) (node (node (lf 86321394720901) (lf 3211625) (lf 1153055659521900632) (lf 86321394720901)) (node (lf 11745468587) (lf 6420151563962208682000) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497927) (lf 783720898799976492) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282128667113555558440) (lf 1153055654153191432) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46731190542357) (lf 783709901133471768) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783081) (lf 963849490866536464) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040845521) (lf 1008911876090331200) (lf 16040845521) (lf 16040845521)) (node (lf 2023655) (lf 140749300727828) (lf 2023655) (lf 2023655))) (node (node (lf 101715094462601) (lf 864780749256523806) (lf 101715094462601) (lf 101715094462601)) (node (lf 855785096216887446) (lf 6198817663272125448220) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 48933972287513) (lf 738675561106538518) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326217) (lf 129754720993336) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 14497218648) (lf 1138821)) (node (lf 10478164980977407000588) (lf 878297596123529256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12416524441) (lf 7084324429206577840156) (lf 12416524441) (lf 12416524441)) (node (lf 1810587) (lf 15838961772) (lf 1810587) (lf 1810587))) (node (node (lf 79790579942186610048679940) (lf 3293511) (lf 1098997068146311256) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 105558217089088) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 175926223028280) (lf 8265006123018195828766) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876069) (lf 101164197019656) (lf 1876069) (lf 1876069))) (node (node (lf 96216999387271) (lf 3309943) (lf 96216999387271) (lf 96216999387271)) (node (lf 130303739125925) (lf 6641539514444890226704) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 1008900880974118956) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429720636300764741676) (lf 140749300662284) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 810733705035423876) (lf 734173611149213724) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1482805) (lf 7895918115857467949080) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 828747552714588168) (lf 14430134419) (lf 14430134419)) (node (lf 17248755897) (lf 140751448227862) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 17181769832) (lf 1409359877)) (node (lf 10551816850382935736334) (lf 810742501865848876) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516123) (lf 7896017197248293535772) (lf 516123) (lf 516123)) (node (lf 15101304989) (lf 891803996086911014) (lf 15101304989) (lf 15101304989))) (node (node (lf 6198790635083801870468) (lf 3473749) (lf 1153055657374416952) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 109962102210632) (lf 101716168335525) (lf 101716168335525)) (node (lf 1614019) (lf 7895981175048344272936) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 8707601867903835865096) (lf 15906676901) (lf 15906676901))) (node (node (lf 149534722342924) (lf 734173610343907344) (lf 149534722342924) (lf 149534722342924)) (node (lf 1433647) (lf 7379472327789397770256) (lf 1433647) (lf 1433647)) (node (lf 128107132035209) (lf 8265042160611307880494) (lf 128107132035209) (lf 128107132035209)) (node (lf 24696963176) (lf 107761669537806) (lf 24696963176) (lf 24696963176))) (node (node (lf 14429659287) (lf 864776894657355804) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025198314593222676) (lf 6641611576436974796824) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426781003799) (lf 1044920335097200652) (lf 65426781003799) (lf 65426781003799)) (node (lf 134156258083004) (lf 11812519974) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 11074183301) (lf 3408175) (lf 7231952429390097743908) (lf 11074183301)) (node (lf 29140078338053) (lf 864786796906020910) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362575901) (lf 8265105201110486532124) (lf 4362575901) (lf 4362575901)) (node (lf 141302345490641) (lf 1098986071620747332) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 24740957888523) (lf 3408225) (lf 8707836089169320017990) (lf 24740957888523)) (node (lf 128105521160329) (lf 117658683621460) (lf 128105521160329) (lf 128105521160329)) (node (lf 125357547602052) (lf 900812290088566824) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040927463) (lf 9002902895471056437256) (lf 16040927463) (lf 16040927463))) (node (node (lf 936845489248239752) (lf 107212048072720) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 131404458762415) (lf 8264952072126085890064) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928551710733) (lf 98961684267060) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007283) (lf 101165002326036) (lf 2007283) (lf 2007283))) (node (node (lf 31337759285257) (lf 1008892084880695324) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416606375) (lf 7896071238244798824472) (lf 12416606375) (lf 12416606375)) (node (lf 9076770979996205891734) (lf 10403086356) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293443) (lf 14496956504) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 8560118003799113007142) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 900818892459933748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 6641611579735509680158) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 76974940848136) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6346382602072256233604) (lf 3195245) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15772016811) (lf 684626313297985552) (lf 15772016811) (lf 15772016811)) (node (lf 127008023044231) (lf 7379508371979579588652) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241449) (lf 1153002877862707212) (lf 15638241449) (lf 15638241449))) (node (node (lf 46731190509573) (lf 878300893584719896) (lf 46731190509573) (lf 46731190509573)) (node (lf 97318390276241) (lf 6198808653873847435288) (lf 97318390276241) (lf 97318390276241)) (node (lf 14966907023) (lf 109956800544840) (lf 14966907023) (lf 14966907023)) (node (lf 16577896681) (lf 1153055654958497812) (lf 16577896681) (lf 16577896681))) (node (node (lf 119309428007049) (lf 900827138461597726) (lf 119309428007049) (lf 119309428007049)) (node (lf 1107989974287171734) (lf 7084261378811794538524) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15101272279) (lf 1071941933532561430) (lf 15101272279) (lf 15101272279)) (node (lf 3326223) (lf 17181376568) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 16376266868) (lf 1138823)) (node (lf 103914386137229) (lf 878307491728326696) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526453) (lf 7895981168451274506268) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 16509747227) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869320014209030) (lf 3424585) (lf 140753461706862) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 105558753960000) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197695665) (lf 8265042151815214858270) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258149) (lf 118756383326216) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745239183) (lf 3219847) (lf 11745239183) (lf 11745239183)) (node (lf 130304007577765) (lf 711647911599128592) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035271) (lf 810743595539005486) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 972891878117277708) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 878294296783290396) (lf 47830836387863) (lf 47830836387863)) (node (lf 64324987412517) (lf 7084306412609045069848) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 972862740790706184) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153056760913395896) (lf 91270471270436) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 134156391448686) (lf 2483134469)) (node (lf 999903581552459918) (lf 94568939356204) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548467) (lf 864776895999770652) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 118759068229720) (lf 15101321375) (lf 15101321375))) (node (node (lf 7379454317793767399558) (lf 3424599) (lf 1044949475913433156) (lf 7379454317793767399558)) (node (lf 97318121824393) (lf 963880284506996808) (lf 97318121824393) (lf 97318121824393)) (node (lf 1613893) (lf 7895990182247599030312) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 1153012773199069192) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114908697059469) (lf 878296495001272336) (lf 114908697059469) (lf 114908697059469)) (node (lf 11142112669538808283150) (lf 6641611572038928285712) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560226109437932765320) (lf 963865983540953134) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443662547) (lf 127552879132686) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671546503) (lf 900809546141335580) (lf 10671546503) (lf 10671546503)) (node (lf 101716973625493) (lf 783709903683698712) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 698139315632504846) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 210014640652350) (lf 13960003622) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 1153022670682914852) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 107214061273134) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 7084306415907579953182) (lf 12953559221) (lf 12953559221)) (node (lf 141302345441489) (lf 1044943975603830854) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 42334217707533) (lf 3514795) (lf 1098997070293794904) (lf 42334217707533)) (node (lf 8560118005452542083208) (lf 123151745450051) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12027736550504451858498) (lf 1008898681950797864) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911047) (lf 8560262102494514708488) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161191059) (lf 1008913528579162128) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 7896071233846752313360) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124496039062568972) (lf 1008905279020630068) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16443547829) (lf 118757188632596) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330428896601853558792) (lf 756694358199435294) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416508055) (lf 7896107267041817853976) (lf 12416508055) (lf 12416508055)) (node (lf 53332287348821) (lf 828747553519894548) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 16376004724) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 1153049059096592422) (lf 13355835527)) (node (lf 10846892702916925472774) (lf 98966985932852) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 516127) (lf 7895990176750040891422) (lf 516127) (lf 516127)) (node (lf 1876163) (lf 6789068426640514777096) (lf 1876163) (lf 1876163))) (node (node (lf 774704907278172292) (lf 3408241) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926403964965) (lf 6198808649475800924176) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259987013) (lf 8264952087519248678956) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742795) (lf 101164465455116) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321931657363) (lf 900809545872900120) (lf 86321931657363) (lf 86321931657363)) (node (lf 864788446912544936) (lf 7084252369413516525592) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 999913480043151502) (lf 8265105225299742343240) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17249001689) (lf 108861718052886) (lf 17249001689) (lf 17249001689))) (node (node (lf 7969822186296669536392) (lf 89620801552414) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953542169) (lf 7895918118056491204636) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564384921) (lf 11141341222) (lf 14564384921) (lf 14564384921)) (node (lf 3457297) (lf 127556503011396) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 129756868477016) (lf 1204363)) (node (lf 990895282651873428) (lf 92369916100648) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953526441) (lf 783712102170083356) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 828752501791981604) (lf 1810525) (lf 1810525))) (node (node (lf 92919001325703) (lf 3375437) (lf 7969876246530466807864) (lf 92919001325703)) (node (lf 31338833158153) (lf 963877535526600768) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620231151792) (lf 963857187447930910) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564517) (lf 134149546344456) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911367) (lf 3408255) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304812884133) (lf 6420223621556246741008) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147913) (lf 7379562416274619760686) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943791) (lf 1153040261258608652) (lf 16040943791) (lf 16040943791))) (node (node (lf 87421443301523) (lf 783712100156727324) (lf 87421443301523) (lf 87421443301523)) (node (lf 64325255864357) (lf 7895963151853741735960) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 140747891343368) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248985325) (lf 108862657576996) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 17181868148) (lf 4630814725)) (node (lf 352291) (lf 1008900880973791267) (lf 352291) (lf 352291)) (node (lf 1564843) (lf 900805693018800156) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 1044936279022436408) (lf 1843297) (lf 1843297))) (node (node (lf 5033287691) (lf 3359067) (lf 9002983993249698086980) (lf 5033287691)) (node (lf 101716705222821) (lf 13086916684) (lf 101716705222821) (lf 101716705222821)) (node (lf 55530505150469) (lf 810740297004122152) (lf 55530505150469) (lf 55530505150469)) (node (lf 7047274567) (lf 1153022668803866632) (lf 7047274567) (lf 7047274567))) (node (node (lf 97316510998665) (lf 810737552788455440) (lf 97316510998665) (lf 97316510998665)) (node (lf 91277957943849737030778894) (lf 783705505637187600) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1663051) (lf 864790089602433076) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 17181032462) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 85767007789084) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859460757) (lf 7379508360984463310872) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415303) (lf 828747553117241358) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248821441) (lf 130853024677926) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1543626759) (lf 3277113) (lf 1153030367264423972) (lf 1543626759)) (node (lf 99517145063557) (lf 1008901980485435427) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685058221) (lf 6420241643651337650206) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 1044953871208480856) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42334217805837) (lf 3260771) (lf 140753864622196) (lf 42334217805837)) (node (lf 3154485291) (lf 5756068777307456864272) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504384708614) (lf 6641611587432091074604) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 1153040260990173192) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004465171) (lf 711652308504789016) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959233624260750) (lf 8265042144118633463824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027415695) (lf 7896107289032050409536) (lf 14027415695) (lf 14027415695)) (node (lf 1684411689229664342) (lf 135249863294996) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 10330573028832560971784) (lf 878297595452440606) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16577355943) (lf 1008889885857775640) (lf 16577355943) (lf 16577355943)) (node (lf 53332287348761) (lf 1071941933398343700) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 108863999754296) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3227973) (lf 891820490170613828) (lf 1122313)) (node (lf 11745435815) (lf 963877534721294388) (lf 11745435815) (lf 11745435815)) (node (lf 1564847) (lf 810734799445983262) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 8707529810309797806088) (lf 1892547) (lf 1892547))) (node (node (lf 17043571204103) (lf 3178869) (lf 17043571204103) (lf 17043571204103)) (node (lf 11068532865973856059428) (lf 7084252365015470014480) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259986953) (lf 7896071249239915102252) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 127552744914956) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339658901) (lf 107212584878104) (lf 99516339658901) (lf 99516339658901)) (node (lf 864788446778294416) (lf 7895909108658213191704) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1071978770662473870) (lf 1008923970718318676) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17248985321) (lf 129752439291926) (lf 17248985321) (lf 17248985321))) (node (node (lf 237595) (lf 963857187447791646) (lf 237595) (lf 237595)) (node (lf 1405158271937216536) (lf 6641584557038233780252) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 14564270233) (lf 13153894427) (lf 14564270233) (lf 14564270233)) (node (lf 3277077) (lf 17181474884) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p33736 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47a62e084f0a3cf00340df519b847a0a6413c919b01294796360806504f520164798804859f0b3c29880b6879b16147bc43c9879a10dc1e451e38c7213842e451e1835218ec2e651df8c6a197a8eec1cf03aa3d5a8edd1db23ba3e9414f8fe4a3bb0a8c1528f9aa3b73a6474782a11d1147667398e9f074a3a228ebc243009609aa8eac46f1e61474e0a98184909323ec42451d18d7e1b9a8e7c6fb0e45473606080eea397046c01451c98e2e15d28e3c47f07cd47160a981bea217442c19d51c381ae3122893c86b11d9211e89388468f871f0c4724255847600dc17d8254a383054c0c551bf8182049a8dec0c101e5449e48c891e8cc70814893861c8ab711ec2ad46618cc6182433051bb924e21a6219887910d108de24182368443080c11051b9883e12628dbc6370cb546d606080f0a3671d0c4738901922e24028d8c24705d200a28d7c47b0931221e3ef87c38f86221c26d51ad80361a328d5c6cd09b712a426d51a9869e1c8a8d3c4a900d213723a5c74b234b20bc481c8f31205468e1c28446a34307a4793519f80a2061a8cec2450db21a328cdd1130fbd16ee0ac85bb0b2120ae4159199922e1f828cbd11311c9465644389150fbd464e1738354915b244c4565191895e149c8c7c047099946360058829122a1f028c5c23b229609628bcc46d0911130625384c0a2ef12a426b515d922a221a8a2cf991fa20a5c7d7513b8476095288cc06d01613ed603e85769ef318d432d47378e6e187279bc39d0d2e00ec12b4f358d2a1404373483587fa20d448a885a81f3054c0c340f581ea003c07c4f3389024462798cf290c893cbe3238f29891a180e46a88d710e908d610282348ab70b9c1b1835a8aaf155c301855a894718842f18640894316dc0c7c7d7104106260c48011031d0b1612180450d660ee416282708173128c21a84a0816f02e400680b69e4f01b405b4f2580a213223e3c7e10f8b002c3e387c491d3191c42fc7b5101743f446647cd86c644ea35cc8d10ae3244c40540858d4e131a041c6a905661bca003d15f0fc5001602c805b00ba015c09480850102020c0038f311eee3f2c7da80550692462480285710d721f341eb83e107ba3f7c702800500020df41bc848505e611641ff844710ba0c1c3e38f9f105620ce34b82548f9b01548c49005000a000415682b51f3e20cc7ef457180aa46248028245000a00041eb828f1fbe0ab41f28f9f20161a5c35e87cc800f016402b80071ef21594793400780ba015c003885f1e6615c480a485f800e015c2b285631e75001e0418081010a04a402d805700aa001400080071f9a3ccc7db8349048a1b7c8c4828f20220f5c15686bb1fc23e84419c6970f9b1b9c47388e90f8e1f34415885f04aa0ffc179848506f5001e0418081010a016c02b805522ba001c8bb88332312159479b483386923cdc28b82b922f2460a003d15d0106021402d805722ee1b8c25880550dbe0f5c1f285651b72001c278855d0ac217042e1861d0f361e843cc4007848a14542878f351e5e20cc8a280071e52154479282ad1e72013c18b86af04dd462612286d505720a3a8c3c75f0cce1b9a8c2c38d088d460e25885170da613c28c0c38507d145fe028818aa2fb45ac42e517b88c6119c13948bb8f9a22ec2f55179835e2e628bbc5651e55457602e805722b945d6257824300a600a28b9c6ad098d45be8b786e68fa31f4448251718aba15842e1861c9b8f371c30e516fa2d6239a265c6b500a6132a8b6c8cb110545ae48b882aa2d3055422348338d761a540028001228a1b9c06b88ed04aa1f563ea88328193082406440078b2e001a8b3c3470682111a003c00700021a5435d86e72286130a8afc8f311751f7641386470fba236240ed15f1039459638b835aa2c7233432351618d5e1c5287bc62f21ed457e48e88cc8ae315ac2b89000a2bb3f3479685651f9508de31e8205024a08da8adc45b093d451635d9144a2b31a5434c8730a29b080c8a6515782ea455644087ff91e61ffa478c90b11e121663ee8858a2a7245c43e48b3923a22ca8a8c7f9119d450648c8846916f08148a047d78fae22da8a7c2032281453622d8220a297220c4658830a29317ac43e89171171451e42b8913102d45063189140a28b001c000869509821b9c8a1c87d122e239a8a0c46904413a9e0438ea6a2730d9c89c513f92361cb289ec2e706ad246e48d891d11e923e639687d98fb223e289dc459093144e620e8498a26f105487d513587e244ce221835ea263091c1248446a25f0b9c194512d81f60d7a895c2971f5544a63ec87f7025d205643787f9923220523edc7db0ff1449e0ac8234a24b0eac437885592322152891c4b3096a1872890c58b0b6d447e1c2911d85ce117c223511b88c205fc10f5119840a069c11a51178d62133288ac8292227245441a5111a1f2123a887c1011e594436493848910ef1f7443b48db8f86236c337510b8f6a248c428c8fb10a1213648e884ca213054c0145107840a08da882c20108de1234116910390da440648e881ca1ff2494412c8d7104943f648e891aa1f7115c24c50f99236247443650f788ca088287ac44f03fe123406988750426206e3ed881aa1e707fc06982130fe704bc248c81512321fca10fc203043d123e2488425091d43c60ff8625089e0842877c20108de08aa876c5470ae9) (ReplayFast.packedGroup 6 0x19c26e52958e66463c3af88c511014a4e205849886230c44942c6ff250910ce4248432a523191442188cea2ff054c8bf528f870a0f0a946c2ef0d194a2e30886170af54a2630a861b0aed418e3cf9062a50f17fc057528581860bc2941c47d093d4a0624b837ea4ff18b43d3527d8ff243c293dc867102549e68ae917aa3f71afc26d869523f549de34a86e6a4eb1a4c37352738d3a130a3f7c7ef11d91f263e48102a4bb011c92e527188b6087a937c47d04611fb615e806f01651f263f687c8a4db0adc0378918a4d718dc119526180e223ea92ec6a7099944d623f9134a49318f4119523f802248c291ac6a30de548c60368912a40b1b5c27851f382a6244a8f8c6110c2e15da8cdc0e1005143ce31b91069073040c41c8278923b3de431a926492330d2c36c828e922b1ffc0054913837e1204486c63d220d23f636f84f091f71b4c2784801838e2002479d123247d238e15a924891c3016c8cd48df89fe47c246bc45521e5235602d9230919701ac93048c989f648d2332c0650cc9231e25491f2906708ec419421183fe0842116c2010459094e11d825284b308ec12c42578476095a109c1ff042508560ff8214841b07fc106420f83fe083a262c4a7098908be100822e845708041154229840208a213ec23d04f909de11e827684f308f413c44df8952137a43cc50124b9209e43c8826902321e440847fb90f21fea432c8d710c921ae46b88d4901f235c40747d390d61f4a430c86b10c11fbe43587ee8fcf21ac3f34545919615123e7c8cb0f9d223e465888e914b23ec452489991f62262420c8fb10811fde47d87f6912f244c44b48579226215a421c91910851f2e48c87ca914324644504867923a219a462c8f312191f0648a87c08e6b23f439a466f91c619ba461c8e10cdd230646f866e8c0f232430348bf9186181a44ec8c50c0d219e45f860690cb231c30348439182181a2a2c89d0a8910ce43384328f97219421942e590860b92005c7cb00151f263e4800a8f831f0400547cf8f9e002a3e9c7d300150c2e031830aa3d701ec8f542cf83de0b3a8d5c06924090f8e27e83e284ab1a6c12a45bb896a16ea8bdc06923553cde1508f369e4b12bc79247cd88f61f328b9c24322f543de2579172810b12bc04240838daa020a36dc20321ed056e103815a85e3091c178428f848a0a3a10dc20304350876101821c8447080c1114273848609ca138c24304e109b6121826c84df090c13744c9895e1322267c4af099d13c625884f08b2312d42c8426b848609aa119c205046508e610282388463081411844c7895e131a2e3c6db0b8d031e12380c6a31301d48c444cb895e132a934c443087e0fa226bc6bf095247ec26b4f27856e04e47935267833e00a28a1c501228509ee360823d232e09ea196c06f048a0adc1a4828e864f0c9c21c832ca4cb18342bd526382ba07d2930c2cb027202ba8fbc50123ed497e09c91fea4bb00f48fb525b830a007c07743ef8a3a12c42df83eea4b318243068576a23f11fc88f5257871e062a92ac8cf0c8520fe435883ea4a70f3c2235251808e149c8f250ed8df643b23e1c6bf0f85450e01e8f35228647da485c29b1215465e8cb86e6a49f1f14444524d8c2e174a925c32f02054926122828f079e459a923c59d248b233c455c919115547de253869523ed490e02d86e7224e48e2920c815090d137625484dca47f1cdc30e81590b21461e35e91868987129c261523d847a09ea063c6ff018d221e35f8886812704ac049523b8d7e136a8c3c8ed1222461a91cc02f03a2025291bc11d005113762d584dca46b1a4c8e85127a24e1f9a915d199012947a60f5922a922f01ec8f4456f8ade18722e3c4b100f6171c27848ef859a1bca004c009020515f648b88ee8af315e4309857ca4671a742cd8748a4630a64917c83501311fa648a87e8a45b07b4915c0430169218e48e8863086548a60a881c70b2e00f40ba522783a216642f55223a4460242912c6a3012d488e3f3886b1122136625484d8a443118c1e1487d894e21f290fc1ed121f010c05848bd8ed20fb245cc1e1016921f62cb803d0bd622e445e8917119621f448784c30cce1d7a90ec7d10e91486e3b485ce899b12bc266488b82061fb444552198c2e184c2e4521390fa245c0349212900300f42cb81510986067443d8669922a2002332c6690cca09ea04cc23d0131485e0a8819ca3d31b4c258851b23d146261a49188a3fb19fc34080288d8b47f4447430b8d8a136a063c3430616031c17848dd8c5a0f321f1c05d24050f7e1ef83e3088d220e48b88dd0cdd1f463e88882921324544845215a3320242909c8892355484600f80f681331b2c13d40978df61c52000c09700020262907c4a70066130a906c7f9103d482e17784468e03151c3805199a33221f2904c2170319481e019918ea40b08f4366827aa40712a436485a909b948061a59188a3ff07bc16580b692170e8441a890a86130c641848446a3fb232c41e46918d221b9a8fdc6e723f34574472518f894e1a742ca84c28ba312c4289918e8b9f173c30885d0a3ef165c26151f58d62464288bc4af222d47ce36485b109b947c68e8805d23df23ac8f6c0950fcb232c3f251e583d201b405a43ef8db601c427843ed87da10f41f74f3784763cda485c23d23c920e641c87ed92161fb28f5c6890cfa)) (q (ReplayFast.packedGroup 6 0x16fe2df83eaa86b081c104826f048619dc0144e4588de122a6d5cdab0aa2391245dc5a91176480a988c6df00fa4c421dcc3b904d950ce06f8212a86309fc20782d8a85f091c1228354a85b18949a4542ba29e01249f341b9836606e4014542983fe1894421542785da0d6aa12c0870265508e240863b037608d2a10c481034e08c2a0fc63b035208caa0ec63b035208d2a0dc481036e08c2a0cc625216d505e31290b7282b454432254138c4a42dca08d1510c8d503e324812f281b1fec46c540b8c2e184c2e65409845a0c1640e864486030c142148300a80f43f4880847727aa08b438b80fb0afd501631c924d0afd42de22a80d304253b5685b8ed509f2432aa01c3690299500623487aa8cb718cc2f7865aa7ff162c2ed85a0a7fb1c0c9dbc631276d4f9e31893e68503108c1b48280a7f707e43bb83eca7f305fc1e453f7889a4ee29fac6b304e50eb6318911a85030a04168435d88620eb21acc35d087e0d629f9c639034617dc2e653d188c24f429f8c27f07d94fbe0c880fb045d4fb69348356a7d71ee43d653e9835a07e2490c9210f654f9e234821ea7cb1c0c9ee415b8b1e056a9f1c42127c31eec24e513988f644e29efc5fd0cb94f0621093c0a7bb11743d653558c5a11749aa53db8f7a18b432e53d985be1c3406f8302a7af1c749eac4770f694f4e2a480c8a7a305fc10d53cf8d5e09ba89bc47b226d0f3631783cca79b1ce42c8516581f645929e5c863108a0bfa429c85306754f263179368a78f413484a93c58d5e09b2429c82510a54f0e22d934c8817115c20543a9849a0bfc21883a8a783116c24e53bf8d661abc3d753bd86ce127a9a1c45d0f764d0a9ddc4d10afd44de1b59136a7730b7c18153b788d21eb29dac7b90cb94eb68a0885527594ece065914ea76305742cf53af8bfa0f329d6c30308620eaa9d5c7b927531d543d553a78e061eba085c54902154e9614491c6a7471f3c46153a188e21eca9cfc3f522f14e7631785fd0f724d6a9cdc371273310849bb529388f24a4a9cbc11706a94e563dd845926f24db29c7c0e9271d23762fe88dca7270fd424453918e3a1ed29c7c0e30051042e08580c8a71b0dbc12d82d0a7171ab426653898eb206441f65387850a0f9a9c2c4670f724e0e31687aaa70317f49bfc7b926c94df6232862f26654dee317935ca6f3453c318831d0f594dde3dd80b8a6eb096c1e2534188b20d8c9a0537381d6453a9b8c4e90d194dbe075821aa6db108405c536b8b0a19829b4c58523bd4d9e3df85fd26cb18b49ad53638c5a4d129b0c5d5079917c62f88f78a6bf1c7489f535d8bfa4d6e31a865ca6b31efc9abc6350b0a18b432f53558f7e1eb289fd13f0f694d4e3df849ea6a318dc799534d88f24d329a7c47908ba4d36206849ca677120c99d534b88ee1ecc87f822ca6930594108534790ca249299bc0df266d4d1631985ef0cb94d0e1b5934188f6127a99bc4b9267a4cdc2ab456f8ade154a99fd3370aa94cf6228862701be05c410a533b822643ca99cc41d06e602e299bc8a510314cd6359826ca66703ac11048098ff2202287dc479080243ea998c1910eb20faa997c27f06a94cb6354826ca29b18bc8a6532b8c5e0882205c47908161272994c7f710454c9e23f925306bd4c960f091c4a293074c2cb803d2292130a991c6a9008a09ba930c51f24c14c8697d839f22f94c7e0a981e50092062a91cc03f25f6452c8c742198092063410182190c3944260399108800b1b3413c4001812a001400051f78d521bca8ccc02f247246648fb52738b3649ca79ac6c11e694c760249209031a44c48cd531b90c621141815319805e140c9625317809609ba163c04f058d495e3509256a62b18ec8835313a2ba1362904c04924114c4635a8053257d0f0602786b3078209c2987c8b50b654c3602684c8a61700bc0e788dea6131ad402984cea60f00cc04a53058c3a055c2c852f586924bd2049c02d00ae024a981c5c10a2223f2980c2bf077209c297fc55d258316f42dc861ca54b4a9412b511780a2445a2b7c8a511390ace15992c08adb15b42b742c7858e1aa41db8270a5f70e7c97d52fd8d42130297dc69f04ad4be636986f2a5ef0e141f552f5827a0de2979c25722fb45f41fe52a5a54a05d2978c15304694bbe3638278a5db01f447152eb82860dfa974c31311c619c4973c27104de0ec418383d5088d0c4e18983b504d54b9636f828ea5c70c1c22352e180ae0c2c8cad19501214b7e03780b4a23307a488c52dd807a0e7412b52db8a62011416491e4a5b3019491e48bf915a22fa964c03f09ee4b2412b5287a50e02ca96bc38508fe0faa96ac6090b994b4e0d1815aa5a306848d852cf80da079c05a52cd8592011403792c0a5971aa413752c9a2d6239c8e852c7807e1a84962839d110a1f5412b52c58b2e130a961d27910514b0636a86a9257f0a3c138911f04dd4af618a826ea577071c95cc4dd0b5622ee45d888ca49f054405e8035249d4ade03681e7015d493e254924f09b94ad6022826aa5671b04958cf370d2e45ba957c03d094e054448a9228a55b01bc15b80aea55718e42e452a980e2147c05952a78c7a08d2952c7ff105d4a8e023852901654a861f981f4a53f1a5c37352778d8249da92bc03f24ae095a94ec6c1053a09e294dc05b053a48e294cc6090ae94a5e24083ea89bb) (ReplayFast.packedGroup 6 0x262d681cb00b20a448ae87e90cd20f8c72b92e5065e0d246dd80090339388643e8e2b1b4e080c0948e231b7604ac6d78dd7863a03d26dfc13d1c45369e1518df49b1f21f46d38d8f1c5e4f3a6c7cd8f1c6a36626d3c87d1c6e387c1488e2d062e013c025800d0056014c48c8e2125ea362443e8e37052236fc73380571b4e397c71f8daf1c96140c0ea80bd0256024497087df1cae1fa492592e49b4f015ca3a82a51bae369c71d8e3d03a221e409592149c4338dc148800d123238ca70fc87d052210ec2228e1f1c423ed43578e2d062e013c13683c70f0a38dca3c91749c6f38dc6cc8d8d0536363a8bac61b1c3e3ed41488e2d001a1854a3d4e679c820a947334dbf9b8a0a946df4fb59c42387c43e82910c36185470e947922ea363c71a8fb51b3145d670f829110fa388470e94790c3618548ba8fb5279d45d670f829110fa388470e94790c3618547178fb59c4a146c2bb4e1d9c3a362c6c682931b1d388670f887d1c4245d43c88fb4a2eb0a4421d860f0d5e0c5c1dc92810f553ed6148861b0c2a38aca3c947b0c2a186c7da8e2a9b7b080c1048dbc9c431e448fe831d052238840068e2d1c3e21f48ba8e2aa3fb0a44710800d1c5a387c43e8203041203dc8ba87911c5545d603a81489c43387c43e82910876183c71091751c5a0c5c02583b90f56125c1bb8117029145d63c8829110fa38ac48c8e1f1c67185430d94790af5388643e82910ce219cc35186af1c560a3c3c783651c4138ae71991fd1b31387e97c85831c5651cc97c81430522387c3578e2d062e013c8ba87910f0a50d28bac29104da0e3c104820722ea516c7008e0d1b9e0a7415285051bee37f41ec83b91c323854399927328cb1f449194e1fa8e65194a3982911c3d38aea398291001a38b47154e1f8f22387a6ddcdc5054636ea6f3cded0546379aa39c87d1b114be643e8d89052251cc3578e2d062e013c136837f082e10ec22283c70f0a37f41528e0c9c6f38dc97c5473852238aea3287910a56387e7128e1d9c3e0a7c14c8e1c9c3f38ac14a8e1ea8cb37d41518e0ca79f38fc1518e1e9c5f0a947174e33a79e38cc14a8e26a79f0a741518e1ca5f338fc14e8e2aa3fb363414b8d8a9c6f0a9414c8e329c6b0a841528d8a9c5f366414f8e269c4b1b5491a4e23841208141a481269bab07840574dbd863a03ba465ca8502e2275243ecdfb1c4a232c0368291040e08146ea824507ca1b5493694651c3248d47098e010d8613cc298851f1c46382c70281bf264a16a40e0887d1b9d232e7128dfb1b7a232c1488e2e9bab37546fb4e2f9c5e010c103843b0406110422283eb0ede0f140c64dbd91960a4422084451c4a37946ea8df7048a01bc36a946507d648d43bd851f03ea36f26eac8cb1bfa0a441498dd49c6338c4150829b1c3938c670f82971c55389646582911bfa38341508dd59bea38bc6fd48cb882637ec1488e2f1196081c1028de500da06fc1ed83d71bea38946ea4e2f808a38b2712c6150c32388c6e987910b91388e30a86190a3e14c42e448cb919637ec02180470522381c0a280b70a5a14646de4dd38d464be26dec6150c3206442e58e051b7a382a6d2c7550795232e148843b0c1e374c6fd88cb015e3694711871506ca395414891fd051e37546fa4e23840e0824a394e218876183c38a86ab0f55369610382090d0a1a1c01448cb80e237ec4658da5251137566fb82971c19374e1488e2d1bf536966d281451bf537463c687aa9b7b373ca458e009b4b51c40c882910c2a186405b80af09e614b4297851900aa01ac03785cb2896374c6e886af1c5a09bc1908da51c96377472b948b1cbd369611e86c11b7a369471b8e35249e37526e8c6190c2a06442e58dd11c42388ca458e25052e397a711ce57052e388a710ce21052e392a6e8cddd052e3742716c317279d374e30c86150322172c7188e2f1c5a374ca45c5ab0b2e071c5f053018d664c02952c69f074a4a92a44c6a905861bcaa43c82b1e6d136e27c84daa90b012407754838c3618548c492010afd52060a0947f808202caa3ec2070412091403e8028a8f724642bd5479869201d448c9478907301c402394650a2619e426646c7866a1b1c41c54798c3618549728574a8ef440c24554758a0a141c72452e580fa4b92a2ec84910e5245648a81748db31bec36c8441088a1a8ca2e919d0ec60faaa39c6770cf200a2a38c6ad008e1494266543da87a3802a37c7bb093d51b633b8714a8d7010c0c65469896215d2a33c51f0de551961038209095e011c014546396b62c0406f8b2ea8b7081c1048da322ea516a6f7c3d71bdd51863a787aaa8bf1d3c39e545d848a1a8c22286190df61a343c3877d0e79516e01680331b5122ee2cb88baa8b349cc9038ddaa86b10ec222932d286a013c1e34e558f1a1e1c3d54e439c8613f427c8e489c87390c2818e549b4700c40168da2a8af1dd43b787aaa8ab037c59454538a42131aa28c2070406013c0c3544f8df64672a26c583029d512e1038203030d512610382050b8206faa23c6bd0dcd510e02e829f2885511614c944383aa02528fec207041247f2a20c43b0c1e1e143c587aaa87750ec12a4d03965e304406a8d02a87f01640e1808ea87b381427b8e0ca87720c43f28000a87350e402980471b1550e66c880451c41485e2d380590386485aa1bc6d5051d))) (q (q (ReplayFast.packedGroup 6 0x46f28fdc815091d47b6080822ca35b31346c78d7a9cc7398c1e55199896651a28caccd71b1e30228c7c04d099d460e1bf8fdaa2eb445491e51558ff2363a8a5c37d1fb544ee43684869f6b12042234f3580964af2735c3fb091d39a63468e5f05160fa2733c3851c39398e221832a9cc30c9c19582e706f9397e3b187670d1939661c292969caf092c16d4e5588c2087a728c6390af5393e06b94249c9b13842e74e4b88ea4d7a157c2af25d105d601d81748d8b1b3436246c780c21b1a724c05b2889390627e9442806f00dca1d4e3f8a02466271ec6df25d938ee35092c89c6f13dc8fd4e358d62131a719c475272138be349944691771a7c45d44db80ba136a715c58f27e538a622e93e29c4f00bca1f4e2588ce4de2711c4532691000601680009c430a6c79a4e1d88be4dd2702c507253537ce01e92c485cb08fc172454589561512485c1c5121537c622a8dd09b3f118c6cf4a3b80e228ea6ebc1431bad37be01f92fc800b01a40024ded80f651226f5c503240d37a601e92729bcf01b49924de388ca4cca189c2bf0625231e03d930280cf019c4634de188fa43ca11cc63d0471361e3578d86941f1ac45074ddf896251f26eec6312801376e16493228a5314a492e48fd80fa23f26ecc477220243f46e4822b0eb206442e64dd38c46191a6e8c62b2865372e110942b01e5372623b87b29b8f09fc8e34dc5889a121a6e1c629216d363e3158d8e8473120c09282389b8303ac9e84dbf83764922250c4a1045536f687e87b49b7708b49948130922b02f401a89149b6f065c1154db58c8e23a446687172202156c07d822c9b6718f46d8c115220d36be3228dad90161eca6d4c47f265d369e238935e9b47069c24083e69b3f1d543d44d9d88ba11f49f14d9b888610dc12d83249b3304bc3f891010459363e06a82129b1b01bc15b80b29b1701141608e2c9b0f012c19082729b0b120411a4d8380621a5c46f41758b320e940ba4d818092085c9089208959b016c94e4a3b8a32520250cd16b24ad283e02884ce93fb00fc35084c28d8b137436292d8939336840958db891770e9412b47fd8d5a514a0f1ce0f1bf60c5c357843b088a078c1e3826c8fd3380470584f51c091f061038209143a286401443e38d4200fc1f146d9807e1a8489d461b840e08245068a0f00510fc600e91ac87c713048a5913a87b70ee40e783d9a3da20c21dcc6a125b9089e1138ae902ce2bf2113c17102d62b7a0fec8290cd20672015c50f2715001e0038dfa8013138c29a40079c1e21f40038009005638743c38009005621f470e878d0c1e10ec3d5402b80120a4421d860f1c5a013c0fe8dd1005507f635183170eaa09b2004c2910c3618541f18e250db200241ed822680130a4436c83d900121d643be876f03fa38b418b800d2869089e1ec82910db2396443e8e1f1c4a0ee4730861b07c6183c30a86191b8e13cc00482271b4638a41f8829f039637bc72046d99232007403c86d887e3015c6d88e6b0256465490142278d46389427983e30c36185430786191c5a0c5c0278227001a09b490084071b8e398472c8e6b1bbe3934720805703aa22ea1ecc6150e2e0a4471283e30c360f641edc5170af50f6614883e307b10ee61018209063a0ee40a18535009a03da1ecc61b0c2a1c5c2bf43b98406375a0fece291cd60a7c3be8e40801321f4004878d1b3d002614880091c4a21f41f18e1f0c3207f46c3807907ca478c90094830c3618548c1857a83fb064421d84410c1e1114a2b83ea80131104222800907ce1104222877d07e1002643e8d8d052207f40048e1d03c7013c716400990fa387c6cb8207040a1df416381e31b3a362c36583b91b22512c004803f001a06fc2d38787252a366a1dcc20704060144203818483fb21f4148843b0c1e07f41138e551c39089e0298e2c83fb21f46c881fd0f0e1dbc220844507d107f6004887d1c3e365c6c28597007a366c34e918f1102240c015877d1b3a1ccc3a1402b90fa0a4421d84451c3a0f1c18b932c801321f470f8d97052213cc27a8dd31b25001e7078e1f10fa0a446c7800904961abc7168317009e0ee4015826d071e001c0fe94391b32365c6c28d9b0d2a140496288810ffe240c91492331b0e1ccc1ed8d9c83fb383414e8df6800f383c00486af05220c5c136838f1b1e0ee470f8e2d00a6013c015804b049621f430a861907ae0f8c1ec85cd0f82089c0038dc51b8636dc6e48dc128ea07f490342279bda37a46e58deb1be637c434a93190b2e1ccc90e400780ae001c72f8e491b5a376c73194750256070c90a9458800f001c2d68e691ca2378c34a931903fb4554914400783fa080c1028007047e090451d89c913fa115411393ca800f1fa46f180071b691fa63f48ddd1bc23764a3a86bd25291fa60038daf1b6636a4a3a92070e665192003c1cb00ae04ac05e92af1c96393ca3a9227000e02423e0c6150c32173401594391b2e36146c08d871b06367425392290b2e054405e805f0b5a1ff456687c080130024a3943e3a8f201d46df400990fa38ac6d38009001a01d46dd83e3025204ac6de8dae87c7387c6c7887d1c560f5c6f38da71cbe002403e8e570b5613f471380310396016491140099c3e363c43e8e2b07ae379c6d38e270062397c0e580590c2a18641ec8e690b9a388400487df012213cc27e88fd1cad) (ReplayFast.packedGroup 6 0x22ac2aa86050b394e1e24093869f6b0e147da5391a2824e443e554c39d6653063aa8ddca97f05749f354bd878a111c12582dd05fd52ee2ed84a090a7040442991eca9730f143579214a6f318142a95329a65204b2759c0751d6630646128c49235b1c347254eb388c61d549bc91ad01a60b7c1c28eb2a35b46b403a93791a0252de22794b588da52ce24694b19d6a21b29bcd1ad1a4e113c9bc94af90de52ae238848ca8770dec77a51ad8f7601d4a5584630eaa1ea43d587030c3e46b468580d500ea343c23a871d295a31b46ce8bad02ce51e4409881921fa1f64a1d54ad82023662a55c7bb29554de603a87f926f152ae03a8ceb01a6118c3aa87a91a721c0c6e1881910920c041258385078946b622a80d305be46b4a54d2af060536f623a8dbc9d6711541e283c70496057475954a785be0bf29c8c38127220bf2759ceb3041952968df800d2399528e23a871d0675528631e8f32a93f03ec48651ad88aa370c8d64eb5a1fa38ca3e3c7c701293ace95782fc9d4b3acc75282a11d69527640c88490601526e7258d26a9331fdc0994e679c4a3f6a1ddc3bb27cd01d603a84190eaa399c03a54978b0e406aa4ac6e305ad524e3aa8e66a907124409948099012077a96ec62925b901d62038074a8b3069492443d98c62453c18e87ae80eb01d41ec875505ce117c1c2847f24510f6603a948303c6332c22f911f0c1e0f64003407580ea520c094837ca74b18a422792dd82ce084292bc5ff24ad01d6974807487b31c0c3aa87ae861b06ac9d24075a906117c1ec80751f8e37ec0f192dd22620e143aa8447259209941e283c71cbe098c18683eb229e03e21ecd48308d63f1c24083d9291e51641fd9491997250d462e5459a8b22eeaa47cd27286a323a1ecd4831f8e120423581e3075a332c6938c8f187604048f6881f10461fe43fb88511ace363c06a842907b152361908222a907105ca41548b88fa1272a1dc7551b3e1c0c39586e328761e52a41c7bb26ee117c24e843d08be1d546cf8317078951f639f831d0f5151ee19083c4a6071d640c89302a8f3035410746138c2651d607280c8a8e70484924473d8b1a1d843a8873c8943162c25052fd88ee4bf49ea48f98e0623e2a34c5f70b9d519627b8ec8a11b11dc846545b870a0f9a968c4b92169467622f818301da086a36ec0af0dba010c10d50ff9f5e3cb419a8fd48dbb010405744998c1218342bf428f89c218e42ba4075a1fe117c24c8d27154e04a46658dfb070a111c8ce83eb0dba0a3c03a941b1e5a0404647519d9f8e0e1403c828f0daa3f4415082a51f323a3413192d1233943fe87f825b05a604a437885871f9943fe22f8499154e04a46658fc71bf63ebc14c838507ce3a34036919d034243fa8dad1b51d6d5166a1a8b90922b166448a545788e650d2a29d453053e0a647cb54539d160a4c74454518766111a8cec45f00da46740575449834e51246d1544ba0e23adc14f9046a8930fac36e828f00ea08c28cec2632339511622f826303060f0aa21c5f703f150fe3bf82d6a8771d643db433d820247b438e833d1045472e03c8918a1ff117c22391cb030246c2846c2e706aa44f407d871721fe08b2844d08d21121c94845543989e61b9aa1ac71d23da43fe87f93d4a70f06dc9c354338b2a4282a13c7030e614e9e2f381dea663120c88e52dd931a0fec51452bd81da0c8a890c5db22414a763b481bb07d547c68f885caa36b3ac414b8ee2a33b010c1e141e3875a078a429c71d10a50f660968299066d078e0f184711b3607041c7848d10de21cc8a088a126621fdc3ec8c4918321c3406b8731025e04cc2ab83010d2e015c018850505460f6270ecc6d1b8632826cdc44f089a30621c4c121220d078e20d8755257a118c094929d05ce078c12d8e1d06c210f41c48d9b06461c4c38880f1236a008ca13919d06a9078e94e87550836118c1c2911f078a183c9d381e2a53b106c3aa8e6725394b163818da6a53b1d5420d846302520df41c28265078a090c94e844f13aa309496e871d258a3f547e6856b1e594a76238848d10da21bc87e87f91c664a727a0cf0f02563d02a00d24104194fde31c88fc87b30f6412b53f385de1c029f1d45d27ed4f3e9408d8ea797097c1e1539184960f12998c7f926614de667593499b8634e2999c18107854cc622791ad1b1e370c685532f889e363a996c2ed088d4c962708578a64706b427385cea63312e42ab53039b924bf687f822aa5f33724998822aa5eb092490452eda7aa459411652e99bf6447a96ec2050902069c1f58e5f25930bac223426588be09943ab83c48fb71f6c0985267834a499a035c06b01650cf6428833ca58b2fe40808c24a397117c22383c304c646c2894d1291045048609091caa46f048c91b5223823e488a95ec26303020f22957c84910314a766128d8f1a694a6e8df800d23794a5e03c828ea51b05ec0c18028a50320542465273834e08e292ed1030919495e0c881f6a49711b42378c789c9b17cc7265229878e0f14a288446a44f110c21c83c4a4470464014521d8cf219dc221843905da0f1c1e2804f02f200a239ec3890e7948561e283c7009e09ba908ca41148a1a32407c80f10e90f96173812504720f941af5209870e00a23edc7db10e93ede8088fa1052e3eda903d131251a111a901c04b259547f6110821f0092)) (q (ReplayFast.packedGroup 6 0xe4c60c8cb107fe23b411b8c6d00ea33dc22987f290a74ccc43647f384fe4d24680439387fe01d44768393181230c461d84510fe62fe4237848d10da440487e8bf908de3724a7493d504561d6407d8717032254521c9c8ed08aa0e4c66587f318ba11bc246886f0ff2214a1c9c7f307fe0e4c23f827f08aa473470e846f091a21b4437952105ba544270ec45508e2123443787f91c39473603a93bc872723b43f983ff191e01d46a2847f04fe034c22a8129082211dc8e6839305ba5444a8451cd9a8a47340b88d6aa39b3bdc23f820d1e9e204c02490fd25f247349ea8443230d544688090fd29d24f5407d9186a92b01fc1259494a94b03d478448e189fa1b34470439381a607fc1c953bd990a4d262389105091a03ec436910121fa08ac6e493d524b706443ac87172269461e38b835e91db1eec9a7486181ea3bd2429cdc319b5213e14591348fe708dc1ff443388f64ef21ffc84f07fe10cc636472b8fe6363a219d45719d50ffe1ff884f086631e46128d2708de1154a8e443387fe213c16f812906f610cc20e8bf8886704a46fc82df00ea034c77a94a51e5a04046428c8f2496545c43783931b890ffe42783ff17f210cc61243ff909e01d41ff8c851a3a10ce16f841d88e6214a1ffc433083a4d2406981ff109e31e423b951105c6206445288490fee298c52f84852a360c041288d3529c6155c23b8813220208ac0e488190fb243f41ff88ed0e561c6c3378dc90e621d6c28291868e5720643ec881321fa1edc39586bd0a0a1b9a1ffc86107fd10762198cb901a601d4094925b083a1eec855525b9776102492d484faa3e33ac4278d0108da01d467b8c1908a6123443787f9228e343a1c9d5110725496e0b2925aaa43034ca8b439381a611540ff83930419547e42780752a3e30c46a28d1d08aa52d2a8fc84f08a2547c61294b51875547e22884331a4e11c4a8ec48d10de1fe49a4443381a60b7c23a84329d6b3ad44094433aa2e247c7194393873a0e4c21982fcaa231144a884dd1a7724abc6e8484f909e5474658484f909e5474604484f88fa01d4069951d198232e416f84750e3a545c427951eaa3b107ca8e551fa93e0ceaa8ec7bb08ba522aa8dc70d1a6954663868d52aa2f11540ff87f922821f2c106839505f9545613f9134a7db11fc13f83670812545441289251b924f543ac871727d95456204836708ee53a411580fb032236a42218dc6a4b73bdc7a7804924b5544e1c58dc6aa23204c40c88631092541aa87c3e92a1b09d419c550788620e4417e54c38716111a9e5c6a904e14ea61a09268a3af3c3c8eb904ca6674404a74532da41a53a2976d10121fa4be42219138a3871da40d788bd25ca51a28a3c4530c5205c4108513988ee4bb2855c12901ea470c7884eb38eb24e821d5c7f904210d0e15190aa84bf451c1d541e38042004c0784075880e118c0f18eb308fe0e14101844727ce482c89883ad00ea371c13f83e929821d541e282610ed21d8c3b3825f07e20d0c8f9425f8ed2397c3bb8add131a2b642ed8fce80eb01d40f18631070a1d54a7741e3880e3acc1c2846303c644e46e38755078e0f1412f80f8a62f118c9d45139825201d47598463070a11fc98b950706fe530a0f1c12900ea3acc231838508fe4c5c9e591391b8e4ccc0f181ab03422a9c551950b0052368499653cb825201d47598463070a11fc98b874d00ea04a41bf81e32a163bd298bd50d01de4f2c1049316aa1b012c02483c2aa1734040698c3aaa13204c6e18d6aaa0f3acca82c47b0e99540e0b38e72a7c31c5c89f474d88c6105c9f047478e9a199c3a355018b0e1c5c72854ff88f638a298bd32d262d53f622682fea9f7049411c863d2246535c38a86fd0af623cca7cc57f09c2161aa7bc44d060553d637e857ea9e72e440438c5ca9e300340c354ef88c652e43d754d981f25362a42c3c7009e0f1298bd485262d53b600b800d01e54f2e9e580ef0412111a999c25f266553ae23b822a808301046c654e988ee08b2a73d4d9008a0f0aa72d2f910d9538e06b8132a9c31aa435283c8a9bf1b9439851f18c7247c2134c71701f60d620c1c18304d20f22a6ed10d0f69536e17693d2a9b30f0c359826e8ea30e143ab87511cd1535e38f87210d19534e38b93d4836f06dc0d88028a797110c17680ef00924f2a759c4071d65534674c8e8b052e3a22a61cef52387470c60c80d51a150eee1dd8ddca7c72f440438ccaa6370e0498d5391a7c6535216ac2d50dc61cc28e1c0d323854a162c7861ca45311840c193ca9d6701d49c88eb30c6211843aa87af075a453c9428385090248a2a47d4b129a936f66de886c871318f48918388a72304a475994c3229e032c03a846129a211d4a6982df06f6523c3aa844d29aa21bc6fc9390a9ab113424654d3a9a211d403a943518d953460948eb32986453c03a8631040629845328ceb18f2349c23b81e3089a12345dd886d27ce50ac88090fd02f634e41168db704561ecc9ea80fb1a7606443ac8717280a13842758d2f016200a404485e7018a4b0474b54c38f76530a117d101109a08bc19b819104ea0f9aa67c8210ae2076a6ccc0d71b31533606b812ea6e315ec2bc854726e14a76240929ca9972b1c5658028a62f1acc98b83c2a5f311dc88090fd25f11ace1e186b3078d53263ac85d2a98f15242bf54c59142) (q (ReplayFast.packedGroup 6 0x13a42e94e2988f238a26d8c63d08fa36c29cbc27f272d4f3e1268d44a78f06ac14483ec9e833d0475d43db80660f6a1f8ceed07e21a329e1c41104fe49a46d448e1806223829a4c5870af14af612e92bc843703b40be821a87e30fc40118126a3af1c4c3a987a88e57108c0fc43d3a7ce05dca66942086930684a8940678692019c9e38e6700ea354c642847718620f4c6a29517279d0f4e03a8c852a420e4c9a08d1c872711dca5640678692399c033839307a51b2ea058e3887a7104c7f74393a3ae0e4c1fa872a80cf0d247338066850f0a7483640678252475c70d828706920e4c7ed837d05ce4f0c7f793c708fe5244197812907a20f3c1e98f851f8a410403286cb04fa20f444793491d4602dc2798067203614648065349a7c653cc2259348a78f475c09482871fb608dc1be53c387ea0fe45e8533381aa520c6c751ed9c4a107a395cd67050e332c61d84531b1e0354409881922021fdc099807f27c6022c6b085ff0e5649cc64784770456064420981f88e5730ec22993330e55126e22c849aa3af42ac1a4518388ea47b2855c459269931360b28c4c86930d241438129090a460a6e1c47f25d90d26143807523ae35141a480751862355c6e18bc70312059c7b04dc380ea33dca8c8c3101a6355c6e1881910920c043fb8cc1084242ac6a9829f29c54d3e1268faca3af0a1c03a812923ae4f0c665837f1a0209349fe93c6a3af0a1c03a812907264d3c1bf8d012a1609348eb5335a66a4f143d4434980ea116c6ee874f0ea64edc660812908f2103424d93c129160de45e38c85010e11dc24d807519ee04a41a4822b10461fdca718d52869310345408a850322065c6ac8715117a1bf41a494d71c7154d61268f98893711e424d42e188ba11e4a37428785220a1a066c2e1019a0c0aa7dc0fb1c71516633d8714867b18e46ec4287a8b20a1c1c98e6700ea53ec19e95338896113467b433d88e209fc246934910e61fdc19e5531871654c2a66d42b24450cf66ee874f0ea611fc101846922624edc13f8a0718da535c64e8715067a5332a7dcddd0e9e1d4c23f820308d244c49db8631025253eaa97c1bb047153e618e837aa8b30a1c1c9848502524c6ea7c8fdaa5071d842c685c8a13b12e484e512d824251640144d9982d64ffa375c2df08a21f2a20fc45b25050b66296921e850f0e4c143931b191e11dca9793b71bba1aac3a782d91bba1d3c6478aa3154e4edc355827f08fe107ca6b9524883f359c68087151b321bec19ec2ef22590b66211847715462a9c6938101083a47b419e82df104609d468087f70e22107c34686eb05b154be03a93e7102200640a981552a5e54c62088dc6aa5f453c64781291a4e46fc0808f2d29f338941bd531ba7860e4a71cc63929f23942458c00f003e062a408d3e72856062a169c5f30b0d0a1e1c9840905a601d46a293b71bba1aac39f86311ace1c445518aa728c2104472f8d6b0d1a189c37582870f360fb42ea8191034e06ec5e88d6d02d64ffc458881103b201fc16cc2d9062e0b5a169c393081204a45518203276e377435586310e9e11a403a848129f63514680845115462a9c38181291a4e0dec16f84750e3a0b4c3468d670df61bfc06b8e392636111a169c4110dd60a1c16c82d3008a09ca204c4690812522a92dc0fb24b54c0e23f827f08ee371c98183e8aa5b45043e5839705fd546e1fb91fb1c45545e225844f186151862339460a923119c223523788220fa212fc45304be451a395cd27191e359c08080d50e5546560808db89ddb008400d8126883f01fc09843939dda107c1c98ccb046e317423b9516872708dc62e839300ea3304604845305ce0d8c23d919526ee204a776c41f0726546ca4884672a4e323c5038a0300ea3214a92836105ce36a423f84111bf63f1c22383f707160e345c8923729ae1bbc776552b82ba0e9aa94c38d07d1549e1b0827f08fe4232932c60924c954961b0827f08fe44f2a6ec47129b9548e28c80b0aa4330c406a8d52a92308dc20f5377a20243f489c47b7824a156a3d8c7170f61107e3db841f197211d4a48441f8f6e0e4c03a9377186230945fc847523da4404436841f18765426225848ca6ef1edc03a9377190a542468e551f889e1232a84c47323da207c3fc80751aa6363c214841ca6ef0e4c3db845326ee546ca848d26aa37107c1c9537788a611d420f93772a36497692e91ecaa3b21b4246551b883e11d49bb8453091a21bc3fc914719414dde64791ed103e1fe48a38d6a883f0db420f9376aa2f302422780751982123443787f9228e336aa87c44f279d36f62258dbd091931360b58c4ca93f05ac7b047b78f6e01d4a4f8c251a3a349c2279509a95621bc3fc94b3a28e34e2a57c7f9295d527e3db933308ea01d4a3e8c31089e52caa3ec475277b112ca595333890201d461d8d451ace114c06a8d8f10321fdca4f812ea39b0fdc9208e229ddb097405282da9c3b090c12282d28fe709d445e47b788fa0e4c22c87b728dd126e206849a8f6f1fcc65c83930e3a11d403a8cc11812114c0ff847d08b208143dd8d9d081a2e8466b919502ca18ac06a88131032205c87e884d0fee22b409780fb262a337411887b70eb2387443182dd0662111c1ee8cdb03124ffca3e8eec9c3b10c41c0950e84bf05c412f47f387260db423e845923710ffe1c583ea8727) (ReplayFast.packedGroup 6 0x3e8486a82551e2d3ae63ba86ef2b463aae8eb837e9ce31a9c3bd87751d8e43043ba877b0efa1bb435187431d8e42a443f86a90ede3ae473890d71da63e84ac984f92192171c7558f8a9d73418476c90e3006213e486785c71f223aae0e493209ce31dd43bd877d0e863b1c854887f2b461bbc354868f0ede3c2c76d8eab073e00fc12b8eb9105a20bc47889030e8e1d1425c866d0e1e0bcc17d92eb1ce13c2e3ba877b0efa1bb43a18ec7215221fc354876f006641947c9932121cd3b1e43f87430d4e1aa43be876f0eea3c2c7638ee71d623afc788c03f0b2a0e7cad392fa9d8f1dd43b7877d0d521a9c3a1887f1d8e3c2e281905d218e42840ea8031264136068d28256999f3e6c7d882951d1d333617386ef0d461aa451d85632b4a0caa12cc03f04b121fe3a195a30dde1a9c35186a90dda1df43b7877b0eea4edc6cf91d70f4e18b443f8ccd199e360478583f520a13c2e6188d5301be12e43868f1521724bac8404d818bc6439486c909120ca56a417d92eb0b0e05147384ccf999e30b46a780df0e1a3c8c86e92eb2129333e1fa824d20ad33366668cf307ea3fba666cccd1a1633c42f183f52151333625c8ccd07ea33dc2f190c0999b12e4850487f90fe33b467e8d0119f6178c25c90bf213e0e7c82c487f90fe35046b18c37049a527243fc87f0e1a34fc6b3824d0bc6419243fc87f097234fc6b3824d0bc6418243fd0bd20b6178c9e74743ab461bbc35186a90dda1dbc3ba874319864edc6cf91d70f5230cc69e8d5d19f2356c0b8824d01be1c347b18d811e151d0e37786a70d461bb43b7877b0eea1d0c8eb8ccf195256bc66647438eea1dec3b7877d0dda1aa435186a72b621a3c1fa874310fe413c12691d70f4e18b4682487f8eea1dec3b7877d0d1e1bb435486a30d4e56c43a187a70c5a35d23a1c3f50c7e42a485790a1215a415c83e9433007e0934261887f110223c448187430cda1c3c2a895ab1e22050c2c35051849a413e82a904f0b2a4142ad8cd9f23ae35246778d472b5f1c3487255ada50243c2a19d433215d55c6ab893a0ab471a8c3b787752b45556e323880b1b9142967d08ed3053e4292872d0e521d551feaad947ea317462c26255ab9f42437c1cf90a6ab53419414f90a8a9e32c740448b92a1a30064a784ed1838202dc76881d50a064282768cec71d7e13d40e68ed10b8e3a1a7c9c4f9039243442e38f92a1cb43942ca90c4ab4f46943a35415a82a083a82fd05f09ea4172ad2c439086a1bb42b2835f0ed223f2ad1c45d0f5149169228642ab431ee46ee559f8f7a1eaaacece23241a36da9a9c45d26a53de62c08f7890a7214c247559b87e61e629eec7bb27b956663aa9572ab2f1cb43ec88d2ab2b18943108b02a3770b7c8dd8e32a9b7114c10843d988ce0f62a3cc62b28f10f9624183e49b070a8c6c14e41806239028ebc46723ad0d262078348808304fc02048bb807622eaa16c45328594fce08e94da8e3f1c7c9f9559380623e826dac4771b694eb622893ac875311441d4524f80c6493a400c4a710015646ac88d5d0bca2f22ac8c5e90bc62f32ac0c44f2b01563e3b485c890bf217c322558d878a445c1e1558b88aa084aac4c1af2435561e2ff85f709e1561600b800d01ed560e2ee85e315a556069208212870f05e41c3552182025482abfc46f1b6d55f60ae81f0aa2f18e42e546118c22545aabdc07b09e1556e00b800d01dd2bb6aad8aec99ab188c3108cd49cc7398c2645579889e3cbaabbc67109e155d622a8210aae7118c3d75571aa7224926d6cdad0c8d55be21e8435078955b62388f2eaad71924301848e803f007c00880f2aad3154477d432584860c92ab3c6310f5d14ee2ff853aaacb11c447451af88ae46baa85ce8d1fa20a747d74fb5840a3ed2576d50b15d9558e19093f8aac34a3410f50b3889e084a192c24706493b0e8598ec309ee3b2a859c4ff0a0a42caaafc6230c42358aaaec6230c4234c2aadc5e90bc62bc2aacc5e51add38de02e8e36aaaf2bac2f28b54870f163c1c355558c4618845b055538996131c79286b10791554631891fcaa9f1a9435483c4aa9b55345e685df1ad155362f285d7179d552e31286230c423112731c0531cc555263118621157d551e57085e5162d4bd623092f5078e0f14121928caa8b090c12282d6aa87034c4de5541aa822c2a829c24320a5550657a8df116294b4e06a8be884531f74114518f98c637c45f74387870e4b4a837c00f001a049a829c24505a141163fc8df09b5736ac7075043a03a1afc8014ebd8d5a463a756c071008a02ca754c30504553a967568ebd1d520a5c1518ea49d7b3ab4152829b1d493aa6754829d20853ab67568ebd05260a7c7524ebda0de0a5475e4eada0a6411414c8eacaa7f06040bc81209cc7117c02680511cc554f6278867d0b2154ee1498f98a413118410191312412111aa9cc86b0c8d54de237881d8c8e2074116552188e65022a8cc46f2811545e30b857eaa2721ac324550b8bca2d723edc7db091d44e687e910105ce0d9423f91388ad70dbc05481470ad6053aa79c115283d538e08a9420a99b37c4a56c81529a9211e9dc88471c65500e0549402a93b037c386949d1be1522e236844b05be38cc48f892722821bac43b94fd07221222a41c4811b65374606f870d1ba14ff63558714a7cb183c9f28006a7c7))))) (q (q (q (ReplayFast.packedGroup 6 0x12c42578ff089bf00fc37740039c86000c6c8864f096213d42808ecd0ede364c6cb40038c9e000c2d38d971c8512961b481172785000e7648edb0b922b4c6c885930972193c56e8621125212bc2588ec31dae1a747658d95094a0ff42518edd119a234c364873310ce1f6400186f90dee1c9a001c883118622242a2800309bd172676484af09623b0c76b84b1096a18e41fe85c89d93193c6cb84b11b2213d476784b11b2216543278ad90bd256244c24d97ab062b742ec8ad89b2712c425a92aa9b2312bc748464f9b2e364c27a84fd095e3b246c8864e9b27365c76484b11f22364c3274f919b2e3b4e25784b10a063fc2721c4b1095e3fd480184f91d2d365e6cb8e430c9f193c9b24e439da612c425790b509f243226cbc4b1095e390c6cb48f1896212d4ac747e98c6a4662329c4b1095e194c82f87e88ca723c425984b50c9e380432686530c393806258883b1f21193e25984b50c9e195430e48f19c0212c480684f520be409241dc4f30cfe19dc258883b1fde4034379877f05220ff43c5878d2012402c8018fdf0e66140c74982c91f3e0e7c4784fef907613cc33f867709f213d484a90251d461e143c8903f0de63fbc14882c9057a3eb47e2803f2356445497d5095907613d427c84f30cfe19dc1fe877f0f161e3474b902120463f8c36486f305220b2415e8fa31f7200fc034917525f520ee279867f0cee12c42578fff1fe21bcc3bf829107fa1e2c7fd8ffd1fea1ccc36484fd1d220af47d98069107648f282dc1671ead20ee41d88c511dd3b2682d84b1095e3b22847c50528c93b2676084f51d91416e281905a8f9708fc12087caa0bf417c7039085203541e62c19078a117035499f5087896212bc82ec6f1015a14e2700d08720ba12bc32786551c02448a843c4af1fe54216329864d224541e625884b30c7a41e2840c817115a167a83cc1150aed41d6238848aa0e7255c03a8a84a0d7045c391505f8cae386c3258651224541762578ffea0b712c425784fd216113162cd84c4a0b30f549294d818ce25162478c69f007e36044784c0582d60594602505580de47a2828c12b011d413e02c803103920a7c04a4de98b3637a41d091569d7318dc32e46998d323ae27c8cf91201d16a62d48f770b5a402a2d4c5ab0b523e0a7cdcf9b1ea216547ae4f9b8b32165c7fd4f9382a246327c8d01109f640027c7cfd105423f1a7c5d087054241e27b7c03f098539c63168e709bab01b46ea4ead8a3205147564eb980723ae27b1c58b117e4ffa78ac1cd25713c46472915d09b71afc26d4f0d80ba00bc0e780949e17484c6f44ee78f12127276fc145016d3b4641f827c8b7f16fc47e48c980b2072475b47c38f862322763d22b241d3ae62a884c09d6f14149834eaba3f22402743c7650b9139c622e959e856301bc02282b10165333632892c096bb05c45ae49018d2a13dc8e848f18b2a1a743a448ef8b521b243af4497892e0dda45cd4d105460a747cb487f8e3a23a242ec46f1e5d216e231862d275520be31b847d04691bbe350918a8d8b0a4c362466b80da010c45c43fd8eea20bc1fe866b057a3f12335c7750ef621fc1fe882f0cd61bbc15c90750a063ada377c82f0eea21fc1fe877b0cd61bbc75146d1a2d64bea335d0730572420a332c82b25f50ff63ba887f1ffe1dd43bd876f04a620bc43f866509e613d41fe85c720190ff63ba877b0ede094c417887f0cca140c33583fd05923a8a335c7750ef61dbc129882f10fe19942818ee7059a42621fec7750ef61dbc129882f10fe19942ca8503052219ac1cf83fd1d0e0b347c3466b8eea20bc75882cd2099199614884f30da2430487386651dbe00cc7c986ef264252248324665859a42421fec1cd07fa216c33591130cc919ae42e885b1202444c335487f89e6021241ac835235520be27981410da21bca416d44b05320a4c7584743873a0e7c7b746ef8a064242161c2c30ddd17ae0e585ab0bd51bbe18a92028ddb14bc477468f8d9a469a129c7750efa3fba0a0c77d0eea1a9c3a18141105e094c85184f52141094e3b7868f0dda1aa435386ef2b4621fc738882d105e1dd43be87430282417c666814506fe3b44179825309ea23c2129d0c7073e45f41294ccda17613d4866482f828221fc35386a90dda1dbc3ba85c7105e42ec7d0803f199a3e3c86f81cd264133363ba877d214e20be4168e712b461bbc0a2837d199a0dfa416c87f0d4e1a8c354877d0ede1dd4416885d22d620bc856906b218a3c2c875482f8dde39c43ba876f0efa1a3c35486a70e8621fc0a0882d10ba45ac755882f21053aae82f908309ea00fc85192fb21a520b6416814110fe1d0c35386a90efa1dbc3ba905f1ffe13d485188f19e22434a417d04d007e095412b8f0f147656aa416c6ed0b8e050443f86a90efa1dbc3ba8f8720fa413484c81cd073e0ff2335c7490cd64b620a0c7750ef61dbc3be868f0dda1aa435186a70dde1d0c73890c11d7220b4478882f120605047558145201d3aae3ba877b0d521a8c37795a31ce21d0c3b7877d0d1e1bb435390c11d7220b4478882f12063aac0a0d08b211e41f4825839f210a1d1c3a284b90cda1c3c17982fb1e1a05049db947e9d731dd43bd876f0efa1aa4353887f21823ae47634f0b807e4bea763d04b007e41f497d908e9d7339c443f86a30d521dec75c8145027e) (ReplayFast.packedGroup 6 0x3542f288f08f9b26d456c8a6c8f8311bca6a45738d0a51b22b3c46d091912d67f9956920250daeacb864886a311dc42f434f9da222420a5c56706d6052c3c5901a8297052c2b390a88297159c80d86850cfe0d4431a836b0c1218e43e087cd0e4615cc2b384b50e2e0d3c1b2814d0eee1e3c0a58fef1bce4b5a0a5c3650296119c46587cd138217543dd878b0f021e3c3d78645064223347d083c921fa3e3c4b094030bfe28724b0d3d512c10d3e342867f06a20dac30487c10f9a1c8c2b985670cee0054011871501ee052c1a7834b0eee1e043c787af086e0fa23e6c6850cee11a49b987150f5e1e043d647c186a2182431a88cb0ace0dac01187cd08d2372c80d878107b23f321a8c67f0d0a1c8c2b384b1096615dc76e8351022e37ec891862d0f9a232a2b3c67f0d0a1c8c1b586770962007400a84af0ace42fc32b85810ca2448c21d8dfb28821eb470f809706c21f02860c16728f11f06a1e87c0a17f232c85f85671dba1f3285fc6850cfe159c391836b0e2e16144658237217e17548538649119a12c425988e9280e11c44f550bf8cfe1a149a187229ba345544674ac388aa374255fc4b10966501c4ed44b5896212cc31e81250aed0dae38b86850cfe1c8c1b58237128e232c85f8925104a21ac6e98947119612c425a89f508ee08ac0c8951715862afc6cbc6211b2d42fe9ea87b508e227ac37bc45b0f764d321b5c6850cfe1c8c11b894711961c5c4e086f706d61f36342867f0e4608dc38b89c111d2191c2128477119e24cc4c9915513e91bde4a388cb000642fc4f7436b8cfe1a143918117046e251c46587170962005425984af0046160c29a8577015618541b5814b01ee0b9c86086f70f9a116482c50c1802a008c07b89c1223e43021b5c4af0cfe1a1439181170962160c92c8535015619dc11b89471196270438b836b06ca1c54acc90c192c242fe23b88e8a17b11bca8f509f8b0e427a55dc625157542beabf91031c8942b620893f0a15312c42578ff3200213dc80850a78c3e27041019122a1471894850c44f10b93b4e2578ed31ffd427e25884af213e3b5427b8ec189fe3b0284fc4b1095e42c484790ca90134b740b38808a12b229446943058bbe0c14abf50738c06122a822d045119d41268a892dc94eb29d45188df113593e46126899d285a259256ec9a5285a292a56cc5d50c4a190c46787f9228e2a6255dc64322a250b2553c4732b392706312862313812996013881087774edc34286770e2a38949b693b70d0a19dc38a8e25004e02e41dd8810948b1d543dd8ddc94534dcc7c84727896212d42fb863b0e4d281e126904893ab179c04681de931b1d6497b49578e2a4f72465c8cb13aa11a431889570d0a19dc013801d002a12bc0118ad926e6453c52294cb0e2a1c349db87af1ff23f4c3bf8781097204fc0a1853d1575255e4ab8a29148a019c46589d51dba1eec553847129aa21b431e8639220243f45038add045608b46e493d51c6655fc0c880fb0eb21c5c532898d20d711fc209951506fe4bb2514c95700ce1eec8398027003a00542578023154e41ac1fb83f5131a28a481f8abb15b2532c2c3908789723fca835caa71196275423282030962123c436910121fa11c476e863d0c724e8471987b5140e2b74532871710a608ac17380fb0b624c9c7ef503f8bfe421a465c8ed154e113c4658ad90c5252bc1084ffb88e253527f7c027002a06327cfd20d228d3c7e1c28aca9d9711f43a648cb9e3e232c7654f918e2a4eda78fd4bf13a93b6e22b8eda95971d54542c463078d232e7c88a850bfe2aec56c88cb1e3e12e45654f1f895e3fcc0a28fc891972a142ff8abb096212bc4658ff11d2213fc41d8ff691972a142ff8abb15b205742cd8f1f27ce1d544654f1f896212bc74f8f1f20113e4656c815d20e605c49f389d49e3f13e47fd4f1d8ef60b5a789c7bb00cd2a160018abb02ba2b649f389d502e22a1420d9073015607ea76ec2030c62448a40ac81504213b6e1c28401078d3b5e1c2840108f20f9a769c4b1201a20ec27b902e9d9f37c4766d1510c913b2e56c816713193b264ae89cd032e264a761cea3052a3f12721c1910eb2173a700d0251ffe165c7b04ccfa8a6333a6cbc5d70c8936563ac8d9291e3059ca0a47a19b2e251c5538a910c6226d454c861f002a12bc01188f1153e190446787f91c021e846ca894301e251e406a8f130b363c72700c61f128e2a9c6cb8a910c82233454c858b0c6226d40ff8015095e008c86088670a9a3c7c6ca80f091e31824478480b901619026cbc947154e2a6430485d711e22a7a6cac0031516160c80749478006365c5568635128e364631793b4928f365c00189bb1b2a251c31a8015004603540788da11b21365e3168f7885930b241384d958c6a1a1433f84b1096616142bb906b0fd125864fa899313f627944f589610c4e546a377c62d096612d410286ee9b2318b4891492988fa4c52393c1a90b951bde23d91928a8b18dc27ec62f0cb9000e70084fd00061bdc39384b10a8a14048024727895e13d427d8ff68def19fc33b84af0dda1bdc27a8fc88def12c47e546ef8c6e1872327ca9109722a622c9c609043d13f627e901d0006164c1668fce89fb172425784fc8b9312c480145938962400c279867f0cee1bcc257901d09fb13dc7fa40039c86000c27e8ed28a8b)) (q (ReplayFast.packedGroup 6 0x128c46688cf21fa1fe4719865314a11c9e08994208ca7009c2098023136a000c54c8ed3228e1ddc53692d7070a07945654615870a4be22bfc8ad114512ce2bf88cb00462a64310802709662a7c2fb87268967008c4a184b3153217ec4f584770afe232c3108203004e052c33f86770962007400a85d728123aa46d7841301f604040c885b10eb20fb45289003201a545495f878b142e4a1c8ed45fba942009a259c57f0966232a2bfc0270046251c2fd8653151512ce01189b51286009c3128727096652844f544b3804626d43128647119e1fe4a0c8a35119a44040a584b1096653a48c180fb14a215fc30a911f0f991c9e0118647119a43f425887a10e4e382c80191230c722a7c31e89eb08ee37242d88ea88e4f008c013880b13d61c9c54f85d71531202e23b8023029612c488090fd29d208ac6e480fb032216b43ac9405153d009e01388cb024f417c4a34027804e049c405895d0bca271a405ca65024e17544a7880b08c218c476e87af0e0625843238621130a177c31c8ad292c3233446988d921fa1f6443b93a10e62123c3ac86e32b35253e3aa8a649017049c01189750bca2a62093c1270046009c4da8edd0c92233488086390c7a202a093c471024e253ca6a951310e9253e013899d12ca3b741f88471220218e431e8a3d1b6e276a093c471004e253c093864911b221dc246844b12c2080c4b4911f12dd25a624783fb12d2447c5094969829654924b0c48f029625741fd9525132d049e01389a51dba192446690fd0c7a049c1dd494f88e2552438e885e8ae7189432286030935009e01185730416009c4b08942804f082c0138015030e12bc4b485d5129e26147cd85d71c021db46c98988929f11c42278625239a191c46788d90ff221dc4a7849a92d3113c3128684929f0fcc22792dd1e3e29e24a5d27d119d24f6089848312670b9c1b2835a8f6f112c3db483ba20243f48778e432741202e011897513d641dc54f47b787ee122a377c40725f11a263b490ac8aeb202c71945738ae6009c408863126e6156a2b9c57511961a242b984f3000618042ea89c10c8a233487e814b096212cc71989a50c72045c2bf4689841615cc01184b1004e005425781870d1225d454c81671ea23d4c27b883b1eb11a2622785750ae6000c46586250baa1a162388f308aeb194c2b9c027003a15cc46589470bf217bc4bd8ab70dde27bc0df81971bca42147c24573804615cc5459079004627ac23b8975029612c42598583051e15e454f954901f6177ca044573896212cc2b9857512f627bc55686231ba60c144668ab70c72501a2bac4b10296160c2bc811701f6552432388cd220243f4a7483ba8ae718f4102907912f63b7489189bb0c3e113c56c8ab3209219122adc6850cee1c54acc449b889e41d21edc29f07b5008e2b9802306e2126a1ddce3313bd049e88084b1096625a423b94071b6e18e452e40238aea232c1dd894b0c46008c2b9814b0c8e233487e8e330f6e24f2011c57511960eec4a58623126615cc00e80230ab636d4093455b8aea232c1dd894b0c4615cc0a5855b127a11cc43f43f1919a19221ddca570aea232c4a7897f0776270432388cf0ff2052c342867f0cee12c434483f109321eec9ee93170e06392c50e4a579cda15ca4bfc94f12fe15d44658f9115ba1c7452b8dd3119e1fe41dd89a528f2059c52c4add9f2215d4465863d214e23a423a8a5715ba0eec4d24f918ae6052c3db497f8aea232c2b9814b12fe374c46690fd1c661edc4b44f658f7647b24a7cd9d0ae6253c736c36309371eec24d494f8aea232c1dd814b0d0a19fc33b84b10d120fc473689a50c4a191c3dd88cd119e126452c90fd0ff24c5c8a3894e9cdb0eec2ba88cb28ae264c525c625126d0eee3dd83ba935b1c0c31893dc92af021c098440188f210024a7ce33149524de23a887e92573f0c81c83351e791fa607583228937126c2b9464da81a190a2b9c5751196255c4e089570fd215d44658e290c9a24ac22e8677004e005486288cd119e43f43fc857304e606144d68e331cda1eec21989c7132e05ac7c88f648ae715cc85f47e98aea232c71489570c9a24ac31290c5119e1fe43f4893708aa4b744a747e98aea232c71489570c9a24ac31290c5119e1fe44669101216e1fa431c863d147a41dc4ed4abf82ba08423f4c5751196189486288cf0ff242dc46687e9029612c42598abf024a15fa862c5752153191c465492b92ca2574a09892a9d93115496e4ad98baa000c56c464d9b6215d44658957138250443264a75919e191a326c6850cee1c542ba88cb12ae2704714864d08ee191c466910121fa53a411580fb1d9242a453a90bf8f76367a764cdc90eb206440a584b1280a3b22200c40125ed42a6a1691471309255e34286770c62255a83bc4771b6d3fbe8da8f8f852a0a8c83b4ec39d863eb2773c3d1088d3ac615282a11d613b467818fa705f640c2736c93d145a42dc4d24e1f88ea46ea4fac45d23711fa632388cd119e43f43fc94191c6628b229ac5ff0a6919364fa89931be2276a2bac14b096212cc4a387e90c9a195c2ba47e98296251c25884b30fd2194494c47e982961fa4738845d128e192c89184411dcd37460438e6c95bb23a432384251ba12b6655985e512f5193e3278a8a9523062c1114a1d95ba25a24b0c9c1136a2a4454c897511e3) (q (ReplayFast.packedGroup 6 0x39a424a8129081a0dfc77a44958252004c01080ef08d204a4009802101de103410186810cf21a2c1248495015e37141ba44958406125434086790d1609245068dc588fe267224ac40d0252004c0108e69065e1254077820305be0fcc123824906ea02bc6fc8a15089a11b46e2886d2202218c78b84470902460c4eb4f1784863e6410b84611e9a0e5450844959b423bd424a83749dcf54444364edd8202214a769c45d22613ab67e982fb1f3137d66fa82fb1c1d39b623f837a9cd3032c8a78e5e8b5711e422d9130892b11e424a9130859f0a441bf40af848a3ebc1218f99048a4514148801300360a5474692b7059e02cc05792a925463dc47e784f303d63f2c7e480650b563d3435088009cbf397c4cc80d5146d397e06b95429c870914121953b1f5d38be23f835e9c1728240698994814b029412e82d09c0309fc8c04de180ea2d7a6cac47d105e3784102845d26aa1ef49a9849d018e3b9a6c9d477045529fe00b800d14fd33661c28405078d30162aa8b9d8c0a167a56ec46d29992b66237925c95a7188c42e4acb832e177c7544ab7822a4922559c483022608c2001c48300052ab68f88579153f064438b92fc95331ee49e44a8b8c664ed253fc637138e04341194a798bbe1912539c45b0c5e4cac539821e8367163c0d985cc94e720bc0248de0863f4ffc18f8db692671384a8b43bb85ce24cc1b28355225e0eec191411d85ce039408e93d294db106c0fa4815889e205424d4a6583be203c2454a5d8972154a52cd10121dd000e31b90f3000608d252bc631276e377450c93fc94a711bc528d4cf045528f62388dae9473065ca5d431f915a2082187c30f063e111a053c06712a5028605380a1005128d63b481af28d1130e01c84c28093030402480029463441c516c4350441265e5378165136d19c633d8407070a19f43388996943b18b431b8469043e4caca1590f3046a03040014a1988ce51848eb87ad0e221a32106c16507ee47ec1064a178d42165c7b746d78df61b5c346402d80ae00b48284a138c421912505c58b0b69280604a91271c5d04de09b91bc93f7013475e84cf0d621eba001c003221127be001956093d7000c97a49e5800654fa4efc0032411276e001928c836f000c0db49cd800644b24e3c00324cd2706001947287a7000c1e9475180061d424ddc00329ad26d600193708243000c09049a58006488a4cec003240d265e0018e689327000c72f41b9800606e24c4c00326392616001938e92ff000c8d8468d80061a32014c003005125ee360805b053e48f43608697053e465a035c13b00d525d602782b292df0ab4988496985823ab2164c045059125960f2917e92bb01bc15b922c929f011c264494782a607840218a1892870bec65248cb80de0af4916480b856e4b7a3e6c13f23fd1e861658ede8cff0e7c537466382ae198c21a821e8cef11bc22786250ca74a0410945fb87ee42ba2e4c167041d15ce27494048ab7110c21c83c28967093418040e78006039c8cd44b19ee63a3c0e18f4e895f30147a48f5d073e3d3a24cc499095e336c2ef8cd8895f17942ed8cdc89332e745d085d7173d008eaa680228777000c357944e824f00448f34027a1aa3c5c2a890b4804735ac6b685db17a100763868c18802b101496b4003824e232caa48003119a049c85440038006008c23881271196009c258910121fa4e843ac801d21de0644a3480150c4a113c1dd8ab70b5a3cc21ddc1271196008c00a8625004e440400e90ef032217fc32388cf11b21fe443b90f10936057495040158962009c0118127119643f49d0875922020074877819128d211c43da8003002a2adc2d684130e3a2acc529862125ae29cc2258f30802b12c40138023024e232c87e93a10eb2440400e90ef032251a42ff8015095e27342d89002802b009c81f84b10046049c46590fd27421d64880801d21de0644a3495490c8e236443b80150b5a16c41dd4015802a008c2388027091a123c22583f304e229fa1ddc0270bfe1722138c75527f100562348631004e19dc00a827104de05fc3aa948d2ae5052e11d86a1007e4e8a00ed0fd004611c409388cb0bf627ec310814b0c8e007446c899310ee080ca6a83bb13b6447c246844b13c9052e2fd8027000627bc2ff802321fa36549d0401d824e232c2fd89fb0c42008c3238a01119e175c3fc857321e2451c1f9815d1e3e2792001c01d0966156c0118471024e232c00185d50c922334880822d01f643f43da91390e3a049c4658023029612c424c8de3214626922adc1271196000c2ea864911b221dc011847129aa008c09388cb0006175432488cd21fa4e843ac8027003a12cc88090ef032211c411680fb029612c451c8621093221fc20983ed145a09fc2ad8a0b146214d622593928967000c2ea802308e2049c46585fb029627ec310887f0c8a277c46c887708fe535408b893313b5007600185d509e6049c46585fb029619fc33b801d002a192446688d921fa21dc25985350776276ca9280b30de6427a327c3f3091d14d67fd80228967008c23881271196000c2ea84f30c922334880822d01f6052c2589348895f271c2eb89cc804712cc0138023015612c425785830a69008e0118a8b0006175401385fd0bee232c54f8a990b161884329864f0946233c45593b127cd194e01180271516000c2fe88cb1532) (ReplayFast.packedGroup 6 0x1a8401f92f284a727ac2118e1d0de2414c148824307fa094c0ae867f14de1dd4529467f83821dbc3a181e90f2d0ff63bf8fda84a727ac2118e1d0de2090c511877504a60ff4826867f2131288e4f5842320a609147a681e107d927ae51189ea94df1e3c3c58e1c93d727ac0128013030a23547a64a539f323f5c7ec8fcf1e9a1a7c3998599074a1d2c45d4a2393d61064231812c93d7004c00d8021144610643aa89ea944700944084a13889e49049d24269a9d209a49ea4981a7aa27c24b5c245048e120c4b549458bca284a46ac94511aa26024a2c945144629da106c0d304190876318821c8edf41f412282431f0e41b48268f6700ca0e7401d922f2642426c3b790988e87090c12983fd14de1d0c8264a2f88f225624fbd14715a92566123824908ba25624d4c70327b925ae089835492c7091c124845912b337ec22345b7840a11f476944af895e258c51785b7084623564ac896a8b6f12bc4b18a2f0cf20914009824305ae1bc426689f71f36294c2db8feb0b363f722dbc3e3048a0e744b589a9150229bc0fd81f10c5217dc0c88a7b0b16190c46688b30b6e282c46a84f91f65294e7d4859b1f3928be122824314a6333c121824511721e445178fa90b323e8a517c245145e3f0414a8e9e94a728440b88994945f091412183a50b32284445c87911f720a5474b4963848a090c7a48f4b1eba28bc529896314220e7c2098f4e94a7090c1228f4b145e39cc7a480311eba4c8454a44af848a25147a5894514a612bc12282431e9239cc7ae803100b62abc1f991dd25f60b5c414877b222602647af4aaf928a294c2578a9588223d3a257c94507c6090c5138a11132a179482d84af0f1e3d82529c243145e09147a54a2f9e920a54739495982e22562511c165138527de1218e911ce6476474f859b14ed26de3178f78917322e4a688fbb052a3e924cbc46f091925de20886f10f310f8e1f1894d8f724d5a4a2c16702d626a249fc19714a50f8e9bf8679002617e426680250bfa062c00d8243016220440f1893f12ee265c4a289b71ea23bac7398f4901aa034c04383e2927f4dfc2fe8025102217e4009801b0162253434085ef09e219e4266818b048624fc4b5895902e227da49fc243127e05ac4fbc9f71ea613e47a849f79cf639e473a84f71cfa1e443c28e77073e3a0249fc93f13520224a81494da6fe00942f780130bfa062c2fc87b90c5a006c121898114ee2abc51189f71b2a2a541fb93690162253404491d90f123a3a511cacf1302006c012862d044a065c0df9369155e2604009801b016225340448e8293bf02249d348e18bce12e42c4859e9013179c404483586f6091487f893a892b24b4a1a89a0878706bc45e43bf8f724d8a1bac6350b021962167c453239904b600980250492090c0c383c2815f092412182cf077e1cfc0578463078902be16788e1106a125403f80af1cd204a4517812d040a0dd40098021094244c4077845d28750dd605782cf106a2384734849500fe28bc11b812c845f03ec489412d8492278498189e1049229241ba82df08e604b411787f091c320d424a807f077e1cfc1678e690486120423f956f13c20dd45249329230520d609482431cd20b3c1df8e431de20e7c77b4495877e0b3c0578e690252090c12282d105ae1cfc148801304920084378849506f60cbc23f8dc707d2171c3ba877b106a37740774835848a090c7788ef31dee3bf47378ef903aa238224ac24500260924121802108f20fa41f387750ef6171c9a6845b01de3bc47798ef71dfa39bc77c839f03aa20d21dfc2cf015e04a41228243077e11e423f8a23015e0b3c24a83bf08f211fc094824513be0fb43b78da293bf38540948013003602c40e08e69015e0b3c1df848108fe10d414886810492090c0f081af078613c44ef8e431dee3bac77c8ef1073a20d2721c013004203ca4efc1291dda09141218fb11f2e3cac4ef8f4a9c2b04a41df847908fe0b3c05786f11b470dec70e4a2386f60b424efc39d06e90efe24a82cf015e39a409482450026091c124802107d20f9c25080ef1b42111c77b82431de20a4400987710ede3bf4aa28eff0b563bac1df81e123a516ae1ce8f3703a645f2250c249048e080c2348446892b3f5c0948013004239a478280ef0b5638542348e6d22610dd64f0810114910b3e20880af825239a41ba84951412103416780ae892b2824009802101e637121bace69048e092472184a11b420dd450a847908ba111a1bace69092a128477b8da11c8604a434086790d1609242428ef506ea11fc4ce914f08c6090c7788013004a28441ce818d1dd5128624a81290d0219e4009868b04920084077820309423f1c2d5837508fe11a44ce44a18252004c01080ef0406390c24a86810cf2091c00d868b0492090c2d58a1509423e646d18f17144611fc4ce89df042e28441ce8f4c9e2f004c123801b004212040d389df12c60fdc5084a23941a04a45114da38252091412483e7238e12045068a239dda443c4eb44a18026008407785ab142a09141248375238e12846ea93e689430924122847f07d21d648e3819104063c5c10b846114220fdc4b18da303f606bc4eb85d5144611bc2508a209e2f11fc89845ab840616aa721c4951cd204a400980211b8a03bc1018df90b560dfa6fcce431f8d371612282431de23bcc1498ef6892b)))) (q (q (ReplayFast.packedGroup 6 0x3bc16a861b04863e9c81d812d06760a5417a82f91c2211ac198433b85aa03bc79d813d20290cc619884af10c50cc61218fa700620b5430d829520760cc417c884d01de04b42358431084e123443987d90d363cec19d834d026a28ac78182fb072e1ca4414911315991a6e077869b0cef19dc781469ba076090c7d3883506631a6c34f892d20610bd617a833114120da4515483584863e9c018829520760e5c41a872e872f095412b9031072e24b63cf9036906b1b0403091748edf0b5417c80ef207604b470882431f4e078c2358435146620d43cf90370ede3fa44968a1506d2293c16f8863072e1064534492d8f1a2aba41ac0ef05aa40ec09681e3146620d481842f981de40ec09681e308d621b447a82f9091a28cc39688358e1a2a323b7c24904860fcc1cf83c514d10be61218fa703c61a1c33c876f14660be438a90308edf03bc257914f0cef050c80a461b8d0e1a0412291a91f7d12be226844f13311256278857885ab0b5424a847f04a6283224ac32f0d0e1a04391871d1fa90f8e0788013004a092412181871ec2369446a42d59fb6090c12282d51bf10c96122824305ab1e348a241e38f761174123824908f2386c22341e187c6289a080c2451f8903c607786870cf228a2077c0a701de24b40788941089e11c4080848d10da440487e81e103c624bca7493d701f6270c49d41e3814e120c719893a8203029c078894108e203bc496844f091a21b487e81e1020224ec38e876f1faa119c1bd4101848a091ca88810083c31a1c34087170e464f54080c237125d03c63dd80a708ba1a1c34082470492386c223847b12761c8c38e903a81df03bc05384a108f624ec38e846b0c62078a077c0a7094203bc23f893a81df029c1f1810109421a1c340832f0e3a3bb4391931b1faa078441a40afa2224f5a053c0f1094203bc09480a7090211fc25740a781e2128423583e3015e01d4540844b091a21cc3ec87f7229e032c2348243014e3e6419282d502650c9603a8a81148209341298a26814f0f8c1928129014e03c425084690c6200840f08dca864b04a41f180a701e2128423580ef12a50b5603f824504863e647d78325052a1c0c16a8a26892744ac7e140af81e211a425083e30492090c24980af1cce078419287030f3e12544f886232ada374c225896113c21e3c1e2449581e202bc73384690942124c1f181e1064a1e7c8a780cb08d60924121839308fe292420383c4892703c4080c481094103c60808237092a19dc4c780f10196186c08082470486397c4de84670c46374c195953711a61c0c07d87d90e5a1c5c4e140f18cee125409483e30026091c124802109261124226899901e2368477a8f0903c2111a249c677092a263c30d849310b919de24a861b139219dc4d449c9892a186c06a90a313e1125607789b1092a0354546449581de186c4d894131466119c3128647119e1fe412482430426083c229815d1b4a29a2080c61b01de12540808a4f1362279c31287dd8fba460a080c4950c36288c236861b092a0f8c0778a230202263ca8789f0820304a477682470492040456c8db91e5a3cfc224844703c20dea4d4c9a1131d12be2578ad5149d125624a82050c3603bc4d4846b08e244c454684671b8d26a631289a110fe293a4d0c62512c7113cab64495840a186c12382491342258c24a844692c7119c057461b87c603bc4e88aa3089e01d45408471091a21bc3fc89f68b6f1134ab640ef81de1eec8a781290d0e19e470e8e670e29078e4d4913e81df078c2db8a2f06ce04a4009802101de117423d91311b42382c3dd93e48b6f11ec1b1896283c711e43dd81e2893b37dc6dc83351c25078e22e9131025216dc77680130036078c9f2849f093a27246c482cb0c3646544eb4e2f889e56b270ed3b703c5292652a8a491c2b188c700c44b1e5d254e241895314c1371e4d88a33283236f63fc88cf1ba5368e2298d8e999f0924121922095ab11cc4f34a218e3a293a501c35f06f50f8e42d83e2938709141238e2e92a71ee455180750e3a36f4540449588d621fc31284938c42270a0f0c12d092611ac23f837d095e078424a8a0312a650d45304495892a27744c7862510fd1256851849483c310441228013004a0f649f387550eda1dfc0c583ed03c255124f5d14f01960e4a257ca4f128250d44f3418d88962b4a096c6870d0246a42498435048e090c1b7836513d604b419580eb027e050c3dc8435048a090c0c684af1d4a1e0c93287ae895f28545068a2719aa1c74ab2418d848a004c01282430f1a1dfcab7818d199e12bc5104acf8e3a2682557c24504863efc7d38297205104b6240836f092604b42c2814526e622e454aca1513ae26548518a26825b0c744f5836506de1a1c34091a926e61a042bc8149003604b405584f114f7104c8e1412d802600940c3812d14ef23547aa4a6f889e18ac1084a5394c2288e4d090a313b927ae1b78493086a04e409a824704860cac9b980fb022a27ac45c899493d727ac31288b9142a54dc4eb48b9848a090c45c49eb848a090c3cf9385144e22e645c878d199d04b622f840702591dbe12382491c26111a3a1c4031c0119fe08a858512390ff6436910121fa09a2129c2910cf209140098249048627ac0e084231c3a414c3788253071e13341fe956f079207841f343fd84861dfc826907d2106) (ReplayFast.packedGroup 6 0x402c0268fed00d629048168f5f23ea3a8426584ff1e1a521c7d542b58056402c0268fed00d629048168f5f09e6149c75082a500ba13ea0fec1fd04f72904816869704a907f60268fed148240b47af802b201601ac7ec89411d42011c0fe402b80d61444015825589963eaa015c06b0a2201347f68fd9148240b47af803b054200ac750804723ea40f40fe8f83038a4c820fed11900a7051480c402b80a601347f68a41205a07f47e1802b12f507f60268fed1ebe29048168f3710621f94150806b0a22386446388fd1f06389c09490190aba33342c34053809a3fb40358fd9148240b47af8e190d7e1b0435d900b1f8640e4288896f118e23f49368fab1f06169c7508f3700b2070c0a881fc809b3f64520902d009a1afc2d5900a809b3f6470c804d1f860ad412a8fab00a61ad418992e684f30c1c82c42559fb201347e182b500d609e47508a41205a0a8c12a4279808e149c0f792de84ab01ac12a8789207909567ec804d1f860ad40358a41205a3d7c45d88290cd2095413c82bf1d4109e627984ff20160f5c47e92171f0509567af88bb22d6239c520929f20590136520902d1ebe08f413d8fab052e095413c8ea10d22013478387cd207a22ec41488310fca024c80c8f3d24f228b23e6c78900d51a4613d8fab148240b414b82550d2e3d7c348903d22de22ea348c6b1099d09e67af803b00d63f64023852723ea0b2c92f81ef24a202d43e68a1b207a3cf47c180551e0e22ec05e8f9284ab09ec7d5806b1fb200ac75082cb057d00ae2798a41205a0a5c13a805b09fe402c80c802b009a158c78382551052444c348827884ab01ac12a87fd206500ae015903310660bec9868f069067290481682971ebe00ec13a88331052444c13c85630d231594495427b84f613cc26542bf89e6144a13dc6b500d62904816827b053a4644750427b9fb2014c15f9301207a01ac520902d04f63a84293851383de0abe76f901884f71a4c02d827a80d73f64520902d1ebe3864811806b1d42141c157900b0a263fb42d586911f56014c980896f207a3f0c349829d24851a46520902d1fb20abc80585131fda16ac811806b1d42141c7af869705461a449218fc28d232904816806b1d420a8c7ec82af2016144c7f68f5f2046074428383d7056a07cc5cc85d18a1e40622d5c6c10d763f0c81c807d056a2462289ca41205a408c0358ea11ebe0a9428985ab1f55144e520902d204601ac75082a5055e402c2838fd91ebe38644b78fc30d8238143f288eb24ea1a4481e90330f3e4102157cf5f204601ac7508a41205a141c02e82af1fda0a9427dc8871e190abe520902d0d7e3d7c811806b1d420744283802f1fb2386427d8fab00a64c0481e86930b32237c95d829d1f063f0c03c82ae89f707446c1406ba04601ac7d585132016290481686bf09f61a5c7ec8f5f0ba21d5c7f68b95111e23ac37382971f8649b481c8725203251c48194b95948240b435f804709ba3e0c9678ad58a4a40623abc2a12561174614882cb15a9144e811806b1f5613ec7ec8a41205a3d7c2898291056e0b2c7e192b31fd9144e811806b1f563d7c520902d008e13ec2898b951fda0a841ce8cbd0f321d5c2e84b9580e2104c05a4ad5a5623fb227dca41205a13ec805901928e22b362b19033155f1c9481c406ba0463f64520902d00d613ec8058969203101ae811806b2016144c265406ba032290481686bf0d6a3f641608f351e0e011c7af8525028a01ac15880b31e7a3f0c036823d249e3e0a540c78b208129a68c48fd89493402c2b2901894831a9c80c8523098d28b62b2900a94531e447f64a238ac640e2505d2fb128f1e1481e48378d9a01a44a38837247914ce2e09022876f408c14886e309e63ff4505900b0a6605141db8fc324da40e45118fed05423eac6c587252065288e35f8a2300863d7c43c887b22ba1374513c3d71f05288e95692b7038207ac7c192b90b2e3d7a50ec06f008a0aba1dbc6bf05220a5c14d8fab1fda01146c582c5256e40cc81e8f830b2a137495c8889038e454c7af8699076e3c1c18a92b49417146480c47518ea2240635f8901228623947af915d125a13747c147518d2a0b2c16082b71fda3eac7e18751258e38847c18f5f128e239a4fbc00d00221594489926a93df11a4ab349e7846608c43048a2c93c301640e591ef288d27260198ec693870e840e78b94937b05440e2819c86ab11fc1b2942f06a926d67c58fa0935306dc11c435588fe0b9c1aa828908ce26a44c28207298526a6233847f05ce37ec1ddd18507752666270921a92c3113c7984953889e21b443791010ff243bc0e3821092830a94985475180ca1d42394c4070e5124ee2eb8a0a8bf7112c2fd45c98c521722497c2052661131601e84c491930a9446443fd88fe0ff21e1c413078524b60218dd4836718ec0d948cb8942287241ac53111950aee15d905484b31a8412c42c98d520b223f4c4512a590e2610283888edf0804a454751853609ea394c47f0ea11a6e31c89b48cef11b49c8461ba1ee398a213c46113dd0ff61b4939687c7109ca834397a0e619121a6cdfb048e092416a9490867711943f4433187fa391217ac6870d020b548d482f485f302ac1f142f581de0b5417a8e9d028a405217ac0ef05aa19dc07782d5207604b40f180cb229e0bd4519876f08aa26c217ac0cb229e)) (q (ReplayFast.packedGroup 6 0x9ec7504037807e3d7c0318fab00ba001475080371f8600ac7fe8fed052601b4811807d0a3e402c36288371f0501f601b803f1ebe01340028ea10cd60fb2036c037000a3a8401f8f5f0086013429891e507d900fe01b8fc300c63eac02e804d000a3a840158ffd00da3fb414983b9258e20a4811915d0a6200fc048406d80ba018c7d5802b1ffa1e448118a171102240c2cb8787207a0e943a3406380c6408c3c880051d42018c81192db1f0601b47af815100563ff401e805d1fda07146f4894680db0014750806320464b6c01b82c707d9018e0028ea1009a018c8058ddb0486017401b8fc300563ff42ea80971ebe0b1c1e0807d207a169c2e7869d0b2a1a3c0368153125a22244c2915302e9025e15f805d00563ff404b8fed207a1a748a485a70175025e0028ea1009a018c805805d006e3f0c0158ffd058a025a0bac4c31e0d02ee0028ea1006e3f0c0268063201601740158ffd00fa3d7c15f80979e1640f203ecfed006e3f0c0028ea1009a018c80586cd1bb60b2422f805d00563ff41e0903d0b2a3c547c18de724d23ed2031c6a90da6519a02ec04d00563ff42798a81204613d480586d300ba47dc7d5405d809a0014750802b1ffa2a0481184f52016406451d8f0709e61b4c91a90330aa20bec7ec81450dda4aa43528043207a3e6c7af83a509bd0136002804c807f00ac7fe803f006e3f0c14980051d4201c448b922d0f0a3e0c7af903d038a05442cd92a4800b017401b8fc300b600ac7fe803305320014031883d0fca223c7248095204607247c18917012100160028fab00563ff427984f920161b4c1d9406380c6402c01b8fc30532016c03e808f0ac6406203eca4900c700dc7e182992355001601b8fc30532016c0158ffd00661a84031807d0fc21f7c8a9916b22ba1b6412b92fb07220e6c80c80050aca02468bd900a800b40f435282f300563ff46f789fd22ba444c01b8fc30d4208f42538e171e7a023c04b903305ee1c1c2b1900b0d9a001434788db0666162c4348734811f3f0c81c892b25dd01f601b8fc300563ff403182990066392482790231f06245c80580371f864b0c5054063806e3f0c14c805b00563ff401984f90a06402c81190190aca1e1481e92fb1052444c13b8563125500de01b82b91fb100de36a802b1ffa00dc7af80631d42023c7d58fd923123cf402b80911fda0f6c14f84f309f2140c379900b20461a94a70807d207a561c4e14091811e3eac05d80631d4200dc7af83d7060e1e443c38f831102408c81e81510ffe05d2047cfd9011e018c750918905863cf40958f06811f406405d80631d4200ac7fe80371ebe00f436a8fd923123cf402b808f0fc21f8c8a9916b22be0c1c7f680911f565224279852b0a2e408c80585970bd64b847c191cb2071024614f83b8811f00ac7fe8091011e13cc281948920463eac3c8829f1fd907f603e82b28177018c75080371ebe073c0e182b480c700dc7af86d51c324b347d580631e0e40640158ffd0a5e48d4819855105f63f64297802b1ffa3b7c37684130d4a3fb481e839d0b36137a031c06f203214bca404037806e406202ec0bb1fd900de03186d500563ff42668ea1006600dc279852b0a2e408c80585a900ba0f5c03c92971fda09540ea80950fbe45747ec918924023cf41859038806f133475080630b4e1b540158ffd11fa402c27c803720461e1481e81fd1f0610dc0158ffd006628a4827829f0cc907f636a803720461e1481e84cd1d4200ac7fe80630b4e23f480584f9246a38641eb8079252e1e2c7f6897504aa3eac1cf8d9f197900de2668ea100563ff403185a711fa402c27c86d5246a40cc1228e190b520f5c03c92971fda25d410c825503aa3eac79e803703f9133603185a7106a14bc93090230cd616a2183c02b1ffa1e443c390231bd640f2031c06301771e348204063a03229a479e80bb00c63a847f686d504324b9494b900b1f060724183829f086f3eac1d9d4891fb10c1e0158ffd09f2334453d8b9884331b5491a90331fda00ac7fe8e1904aa0c1c805807d27ee23f44ba855d08fe3eac1d985032046245c2df87850b724b5c21b8443071640f410c839f1e0e0cac4a143b380563ff437986a5207a410491c878b20450c1e36a802b1ffa00cc27c8fd90696522481c86f31f560c2c35288890da240f205dc0631d423fb470c84f30176402c28d807d25ca408c4ba82551f5600ac7fe9239207a0afe3bf9040817702ec80c42559c320a7c7d58fd9009e4b2c9e583470766447205dc0631d4201742798fed00563ff4295902309b2222444891530fce37ac720903d07823eaa031c24500de010ca1b832f04aa19ac0a9892d09e6147c01481290212402c05d8f3d00c6222c26c425580de50dc23f92d707d6095413dc52f20310956021824500de0e2c0148443286e11fc70c87ed1312042a026cea1059a3f62015c04d00562b54750402b8056095481686a700a2406429184cc84ab013413d8fc304aa402c80c852120464c247d58d8303aa072c15aca271fd909ee02d829d009a13cc01590190a42143c811900b141e1f0c81e42558ba201320fec0491e0d01ae14889191fb10136792802b948240b40268fed056a00ac1508254805700ac80582b503fa3e0c13d804d1fda3f64520902d1ebe01ac81e894112163a847e1804700a63632035c2b50056) (q (ReplayFast.packedGroup 6 0x51402e806100362a52080c0ef027e453c0a28100812303bc09f914f028a01742318091017a04060548013004a061453b40bd943e1c34504409181de017409f8139028a04a43438681048a3c047de8f39017a1b1c80a872306d2287c50480df132901760f1810101220174122824302ea183c21d8e3110fa1ebc3bf8e0c82eb03bc02e8091020205d412486810cf21a2c148837703ce267409f87a50892091c122813906be1c5c8a78061028a090c6e280b308e2123443690fd130212d42948fb683cf0a440ba80b588fe0dda00dc57924ca1a04009801b123a147405a85f109e105d607782470492047e096949082030174048878d01de090c12281451f6d024e0a88035001d024645c805c80c303bc11b8db3025a0dda02ec0ef048a090c080805d027e0c6418e8091023e1e1c3d4405d8202017418d82910d0219e4122824301261bcc0308ec2823f20b48389057052a3afa030c2f901dd0176080805d0486091c195845f00c203bc14882450486047c0ba8fac823f1a0433c8013004a1bcc055811e82030a4407786870d0219e40098025020204fc04986f301561c548a78d9f023f061c46a8f608127024c08f4175a05e0a5c7e2411f84863eb2080c243048a3b0a049c0930201046651594cd14a902ee236846f13b902ce51989b101be2a3204bc6870d0219e43458aa324222b1c5308add13a1024e14b902e81233fbc8da9047053a41a2047c20308ca44c203ec4230f35014e87e910100a608aa037c5d71e6101b62fc8f7880d70644a6440638b761872030c245048622e4761405d848e090c232832a80b7440487e94eb00a74e246e440418906524201fc7b924fd00de08f8119005206dca98402b87c20f74223400f80be02f43e4400580563ff4002902d001e13cc27b85050a02402c80c8ea1204600dc7ec803f12d2124a01bc005205a00ac7fe800f0a0a3a8480c84f7201600dc7d589691fb100de01b8fed001e13cc0158ffd000a40b480c84f72016014c28090230a0a3a8402081e903da3e0c7af8f371052444c96c8fc3007e3f62020c0371fda003c279802b1ffa0014816901909ee402c02985051d4201c428090231fb200fc0a28fc3243e02c47af80111e6e20a488992d91f0617042b28912806f0014816802b1ffa003c2828ea12032140481184f303de1e847ec400fa0320104750800f00563ff4002902d0d2a00dc3ef87e522ba23ac26d805a806f0104750800f006e0014816802b1ffa017428a856509c2138c8118f3d00ae38fc75b8f5f0382072c8f98f8280bb00ac7fe80411d42003c00280612059016600f8810809b164c11a40419fb20014816802b1ffa003c01b90190a5a051428c90230ea2402a007c037000a40b401580412066003c75080591fb1003e0268fc3052200148168e19054a0a8c7ec8fed001e3eaa026c005205a0a7414b8ea1009a3eaa020cfd9006e00ac002902d00823f0c14e8ea100b30edc29690188083001481680411f560a8c750926d155d01061488005205a010448c8aae80830a44002902d1c32005c006806f1d420a947f6831304f20c4c135826f076219cc8b38058806f00dc75080411c320a44002902d1fb20a947f6829d1f860a8c7d5800f20661c94820903900d60d2c0068497079e0f5418992e2801f1abc18b8e2d04da003c00683b50762238c8b3867b00b30bc482c404180563ff4002902d0d2a0174031900b00821b9c2d58fd880834064002902d00c6402c56680591e0e00dc75088e52226018c805805d1fb238640208dd727ce085c2b285631c7a023a02cc0371d4223ac3f280632016024c02c901880c700ac7fe80371d42001471b902c80c338dc805405da0323fb40158ffd006e3a84002902d00ba23944758f112226402c3f288c91f06158c2b28f3d00ae3adc04781d50a6623f202ec02b1ffa0014816869523a2016e3738053201501662b28f3c80a7001481686bb1445010602d8059144e3f0a01bcfd900c2010480580371f860adc02e9023000a40b40158ffd00a6240202ec005205a00dc7e18041201601747d582b70d7e01bc9168f5f00c61d5c7f64063806e3f0c93682b7008207bc92f8edf0af10186002902d052201847d582a11fb23fb403185132045018e01b8fc3000a40b40308fab05423fb415d8f5f1fb249b481c804120161afc0158ffd10f221ec8ae84dd06163e0c79e81e71e4d018601b8fc31fb2017602982b080833f6401b8fc311fa169c36f93f700de09140158ffd000a40b434a82b700820cb49728f3d27e600fc811805d1ebe21e444287d500c201147d58f371fda0f5c7c1805f100101860378245101600a40d7838b02b50176021866b0052055c2e6403f80820adc97293f3068e0cbc36f832d1e7a23f42d3806f048a0014816895d0b823d7c7c1815100be00fc7f685bf038a0e2c0ce8029100601148b58f371f5500fe0208f07017a00ac7fe8039094e386450e91ff1f5604a411d87c8806f00dc7d5803f206601366c58fd8807f00dc7d58045000a40b40158ffd1fb240641608969028a402c059803f22a61a64783831529d900fe0348889247500de01b900b000a40b414b803f11ca444c80c82750ac6159479e8061011d00fe002902d005649dc7fe403780563ff4002902d052e3aac002902d00d248ea002c0051d4201347ec803f1ebe00dc0f582af000a) (ReplayFast.packedGroup 6 0x226c06582f50ff626fc098862f01f628c2189c2c712fa0b0c55583130bce2af2189c2c712fa0b0c1898aaa868f0b1c4a4433ba6a20cea17bc2c705ee27ca19dc5fd058e18d44f98d9105ed0cd619a85e70bc22b4219ac9830bb2261a001c4650db6039410f80ed00050c4e09484a70952022474b8ff50626400a199c295261d0cb625384a90112142a165c62f0c6e17f48a793e728561ee442d931f03160b2c935855f04dd0cae26484c7001a55da192c08914c90c6e45f859e8633022425384a90266142c44b87f4858f0c64313937f0bfa17541638983031e17bc5684319894e12ac25682c70402219c44f85530e0621b4316846f091a11249f54313808e01c405843078e060be639f89ee831f0ad40c7957e858f18b417c82c7060e1ee442d8253135627144ad830f8312527a183c2f91196120c3168637090a0b0c183830f129a50ac9f3914f08d2081425384a906f653b400f826d1b9604fc8f985490c3a170c4fd907e861f50ac9f3914f08d2081425384a902ee0c2c4fd813f002e03842a481a906f61874a9e907e860f129c183430b82ee061a183d14f08d218b43dc8e2513f6420a17cc635058e2644234862f0586129c255821f02ba1ee49a295a10cba27e471a89ff0e7e17f43138e531ec6257a163c2c705f2253449842f98c5a1ee412982c3094e12a47ff901b201a4d144fb84c885ef0be417b42fb8bce0bd217cc201094e12b4255862d05f227143138867113e154c381870d1336119c9f542f98c56113c2378201095a12ac432887509190bde10084ad095626fc17b886510ea42f217bc62915790bd625384ad0c52059c84093a485e30e1494e42d5852a22d42da42cb8c6e18bc32f42c98f72197a163c4a709564cbc315908a858b25f46db8ac0858718b403642c1840212b42558607104e08aa15fc2b701f608b49a588250eb22494a69858109c2486414742bb90421f5c15a41498156052215cc5f9136d0ade2708aac856b12b425481970b690ace04383f903bd0ac622b91a2855f09fc208847f27864ea41af42a5870a101c35980ef25ed0a861c2840324524e1c014429d81aa0e4a14cc38515090a5e6e991511b450a5625584ad10850a4e2258165280109ee397891b27a909e60bb80e684ef0d846d4426f8406198c30e426d88d25542135cde11a99095e232822084ab10f489942538bfa3ae2124d42713dd01a6034834f22f5091e7a78245848a091c5bc817117a9091e0b2816b187d09166148bbf02ce3522121c6fb29e908f61d2874b04ad00de35586fd0169004e00980368433004c4d440498026012210bc01314fd028600980a083df004c36b41ed802628620f5c01314ad000e009800283d3004c33841e7802629ca073c01301cd078e009842683c3004c4f241b98026276a0dbc013036d061e00989cc82eb004c4e3413f8026270209cc01307a504860098728823f004c4dd411980261a6a080c013071103de009812081e3004c4d240ef8026264a05ec013037102ee0098984816b004c3464029802600a2059c30f04dd029e31b867f022a48142bb40138026029a010c6090469004e00980b3064a0082059c0131fb5029e0098df90041025e41588ba8123188c047c44b2ad9017623a910a8043008400982528043008405389348043004c010899505aa1282010c021142a023c009896b141a11b402e81ff069a282416f94d510da21bc43187f9012218940f040918486004c1a68f991fb62824124821304223ab40ae83950f4a1e7c1e58a108043004c010808f8026023c5178a14811f275c053893500ba11bc0098245091a21b488090fd04d21ed438e8a0c80bb004c1238243089a113c504833b1329008623e895880370b7ca514013848a006c7e28e1b03c6017407780f1011e44c423582f526ae004c08a84831e7e2884567833502320dbc506401381e203bc009836f1529004e07882431f5a1a1c340867900261a2c010871501ee40d43d68f090c3e18b405982fb242212bc42e89d8811f006c07882431f5a078c02e80ef0d0e19e40098021086a119c6d9871501ee40d478480bd05f60da451b808f26ae025a00dc1e30035023e311808f095e02ec42e89d9299a263a047c11f1361006e02e8091011e006c08089ef094202d412282430f0650fa080c05d0122023c0808237027204fc4d88a4f151a2b0c519413f895e52aa09cc021002603dc43690fd027e04e47198a54827f38cc515413990de1fe434386810e46090c6f88acf1da1040602e809101de04041b48a15143e28244ca812d88e25332080c05d01221ee4080411f94662b0c5274101823e28842578100823f047c4f88a8d146e260487c87c0823f1a1c34087230042004c07b8f03012e188c059847110fe294a080ca21159e11c4246811910da21bc87e87f9020237c49eb89f082034f5c4ec4091811e03bc3438681048a091c1248243025a0d941b7949108ce283419581350e461272047c0ef0d0e19e412382490e2a0dc4096836506de52440478a0d142a2654102846d089e275c246806190da009687e93d6803703bc34386810cf2009438a937306ca0dbc391801a804b03bc09f8139028a091c121802508764a2441c832b1b5636846fa8a36804b03bc1238249023e03bc09f86870d02004c012914f012244c48d4801b059602a40808187199d006e0f180ef0272)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xefe27083be879b260c4af8621079708041e4c29514e90f0654b85e512e50efe25384a9066a3fc217bc295119d063e0c78e3505ee0872073c0e7229d0ede35286a313dd0ed625384ab0c46155484a86468727175c4c3434f88360f2218cc4ad095608049a3847706310d364ff85d713f10d2e54e85d7152d0cce0bf838727a2039c0d6809b03e5017616f805c856b11949b7418f80a2445c9c589ee827f0ad40c7813f06664f9c0ae834b05760d3ca1189f88697129c25683928667129c25693e702ba0e4c56842b5831e029c56b93e7229e057406582b515910c6e9db878113dd0bde75e89ee85eb18ec494847d229e4f9c0248234831f029c4e982c705ea063c4d942f5814e274c1a78991027e272c17a83f305ee256c1a682f113550bde31d8f32831f029c4e984ad0956063c23e834b1321063e3dd813f139612a40c782011cb639944c885bd0b8208d20c7c0a70666274a09fc13f05ee26cc714818e85ef0c6c053813f13a60d3c18d80a7027e274c17b8875076721ac32242f7827e264418d818f08e20bdc3ac81a70826120497b950913550c6e09f80a713a60b1e31089c4827f063c053831b058e255415d80a71592129c1d993e702fa05dc19a82fb0402391c50281e5027d0ece31884a70956227c45483b5076615521dac0a7094e12b40ae859f15ad0b1e0c782c727ce129c25684a902ba05f40bb82bb157a167c45488b30b6a064425684ab027e27cc1008866858f129c2558623058e453a1d9c0a70196035c111846514850e760d081ab01cd0c6e0c7831b27ce50ac0bb83b3073a27e21d9d3e7229e057406583b3056a27ca1d9d3e7229e0384a15830a8577029c1a382bb15ad0ec61cd89e6873f05d455b431b86360e7c1a3c621068d0e7e1a7831b8402029c25384ad09562b5c56493e70c4e057418d439da8420e6e086810700510e5624180f104610e4e31092450b3d0e4678989548713104c1bccdc300a6088613f837e831f029c0c7898b12b6088431089828443029c4c584ad095608843dd897308e23cbc2159290844311a431884a7095a12ac9db8ddd0e7e260c2ce88a90442219c75e8e52821b0434a0d434f895a12ac1a5c20125210bde25684a90b660bdc3eb842f12410bd625684ab0c8a0d2c466842b10cd063e17a818f032e06444fc8481254d0d3622583f7069712b42558397085e4a42063c41f08fa116c10193b7081247b40638379088e055407843478c462af217ac2f5095212b42da87d711a21914311818f15790bd60c780a715ad063e05382f513a6063c19ac4690c6227ec10e8051141e133c35689ee831f063c2d3833486771e243c787aa866b029c25384a91fea3fc4748851d0c01063e05382f5031e0aee3138ac8831f169c15d84a7095a0bec0c788a906750bd617a83348677070c2cf43358c420cce25684ab25210cb6203829885eb169c15dc0a7094e12a47048e03057637fa163c0cb0aaa228492a42c38b3e057410e42bb8a22180215ac4a7095a12ac16341e782e2167a053c0a70576129c256833303ce07fc31482fb11520ad416185d9031e167c2ce819102ba05c439f882f1db6278a161c0a705760b0c4f6882f0322063c2ed935112f10ad619982bb03ce18a40ff8295103e0bec409832d014e0b0c23b8db7056a25e48a3840b14e10ad60f3847706660aec31481ff052a207c6db82fb1152224c10580a7094e12b425485d90a16063c17b859f00fe06443ac815d056a10840f841e783ce0ccc05382bb0586129c25684ab26aa1c0c87b82f50bb22aac6ff856e85eb029c738873f26aa1c0c15d84a7095a12a4255859d115222bc45982fb114a16d41008553032220bc4f941e786660cb405382bb0c3e189c31a865d137e079c4f9847705ea17f44be433385760efc19989cb066a189c5604335877e029c0f389ff0402453406584a7095a12ac44e88a50aaa2b02199c3bf057618a40ff80a7094e12b42558e7110b61cfc53e8171117e168a196c7bf014d0ad605382bb12b605c4200896c814f029c15a8973065a4d444f4432d84020efc0538a9d056a25cc15d82c31512176425384ad095212ac54786271086063c17d8895032222a4285859f00fe104cabe42b5814e0efc54e82b5136607fc15d862902ce129c1618a890bb212b42cf88a905f712b42558866856b0aec1df80a7153a0b0c54485d9094e12b417d82b5116a22ac2cf8627151d0ad61df80a7153a0aec1618a890bb212b425482b50b6a27a40c886371b090bee31782bb014e05740b58e5514d50bde25684a906650bd61df82c3032e08ac41087d7056a175427e832c85770aec9b382f485770bd41df82c315a22ac44c18335057636544fc42bb88ee0aec6db42f5814e2a5a16ac37121f50b1e31385550afe167a162c4ad095618a493d8ec8842f18cc6c8418f895a12a416a40a7858a063c2fe83cd0bfa0b0c2c293af0c1a0bdc10b94f3014d063e16282f5031e0b1c1618aab137e0bec55e432d939617844dc418f858e25f431793610c5e161432d82c7065a2b040c789f2865b18bc2c282cb236d0c6616083138b5a3722162c33b068e0b1418942f5858e25f2162c33b058e25f42ea82f505860b144f6818f0bde2ad2162c3470baa0bd419d832d1126440416389f30bde11bc16242f5868e18d419d82c705862aac4be8089062617541968319157a) (ReplayFast.packedGroup 6 0x543c224425b843230e431283b48433024c12d82e704322f946b680751ab20fdc24788730fee453c065812f026603ec043827719b9086612d80930056453c065821900aa0edc5c78bdd031a2f121dbc471076e354464d844b07ee1edc6c9956b10e6072ca4c43b78c46374c79788cd11a6236422591010fee21dc64190ef026609660e4848e80ab453c07293e70c620bcc1c787552b3206e41ec8321066a01547e68f991f92161c12c84f309c620a49898fca84330b9c5e78d65191a374c46688d3071a1fdc1b08133010e3322015c4670906080c1739185023a049411c8219005603b41af8335043a047c02783b70ea61c4c35b41dd810e0fe40ee43098e261c4405a425b8126096c1848be51ada019c69d80751ab211b41fb87b710e61f6438e872d0e0627bc3c18fc6861312b423883091772100c68d844b2ada188c69944039a66374c46c8877091e0fec25a8cb686130c249de84c2861318c4acc87031c95096e049825b07b21d541848be51ada34ec6518d5907ee3b72184c4ad061234cc63b818d1a350c26a3e84c284b708141be8467090203c48a7830907162042078c40304b60e140788fb4898712bc6a844b58822524a257c623126d12b61da86231ac90e565bf950f17b903c62ad9387288a0ba40bd8028809b120c1738465043601341ca80f102ea184c883404d833e05dc02644ab8e1a1cb2254c4530425129e8a8932e89431cfc2d1449d846e2fda10dc4650435125e04980f508d63c3a249c3e1083d0a9622f8205070a069c240942125920784152446b88d6035c06a8c1688d734240698c468893313c49b8c2287cf1c3433b40a78e92240c1f340038c5e000a007c0a7001d052e053814a886f029c3e3442f814e2452005c0a70015109e05387d2883f029c461440b814e220a204c0a70cdd0f9e05388c087c3029c3e743db814e1f12098c08902610f56044813287a744a4a7443cd9ffe195c7fa43cb9abe0f062fc8374877f1524a3a43b5926e34921c9c93719d10e3623f937685f724dc63b4049a7ce01248a742cb81ca0c2a163c2cb0a89024e0498b1905f62dac1638b0506bb120446542c781262c6417d8b6b1b2a2d5c22794b5058d0d2e2368f2e85f7024c58c8b631ba6233487e8e33058f08dc5a0409388ee024c5a082fb27ae2494493886b10ee0d2c5b18dd316d60d745ab82c709190d763de8e6686972c140498b4127ae247c3fc834b071a2d321a5c09316824f5c492886b16c6374c1a542fb81262d0459982fb16ae018623b806129a90bee0498b4116660b7c23b820127ae1c7448f892325fa21440c8833904ea2d0459984791dae2d343758381081a0f9a0afc38508064c0a049c2fb0126057c5ab839306ba1ee45b5435d85f6057c5ab8477169a112c246887510d60d721c9ce67276e3774355863108ee2d34225848d10da43f43da8717220253a407d887510d6080c1ae8b6b0c6a1c546c086830486151c1c8c57b0c3a160427880190b210d766e98b6282bf024c17d87bb08b62d341ae8b3302be0d9c1c8435d88f60d8c8ad415f88f6456a049c0a705f62d34197847712a22c14229809316ae1234436886f22021fe4a7594e916c618ac53790b302be05b4007409381262dac58282fb169a18b41a3835d16650e465929335269d0d1e3de934081270bec5a68b0508a60cbc23b89510c4a0d1c5ab848d10da21bc88087f929d653a404990b2868f0bec5a68b0507220d1a1aec45d08a61eec9ee84330f562d9c3818b250e7e05c48a3824d1032205c424885706ba0bfa1c8c47b05ce0d8c9bb8813071b451c5b342fb85f6080c1c6911f16650e3617d8a4516ae11dca6a886d220243f4a7587b303221d641a6c40725ad0bee17d834b90b62daa17dcb0505f62c141a3cb3316c60c668228dd285f7029c197847712a20bec5ab844f091a21b443791010ff253aca74831916c629bc06d8151001d024e053809321e10c66859862916cd0bee1b18417235d0b1e225885b169904fe3df934c814f029c09f8625095a12aca148a74858b0e34a2f42c18eca1d8405a429985da06da053c13f014e0a643148ad6857711c4a474299814e12ac256813f03fe219c4368299154a113ca554299814e2b5c0538391027e029c14c898b03fe0b14521837105c10a6609f8629014e0a644099147150601d44aa80a7226e298c09f81ff095a12ac38e8db1140a219449293d4853304fc0ff82fa852b057414c418f8e261eba09fc0a7031e04fc14a8adb058e281415d8318852b0aec0c780a7058e281410084ad095611dc4328295124a207c9ea8dc90e2e1d64a7480fb058218e4053818f13a604fc2ea85cd0b9e502c2c784eb01ce38e217bc63909d23a1c2e793ef0c210b1e053818f2942262c053818f15ae04fc2ed8adb0bce2ae41df89d2831f063c163818f0796264417b8647119a43f4719927313450bde0c7895b027e17944e242c183220b020c7c13f031e0aec1a585e90bca2ac41a385d505ee0f0417a89f908ee0b040c8899886970d1c4c186210696257c17a83c105ef11c4797864708560bda1a5c22507990d1e1a385e507250d1e4c185df15a1063e09f818f068e18841a583cb06990d2e1a385d70c420eb46ce8a7d011e0d2a1a3cad1068e2af418c83b5069a032c45b43c9a9aa0de4436418f85760efc0c784a71bfe0f221e7d40b1ca1)) (q (ReplayFast.packedGroup 6 0x361c4f7425185ce5242063d42b0c6249c43dd8a45018e20440a9926e820318f497881008443440422583f7227500ce049803306ea0884163885b04a20a0c6238d5108e2123443787f9228e35e2141c09300660dd411082c70c5a1ee41e0839310b60944238848d072a543c436886f10e64d4445087d917ee0f2c01f87ad0e3e1d4c3a784350872119c05a951126ee0a0c1bf43cb9882312c25c870321ee1cc42ab90830dca11ac1b08c0687270e4c23883ca8727216c238950f185e31041c98c4a876b12844f74391851244d2163c6350c5a1ee442d82c7276e0cd4238870307824f7c1da8bdd171e2f145eb8be1089612e42469105210621cc07d87d907221cc41b086e5173d0ed631687b9078211c442d83b51aa235e41c98d70876b216c3dc82c708e218b41e083b52b421d4c3a7811f066a0f3422583f70f6e44146c9886d01f6064487e83910f6607b43ac884e879b35546a584b90bce0f3485d43b59906327c64a839388960fdc0b58487101e277a110c39306ea0ed4699846d012600cc1e58bdd26a208821e5c85b1aa2311c16786291af10ed6049803306ea0e4c3dc862d10b6094423883b52a1e12342338c2310e61eb438e88f8876b0dec24b4393806618b423487b90f5a453ca7c8fda871b1bf42bd43759aca024c01983b5071a32341e58cff0e1a035c31687b910b6350c1e980fb072230e46d188190fee22942ab83930bfa0dd46af84b91ad10e4e019862d0726024a1c8c7b90c6a18b410195a1276e1d4c3a78d810e2a00dc08f839104850f2e3dc86350c5a0f2c9ef8bce87971ee431681ed0e4211dc23f82e72a4a0a2c664835f010e03ec6dd43b581263594692838d191a0ed414e8c38876b27ac646438d80663594049838d1872035442d8d431b4620643fb862d26a20e4e3dc8bcf07aa0f2a1c6c35d00650bee31185e30972190c066d0950aad013622786528067024c019804d189e35b403a8d59089611c4246886f0ff2451c6bf404d806635b404980751ab2112c0668471091a21b488090fd009a08dc65194e929d64f546e480fb03221c5c3ac906b006635b404980751ab2112c238848d10da43f4066804d046e328c6e48759220253ac0c8811d08fe104c9e3838c843303b4014404d812634eca2b8ca3041a34448d68d7c806700cc0668093009a08641da4251889e112c6174219889211c4ab68647089e112c4668c2f21fa4e843ac849d220208ac0c88014809b35940198c390c4a191c46787f90126504c67f80cd052e51e46a1815d08ce0942019c093019a08640268033076e11a42db956d089633d40bf82518eaa3362019ccff00663592127c70b04a20c020fbc24f04a2124a019ca9b0382188c06b870d1ba6233446788d32202450445088ab0fee1f6411b83010ab2155c09781330e623234302854322b2141401980ff054611dcaad822b13c2272421b8a0102a21682026c219019a07dc026847105960bec1c983b78c42188c6bc439388e2191c46688d9220221dc08e955b0456123c3ac819107e64f1c23f838da29e0fac076838b00510bee6418e15193507de0668219009a32346b284770c46374c474955b119a234c38b91010fee1f6411580931cce1d6408e824903ee05f40bb802905f627bc38f874f0ea602d4276828d0dc10bee0268c8d05f6453a0fbc191009a323410e80cb026601fc17d89ef06361e0c0fb42fb85ce0c741c642498dc61dfc12442cb8c6205fc3aa841b2b32558c10e4219812608642568393089a100ca5a8d328433024c066820d044212b431182188443326ca2b8d32843311c479786470896233446c910110ee123c1f982fb2306346c0bf8f1e841b4f9c0be82cb229d06760ce800b900a002a066c093043208845f28d6d00ea35646888451019a083462740cd844208646888d6d01262f9403a8d5907ee123c43987f710da43f488080cd1946453ca2b94eb1b92032c69d81910eb250948568cdc819b01d46ac845107ee123c43987d90fee21bc4509141044a35f406b870d0aae393c1ea812f026619dc06683010e5a1cc43508081020b041438d87ef0dcd0886049821904420edc24184cd09b2130a266c483046e130e226847129aa21bc3fc9419296a308a241c9a1182d10b6312956c876f08641108483229e4f9c31884690126372ca7680c3238a10b48a780cb0c6211a410183b72b321c0c26183df88fe101c1c283eb07be471a261c393080619dc699448381260864241822087270e4c3108d0c890710b4241844d080655b43108d78890734243118dd3072655b446688d90906112c87e887719ea4e84247875907f61d0c657442d97562f74201cdd3089a233c46c914110ee096c21694d4844308640498cff282630e42568403191a11fc31884691aca372c6e982ed119a0e341109510880708dc256425b81ae1c3418141598e7205642c8421981260864261825b17ca35b403a8d59189e328c1fb846f0805096e261825b0432133426cc44908e23cbc323844f0896233446c8bf7185e440487e8877274253ac247875903220fcc96b44cd8986096c10c8bcf18723234312955b0c8e1d6446688cf22021fe4a75942d03220d346a144c3846e096a224c6250c46311a12dc25b0432024c5f28d6d1a7601d46ac8c4f08da0fdc201ca131afd096e12d821901260ed61da8d331496311a1dac4710c46) (ReplayFast.packedGroup 6 0x30cc8a38d3c80830b9c02040558c7e0152076c63f01d907ee57f9147168907d631f9496836724dc59f4069926e2cea000c0010bee01a20c7c207250904ae2338753031d02b605681ad0de2108c0fd8a0f0f3101a6000802700d21da42098e2b03f251ac0fa4069835e00060008027044e06240d98f610be63d5caab83e52b2a08640dd9546800306cc2f980272a96508c0d984e109e6062431c82f30b4e1da4941921b000a478c2c4860b0c3200047ab8dcd1ec23d4c364803d22ee3d64444888d0afa2314477866d0cce1ccc26b8f5d0c8e0a443cf88cd04523d6c43380691ea1000600284f30002409480686c9203645dc444888d22a6231447786671be6119c3d681ed1ffe1ba498494710f3640bc7d68ea307ae3e3c26b4001800a13cc179803d00023824801901d208645dc444888d0afa23143af866d0cce1ccc26b902125220a443cf8229203e3fd4034c54b0e1d00f623386e90efe0c72000c46703220014279803d0d9245dc444888d1122454c46287e711de199c3998df30002135c148893700d204ac3cf82291f663f241ee916706f908a6233930913f63982095c79907ae3f02000c4f320223fdc815930913f614943c191db000100f62799001200a00f47f8812b0a4a08a474981d105a62e2201ec6bd007a1a548a492951fbe1e0c80443e588ce138431c92831266173c305876d0eca0c7618487ae80033a6477f81d1000104ae4fd85251df204ac74941b3804e0f940d9831c87cb009c1f281b38baa062431f85a70b0e06cc7aa87770f161e043c780052022405c7f086bd0d261ccc1d0843d8e8a106647f89090ebd0f9601381890c7e161c8078f55048a178c2f48b7d17860c8614b8bda863b06245768f57044f089c5818af102ca2d2a0bdc465005203940be822281db161c80740558b0e4362013c50f00aa009c2ea825702f603b4715831d264603948a7431d8baa555410c84fa81db01540138257066a03b42ea84f515d905ee12b807702f5095e318876509b607b20bdc33501da55540bd953910e905eeab289370e2e13bc1f2832081db175431895990eaa0b2c39e87130e222bb418482c10dd213943cc85390b9e106407692b6804f0cd402a95550a1e11c431f8645147a217c46c875910ee05ec31c84ef04ae17dc71581af146a130c2e684e109d616342c380e5061208640138b1484af015428784712aaa28f43ac864511b221dc0bd8639119e2284318846504060c7421e821f04ae204430e80cb02a614fc2ac8233281513be03b871d00560c862388b370f6e2b9a18ecaef0f6e2d220bdc50f00aa555451e8759066a18c4232838f262e56643aa873d0612087c12b83d902f6039419084ef063a06f42e7450f80aa2d4c311863f16aa0cd42878b1108ee374caad88cd11d21d64880871729d253ac07d8191280a38e4270855d210e2d42287c05516a6188c49b850180562ce227ecb610bc62d6a27dcb130bc62c5a178c40705e113d621e91e289cf182c96a44e388e21eda26fced5211e3b0485844dd8c16163c54844db8ec21db426644d98c92503409944ad85ce0d8425644c38eca13a492684c281db03b4021821c899b0c244f744c38c7e1d9427485cf0baa17cc42f8587239112b623292bc894306bc00a41ad8bee138482e41a3835a068a128c7172ac9086631c863f2aca54dc32388cd0e2e03ec6ec86171c7103960728218817b0e2ca484055817a0154232863f0c62453c19a80e504a20e3c39e8755262e56640f183d90e261c4419080b50eca13bc18e85cf2432064402492fd0e2e38e218ec63f0be60cec3c58587136a40447f98fa11c764002128d3e7040620440aa831d0c42188ca2b82511a610c7621e914f0c7e0c74250425188fe0942250c6391bb2458a21ec4650c16163c12b821f01da062a18ec5f30636161c18e8fcc867b557c08d833d119909be0389522817b086c31f93e7229e10f40bb80e50942399a050c4eb28d1015613780a1017a0152169cb8b01222e1a02ac63f0b4e127449b956d2aca191c225871711b221dc24782d307f60154637952518a90b4e02a8b8684df028405e863f0b4e18e4137805518f509be8a780cb27ce05743188b89191617946448623126e31c432388d10ae2233c4508203071e0acc4088c570b1e0d8430e853f0ab21c0c18d8fce84671c0c18d41b3a0360b4c81240bd8c76080c318914f2856039405e823301ee163c137856d0abe172c2e987772035046e6e986451ac617945e540a1823612740d9821b0c7e028423889371e5e112c637811d27ce10f4733817709433f342358586893b18843118c98892f1dcc6ee44878bea4c8a241c4150e9a1d5485f9399062e55ba185c4eb0b9d0286645821b0bee4f9c8a7833502ee0394014848326460f4c05084e70615120e644863f190e161c1c3446b805217dc991877907a510f610d914f01ca4f9c0bb8029035a17dc71283d90f061db40fc80710b9d068e0d18028836746740d9443789c214e21e9c5f5005202849f443878bc64b42185c77d0a7106ce0bf838727a2039401481ad02b717dc536411b8436046a03bc5f70436507c0d494690366478403b860b0052030412b411ba83a10f4a0f81a90236061c185815a879b1d643d8835887971eec019439591da00ca1c9c24d1d4d0dd600c800d03150db635c82b2858f0db44fa4283a7ea))) (q (q (ReplayFast.packedGroup 6 0x1d6446781910ff2100468b942d031e307a08cc4770b0604642f28d30864f24dc310862500aa002c0c78c4485e3035c96942eb89c201aa133c755082e1e5a09bcbeb157631ba02ac1370c46015449b836d0bd21794695405580161eec09b863f04ce00042c380551cba07ac311893705d507ae31c8631276e37746c0874f006e07ac96090ec85d703d42aa8f1884cf002c133818f8f76063a133c45d0f76127c32488cd0c460b841b883730ade11dc2b9840d09b5090e05d830906520c9c175897f04ce02d209bc5f309c218e4941800b0f76117412184dd09de00041788203026d13be00587bb0a891376121800b05ea36c400082f18c46191c46688cf21fa1fe449b84ef09f615542f2855b216e0bc2121c5f300161eec8124137948a18c49db8ddd1b0207ac01b90ed04861874837813709b901ae87e91010c72501ca75806b1b9115ce32388cd220218e4a03955b29d601ae30b806a8adf188c49b8c5f06322faa2adcc0b0b92339a277c4ef15f515562aa80d501ae302a2aad45515f5127e23e849e8a8b160c80d449fa036127c09e89288a6717a4aac40c992fe0322078c46501e1031e6ce80c685270fdc14940b38d5e02ca295c62512a50ef61de94508507012c14142b188f20ac2138c41b04e114a60008394858b1d8c162427785ce09da0fecddf03f9149e23f874283d311fc0f444c58d3a1312285c46f1b2514262378ea8877f11b42378c7284b343c40e9849a8233502442f80fb077d002e08c85270a12002caae852908de191c46c88770f6e14ac68b95650e2e11bc32388d910ee1edc46691010ed208ac0c888d3113254dc07d94051c9a34642688d150bca12e412c850a8a5711bc32388cd220208aca9b819101f65594ab887170eb214aa294c46f176a188c32395372aca55c446688d901f61c5c3ac910110ee08ac0c88529011e2eba294c6310e7a5664a6a85291745002e08c850908de149c2d3852f0c8e54dc46688cf11b203ec88087f910ee08ac0c8800b2aca55c43db852d0e2e1d642958c1a8a5f1894068c623183d002e2378bb512ce2dcc31186472a6e233446788d922021fe443b822b21e242cc24d815100be26f401a80d10015142608c8527284631cc5c2862308e2191c46c88770f6e31bca6a8c5f091e0fec25a8c528233149c5d8942318e211dc69086230c8e2334880822b11a6226446788ab1142064423b86231b5a1d644748717103a03eca0284d109c2347c2f481191a26348c25c816b0a12167c39293788a4f149c49b86210c46187c2978531a96a112c6a7452fa58a5662296c44f21e20714722452b9c9a0462294c5730611149eaaf8936823350142b9873d08c61d542038385117a4bdca4283c525ca377c21f808304c21e543cc80b502321c043d192fe8a4b12e4285855303862e72249c4bd0976124a291c4290a43543445e451f81b60544007451d8b064c9228dcbef1c4631ea28cc62117b51456aa589368a27292c288c4af1869143e6f88e2319d913f623694d489f72e8c6f88b72858311348bc418f8c7218c49f3942b276e377498b818b23821aac3a7858f031e151c01b82c127c513d698b801f03150a3e2c1828e89df37c459441b983720872272c273009e012c10e405980b2453a26dd2e500a50efe38b9324800300041df90aa89af2c7c2578b22815b068c05644a19d623b8a1f0c0ff01fa0f8220cc28b0ed60fb21f2c1c91ce50f1e33a867d0de50efe3dd8000870f081c8b4436d976e178c5d9430b926e314a039d1bf00e60c2a19ec3290d5e0c8a0dec289037a22f2064c02901ca03220d9c2e9077d046e2e987770b9502b62fa8932807b05ac2f2836d0c85009e2f2816b0c860e9c42c88d88003000439e80ad004e000422f81a9007903b66458bef17124304644403d807a009c0769595126e2ce2076c001070e009c31f80012a961d5401e80ed0be6508c08d88cd220243f40d9833d27aa53a430b831d8e2e53ea0d9d54b0986322c5f788f11711056e3aa815a81db00f4000838f0b4e18fc2c381b32b22405c7f980ed0d3a0f92056d31709de02b40fa860b0eca478a01ec03d004e000422f81a98eaa06a2169c4e703c30c24acc41a9870a1da423f840709424bdc0adc3c7290a03e201ec03d000202b61c785a70c7e17cc0fa858703661ddc3c0878b202e3fcc00290110e661af420c869d0e8901a60d4941f03c2056a01ec001007a1cf403481f509ae02b48a5406980d21d6401382d309b501a6000803d004e0b4caca831d00d10e1e25a8a7a863b000401e841b0e7a478c3058755063901a620d863f0b0e03b403484fc807b00f400083870e7a135e3b284ee870f0b4c01e902515da135c000403d804e0b4c272800105a61cf41c391e30c161d5401e84070f3113be1848d9e89cb1d6426dd5952ae1135e8f1860b262d0e1e57680ec8367131c358861a80d306ccaa9838700d1130e49b8c7285a70b4c22784711e520b4c21ec6250c8d0bc67198c2085a70b4c00082f10be61cf446c8877119a43f49d0875923c6123c305875507e64c5c18ec03d0f310bc631f802705e20b4c46680010b0e07d4703831d071e169c3aa861b202e3fcc34e8595201e0f963bb878b000a404439986bd08790c768808bf52306447c61042f185e20002169c0272a96191a114cc8b18f6451c5f742278c4a188461b42199aba) (ReplayFast.packedGroup 6 0xb542b74111846e307204ed42b23824f9a01ec1110139009e61c8bef003f11dc565400b804e00f400f8bcb08e2002c0008ba9089a1464797400b804e007c28c801f004e00f45e5800b022e06d4226844f08962ea45bd8bc106ca03ac19e811d0c6206e4acc41b58016007c013803d179654bc42e8b8a803f007c005802705ea0d9c1ea847102420ea43b484a50306122ca6e88750e2e21ac1d985330c91060e1fd83f7197d04863b4847f0406118420381e9070a1cf41a681bd241602d40da81210d66060c01483c505da0ef21ead37305e90ea6226844b19e10d9e1b3801f8002002c17a82030c6211a4a1593e7229e372c00f82ed06ae062a1b3c03d004e002c1d4800b004e00f43b484a52abe358c66285e5128a0d4446688d30e2e01ac44c83b309a2356c372808d0a190bd61b382f5004e10dc0008c1300160f5411b8bf287ab0f543e04437804e0bd41b3800b039a08dc3128001162a319c23890f486cf00f417a8001004e2d4c67d941318690bd6005836705e90f5643a886b128a311217ac3d5004e0bd4005954b086d061623f82e706ca119c9748387030910de08b83550b6e304a1eac2f5004e11c431282cf039a31fc14ac755080e0a5471741cd889e18940e691d485eb002c013803d05e90ea66448367822636fa17ac11706aa063a178ce231a7d063e61a8cfb031e358a01ec0270c7e00f417883a900021eec17a8ddd276e2f6c5c587530e9e360401b862108ee1c5440e86fb29f50bc6013803d16f60ea40008aef28262ea20fac5f3056d02063dd9316807b002c11b83a9001611ec0138081093a2c5422e87bb0e9a10cc64c8c7f007a3162040c00b0752000423d80810752552c0fa41eb8326036400740c5889a112c5954027801608dc01380c503d62e2431182f1000216dc5c142f1818a009c00581eb171211c4311864711b221dc08b94d506aa2e0a0f5c00b08f6031401383a900022b845c1941301022db204ec09d0299074e1788b70818b009c311836703a6000432381eb000218fc23b88e908d218c48a7826d0e2e03146e541d3804e374c46690fd1b921d649ea8717220253a407d94eb0322236443b88d30fb211dc1b3800b03a60abc1a683d50e1a53545cb83b329be2f221eacba7172614d45d243678752156a0f5c8d910ee233c3fc81eb1be20bc63e08b7683d72dc48518ba6820b18c48a7942b09ea4f9a040c74d00b1009e26181eb0002188c0058647119e234c45087f70fb2009c040810501ae1c3409983d50aae1cc42db807f190e12dc37185f3086d041632388d910ee318c27795711cd61d642938c508103002c0f58001004e188c32388d30fb21fdc46788a122820cbc17880d71c9e1c34180813307aa1564097872d0e621a5c040854302090bc600581eb0002009c23d82f106ce27d2178c6230c8e234c3ec87f7119e2284000863f18a2021c4ab813301f6032c178845b135a1cb439887170dc61b9471c8c650a7e185c30685f309c2154c1119517096e24b429c40278c46191c46c8877119e45043fc954116161c340138ffb1621009e23487bb148a2c5c2198b0f004e2c22261c6230c8e233487e93d50e2e4404a7480fb03d60004005863f0ae6130c8a7942b29da007c062802889871374261457383d6156e31181f58c8e23343dd81f48a4b09fc16b41f585d607d2062c0c51c7113be2928c6286af11fc8d1428da9aa31820dcc73d0372047c184828d06b10cf623282e701d60cf20f5cdd303d613bc00588d910ee0d5c735876926e63fec62885270a4914b6a95821c8a4b138c630435791a61f640f584ef0752002c3b4937318c61c342528c570e5a1cc438b86e50766321a013c451049a0fe417f8431004d0bbe912871505de0d5a0f5cdd303d611bc277800b119a2364880887721de08b43db819101f60eec3b490ad069a53547358ca4877711fc101846505ce03ac1dd41eb9ba6002c277937307521da409484a511a215c446987d9119e450446691010ed2188c19794eb29d201ac0c8819309a213841a6959103d61c342ad85250a59156e3868a871a7a1474661452591a6226446788ab11421492296ccc729be35720f5ccfd19da329c0f58cf88a571c3428ec4b301bb037400741eb82d607aa277c3a9001613bc28e852b1ba6188c46787f90a5a15162db8be88a5b4e946f88c688a5736f48c7451d8986374c26ec46f119a233c46c91010ff221dc87787b7032214b426e87690a3a4b5a261cdd3119a234c88090fd0fb211fc3b484c3181e1c34a7494eb27aa03ec0c88717055e393460094df1865130e46684c3070a1bba28ec3f3080e39142268c0c89df0ca400541d3801613bc6e941cd889e074c2958e451026073452c44fb81f60d52277d1391199074e878844f0a56074c72244dd88de1edc26dc7c11819130e46c8877119e1fe446691010c46143c29690ee893f11345f443b3822e14721d4d34300150db642a91410fd20ea2194c11706a90c9e386832710964ee2193c62307650bf66f880df295107ae1fc89d4823317a432683d480ab093417e400b864e557402a8119064e2cf40008ce5001618fc3239413119a307c17a910121fa080c26194e929d637249ea80fb03221d6438b8e390ae6502c2ae87bb03d5063e4a291511d910466193955d00aa002c6d8832718e62ed423b81191a5217a46d686491d52)) (q (ReplayFast.packedGroup 6 0xf1424080b281e3009c0768dd311b221dc73588cf0ff24cbc0058485025200cc31195710eb216dc182811901e22fa45fd83850902101c2939387246e396460582750362374c46c8877119a21342388567085208bc19b40f1804e121407681291ba6233c3fc932f11b221dc00580330c460c1408c8385095e12d47358be7125e2ff2076c119004e03c4076818504b2188c2ef864511b221dc23894d50c46177c32288d910ee2334459847110be1c5c51e8759003e2c2c2038e59166206440d8893b09a20e147358b1d0c7a03da12cc6230bbe191446c887708e2535431185df0c8a236443b84712a3e2be20c2c02701da188c2ef864511b221dc23894d5030906d63aa81112b31061608c8385004e03c407681850c46177c51e8759003e06d431882592906317a0dac6230ae9061631185df0c8a236443b847129aa0e1431185df0c8a233c3fc8a3d0eb2007c0c284630eaa0cb4203948502ba29bc5f48c0b1cb20a647da40ed81e20464013800b036a03b408c802708e2002c17f85e529aa343217fc38508e212bc17f8623147a1d6431882598a4e1d5420394ee836b03b423884af036a36f412c830a85ff535467441b588e2188c51e86450eb2233c3fc81b50a4e0bfc185d4d5182d0bfe24d8df107f632ba146c15d0659061631185df0ae903c608c80270c46002c14685df003e191446c8877030a080c88f82a126e603c473584d68543188c73584b506150616311828d0bbe191446c8877119e1fe446690fd070a117c7358e330eaa12d4203832d290a05745378bfd030a2bda146c09301da12bc73584b5196e0d949748cb68233009c23884850c46002c08c81291ba600cc18295710b6e23642ef875910ee138c150828d06ce120449b8e6b19be329409282b28543009c08c800b090a04a40198dd311b221dc27186232aca1c5c46787f9265e177c18284af05420bfca92956b07f600ac62a42ff8c46177cab287171ba6236443b84e3095e55b421588cf0ff24cbc15088ab119a22cc1828c6f2ad618f468c858b252214fc16184d9281e072407d93bb12750a8673582a08587032c2a682c28543306ca928bfe8233009c23886230016046415085df0c8a217c46c871710ee0bfc1b589371cd62cdca928b2086d7191446c887708e2535459542ff8c46177c32288d910ee007c23882ff29060a321b3c367089a113c60643678c461a1217fd3730c46177c51e864511b221dc3ac82ff089e24dc7358c1b094a2ffa17fc6230bbe1a12150c11908e2188c04989371ba6346c46c811710ee53541aa8cf48233138c076c87510d6374a03cc44b049a53f421883a6804f002c01388ed0066188c00f80790232118c17f875501da27bc150875513de118c311800b0066007c08883bd18c50a861e681119f6a101c37f9161244d03b6005802711da00cc03c81190c46007c17f8dd3119e1fe40768111065a0574a3c411980f2002c01388ed0066188c1b38dd3119e234c3fc91410fee143c15083d50232002c01983671ba6234c3fb8e4f0fb2233c8a085df08fe0dac13f841107c7035c386873106025254099436b81ae0dfc65d84510e1a096c1b5940f05ba45921dec47f1ba6234c3fb8e4f08d218c4311800b0066007c2ef8c5704da372c386827f05da0ef208cce4f01ae188c099811900fe0f8c208837b0c4624dc68f870d0de2395c18043e3926e32d21eacdd3119a23442b888b30c46007c2ef8c6319da24dc2408ce1024a08e40c881dd194e0acc3ac912119f90ace13f8411055e54a4159811f0e061d4c4f743678c46007c17fcb2d16221c34725823716710ace1b382ae85431fe4311801f0222146a07bd229054203dca6340f987c61baa010c0f9004101e6311800b004e23b4019801f05fe0acc2328203080e0e1488f944504ca0f3424092c901de460497b8079036225fc7da43cd926e31c21b3c71706d50ace01388ed001600cc2ef8623003e0bfc1b3833d0565004e256801304ed0ef68c3836a877747041ff818a8567374c468857108ca080c3118033003e177c63d893718e20b9c23f863127ce4614095815d023e0acca928c5686cf188c5888641119a43f47198500867b120408042ff8c46002c01388ed0066007c2ef8645119e1fe417f80ed022251e40ae833d065b1d54196433d82220a5c3118937046e344a088c623126e0442076c00b004e23b401986230bbe191446787f9003e03b217fc62315fe2c447118205126e2d1488f8b38820318c4a15810127cd0bd685f8755297106de2a6859e836b33a46f88c22804f06d4013800b2906188c0db85df003e190446688cf21fa450442a8e3318e2045c1dd8c630e1a18c423481bd18ae06e463d83850eaa566420394b8837b0da413f83cd278506e622883f9049a12cc17f80cb086214b20dbc1290c46323454d84772ab6374c49b881d11d21d6446688cf1a4a03ec38b9101228244e4a758cff0322064c386951519920d3428e8d42836b1bdc0134137880e1d54132948501de06dc97b4027a906002c31181b5003e04dc0138319126e318c1948c70826f188c2ef801f126e4d0c09b41b58c4606d40138c8d0632374c49b8cff119a44e469241b58c4606e40da85e5126e4d0c69b41b98c462fdc49b831918ee0ca463541b58c46191446690fd220253ac6e481910eb2100449b93431a362aec6114137826e) (q (ReplayFast.packedGroup 6 0xeb41418279066f108c054839d050a07e478e83ec86170a6461243058926167a17fcf9f29d10bc62278471093621bc3e582f0853704b42278471196228fc24682f110de0fd43fc8cf7051a29ba12cc4710536113c24694b510da21bc52f91010ff253ac11682590a3e29ba14dc4711812309438e94b527ae02bc214892310a20ce414d827a85f3113c31584710ca50bc6227862b08e2126cac0850b102a21b406d81512202003c11642e998da53345fc42b3881e0ff422193028543204ca59429988e21c74a5a93d7015e10a4227844b12460fcc61888512a1a4e3213bc2770503366ca5a427799d608bc61240a586ca09fc1a48277081e043c08480a5005107be2e784e703de1eb201ec5830079060604d82808013160c2ff800882f305e40c080288293160c0a4426385d2042a120cd0101be30ea11fc23f0482218a124cd4505ba08f62318356845f2b0c0968d2683bb098c01441d38e1a1dba077c47f04fe10440779528839b10e41768dca806f44349d0400391da000c5e8803715e601d45e3844b08e2123443690fd039a08dc7198bba839b000c579807500ce2f7c238950f17022f1c225848d10e61f643fb914f019604cc097805901f601fc124886d1722515c5dd82e7039a0f641b083150f06476c5d041cda1fa4f5438b847f06b500dea41800317a200dc5d693731702113ca5a8329177500de0018bdf089a1c345c8846f29aa5334436886f1702440487e9141040611a49f3914f285652d49d087b529d608b40658bbb0eb21c5c0c880fb29ee0b741ef847f264e0eea001c8ed000600da082c3691b5101b631384b90e060be42d24037806e01b45d38bcb17622b0c5bb82df0f720d745c4841d27922baa036c03700da2ea415d8bb480db00dc0368ba3020a52dc5b841058f720d745c193c928ae2b92036c03700da25341bd81cd10c101b63dc80370c5a56849db83350ea61c5437d93c906f60f0438681dd212e420c38e84b9176d00de316806d17962e9c386810515d6035c01b8b771be220643fb88a50fb204cc2ab87b907822f242828730806f01b45d3810515d62f2c06b870d0c5a080c31a87b92b420f049db8bcd0e7e1d3c5e48d810c4e12e401b85570c3a228c45388a10b1222b43fd88f70b3a04cc2838730820b01b45e58ba70e1a18b442d87b9177a2a645bb83c117924cdc5e6406d80da2ea40e98aef020a2dec06980f50f723c220e9c85b17821ee499d8b8b27922dec0e9886f0ff208ba036c23d0f720a64036423da6760a84096823d17050a8699d829916da08f614c81d310da43f488087b90c5a53a49ea80fb0e2e18d41e08585047a15e432c8435087217bc47e951085332a64082c7b90209096631590b283a711bca8f81d2847b1eac3d686ab0e2a1bec1c6406d839a5292001c00310b61ee40368bdb17962ed45e0846d047a2dec9be835d15de515c5c5423d88964a048a341e384ea4e32001c00308ce18b442d87b90f5a01b43818bcb17362f04238853510e61f641e094df17a5000e0f180030f7201b4a938b8a83c7078c5e58b7b08e2113c246886f0ff2216c5e0822fa28e2f6a0f1c7b900db399c03641dd9792369c5d940bd85ce11fc05e406d8c5a0774036846710b618b43d687ab0d56131c0c484670c5a1eb43818f611ffe091425c8e4b176d0776316806d26ae119c31687ad0f564d6c19d87851fb60c5c1b080b723b62b8c5cb818f16dd07360e680d701aa2dc20e6cadf01be2b920dac0d5025e12446d1418f88e2543a0adc37313e9009e34f823c803f18944b0401391da056c3188469031e007c00980b30369004e476802702b6063c00f85df039a11c40ee8621045e1924ab588d9030614c443b8d1729aa004c67841dd88e2177c53c885f11b21c7443b84e329aa345c0158cf0839b557c0138d3f003e177c53c88cd11a243f445985711c6634840768b531ac608e40e681910eb244820e6c481024a08e4159819103ba331200fc5df004e078c23881cd065a057400f849d14f228f442f88d90eb21c7443b8c731cd6149c62c401f8bbe065c00f893f25fa0fec38e8cd502be55720e6c5df004e08bc0e68c7e845f177c1fb956a83c7177c64481cda0ee44041f8418f804e23b40058d650066063ca418c9a831f11c4013800b031e35441db8d790bca0d447548a3d0e3a06443ac834d1a65063e013800b09c621d4435825882b707342ef88ed004e078c240822f08c60e1420380b3031e552c0ad898d147908be013954b14f2233c46c87f910ee08bc27184712af230aa0f1c5df05320cb40ae81e30c4a2fcc61a819708ee294497e83fb0e3a33540af852e83c7078c00f8a791296322214cc2990c4a2fcc61a85fb18550a660f1801f1912546c63f41cd91da009c0058d650892311c238844f039a0b3ca5a8c9b1aa234cc11c8463070a101c0ad410188fa040212cc9451af108be1788c3483c7007c5f941bf87d20e2c0df4185889a217209ac135229d030e0618356826f0d94974411985da0d5a07bc63108c206d2078d14f01c2078a076cab303622042059c38509020814a4882e908be4b2409b40278016009c08c80ed01e202cc2308485025200cc31195710eb216dc1828385095e18c420387552b3253bc088852718bd02ce23082031ba6236443b8485025200cc3118305070a18c488f8407096a1d54acc94450542) (ReplayFast.packedGroup 6 0x3de5098d7a8147520c09a80a301ee00840a3838508e211fc64e94d50dde21b20a3c471065e04a4a6a886d220211c45628c49193a354ca7594e903d60a4a09ac0f71b360084a5a8d34822305840ce40f7804203dc68540618372093403040f7804203dca418c9c81ef0084238844d014618c43e094b510da21c469a910121fa15c408b8db729d637249ea8d7d03221d6438b8e4d2a2a03b46b98cd7030635ec07b8d52814712140034061860e0eba010c485000e01840518c190c5611c41678cf7026a1d5423181c1070a0cb420381110902521401087ae826b01842428007014630643158471059e33dc0948c6d04ee0a040af829a8147018424280070146520c63640a388e218c40518ceb01da33dc1fb844b0bf61edc2858d1110e206443b485711c9a42b46878d05196203de0b589d481db0e143aa840702be53ba051c471015e4f5c38e94b507e6248c97e842910a206440cb83390fe6344203cc6272632179c52e860505850186a418061090a11c403c8463070a1d5420383c5049652745fc827729aa11fca724079890a001c238870d089a04a409682e929aa273c61880a310de09dc14083f70ed2450442a850b094a214c0c98c0900f212cc0b4800e80c31c342428007038211a4030848101ee03b440893e7229e06c41c38231062204d47e9410787ee44943db40a5815e34e2030c0a508e211a431882030e1a1134242800729aa21bc8a088ab00c20e143aa9599065a101c39e8121078a36040ae94ef049609848e794fd016a0b7c37e81471a71018623894d510e61f644378855228202943b4870d090a001c0308c85037231742528c790e3a1cb2030c47129aa21cc3ec886f114221548a0886d21fa02943b485a70e1a1214003812900c20cbc252814d03724f5438b94df020d0536880870d19b62894a7594e900d6064c2708cd301bb037498c406188e2535443690fd00c2534c242800708e25354437885522821c340dc83f7014a0cd4455886d0c62080c22681d31a7232e4035816b082213840a380e70aba42720a3c6270c720a3c30e88e101cd0296238846904061c342268485000e5354436886f2202450405283850eaa101ca5e83c508fe092ca7e82df18f241dc69d40a588e253544378855228221b487e910104161c342268485000e02946428e33037231e462e8117037902966db80c31ab253a407d80a4814711bc61880a3189d041e6ac83b31a99039ea5a8d2e818752d469d40619a3a018467b40a5989e34443d994eb27aa1c343ac81910e2e06e4a8a8cdc814708846db404d88d218c49df84e48097042c0518146802b041c054817903e1001e0038003002a538c64e4015800e359c00180151a164dcc624844f296a0ca469a401588de11343e094b510da21bc4398d35220243f48a08841022e0acc1158dc927aa335c0c887590e2e005489a8d5304ea0fd412682a70e4a1b942598d730196052200ec0eb07360ec40d280c8800f000c00e804b000e0ca402694e3191d01366938ccb0e3a104c13d86e30dca358405585830bfe14ec29e92e526123a92003c04d1996340438680e7187609043158455000e212c40d821502ba0cb46a2933d1ad5001e00384b304920c0a026cd01235a349a025c01d0006012c052801d0006012c1b780a9009a051c647404d803a349c001804b27ae248c428891f11561fe423a800308461c749b98c3b0c5602a425a8283009a35146b68d611ad612e42ec858b03cd0136207836f0152160c026814d0852114c07d833f03c63512026c583007a053c06580bb042a0684abe404b809a349c0c0836901520904680870d053237ec23f840f04fe0d24a1882d10d520bbc7919585009600a4139917301850136680870d06b630ec1208455108d0076001804d003a0ca400e937305f2061c11e817507ea538c227862b03fe31e46428a7b065a328c0ae8ca11c66162c48f87f9108608542a78da682eb538c62e410b9b662adc21f819f034a05d405d810a85f34dcc2388187047a113c244886d29c643f412cce3318f108f6a718bf8830f04a412c401d88e2061c00e80e71b3608f424483f30e4e31b462e870d0a6a001c1858c84847b366c437823722821fe46368c5d17f21c3406f862b09660c0410a8c85049605743aa834e803b061c197812905f20a6c604801d000e08f41f983f518620c2e2318755070a0d5c90a830d243908f6094832f0536366c1008471091221b4437887321fa21049ea8dc90e2e1d648a08c191812104c11e82dd088610e49d4836d20fa41ec618879f297108f623f8117000e0d7c13a830b047a30c2185c24d09660a9c06586e50292310a178c20105e10be60c380e7a7ce05dc073809b229e104c9e382a10ee21ddc6ee42a188260e740fc418786ee09dc8a783ad0196061c2258413296a3f1c1fa8cb885330da405494310eea1292141c1af2885061e67b83e71a390136001804d014a0acc2388181046e0ba20c0d14f27ce0eb4141818104f101360018299030e0dbc9b980a9009a31e40a3cab7022a067c0d280bb028d01361b784710e3a3f542b580cb01d2038c026839f17f10136315804c830f09dc8a793e7285605dc06580e10542061c63c42a187ce061c636429980060d9c0549373061612d4054937305320dbc68e82f90196053c0a385690abe1594a0382a086cf09dc1add14f27ce))))) (q (q (q (ReplayFast.packedGroup 6 0x291420d80e90c4a1eec85f80810eaa1c0c304860d01ea504c3238ce5119a556c2aa875905f63c64a0387950a2e338a074cb2906322cf2067ca45083618fc61087bb217e02043aa84770c423604304860d239e556c40e875901f6099c3ca857b0bfe48d499c85868167317c5228beb063231ca00ec0c7002a02cc00e8dc10a5e033c074846f029e0a5423782010a5e267c6108c23183e175c2c58d97065a54647548a3d10be4a44467815d00be06643ad875d0e3202fc455830481d308045268d231a42374c46688cf220222ac23b94eb2ab623a4a74819100be1d6438b871b0e3203a469285d70b161d6c0cc832d2522057405f830481d317dc39e82f705a5033e2978c7112c62faa00ec0c7002a05240a681c101d20074067814f8bee1d54231841b070a28d43b483c3290a0f140fe8798803b11bc14a801c819f308c69b8ce914b6033c3e0414d8a5e31c42db8c5e821f17dc19940b38166031c00a810f029a106c0a7846f0a5e14a48518647184223342eb90fd0a12014c6e484b525ca16c41be8fca829f14bc2948b391a4630746908d9701aa233c3fc828d041d05362948c71161a31d45f585d7089e31cc7668d8e821f02cc16580c68167005408781490a5e02cc67090a1181502ce32388d910ee1f040598b3882930eb4063410f98e2317c63a80eb8c4216da00ec01d01d63082085c6211e5d03a66908c1d06323382063c14f002a031c0098b85176a105c6e988cd08f21852063c0150026031c005810e818f2e141008bb112ce002c5da8bb90c46374c28483512a3228f4467805f03321c6c38c85af0eb622ac196929102ba2edc2a183048187180ca6a4069889a18848ea401d8f82302a00ac0c3003a01a40748015018d03a600e80c300d203a46ce8d1281d336741528b3919c20eb4059d413183901a6061801d016601a2063cdb11a2502ce6d880c680d300740a780e9003a002c0098a45021e02cc03440e9803a030c063c013176101a65738b73282e2e8a00ec0c71b62031c03480c31c6624944358181029a33b400e8c270c4a53cc08a810b0c82350c07485dd029234f20c0c0690186004c5de40c7a942031a0bac62511ad053623a814d1a7d031e03480c302ea031c7b28514818f030c0348175018e004c5e08ba515862dd20bac9370c4235020b0c475181e053461a406982c2030c5258d9d075a30d43118e33124a21ac0348c370c82175c61c41698c4224da0b0c0c300263b2c0adce33124a21ac6e98bca829f004c5d7401d856a378c10d81770c1a00720a6c71d0e1a44fa087c10f0bbe179469b410f976e175c5dc410d9be22eaa00ac481070a508420281a72892043400a40f78bae2df2075c14d10e9034622694a68187030c07b80d1016626841068c1a81a311b408780eb126e18841068c2c818703dc06180d9075a268460580d10b6d05364358d96821f1894abc40f7802603dc5d780b317461134ab681098c422eda07bc01301d624dc3108bc28187030c075c7551c961c0c4f7851481b3036466f40e791b221dc7fd40d98b6e188468c40c3926e52d4310844d19e502960d083fe80f312cc9578212808b407c74d81d11eb500967ab8f47039639ca010c153233d001e010802501660094010813705aa008401284b5065a05743aa8467070a101c1e28265290a001c06c804500f2359c6478d2718761c749eb92fd123e248c0cb87f910a218ac23a81911ada148c108407987f63024a5b8cb8808b3f1c18b83151fce3bdc2678fdd0aa231246b383bf01ed0096476802500420d94173846706aa11fc0898109021e37ec05e9185017600a41218323008a0a2c12e913d0d9e542c8468c5c804b00940a7800701b211c40a6807907ee52dc6184025800e02946938d451ace036461d862b1c46009440940a5800e029423b815b0299029601080eb043a0574003847702b634d468e844b07ee1edc2fd850b018621bc0c88769114222ac72680a500da039a0adc477015e1c74a5a93d707e60fdc97e8429124606440cb88510a4235620a7d483191d05360a68d3480f352c4247406d80f2179c036414d984a34740a3c62b059d001e01080032736001a09ac0ab289904461b8929281b34dcc01040cf8c521154436886f22021fe4a7494eb2166084402f80d9019e0442078c1f10152539a077c4130505018622a93d88043008403080ef1b623402077c0ef1b620182077c061004203bc0788c3b1ace118c7da82dd08aa1c3417e40f18c62043407840ef80c236c40308237004235146938d6708a21c345618c3b229e032c42340edaa6a332a051c0ef0169018603088ed0382001a030c0610145023620b8479070a0232051c02111da3402046c45d02b60bd2030c8ed00c2118c0108c8f17a2023461d8147014606a46b640a3a0ee207c3fc8df11acd023631880ed0c6256643818021293501860108c8f17a2028c03080211a8a30ec22881470ed230ec2528117199604d41fc8d61011a20246b54147845e359a030c0211a8a00845e88d6b02d61da40308d27022e129466583f9049a04d46b089d50dca02344068841055504d62c181f480c3114423b82df27ae1c7448f892325fa450442a885103220ce413a88bd07e610440308cca8147323c6a28bd11ada41dc4128925032e11dc6b5802302d628e4528875907f2332c25293d71a4d008601080a31a15) (ReplayFast.packedGroup 6 0x6e02e8477045a207c41187f910a2006c0a0405d80ba31c20a0c08d228e348a088c03129422fbc00f80fb08ee089c40e4031934200c204ace33011900c600f80fb010200c4237822d220221b404a4031a94200c40a48af4806300c400f80fb08de08b4880886d01020256a8484da8063528400f8be90282045c5f5401f803e04440188081012a2cb467d829719d90256a09831916a500c608894a10c7e007c0e0808115fe309c6078bef01ea30d431180d70c8e3ba446788d301fe450445087f70fb22bfc61a80d71e123bec22889af0b0e1c3412d824f09e604cc2598f010e621cb4180855705c600c404a879f0d7627243f08f050e82102a088c9a1294204440c2814997e6100c5f44111803e2be4aca85b681bb104c02940a5870607da007d101040211dc11f800e80d31d64052401f8222053c088822701020524088801f02c2307200fc111003e528403480dd029f30dc67e83191ac50376113808101ba0526a08814e81bb175c2f181a517dd01a608882270102191446787f900d230dc0a48cfc80d3044411394a100d2191446787f9065e02040a78c350222303c38682270c8a233c4d78081184e22ac45087f9119a43f4880801f025253a4a758dc90eb2037410c80ab0b06436486a879f12ee104c60093c52149037638684b914ba037430281630b3d053e0a4814e83c7440487e831329d5018699e92af00c106e61fa8a0682230444aa590a1030b552c0c281b1889621720c2c081030a3032061c46f01850446a508081036204440dc8c69063232620dcd1470ff221bc4678ffb1ba6319a088d4a1022215120d8cc6118fe04b45f640d188e2542200fc01f2a9617540408645119e1fe4068814919fa053e8a38cec829337c40a78d6302e234fa068c5d52a96528400f806901a215d460e40d1803e0204aa58c35181e034460085d50c8a233487e910106d209fc13440d18e1a175432288d30fb2233c3fc87310bfe1b9410c406997de318c7678c88803f17540a4954b08de03442ea94a1003e01a20a4d54b0baa52840a4417f8aea003a068c44b23a901a60408c2d181a01a45f640b397de451c64540a588264f1c23f80a50051020605986210c4a187c0dc838f0362005400e80e9010231a40a0817f043a09c4065824b01a2322a0a0c2bb17dd02ce1c781b1019e079c2eb80e9075a05040dc8015003a02cc6454141871e03a420d81b1003a05042ea8574837303a41d6838f036200740f181b90c4a188460a82bb044d06e60dc81e3071e06c4067801d0aea175c0f582bb186d07ae1c781b1003a06e4196815d1d6a55d20dcc38f0362033c0f385d7182a0e3c0d880cf03ce078c2d3801d296e06e20f3c38f036215d400e41e381d2106c0a085d503c50506040860f0f7642fc3aa87970f3a050438a86ff0561078eaa590bf0eaa118c1c781b1003a11cc074841b1d5206441c282e11dae0f1415694b881a313f4a2e80d083c3138429d41d3889a47520dcccfd0bae33fa0d8c0e90353106c23181790659069661c81a51865037638680dc829311c40a441a79aca175c6b141a58b060ada007d4eb001e53a20d0c3e105c9067e0cf84a11d7d067e0cf834320ad067e14f8eb120d105e61c2830d02f204661048118830718846cb858b248d03a6074838f01e2447c0f486190c1e0b140f0414d90be36bca04925b1d51043e5c58b6d06322e0a074c38f01e203a43aa89ef0406118c23f8385080e0f1490586af034103a6087838f01e25414009819f0eaa118c1c2840701d2057c90a40e9871e03c4087950503060e143aa8463080e0f14a42847f0d5e0984aa795991b3e5364307834d07be516c3bb834106a642240a685d701d106860f48407070a1d5423180a32429067e5c58b8916da04b45c1414d8026233446787f91b86067a086c00b029a04345bf419f97162db46f88b82833b18943118b7a830f0eac46741838026002c0a680db16fe04b45d541819d760a1c849416f838a0f920a7c4550c4a0842087c38f046e03c604680cf002603c42578bda81e318842eb857481d3004c6e98bda819f023408780e901e2033c257814c81e302342578015011a043c074814f02de342420a8457075a311c22487dd0126115431282010e3a38cc70f92fd123e0e040c887f9157e03c20b7c0e90299053e2578c9a829b004c5ee41499e62007c24f41118c4a18845fa410f81d202340878449126d043e3aa83ad13de4b1406d40e9811a005428a800b0c7e1d54231810f059609c4318817f13de1abc1118d810e2a4a6c8e785471c71017638e805c81b7004c5e740c781b605bc10740b3a96e2fd2046c01d018e02340598d1308b2044400e8b371a2e374c46688cf22021fe400e80b31a26005463780e908f2031c210808d0f760b1c9e08d191966306c2eb80d51b1e51e426c842502ba01fc045822b24ae3452074c0c7003a02cc689808d019f4e6c29440b3803a02cc00e8b371a32007400a8c6f2146306c0678201148e18842eb8d970b1654dc28488cd119e03fc07e819921fa228445588671a2e150416193d51b92136438d875b005e124c1f0855701b31c2420f40cf803a023429480b381664dcc046c01d011a344c71480c68167306c00a801d214631ba046c01d01b100be25e802f0b3d00760638015003a120c04680e919ce02cc0679413167d03a604680b3019e)) (q (ReplayFast.packedGroup 6 0x2e0a01ec237007a00760078013003a2e2404d8b850652043a04dc00f01d2004c5c3844b01de0d2a00ec00f01de03a4009801d01362ef45ba8bc1025a2e94128893c8137044c007801301362f2c5bb831906aa2e9a04dc00f013602b40898013019a11c4717817117b5033600780131ba6233446788d921fa1fe443b8df108e206f429a8b92815b03bc00985b716e1026e0898354803b004c007801d0026003c04d80ab979612bc5d8409b801e03bc047405d96f612bc5b9403d801e037400593e706ea04548f98ab6803b037400a8b86801f00249cd8009065200f423b800f003a189400484670c8e01746d688e90136233407d87590e2e17dc31c806b1bb24404715803b09d6182c2c685c3251607b418482430f5e05143c181f88137003c01e801d0c4a04a432388cd220253ac3128647119e1fe446690fd27ae556c0468a4d1a4a16b4a6d84a9033205b404d400f807a007422786250252191c46688cf22021fe487790b321e2054401a834b001d00f605694831916002401e836518e238cc492886b12461f6438e801d0c4a128c320872f190e175c37180ab0b06078464640c388a610b201ec009065200f2025cdd318fd00f6004804b015a31c4004804b019a00743128e33124a21ac3208c8b0946175c643803d191902b6056843d003902b6238801d089e3ca201ec03d002202b205dc44b273d0076004939b003902b62c780ac803b00249b9801d01760ca400440bb8a22307200ec01d0176552c0d840bb8186188c05d40c3811e007205dd48317e5007605d801d095e023200ec01d0176188c00484fb2a6d02ee61580bb011a033c719892510d6365c622401d81862fb405d801d095e2fca05dc137001100f609a803d0175042e202817881e3175c0c1402f8c4e00ba06dc00b01b5031e31380c681df004c0ce40bd840e02f2020c2050081038e0468d1c81c30bcc00440dd871e03c2067c38f019d00761c7801c819b038c13140138382004a01dc76505ed009e01d802681871c9c00a40a9a202080423b94e90342218a04dc6250c8a2334880817e803f114c00f40918e2e014e2a48e3880631c349f0401f8c4205c40c38644801323b4004401b8b0e1252004c091294200c46318cfb0c4600245968647119a1f7400f8ce08013006c048803119f64f9ca15914f19fa05740bb80cb01c209e40888cf902920022018c0a90e1a5284048801b00a602a4311803100664ecc04083350136191c46788a1119a43f4880863f0ab214fca74831d27a9026e3118c7b19161c3432382fb119e321c8a081ad0966315a034c0cd1ba500c604880530152188c018806916aa1f7423b8dd30826348c1bc88cc80d300c46cb88cd2202233c45085d7003602440548053040201a4040804d0c461c3498c85570ab2026c2a085430bfe030c2cd84771b5a0d4438d94eb0eb606640cd814b20ca418c83040c39b2e233c45585d70b16188c2cf84bd097622842ac85410a86365c46691010bae3e8c11d84771b5a0d4438d94eb0eb610240cc819b084d026e311809116a21f7400f8d1e80d3188c06b8b551b2e175c2c588cd119e22ac16188668063014c040801b009a02a404894a118f62c44645845101ae365c2eb870d064e233c46984d918e245043ec807f09661cc462b86e30061014e00d80a927ce453c13c809b01de0026a50801b0122030c9f3914f04f2057419a942b00360384065809100a60024034405388ee12bc6e984131a462334144805280d3188c0888d5f0bae24dc23b8daf00d2347a061d3e7229e09e404d80cb02ba322c0888161190d02a6a508091191202a431f955f018617dc0d78769281611dc40e831d11d1030e0488d65294232245a9955f1ac6069c6cb9521119a007c69040a9803602040488d3f009a4f9ca15914f1ac6038413c809b018617dc0d180a903f2331406e824d1ab6178c7d140c380364f9c8a782790136032c0488d630102013469f8d651b2e233c150833722820c6c6628703096502460618dd311b221dc0a7844b132e0242061c0c3029e112c048846f0216341a0b1c5f70d95053e0488081018633c4311814f1656191c46687dd003e02320a7c01b27ce453c13c809b029e17dc150414f8036030c048814f031a453c9f382790136032c0ae808119e6044467781618bfe0a820a7c01b229e4f9c13c8081009a024423780c3075233c46838d090c42175c1cb83f5066e32aa048c0c32942319c040809118c1052606e83d28013026c00440a981521caa088c6230972178c92a88a11156301206ed3e702ee50ac243846b092d030e00d80c3029203742fb846f0c7e1f04436910121fa43bc116819101f64e8441d875909c2502ca8093d481bb17dc22693e72856453c07082790346026c0fc83f31c8a21b4275883a8187030c09480332942113408887c115b22b4c436887510d6365c00f8d3081870374019844d029e5554061414faaaa528458b847100dd03760a4801b27ce453c13c80dd076e16da06ec44d15a611bc22680c30c421f04a5a886d1a620a2406e40c3818619143e081e310d90526a508111893a16da018c40f0a49007e23b838880370444018801f01f65284040801b18c633b417f8cfc80370444018801f01f65284040817500362c445aa932d03f5006ea50801f0062044407d811700350176312881d0c8e11cc46787f90281) (q (ReplayFast.packedGroup 6 0x4e74000844b18f22d0c925848d220a21b4437887301fe03f488090fd0fee08ac0cc81e327421d743ad85af2766000487e8b4327aa1c642429141089600540098d38802b000452f838f06f6013467581f7060208cc8254013800222ac52f82f31a6a189c2498133298a167c01783990151002e9ce80010012002c58d80671c66249c8a793e710ee05dc05d8c5d001e039463691ad1939002e000846d0c62112c1008ad91c66247c493914f27ce21dc0658177082602ec8bc8b2700162cd407281ab050a003c1f6876703d9003e20981ab050a027c9fd400991da0022005d14101f100269ce8001191e359c693820108ee4f9c9eb8d6b02ba247c492935f0b16189c45588650e06152c1da4001800203a40408015017a03ba000c01d0016005400086250012003c5a58013282633cc2948db50bbe32046ce8bc2801f002c2f285d7001e14a406694131749004e4d08d408013004c00480010c4a002c00a80cd282626845d28bbd1b6a0162004c05d00021894322800f002a49cc46787f90016006c00490a31a81006e005803d161e012c1144009919e162ca1487f9119a43f488094e929d64f546e4805f017e066436186f90eb6428c005803d019e299c69f80d5018e124c03483e101b10006005803d185a00042f285d7001e2dd2000c00b007a00040098b748003002c01e8c2d002a00f4005862115fa191c46690fd001e11fc2c5800905ce000446788ab2202269c31f8c2b24e62fb4a74955b29d64f5400d95108017007403787bb002a1174219801f011e023401e818900160254294863f0932024c05581650bca026c68640aba8262eaa04ac5df0bae0c84578408d811e007c01e808d0026036c5bf408f80ba01be00e806f1342023c037801f0c7e008c00080950bca2d54a098cfc812b2baca098ba6811f01bc00f80c3001e175c01e809516a901be00e806e811b177c07b406f803e00f4037800f0a5200cca11808d007a023c2f285e909c62fd461f82eb10d9023e01e8b7101d62df2046cb770bca30da037c01f007a177c2eb8b7d003e175c01e8015186e112c238848d015a49cc5fa401f803a00f4aa5864511b221dc068803d2a96191446787f9003e004c01e800f0a52043202ec45d002a11ec004836328dd007e476803d2a96191446788ab0ff2233487e910101b6004c00a863f019e037404a801f0b1626bc61a9273016611dca7494eb1b924f540a6801b81f603fc07e819103321b0c3ad87170e320a2c14484130926006c2cf85ff24c500f6009803c80b308dc5c3403d80de0174094803d01d20162037c015017a00f4074881080bb007401e806f007a0054047803d15e200f4066808d15ca005402e93ed15c60934206847708b603a431085d7029a1eec02682891bba419436e8785033d023e11b8ae0811b00f4578805d002a0d8c173847b007a365c46687bb23da4ddc570405d807a0174037c00b0125017601e8aeb15e20334238844b0c4201ba01ec015001200d6318812b023a18c41738465040611fc05e9185292205ec08f828902460952007c009001e14a200ac013006a0174046803d1b62023c05580150a5102aea508ba328262dca00ac08d007a00d46ce805d006a00545b9801f176d023e01a8db100ba5284573403d811a01742978035002a191c46787f9011e00f2046c0350202017401a80e7002a2ec4084808e80bb004c046805d149605a45be408d806a367402e808c812b358c14b8c36811b00d400a947d0a25017601a8101006a0054a3e80e702b500d600e803500ba127432388cd21fa025424e808f002638cc5c28c7318e2002414b939517d5017601a8b0d1c662494435805d0a5200245708945162d017601a8b0d1c6624944358d97162d00d601a9457011a036c009847700ba34cc5da800901564e54698801f183d02ae0468d212aba380202ec0db072a374c466910129d611dc311881d01fa03fc4748dad0d86023414b801304021d6c0f181990b5e4a442a080e112ce017470084690c6202ac3dd87ab176e1cfc24980f081c303f407f808d031a042c00480e10402188c6e988cd03c64a442a0910129d6066446788ab011a0a5c9ca8c21133e040a085c0e10402188c6e988cd03c64a442a0910129d6066446788ab011a293469181038926167c078817307320e8c054403581b6024c100810b12722cf423b8dd30c4620746d688e9119a233c3ad875d0e3244040f188ab29d6066c0cc85af2522150c08187eb07b6102c38484bf00d200d42cf8b3e8217036c0499555095e15d42eb8b6081df117c202811902160e14947830d03b9012e5f68c7f094e012a00fc5d7003d039e106800881bb2ddc6d18bca81b7002c0008008819f07ec5aa40cd81d22ba204dc45d071e0bcc12693351e9101e622980df0e1a01e201ec14118390076476803d065e003c074801d002604a423b809b179625c406d8bbd0c46374c40e8dad119a233c3ac910122724504252822b174e2e5c0cc852a8137007423b800f01d2002c009809b17822f74225848d015b21b443a81e32a25026e00e803d001e03a400580130c46026c5e28dd3119a0ca40f181d31749026e0c6801c807b007423b800f01d2004c055803d176a51f45e0403d895e188c700808c803b00749a1800f007a004c5c284af171500f66d8801d801e004c00e803d17162e246e9937301ce) (ReplayFast.packedGroup 6 0x1e24208803f270a300c9e280b7010e476200ec08d0c5a1ee49ae801c815f2534046401d96f20234316801d1882216c6148c3f11da02d46194075815e01d44768109089e0424a5a8138815f23b406d810301be01d4084844f015e52d4096810b015a06a40a5414d890a00ba0a5c0c302120fd40a640df820601d406d806911da04240a5862b029e02b406f94ad2b15053e22794b5015e042c1fd814daa4e01c20a5c47701b5052631588ab02ce176c2c581b7108504ee07a8eea81a7034c05e844f00ed034e2258453011d02060948080815753040044081827602ac040810301be01d2040c0d701a602020a2c2f3028a518c0698c3c8283050484841458276518a0a0cf870282072c4878eba82833e1c84881c71ecd0166059805907ee033209fc23700cd04f60b380be8277035406b807c827308dc085410190de1fe48a38100826f1c0c11b8e4b00bd02be05782f0826b3dfc09a8e9a815337b4054413583863d6a098c94d000d048e2c28006824307547bd4025804a04840e181d11ef5048674b81c71d0500de2388036822f116c09f41058b1e062a062c637012318b4164401d8f724d12007c22508e2070423f815f04fe0324048801d1656003c67780fb2696214c09181410eb20fcc0df93f0812309fc08b8369020a0d64221871726064f541f99110803b02440628121003a01f2090c46f089e1234436886f220243f43fc94eb29d24e843da92dd032203ec3ac87172a2a32b2062c46f03820224a78815f165603141fb87b729ba214c285886d0e2e03ec09c4091826a04dc07d910502620244062409f8eb21c5ca8a401d826a13cc24281c10242007407d885302620fdc595401d8ed204ec00e809e827742b454f82ae803b0dfc05b87b91d75003e09b800f08de0bac0a0886d00620074246400f88fe11bc654815f04fe33bc22583f70f6e003c285833110da0d1409cc19121fa3acca8a4137890a00cc83b81970bf6209497e89250e2e4e843ac8091055e329209ac471090a1fc43fb837910e6193a08fc85b0315024642d8031012102d62ed811e8123001c056407d812202d403e8be90c6e04e4048894d090a01f45f48091046e0dec3dc8fda816b02d43dc8090816b30542ea8137071e024403e8be90c6e02d45b8818902d6120488382350bf230443168d950cbe303c238844b07ee0c947b48af907ae1e44208813d027606045fd40b58bfa024203ec0910f72024409a8b710bfa4dac57c8145181e11bc609885b181a112c24688730fb221b487e862d07823044a2b93d51b92302c3ac8c15097201f438187250f5a1e9c38f843508721d4c3a79511098e02d436a90c280fb02442fe873129be1b8c03e8bfa828b04d45b89367012105062f68581057d04e69ed8c0e826f04dc6064135812230543dc81c1026a04de42d8090826b0c3c606411f87ee05ac49f411d846e038208cc23701b504563dd8014822712c474181cf1e8d02a66e78d890386379204dc0a9032e026a088c55d0c3900060008c4c80070004001410f800209aa086c0011721042e0008b42821300045ac410380022d92080c0011ae903e60008b6881ef00046bd40f180023282077c00117c503b60008d6a81d700046bb40e98002313a073c001192d03960008bf881c3000464240dd8002323a06dc001163503660008bd081a3000455040cf8002359a066c0011ac103260008cf6818f00046a940c380022d3a060c001178d02fe0008d56817b00046a240bb80022e02059c00117b102b60008b348157000468540a980022e82050c0011981027e0008cb08137000462e40958002332a048c0011831023e0008c3a811b000462140818002312203bc001186101d60008b0680e70004604407180022c9a037c00119a501a60008af280cf0004612405f8002349a02ec00116bd01660008d4c80a70004697404b8002341201ec62f22360022009c62d002500d603884f08063000403a40078002001a00dc00104b1002e00088dd000d002600f8009072a17dc00d863108d209b4545800b1b96000464784771ace34043868091227d002e0048395283e002ca0e401f80120e542fb8217003600740008009072a09b4a0f847108d218c4246886d10e6372c87e87d900a61c5c9ea8c6d0956327200ec0012a65006e004839504ae00241ca801b0436047471581a3014200a200dc009072a095c004839500ee006c2fb8073229d006e0048395043617dc23281b3034651a4a0584e7043e13ac0be817701910056000806680130eb4004937b0f720022007c46f1dce1232004c001001e2d3c03387bb0002003c6a28009082604e46428035005e33da007c00f29fe0022007c001003611c42258009027211fc209801f009a0054033803118da00f41a4827f2856453c007802905da030400e8c9c807b0004636837f03723172018c47106f2547200ac001166a104c2388031002a2c9a018c47f04fe000459a863116ca09b40e6801c805f11c41e4401f806a002200dc0090272002401a804d0036002200ec03106bd006e0008c8f006a34045ac841308ee0de43f8884511ea006c1bf80ec80370004209827f07c6359a00ac37f0371004e3dc81ec80134e740048013075a038a009c015041a004a00ac009075a00046429457169d002e21a91fc80130024005801388d218c48fe942080170834004c0090016)))) (q (q (ReplayFast.packedGroup 6 0xf601e870301e21ee49db80ac807b02d458b80b901662e3402c803d01e2326431687b900d6320422583f726662fd423484710f6e1f6c43980fb0fee1f64099872d0196035c38e822318d231d41ba890f06c23d0205cc0ad057203c2059c485016a2c5c05f80f0807b02e464580b5162e03c4061803d171a316c73588730fb218bc3dc93b707821c0c05940c3817202b464540bf807a02b205ccc5b00d6320407887bf26ce103408b8b8d03122fd40b283f91ed102d64a680f0815b11c409880ac8167028c39840b1811e4b7406c40ad97ea2c5ca878c988157028c15440a589e61302005c5030015028e372800a813f1414005408b8116002a049c5e10015023627f800a811313e4005407989ee002a03ac4d5001501c6269800a80df141c005404b870a012a010c1e5004100f6094803c801304a4004406d8b8a0562035c85b00a901a6098837c80c3005400e405d8ca2192c98240598112002a012c1f300490156003802a80a7001c00e404d802a1eec01880bd009a11b4237811d01c5013601880bd0416034c246886f0ff24e9405f404b880e5632020d4dd011d00ee29b84df001500ae018801d91da042401580ad089a0074203838500ea11841018631229e1d54acc80cb078a53bc38186af108e042c0f4847f2416028a015c01d080e0e1403a84610c62453c3aa947b2b3100764768109018601d4004806907ee112c2388489005623b40848471003a21b487e87b51c661c5c0858239024a01041ee82548057030c47680750212002403480f902d60fdc22580db0bf63914019886d10de040c45088ab00da0bac005401d91da04240618075001201a41fb844b003a00ac04990af023100ae4768109018601d4004806907ee112c238801d091621bc8a0886d21fa440423480ad0406508c06d8dc927aa53a404e8811229e4f9c3ac871701f60554065847f2a2a111c03882dd00a9007605688ed0212030c03a800900d20fdc08594b10581002e476800b019a00740158061179100ae00588ed2702033200ec01d00160334003811500b900763dc93c90c5e4d6ca15914f27ce37749db800b10b617f43c487851162361c1ba80f3016238948ed80b905b6330a007d10329d5002e005801d000e043c242805d0062003c00480b308e21edc43690fd1c661ecc3da80530eb21c5c0158125055e012c026837f00de02dc1c9401d800e043c242805d0062003c00480b308e21edc43690fd2202016410180e7230641dca7594e927aa372402980eb032203ec38b875900d6545489a806f016e021c7468e8f08d238f2007c01d08e2001c087844b02021232005c00b2702000a005c00b0f724f242388485001e112c1fb835d091621cc3ec886f1156027c3dc8ddd0e7e4edc381803b1922324c63286271b32004c3988c950eca13a439686e30bde486c38b879b07ae1b8201dc471090a003c22583f7091621b487e9101013e36dc6e4850b00661d640c885ef0b9e13a4009803b165d0186030885b038209140c4807911da357203cc01d0f7218b43148079011a23b46438d1f154e4d146af408d90b634f46a38c7d1a2a4d6414e80de80f3070442d87b900f234f422e934308660d1c04680f501be32f405b8dd080f3007431487b90c5a451c4098817220222b403c93850256119c0099461068e1cfc6438d9929d253ac6af80fb03221d9c14585ef03de44d203cc01d0f7201e49a1808d01ea3bba03ccd5b190e33e403c8cc320ee53ac6af81910d11018600e885b1b2a4d4400182450312002c69e8d5d1ab602d4a4186271b46035440b88ad00c2347c09d8d9510b634f49c2801300821cfc1c08d9904be357c1f981bb083101866ca80b510b634f46d18817115a20643fb80d50c4e01840978cf901f64e1439f8d991b7e357a005c471003a113c42d80a50006002c94084710156543c5378b5d01bd02ae6a391471add02962388485001e051c1fb8a131add027e179848510b61ee431693b71bba0d7402680a50d561cfc001800f269e027a052c4850f7202ac2fe914f0cc2050c7ed409f85e611c422583f7091621b487e886f10aa440438187150dea027c6b78aa9192205ac9e4850b29d237249ea8107075e2d6c0ca819301fa1b0c052409f88e2112c1fb848b10de027c649816b27924eb406b8b12813f4d1404f400f90b61ee46a48d3d01de00741ae8c7d2792037c0078d4681df11c422792812749027e23b844d29aa52d4436910121fa53a4a7590771b924f5407d819119a2027c69640df90b62d1a05ad48316a100960128002814312c40b78112810303d403a8081031202d204ac09507f60fe405e4095812a0fdc05040b59dd602be00080bb018205c40774001800204f403b408d828a340a007c46f001e000c046950f003902362428129075a0022007d45708de543c00e8469040604a401d83f707f6043c42d8d15197a02bca93800e807711bc2428129091e214c43680fb220243f46db94eb0f664f5401981910eb21c5c06f87b92b4217bc05a93b70e9e00ec20890ad0612023206fc1290b0e00541e7878f1fc102d60e087b92b4217bc9db874f243600ec18484eb06fe0502057c46f02520bcc226870d0f820534882913f10de03ec38b9141264e0b7412d408d86f641f200ec08d0c5a216c3dc8c29015e2c0400e8bf10c6e3654129865d18662de40c483f7048e) (ReplayFast.packedGroup 6 0x14c02d800f090208d4486855f0049011e00a8069008e01440254069801e132202dc205001e013400a805b00cf049c264405b8876110422283eb0ee21ddc03440579ea23d4c0448e72805f37b40404021805e43dc0108789007d00060248000804300bc9288021002a012e0018027804e3a52010c4cb00422594230804a808b1874479806d0f2900be09891a100cd00b67428f8d013e3e22013cf55039e3f82005c00b1d36009c803808d204d009e042800b00e5009601580530c3a16ec33a84c680173a6c81a80250016404c018901e804b00b40138e0f008a15747fc8e35065613a402d8057010a009403e802f0f25015e7078e35099615942ae805b261a3c9404290e11e423db48338f4521d23e540a881d10476015c1d2842e808b42e4013808521b500b60138ec5010a3b82013c02d1d8a009c71a8ee4804f01140139033004b171c7928024804f1ccc2658eaf008a3b647928e7f0b32028c0134045865617047928135010d00b67fc8045065600b42e08f25026901167fc802d1e4a0112016c06f010e435426590610546132c830930d1e3615947928f431c6a3dac016809721c5021e05c8002810300ac02991eb0aba018a03fc13123fd01e67ac8f5300f23d4203bc0a9000500de024801b006d0006048800080bb01740004069a7060002032c0c50001018608f80008027004c000403f807e000202fce710001016e666800080b356840004055a70a0002029c64b000101362f78000809318d4000403d8f72000201cc65f000100de32e80008063195c000402f8caa0002015c6510001007e3178000803718b400040158bfa0002007c5f9000100268ef8000800f1d8ca94400180a6045400d8129000e017c11b80dd003e0e3c00080d9001211dc00a80d3001e0344067862b1b1e06d4409881701f603fc07e910121fa22b4a7587b30f6a06443ac87170e321c6c076817102c60f2c0f181990eb616bc18240078036001ca2b80dc803f015400d80150f7602f200dc00700aa0004094801b01c20434225801f01ca52ac43787f90115006e00d80010005006e094846f0036112c246886f0ff2015400f800f2a1e451c07b401b88de04a402a80010182007c03b950f018d000600a81290002006c0158031079600bc2fd93e701a900be08a81290056005400083cb00364f9c007803901d900ae08a802b000e0372015c007006200ac247886f0ff2006c9f3808b001d00ae1fb800701c1006e08a8031000e006c01580e107ee0372015c129022a006c018809500c200041e59077220221b4015846f07ee5354a2b80c92a4e038a015c12900c200041e58115003641dc4128925032e00c404a802f28ae372497e805f0eb21c5c8568049055d006e0948115000e018400083cb0036201c2b8910110e2123c83b80dc8037001c0ae8115006204a403080010796006c0eb81df032e16b407080dd089600da00dc12900c200041e5815d009a070408a8007010e00f40ed8191032e026c06e848f10da43f4208801b00561ddc856403d810e01fc0e5812900c200041e585db0baa070401780312856470405987790f1a1e0c0028f7d1f021af4399803c809b016404981de807b1a4c8d99438805f00c40e081888003508c09480610f7600bc007804d0002037423883f7142600f2017c1c10101000601885a7038204a40308081005e1da400281150312016c3c6878308223d647ae86bd0e661d7c488883f1e9a07040c48dcf00d20dfc197847f08ce0b9ca48905907a23d2c000806504f9016e01880d5001e114c01781c103123d3c1fb809501da515c058805f102609fc02d40818c7200c409480610ed211a431893e72856027445881050236173416284e90f0213346e5402b80fe02cc0e4812080473a3c3c88e96803b3df403c8f74800f0cf4a5088ed0902508c003801d0056062405780610796003c0018081009a119c0118f57011e1e3c3048f4f220e0fdc07d81b5019d023e003801d00c21e04026833b1e9e1ebc1fb81368047000c2ed8023031e03da01cc5db0c52059c2c581ff032e11dc83b959d14720c7c40f88210eb61fe445585710fae17242cf81d90b6a052434e8039011202943e88744811702b48a380e0800306240008f46805f00bc007407da2e255ea039ce9b1ff20224803406781963a52020cfdf1fba01e47f2402f82ca0132007c007019a007401880d3011e003c06f80e4801f003c03e80cd011e007401880d315b2019c1738077005e549c23f80e900e617ec1fa848f0176214c01b80410a1621b420980fb0eb21c5c0c885ad0b6254441c88fe31fbe0a2cac3402f819a007401880d300ee003c03e808f15b2019ca9382e708fe01cc1fa848f10da21cc17595111082022c13a80aa801f036c003801d005e0644066808f089a003c06fd4b5027d003e066808f01ca003c3e0402f805e0334047823928fa019a017c129019a023c22682f301ca037c07485fb15b202ec0338413005d037e066808f01ca1f0443690fd0252005417987691c9a4f5c033802f215a1e34039837f01463f4206dc05500ed035e39b8794819b001c06640d5809a01da066c1150039032e808809f1fe5030e0618e911d3201e474940bf87de02fa061c0c31fee022480240c3811a027c7f840bf91fa0fb205cc5f7065502d62b0811081673a3c7f181cb1ee502b601e88ed1915)) (q (ReplayFast.packedGroup 4 0x3c026800511f6498400a801f00564344025401d800e1e2c0248039002f0014007804d11f6005c9308785002a000c09180a10aba02d4868837500ba1cec2308dcb26ea0f1a003c005002a000c012800f000e00b40508de5001700ac0298031009a157405a805d02ae4f3406b4007800a003c02680be800b00040918015000600940078007000a030c02081c500f20b64021801900c10016476804d024600cc00a8003000e1e143bd80050b623f7c0e280511ea5001e0918007004a003c00a8f751eee022400e8e83016e0b347b8400780160094007803b000e030c3c280508017008c00a800f004a000c01d800701861e14476804d024600cc02b81cf1d3e3a4c748807100ea1dec0028733074248cc482916d098a241c3ea88ff2226166c34e80150006073c3c2800f008a0a441fd80471526002c38280a6808b0ee404c8e8901063a2a011c00f004a00ec00380c30baa3f747ef80890045001e091800f009a005488c8011024e48c410280070abe00ac0298031009a0112003c04d002a003c0919119024e08140089231090202dc0158053057a001c2af806280770054007804d007604c488c8065024d00ee012803b0f0a00540258051802a01ac02c8188808f1a8c37980551b010096007804d002a3c9401280670006253c0504025808e) (q (ReplayFast.packedGroup 3 0x1c5401f400b8412080c103807721a200a2004c55d00220034a9e8dfb0c39001e015812300fe00d4137867d002237ec2c880b4800b048c00780030f220014061878921ee00fa002c003001e005420880b68007006c00e8007000a0054001800f009a002405f801f002e002400e8007000a005400180a10016007e6fe81c91b11002600f87770011007e007804d000a23f41f6801d8036003c002804923d616ec00a8ded0ada18742a4801d001e00540268131247e446200ec00f002a001401789170042013403d88fd00060b5c0138153009e00a2003c005002a000c007804d000e498447d801f003a080c8688112803f) (ReplayFast.packedGroup 2 0xf401b800100061e2402a8007000a158c2b2800f009a23f4015812300061e2419d805f086a10e45014007800a000c3c4800f009a001c00c84f100aa360401f4007801e00ac0028015009a000c00380530012002c05a953d09da004c026800f00a600ac0028009002a000c003800b016a164434186750f12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33736 : (runProg 6 (evenMask 217) (s33736,get4 s33736 0) p33736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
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
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h27 h40 h47 h56 h63 h64 h80 h91 h102 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s33736 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,(R (R (R Z7453 u16 16) u40 40) u80 80),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4232,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u91 Z1440 91),Z5077,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R Z2290 u106 106),(R (R Z6310 u16 16) u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨Z146,Z3637,(R Z7647 u24 24),Z146⟩,⟨Z968,Z4450,Z968,Z968⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5240 u106 106),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2514 113),Z6761,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z308,Z3843,Z308,Z308⟩,⟨(R Z1118 u24 24),Z4758,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1832,Z5459,Z1832,Z1832⟩,⟨(R Z2731 u125 125),(R (R Z6941 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z499,(R Z4094 u106 106),Z499,Z499⟩,⟨Z1254,Z4916,Z1254,Z1254⟩,⟨(R u103 Z2061 103),Z5954,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3090 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,(R (R Z7471 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z721 u80 80),(R Z4286 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u124 Z1458 124),(R Z5108 u106 106),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2330 45),Z6362,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z176,Z3672,(R Z7696 u64 64),Z176⟩,⟨Z1004,Z4533,Z1004,Z1004⟩,⟨(R Z1657 u80 80),(R Z5293 u106 106),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2532 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3883,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1140,Z4786,Z1140,Z1140⟩,⟨Z1855,(R Z5533 u102 102),Z1855,Z1855⟩,⟨(R u103 Z2832 103),Z7022,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u91 Z541 91),Z4134,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1323,Z4947,Z1323,Z1323⟩,⟨Z2159,(R (R Z6042 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u126 Z3196 126),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4350,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1491 93),Z5151,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),Z6518,(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,(R Z7753 u64 64),(R u65 Z221 65)⟩,⟨Z1027,(R Z4599 u102 102),Z1027,Z1027⟩,⟨Z1735,Z5347,Z1735,Z1735⟩,⟨(R u49 Z2579 49),(R Z6840 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z392,Z4006,Z392,Z392⟩,⟨Z1175,Z4820,Z1175,Z1175⟩,⟨(R u45 Z1879 45),(R Z5601 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2956,(R (R Z7117 u24 24) u64 64),Z2956,Z2956⟩⟩,⟨⟨Z565,(R Z4156 u102 102),Z565,Z565⟩,⟨Z1353,(R Z4982 u102 102),Z1353,Z1353⟩,⟨Z2224,Z6130,Z2224,Z2224⟩,⟨Z3317,(R (R Z7420 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3587,Z7547,(R u1 Z100 1)⟩,⟨Z924,Z4402,Z924,Z924⟩,⟨(R u93 Z1532 93),Z5209,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2486 u80 80),Z6638,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z275,Z3773,Z7818,Z275⟩,⟨(R u29 Z1050 29),Z4734,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1796 103),Z5420,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2626,Z6869,Z2626,Z2626⟩⟩,⟨⟨Z466,Z4056,Z466,Z466⟩,⟨Z1228,(R (R Z4869 u102 102) u106 106),Z1228,Z1228⟩,⟨(R u103 Z2008 103),Z5712,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u124 Z3028 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z593,Z4202,Z593,Z593⟩,⟨(R u91 Z1403 91),(R Z5036 u106 106),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2251,Z6222,Z2251,Z2251⟩,⟨Z3352,(R (R (R Z7436 u16 16) u40 40) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3433,(R (R Z7458 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4254,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u91 Z1444 91),Z5083,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2313 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z159,Z3644,(R Z7667 u24 24),Z159⟩,⟨(R u91 Z979 91),Z4515,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5259 u102 102),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z329,Z3850,Z329,Z329⟩,⟨Z1124,Z4768,Z1124,Z1124⟩,⟨(R Z1839 u40 40),(R Z5475 u102 102),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u56 Z2746 56),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z508 u106 106),Z4100,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1287 93),Z4926,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,(R (R Z5970 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u124 Z3094 124),(R Z7354 u40 40),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R (R Z7475 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R (R Z746 u16 16) u47 47),Z4296,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u29 Z1470 29),Z5117,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2336 45),Z6386,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z184,Z3707,(R Z7717 u64 64),Z184⟩,⟨(R Z1014 u24 24),(R Z4553 u102 102),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5317,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),Z6795,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z353,Z3950,Z353,Z353⟩,⟨Z1145,Z4799,Z1145,Z1145⟩,⟨Z1860,(R Z5542 u102 102),Z1860,Z1860⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7068 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z545,Z4138,Z545,Z545⟩,⟨Z1329,(R Z4957 u102 102),Z1329,Z1329⟩,⟨Z2197,Z6062,Z2197,Z2197⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7408 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,(R Z7501 u24 24),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4370,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1500,(R Z5160 u102 102),Z1500,Z1500⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z6542,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩⟩,⟨⟨Z244,Z3741,(R Z7769 u40 40),Z244⟩,⟨Z1031,(R Z4603 u102 102),Z1031,Z1031⟩,⟨(R (R Z1760 u102 102) u106 106),Z5367,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2589 49),(R Z6848 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4015 u102 102),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1180,(R Z4829 u102 102),Z1180,Z1180⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5610 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2970 u60 60),(R (R Z7188 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z573,Z4165,Z573,Z573⟩,⟨Z1357,Z5002,Z1357,Z1357⟩,⟨Z2236,Z6158,Z2236,Z2236⟩,⟨Z3321,(R (R (R Z7424 u16 16) u24 24) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,(R Z7556 u64 64),(R u1 Z104 1)⟩,⟨Z929,Z4426,Z929,Z929⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5215 u106 106),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u49 Z2494 49),Z6666,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z285,Z3797,Z7834,Z285⟩,⟨(R u93 Z1076 93),Z4738,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1808 103),Z5425,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z2662 124),(R (R Z6886 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z473,Z4068,Z473,Z473⟩,⟨Z1233,(R Z4884 u106 106),Z1233,Z1233⟩,⟨(R u103 Z2012 103),(R Z5732 u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u124 (R u91 Z3035 91) 124),(R Z7247 u64 64),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨Z600,Z4211,Z600,Z600⟩,⟨(R u91 Z1408 91),Z5058,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2260,Z6254,Z2260,Z2260⟩,⟨Z3382,(R (R Z7440 u16 16) u80 80),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R (R (R Z7462 u16 16) u40 40) u80 80),(R u65 Z21 65)⟩,⟨(R Z694 u16 16),Z4262,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u124 (R u91 Z1448 91) 124),Z5092,(R u124 (R u91 Z1448 91) 124),(R u124 (R u91 Z1448 91) 124)⟩,⟨(R u109 Z2318 109),(R (R Z6333 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z163,Z3651,(R (R Z7672 u24 24) u64 64),Z163⟩,⟨Z989,(R Z4520 u102 102),Z989,Z989⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5268 u102 102),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3857,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1131,Z4773,Z1131,Z1131⟩,⟨Z1846,Z5494,Z1846,Z1846⟩,⟨(R u126 Z2769 126),(R Z6991 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z512,Z4123,Z512,Z512⟩,⟨Z1309,Z4932,Z1309,Z1309⟩,⟨(R Z2133 u106 106),Z5990,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3098 124),Z7378,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R (R Z7479 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z771 u80 80),Z4320,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1477 29),Z5122,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6422,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z189,Z3715,(R Z7733 u40 40),Z189⟩,⟨Z1018,(R Z4563 u106 106),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5322,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6805 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3983,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1160,(R Z4806 u106 106),Z1160,Z1160⟩,⟨Z1864,(R (R Z5552 u102 102) u106 106),Z1864,Z1864⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R Z7073 u16 16) u80 80),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u91 Z550 91),Z4146,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1335,Z4968,Z1335,Z1335⟩,⟨Z2209,Z6086,Z2209,Z2209⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7412 u16 16) u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,Z7515,(R u65 Z70 65)⟩,⟨Z901,Z4380,Z901,Z901⟩,⟨(R u29 Z1505 29),Z5193,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2472,Z6562,Z2472,Z2472⟩⟩,⟨⟨Z256,Z3760,(R Z7781 u64 64),Z256⟩,⟨Z1036,(R Z4651 u106 106),Z1036,Z1036⟩,⟨Z1765,Z5376,Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R Z6855 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4025,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1184,Z4849,Z1184,Z1184⟩,⟨Z1943,(R Z5619 u102 102),Z1943,Z1943⟩,⟨(R u124 Z2976 124),(R (R Z7192 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z580,Z4170,Z580,Z580⟩,⟨(R u91 Z1389 91),Z5007,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2240,Z6178,Z2240,Z2240⟩,⟨Z3326,(R (R (R Z7428 u16 16) u24 24) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R Z7587 u64 64),(R u65 Z118 65)⟩,⟨Z933,Z4431,Z933,Z933⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5224,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2506 113),Z6724,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3813,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1091,(R Z4744 u106 106),Z1091,Z1091⟩,⟨Z1815,(R Z5434 u102 102),Z1815,Z1815⟩,⟨(R u124 Z2674 124),(R (R Z6932 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z478,Z4077,Z478,Z478⟩,⟨Z1241,Z4906,Z1241,Z1241⟩,⟨(R u103 Z2022 103),(R Z5755 u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3081 124),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4218 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1412 91),Z5063,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2275,Z6282,Z2275,Z2275⟩,⟨Z3392,(R (R Z7444 u16 16) u80 80),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,(R (R (R Z7466 u16 16) u40 40) u80 80),(R u65 Z25 65)⟩,⟨Z715,Z4274,Z715,Z715⟩,⟨(R u124 Z1454 124),Z5097,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2324 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z167,Z3656,(R (R Z7686 u24 24) u64 64),Z167⟩,⟨Z997,(R Z4528 u106 106),Z997,Z997⟩,⟨(R Z1653 u80 80),(R (R Z5278 u102 102) u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2528 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z340,Z3875,Z340,Z340⟩,⟨Z1135,Z4778,Z1135,Z1135⟩,⟨Z1851,(R Z5514 u106 106),Z1851,Z1851⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R Z7015 u40 40) u64 64),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z525,Z4130,Z525,Z525⟩,⟨Z1317,Z4942,Z1317,Z1317⟩,⟨Z2152,Z6006,Z2152,Z2152⟩,⟨(R u124 Z3102 124),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,(R (R Z7484 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z776,(R Z4344 u106 106),Z776,Z776⟩,⟨(R u93 Z1486 93),Z5142,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6477 u24 24),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z193,Z3726,(R Z7743 u40 40),Z193⟩,⟨Z1022,Z4571,Z1022,Z1022⟩,⟨Z1723,Z5335,Z1723,Z1723⟩,⟨Z2575,(R Z6822 u24 24),Z2575,Z2575⟩⟩,⟨⟨Z385,Z3993,Z385,Z385⟩,⟨(R Z1170 u24 24),Z4815,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1868,(R Z5567 u106 106),Z1868,Z1868⟩,⟨(R u113 Z2933 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z556,Z4151,Z556,Z556⟩,⟨Z1348,Z4973,Z1348,Z1348⟩,⟨Z2217,(R (R Z6110 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u126 (R u124 Z3302 124) 126),(R (R Z7416 u16 16) u80 80),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3570,Z7524,(R u1 Z90 1)⟩,⟨Z908,(R Z4396 u106 106),Z908,Z908⟩,⟨(R u93 Z1528 93),(R Z5199 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2482,Z6586,Z2482,Z2482⟩⟩,⟨⟨Z264,Z3764,(R (R Z7802 u40 40) u64 64),Z264⟩,⟨Z1040,(R Z4656 u106 106),Z1040,Z1040⟩,⟨(R Z1787 u39 39),(R Z5397 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2614 113),Z6864,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4050,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1197,Z4854,Z1197,Z1197⟩,⟨(R Z1948 u40 40),Z5638,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2999,(R (R Z7196 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z587 u16 16),Z4194,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 Z1395 91),Z5016,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2244,Z6194,Z2244,Z2244⟩,⟨Z3335,(R (R (R Z7432 u16 16) u24 24) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R (R Z7635 u24 24) u40 40),(R u65 Z128 65)⟩,⟨Z959,(R Z4444 u106 106),Z959,Z959⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5230,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2510 113),Z6754,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3829,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1113,Z4753,Z1113,Z1113⟩,⟨Z1822,Z5454,Z1822,Z1822⟩,⟨(R u49 Z2693 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z488,Z4083,Z488,Z488⟩,⟨(R Z1250 u120 120),Z4911,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u103 Z2026 103),(R (R Z5796 u102 102) u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z3085 124),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4227 u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1427,Z5068,Z1427,Z1427⟩,⟨(R u124 Z2285 124),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3397,(R (R Z7448 u16 16) u80 80),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3424,(R (R Z7454 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4234,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u91 Z1441 91),Z5078,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u45 Z2299 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z147,Z3639,(R (R Z7651 u24 24) u64 64),Z147⟩,⟨Z969,Z4451,Z969,Z969⟩,⟨(R u93 Z1593 93),Z5241,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3847,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1119 u24 24),(R Z4761 u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1833,(R Z5464 u102 102),Z1833,Z1833⟩,⟨Z2734,(R (R Z6942 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z502,(R Z4095 u106 106),Z502,Z502⟩,⟨(R u29 Z1261 29),Z4922,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2063 103),Z5958,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3091 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,(R (R Z7472 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z722,Z4290,Z722,Z722⟩,⟨(R u124 Z1459 124),Z5109,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2331 45),Z6366,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z178,Z3674,(R Z7704 u64 64),Z178⟩,⟨Z1005,Z4534,Z1005,Z1005⟩,⟨(R Z1658 u80 80),Z5298,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2549 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3884,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1142,(R Z4790 u102 102),Z1142,Z1142⟩,⟨Z1856,(R Z5535 u106 106),Z1856,Z1856⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7030 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z542,Z4135,Z542,Z542⟩,⟨Z1326,Z4952,Z1326,Z1326⟩,⟨Z2161,Z6046,Z2161,Z2161⟩,⟨(R u126 Z3198 126),(R (R Z7404 u16 16) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,Z7490,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4351,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),Z5152,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),Z6534,(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩⟩,⟨⟨(R u65 Z226 65),Z3737,(R Z7758 u64 64),(R u65 Z226 65)⟩,⟨Z1028,(R Z4600 u102 102),Z1028,Z1028⟩,⟨Z1736,Z5363,Z1736,Z1736⟩,⟨(R u49 Z2586 49),Z6841,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z395,Z4008,Z395,Z395⟩,⟨Z1177,Z4821,Z1177,Z1177⟩,⟨(R u45 Z1880 45),Z5602,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2967 u60 60) u62 62),Z7153,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z567,(R Z4162 u106 106),Z567,Z567⟩,⟨Z1354,(R Z4984 u106 106),Z1354,Z1354⟩,⟨Z2230,Z6142,Z2230,Z2230⟩,⟨Z3318,(R (R Z7421 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,Z7549,(R u1 Z101 1)⟩,⟨Z926,Z4403,Z926,Z926⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5211,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2487 u80 80),Z6642,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z276,Z3774,Z7824,Z276⟩,⟨(R u29 Z1051 29),Z4735,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z1798 103),Z5421,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2628,(R Z6873 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z469,Z4058,Z469,Z469⟩,⟨Z1229,(R Z4870 u102 102),Z1229,Z1229⟩,⟨(R u103 Z2009 103),(R (R Z5718 u102 102) u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 (R u91 Z3029 91) 124),Z7210,(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z594,Z4203,Z594,Z594⟩,⟨(R u91 Z1404 91),(R Z5037 u106 106),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2253,Z6226,Z2253,Z2253⟩,⟨Z3355,(R (R Z7437 u16 16) u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R (R Z7459 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z671,Z4256,Z671,Z671⟩,⟨(R u91 Z1445 91),Z5088,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2314 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z160,Z3645,(R Z7668 u24 24),Z160⟩,⟨(R u91 Z980 91),Z4516,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5261 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3854,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1125,Z4769,Z1125,Z1125⟩,⟨(R Z1840 u40 40),(R Z5476 u102 102),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u56 Z2747 56),Z6954,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z509 u106 106),Z4103,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z4928 u102 102),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u45 Z2084 45),Z5974,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3095 124),(R Z7370 u40 40),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨Z35,Z3489,(R (R Z7476 u16 16) u80 80),Z35⟩,⟨(R (R Z747 u16 16) u47 47),Z4314,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u29 Z1471 29),(R Z5118 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2338 45),Z6406,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z185,Z3708,(R Z7722 u64 64),Z185⟩,⟨(R Z1015 u24 24),(R Z4555 u102 102),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5318 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),Z6799,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z354,Z3976,Z354,Z354⟩,⟨Z1146,Z4800,Z1146,Z1146⟩,⟨Z1861,(R Z5544 u106 106),Z1861,Z1861⟩,⟨(R u56 (R (R Z2863 u24 24) u40 40) 56),(R (R Z7069 u16 16) u80 80),(R u56 (R (R Z2863 u24 24) u40 40) 56),(R u56 (R (R Z2863 u24 24) u40 40) 56)⟩⟩,⟨⟨(R u91 Z546 91),Z4139,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1330,Z4960,Z1330,Z1330⟩,⟨Z2198,(R Z6070 u40 40),Z2198,Z2198⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R Z7409 u16 16) u80 80),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3533,(R Z7505 u24 24),(R u65 Z67 65)⟩,⟨Z883,Z4372,Z883,Z883⟩,⟨(R u29 Z1501 29),(R Z5172 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2466,Z6546,Z2466,Z2466⟩⟩,⟨⟨Z247,Z3756,(R Z7770 u40 40),Z247⟩,⟨Z1032,(R Z4604 u102 102),Z1032,Z1032⟩,⟨(R Z1761 u102 102),Z5368,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2590 49),Z6849,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4016 u102 102),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1181,(R Z4831 u106 106),Z1181,Z1181⟩,⟨Z1930,Z5611,Z1930,Z1930⟩,⟨(R Z2971 u62 62),(R (R Z7189 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z574,Z4167,Z574,Z574⟩,⟨Z1358,(R Z5003 u102 102),Z1358,Z1358⟩,⟨Z2237,Z6170,Z2237,Z2237⟩,⟨Z3323,(R (R (R Z7425 u16 16) u24 24) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R Z7560 u64 64),(R u65 Z115 65)⟩,⟨Z930,Z4427,Z930,Z930⟩,⟨Z1553,Z5216,Z1553,Z1553⟩,⟨(R u49 Z2496 49),Z6694,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z287,Z3799,(R Z7847 u64 64),Z287⟩,⟨(R u93 Z1077 93),Z4740,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1809 103),Z5426,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u124 Z2663 124),(R (R Z6902 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z475,Z4070,Z475,Z475⟩,⟨Z1235,Z4889,Z1235,Z1235⟩,⟨(R u103 Z2013 103),(R Z5733 u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u91 Z3045 91),Z7273,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z605,Z4212,Z605,Z605⟩,⟨(R u91 Z1409 91),Z5059,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R Z2266 u60 60),Z6266,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3384,(R (R Z7441 u16 16) u80 80),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R (R (R Z7463 u16 16) u40 40) u80 80),(R u65 Z22 65)⟩,⟨(R Z695 u16 16),Z4264,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u124 (R u91 Z1449 91) 124),(R Z5093 u102 102),(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u109 Z2319 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z164,Z3652,(R (R Z7677 u24 24) u64 64),Z164⟩,⟨Z991,(R Z4525 u106 106),Z991,Z991⟩,⟨Z1641,(R Z5270 u106 106),Z1641,Z1641⟩,⟨(R u49 Z2524 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨Z1132,Z4774,Z1132,Z1132⟩,⟨Z1848,Z5510,Z1848,Z1848⟩,⟨(R u126 Z2778 126),Z6994,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z513,Z4124,Z513,Z513⟩,⟨Z1310,Z4937,Z1310,Z1310⟩,⟨Z2144,Z5994,Z2144,Z2144⟩,⟨(R u124 Z3099 124),(R Z7382 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,(R (R Z7481 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z772 u80 80),Z4326,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5138,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2409 109),Z6426,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z190,Z3716,Z7734,Z190⟩,⟨Z1019,(R Z4564 u106 106),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5327,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z6807,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3984,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1165,Z4807,Z1165,Z1165⟩,⟨Z1865,(R Z5553 u102 102),Z1865,Z1865⟩,⟨(R u49 Z2895 49),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z551,Z4147,Z551,Z551⟩,⟨Z1341,Z4969,Z1341,Z1341⟩,⟨(R Z2210 u47 47),Z6090,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7413 u16 16) u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3542,Z7516,(R u65 Z71 65)⟩,⟨Z905,Z4384,Z905,Z905⟩,⟨(R u29 Z1506 29),Z5194,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2473,(R Z6565 u64 64),Z2473,Z2473⟩⟩,⟨⟨Z261,Z3761,(R Z7795 u64 64),Z261⟩,⟨Z1037,(R Z4652 u106 106),Z1037,Z1037⟩,⟨Z1773,Z5377,Z1773,Z1773⟩,⟨(R u113 Z2604 113),(R Z6856 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4030,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1187,(R Z4850 u102 102),Z1187,Z1187⟩,⟨(R Z1945 u40 40),(R Z5620 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7193 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z581,Z4171,Z581,Z581⟩,⟨(R u91 Z1390 91),(R Z5012 u102 102),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2241,Z6182,Z2241,Z2241⟩,⟨Z3327,(R (R (R Z7429 u16 16) u24 24) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,(R Z7596 u64 64),(R u65 Z125 65)⟩,⟨Z934,Z4432,Z934,Z934⟩,⟨(R u29 Z1567 29),(R Z5226 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3823,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1095,Z4746,Z1095,Z1095⟩,⟨Z1818,(R Z5436 u106 106),Z1818,Z1818⟩,⟨(R Z2677 u120 120),(R (R Z6933 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z479,Z4079,Z479,Z479⟩,⟨Z1244,Z4907,Z1244,Z1244⟩,⟨(R u103 Z2023 103),(R Z5756 u102 102),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u124 Z3082 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4219 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1413,(R Z5064 u102 102),Z1413,Z1413⟩,⟨(R u124 Z2276 124),Z6286,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3393,(R (R (R Z7445 u16 16) u40 40) u80 80),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u65 Z26 65)⟩,⟨(R Z718 u80 80),Z4275,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u124 Z1455 124),Z5102,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2326 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z172,Z3660,(R (R Z7687 u24 24) u64 64),Z172⟩,⟨Z998,Z4529,Z998,Z998⟩,⟨Z1654,(R Z5279 u102 102),Z1654,Z1654⟩,⟨(R u49 Z2529 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3880,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1136,Z4779,Z1136,Z1136⟩,⟨Z1852,Z5515,Z1852,Z1852⟩,⟨(R u63 (R u56 Z2792 56) 63),Z7017,(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨Z530,Z4131,Z530,Z530⟩,⟨Z1318,(R Z4943 u102 102),Z1318,Z1318⟩,⟨Z2156,Z6018,Z2156,Z2156⟩,⟨(R u124 Z3103 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4345,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1487 93),Z5143,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),Z6494,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z194,Z3729,(R (R Z7747 u40 40) u64 64),Z194⟩,⟨Z1023,Z4572,Z1023,Z1023⟩,⟨Z1729,Z5341,Z1729,Z1729⟩,⟨(R u49 Z2576 49),(R (R Z6828 u24 24) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z386,Z3994,Z386,Z386⟩,⟨(R Z1172 u24 24),Z4816,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1869,Z5572,Z1869,Z1869⟩,⟨(R u113 Z2939 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u91 Z557 91),Z4152,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1349,Z4974,Z1349,Z1349⟩,⟨Z2219,Z6114,Z2219,Z2219⟩,⟨(R u126 (R u124 Z3303 124) 126),(R (R Z7417 u16 16) u80 80),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3581,Z7526,(R u1 Z91 1)⟩,⟨Z920,Z4397,Z920,Z920⟩,⟨(R u93 Z1529 93),(R Z5201 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2483 u80 80),(R Z6597 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z265,Z3765,(R Z7803 u40 40),Z265⟩,⟨Z1041,Z4675,Z1041,Z1041⟩,⟨(R Z1788 u39 39),(R Z5398 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),Z6866,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z455,Z4051,Z455,Z455⟩,⟨Z1198,(R Z4859 u102 102),Z1198,Z1198⟩,⟨(R Z1950 u40 40),(R Z5708 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z3011 63),(R (R Z7197 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z588 u16 16),Z4196,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1396 91),(R (R Z5022 u102 102) u106 106),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2246,Z6206,Z2246,Z2246⟩,⟨Z3337,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R Z7638 u24 24),(R u65 Z129 65)⟩,⟨(R Z960 u27 27),Z4446,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u93 Z1581 93),Z5236,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6755,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨Z1114,Z4754,Z1114,Z1114⟩,⟨Z1826,(R Z5455 u102 102),Z1826,Z1826⟩,⟨(R u113 Z2708 113),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z491,Z4084,Z491,Z491⟩,⟨(R Z1251 u120 120),(R Z4912 u102 102),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2027 103),(R (R Z5797 u102 102) u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 Z3086 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4228 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1430,Z5073,Z1430,Z1430⟩,⟨Z2286,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2286,Z2286⟩,⟨Z3399,(R (R Z7450 u16 16) u80 80),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3427,(R (R Z7455 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4235,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u91 Z1442 91),(R Z5081 u106 106),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u45 Z2306 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z148,Z3641,(R (R Z7660 u24 24) u40 40),Z148⟩,⟨(R u91 Z970 91),Z4452,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1606,Z5242,Z1606,Z1606⟩,⟨(R u113 Z2516 113),(R Z6771 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3848,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R Z1121 u24 24),Z4762,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1834,Z5468,Z1834,Z1834⟩,⟨(R u56 Z2737 56),(R (R Z6943 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z506,(R Z4096 u106 106),Z506,Z506⟩,⟨(R u93 (R u91 Z1281 91) 93),Z4923,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u103 Z2065 103),Z5962,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3092 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z724,Z4293,Z724,Z724⟩,⟨(R u29 Z1468 29),Z5110,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),Z6374,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z181,Z3675,(R Z7705 u40 40),Z181⟩,⟨Z1009,Z4535,Z1009,Z1009⟩,⟨Z1659,Z5314,Z1659,Z1659⟩,⟨(R u113 Z2550 113),Z6793,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3885,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1143,Z4793,Z1143,Z1143⟩,⟨Z1857,Z5536,Z1857,Z1857⟩,⟨(R u56 Z2841 56),(R (R Z7038 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z543,Z4136,Z543,Z543⟩,⟨Z1327,Z4953,Z1327,Z1327⟩,⟨Z2162,(R Z6054 u24 24),Z2162,Z2162⟩,⟨(R u126 Z3199 126),(R (R Z7405 u16 16) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3527,Z7495,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4352,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1494 93),(R (R Z5158 u102 102) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6538 u40 40),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3738,(R Z7762 u64 64),(R u65 Z227 65)⟩,⟨Z1029,(R Z4601 u102 102),Z1029,Z1029⟩,⟨Z1737,(R Z5364 u102 102),Z1737,Z1737⟩,⟨(R u49 Z2587 49),Z6843,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z398,Z4010,Z398,Z398⟩,⟨Z1178,Z4827,Z1178,Z1178⟩,⟨(R Z1894 u39 39),Z5603,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7158,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z568,(R Z4163 u106 106),Z568,Z568⟩,⟨Z1355,Z4985,Z1355,Z1355⟩,⟨Z2231,Z6146,Z2231,Z2231⟩,⟨Z3319,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3591,(R Z7551 u64 64),(R u1 Z102 1)⟩,⟨Z927,Z4404,Z927,Z927⟩,⟨(R u93 Z1534 93),Z5212,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),(R Z6649 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z281,Z3793,(R Z7826 u64 64),Z281⟩,⟨Z1065,Z4736,Z1065,Z1065⟩,⟨Z1799,(R Z5422 u102 102),Z1799,Z1799⟩,⟨(R u56 Z2647 56),Z6875,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z471,Z4064,Z471,Z471⟩,⟨Z1230,(R Z4871 u102 102),Z1230,Z1230⟩,⟨(R u103 Z2010 103),(R Z5719 u102 102),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z3033 124),(R Z7214 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z595,Z4204,Z595,Z595⟩,⟨(R u91 Z1406 91),Z5042,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2255,(R (R Z6234 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3357,(R (R Z7438 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3436,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R Z692 u16 16),Z4258,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u124 (R u91 Z1446 91) 124),Z5089,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u109 Z2315 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z161,Z3647,(R Z7669 u24 24),Z161⟩,⟨Z981,(R Z4518 u102 102),Z981,Z981⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5262,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z331,Z3855,Z331,Z331⟩,⟨Z1127,Z4770,Z1127,Z1127⟩,⟨(R Z1843 u40 40),(R Z5488 u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u56 Z2750 56),(R Z6975 u24 24),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z510 u106 106),Z4104,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z4930 u106 106),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u109 Z2121 109),Z5978,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3096 124),(R Z7371 u40 40),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,(R (R Z7477 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R (R Z748 u16 16) u47 47),Z4316,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u29 Z1474 29),(R Z5120 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6410,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z187,Z3710,(R Z7726 u64 64),Z187⟩,⟨Z1016,(R Z4556 u102 102),Z1016,Z1016⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5320 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z6800,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3978,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1147,Z4802,Z1147,Z1147⟩,⟨Z1862,Z5545,Z1862,Z1862⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R (R Z7070 u16 16) u24 24) u80 80),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z547,Z4140,Z547,Z547⟩,⟨Z1332,Z4961,Z1332,Z1332⟩,⟨Z2199,Z6074,Z2199,Z2199⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,(R (R Z7511 u24 24) u64 64),(R u65 Z68 65)⟩,⟨Z894,Z4377,Z894,Z894⟩,⟨(R u29 Z1502 29),(R Z5173 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2467,Z6554,Z2467,Z2467⟩⟩,⟨⟨Z250,Z3758,(R (R Z7775 u40 40) u64 64),Z250⟩,⟨Z1034,(R Z4649 u106 106),Z1034,Z1034⟩,⟨(R Z1762 u106 106),(R Z5373 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2591 49),Z6850,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4022 u106 106),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1182,Z4832,Z1182,Z1182⟩,⟨Z1931,Z5612,Z1931,Z1931⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R (R Z7190 u16 16) u24 24) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z575,Z4168,Z575,Z575⟩,⟨Z1359,(R Z5005 u106 106),Z1359,Z1359⟩,⟨Z2238,(R (R Z6173 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3324,(R (R (R (R Z7426 u16 16) u24 24) u40 40) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R (R Z7577 u24 24) u64 64),(R u65 Z116 65)⟩,⟨Z931,Z4428,Z931,Z931⟩,⟨(R u29 Z1555 29),Z5217,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2499 49),Z6714,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z290,Z3800,Z290,Z290⟩,⟨(R u93 Z1082 93),Z4741,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1810 103),Z5432,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u124 Z2668 124),Z6904,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z476,Z4071,Z476,Z476⟩,⟨Z1238,Z4904,Z1238,Z1238⟩,⟨(R u103 Z2016 103),Z5738,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z3079 124),Z7278,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z606,Z4215,Z606,Z606⟩,⟨(R u91 Z1410 91),Z5060,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2273,Z6270,Z2273,Z2273⟩,⟨Z3385,(R (R Z7442 u16 16) u80 80),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R (R (R Z7464 u16 16) u40 40) u80 80),(R u65 Z23 65)⟩,⟨Z696,Z4270,Z696,Z696⟩,⟨Z1451,(R Z5095 u106 106),Z1451,Z1451⟩,⟨(R u109 Z2321 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z165,Z3653,(R (R Z7681 u24 24) u64 64),Z165⟩,⟨Z992,(R Z4526 u106 106),Z992,Z992⟩,⟨Z1643,Z5271,Z1643,Z1643⟩,⟨(R u49 Z2525 49),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3866,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1133,(R Z4775 u102 102),Z1133,Z1133⟩,⟨Z1849,Z5511,Z1849,Z1849⟩,⟨(R (R Z2783 u102 102) u120 120),Z6996,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z517,Z4126,Z517,Z517⟩,⟨Z1315,Z4939,Z1315,Z1315⟩,⟨Z2150,Z6001,Z2150,Z2150⟩,⟨(R u124 Z3100 124),Z7383,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨(R Z773 u80 80),Z4328,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5139 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6458 u24 24),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z191,Z3718,(R Z7741 u40 40),Z191⟩,⟨Z1020,Z4567,Z1020,Z1020⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5329,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z6812,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z382,Z3986,Z382,Z382⟩,⟨Z1167,Z4808,Z1167,Z1167⟩,⟨Z1866,(R Z5554 u102 102),Z1866,Z1866⟩,⟨(R Z2916 u61 61),(R (R Z7075 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u91 Z554 91),Z4148,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1344,(R Z4970 u102 102),Z1344,Z1344⟩,⟨(R Z2211 u47 47),Z6094,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7414 u16 16) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3564,Z7519,Z88⟩,⟨Z906,(R Z4386 u102 102),Z906,Z906⟩,⟨(R u29 Z1508 29),Z5195,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2475,Z6574,Z2475,Z2475⟩⟩,⟨⟨Z262,Z3762,(R Z7798 u40 40),Z262⟩,⟨Z1038,(R Z4654 u106 106),Z1038,Z1038⟩,⟨Z1774,(R (R Z5383 u102 102) u106 106),Z1774,Z1774⟩,⟨(R u113 Z2605 113),(R Z6857 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4031,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1195,(R Z4852 u106 106),Z1195,Z1195⟩,⟨(R Z1946 u40 40),(R Z5632 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z585,Z4172,Z585,Z585⟩,⟨(R u91 Z1391 91),(R Z5014 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2242,(R Z6186 u24 24),Z2242,Z2242⟩,⟨Z3328,(R (R (R Z7430 u16 16) u24 24) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R Z7617 u64 64),(R u65 Z126 65)⟩,⟨Z936,(R Z4436 u102 102),Z936,Z936⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5228 u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2508 113),Z6750,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3826,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1101,Z4751,Z1101,Z1101⟩,⟨Z1820,Z5437,Z1820,Z1820⟩,⟨Z2681,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z483,Z4080,Z483,Z483⟩,⟨Z1248,Z4908,Z1248,Z1248⟩,⟨(R u103 Z2024 103),(R Z5769 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 Z3083 124),(R (R Z7297 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4220 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1424,(R Z5066 u106 106),Z1424,Z1424⟩,⟨Z2277,(R (R Z6294 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3394,(R (R Z7446 u16 16) u80 80),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R (R Z7468 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z719 u80 80),Z4276,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1456,Z5104,Z1456,Z1456⟩,⟨(R (R u109 Z2328 109) u125 125),Z6350,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z174,Z3668,(R Z7689 u40 40),Z174⟩,⟨Z999,Z4531,Z999,Z999⟩,⟨(R Z1655 u80 80),(R Z5280 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3881,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1137,Z4784,Z1137,Z1137⟩,⟨Z1853,Z5516,Z1853,Z1853⟩,⟨(R u63 (R u56 Z2796 56) 63),Z7019,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R Z536 u27 27),Z4132,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1321,(R Z4945 u106 106),Z1321,Z1321⟩,⟨Z2157,Z6022,Z2157,Z2157⟩,⟨(R u124 Z3104 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R (R Z7486 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4348,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1489 93),(R Z5148 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6506,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3730,Z7749,(R u1 Z195 1)⟩,⟨Z1025,(R (R Z4595 u102 102) u106 106),Z1025,Z1025⟩,⟨Z1730,Z5342,Z1730,Z1730⟩,⟨(R u49 Z2577 49),Z6833,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z389,Z3996,Z389,Z389⟩,⟨(R Z1173 u24 24),(R Z4817 u102 102),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1870,Z5598,Z1870,Z1870⟩,⟨(R Z2942 u125 125),(R (R Z7080 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4154 u102 102),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1350,Z4980,Z1350,Z1350⟩,⟨Z2220,(R Z6122 u24 24),Z2220,Z2220⟩,⟨(R u126 Z3306 126),(R (R Z7418 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3582,(R Z7530 u64 64),(R u1 Z92 1)⟩,⟨Z921,Z4400,Z921,Z921⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5203,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2484 u80 80),(R (R Z6626 u40 40) u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z266,Z3767,(R (R Z7811 u40 40) u64 64),Z266⟩,⟨Z1042,Z4676,Z1042,Z1042⟩,⟨Z1789,Z5403,Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z6867,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,Z4052,Z459,Z459⟩,⟨Z1199,(R Z4861 u106 106),Z1199,Z1199⟩,⟨(R u103 Z2004 103),(R Z5710 u106 106),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u63 Z3016 63),(R (R Z7199 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R Z590 u16 16),Z4198,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u91 Z1400 91),(R Z5023 u102 102),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2247,Z6210,Z2247,Z2247⟩,⟨Z3339,(R (R Z7434 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R (R Z7642 u24 24) u64 64),(R u65 Z130 65)⟩,⟨(R Z962 u27 27),Z4447,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u93 Z1582 93),Z5237,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),Z6758,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z302,Z3841,Z302,Z302⟩,⟨(R Z1116 u24 24),Z4755,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1827,(R Z5457 u106 106),Z1827,Z1827⟩,⟨(R u113 Z2713 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z496,(R Z4087 u102 102),Z496,Z496⟩,⟨(R Z1252 u120 120),(R Z4914 u106 106),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u103 Z2028 103),(R Z5802 u102 102),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z3087 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z618,Z4229,Z618,Z618⟩,⟨(R (R Z1437 u27 27) u60 60),Z5074,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u124 Z2287 124),(R (R Z6306 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3412,(R (R Z7451 u16 16) u80 80),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3432,(R (R Z7456 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4236,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 (R u91 Z1443 91) 124),Z5082,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R Z6318 u16 16) u40 40) u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩⟩,⟨⟨Z158,Z3642,(R (R Z7661 u24 24) u40 40),Z158⟩,⟨(R u91 Z971 91),Z4513,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5258,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2517 113),(R Z6778 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z328,Z3849,Z328,Z328⟩,⟨Z1122,Z4763,Z1122,Z1122⟩,⟨Z1838,(R (R Z5474 u102 102) u106 106),Z1838,Z1838⟩,⟨Z2744,(R (R Z6944 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R Z507 u106 106),Z4099,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1286 93),Z4924,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2082 u102 102) u120 120),Z5966,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3093 124),(R (R Z7342 u24 24) u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,(R (R Z7474 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z741,Z4294,Z741,Z741⟩,⟨(R u29 Z1469 29),Z5116,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2334 45),Z6378,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z182,Z3679,(R (R Z7711 u40 40) u64 64),Z182⟩,⟨(R Z1011 u24 24),Z4536,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5316,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6794 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z347,Z3886,Z347,Z347⟩,⟨Z1144,Z4794,Z1144,Z1144⟩,⟨Z1859,Z5537,Z1859,Z1859⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R Z7053 u16 16) u80 80),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u91 Z544 91),Z4137,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1328,Z4955,Z1328,Z1328⟩,⟨Z2189,Z6058,Z2189,Z2189⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7407 u16 16) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,(R Z7500 u64 64),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4369,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5159 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),Z6541,(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3739,(R Z7767 u64 64),(R u65 Z232 65)⟩,⟨Z1030,(R Z4602 u102 102),Z1030,Z1030⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5366 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2588 49),(R Z6847 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z400 u80 80),Z4012,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1179,Z4828,Z1179,Z1179⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5608 u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7173 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z569,(R Z4164 u106 106),Z569,Z569⟩,⟨Z1356,Z4986,Z1356,Z1356⟩,⟨Z2235,Z6154,Z2235,Z2235⟩,⟨Z3320,(R (R (R Z7423 u16 16) u24 24) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3594,Z7552,(R u1 Z103 1)⟩,⟨Z928,Z4425,Z928,Z928⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5213 u102 102),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2492 49),Z6658,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z284,Z3794,(R Z7831 u64 64),Z284⟩,⟨(R u93 Z1070 93),Z4737,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1800,(R Z5424 u106 106),Z1800,Z1800⟩,⟨(R Z2652 u60 60),(R Z6882 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z472,Z4065,Z472,Z472⟩,⟨Z1232,(R Z4883 u106 106),Z1232,Z1232⟩,⟨(R u103 Z2011 103),(R Z5720 u102 102),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u124 (R u91 Z3034 91) 124),(R (R Z7237 u24 24) u64 64),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨Z599,Z4210,Z599,Z599⟩,⟨(R u91 Z1407 91),Z5057,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2257,Z6238,Z2257,Z2257⟩,⟨Z3359,(R (R Z7439 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,(R (R (R Z7461 u16 16) u40 40) u80 80),(R u65 Z20 65)⟩,⟨(R Z693 u16 16),Z4260,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u91 Z1447 91),Z5091,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2317 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z162,Z3649,(R Z7670 u24 24),Z162⟩,⟨Z985,(R Z4519 u102 102),Z985,Z985⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5263,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2522,(R (R Z6782 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z332,Z3856,Z332,Z332⟩,⟨Z1128,Z4771,Z1128,Z1128⟩,⟨Z1845,(R Z5489 u106 106),Z1845,Z1845⟩,⟨(R Z2759 u62 62),(R (R Z6981 u24 24) u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z511 u106 106),Z4122,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1307,Z4931,Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z5986,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3097 124),(R (R Z7376 u40 40) u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R Z750 u47 47),Z4318,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u29 Z1475 29),Z5121,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2359 109),Z6414,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z188,Z3712,(R Z7731 u64 64),Z188⟩,⟨Z1017,(R Z4562 u106 106),Z1017,Z1017⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5321,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z6801,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3982,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1148,Z4803,Z1148,Z1148⟩,⟨Z1863,Z5546,Z1863,Z1863⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R Z7072 u16 16) u80 80),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u91 Z548 91),Z4145,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1333,Z4966,Z1333,Z1333⟩,⟨Z2205,Z6078,Z2205,Z2205⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3538,Z7512,(R u65 Z69 65)⟩,⟨Z900,Z4378,Z900,Z900⟩,⟨(R u29 Z1503 29),Z5178,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2469,Z6558,Z2469,Z2469⟩⟩,⟨⟨Z255,Z3759,Z7777,Z255⟩,⟨Z1035,(R Z4650 u106 106),Z1035,Z1035⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5375 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2602 113),Z6853,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4024 u106 106),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1183,Z4833,Z1183,Z1183⟩,⟨Z1934,(R (R Z5618 u102 102) u106 106),Z1934,Z1934⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7191 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z579,Z4169,Z579,Z579⟩,⟨(R u91 Z1388 91),Z5006,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2239,(R (R Z6174 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3325,(R (R (R Z7427 u16 16) u24 24) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,Z7582,(R u65 Z117 65)⟩,⟨Z932,Z4430,Z932,Z932⟩,⟨(R u29 Z1556 29),Z5222,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z294,Z3811,Z294,Z294⟩,⟨(R u93 Z1083 93),(R Z4742 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1811,Z5433,Z1811,Z1811⟩,⟨(R u124 Z2669 124),(R Z6916 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z477,Z4072,Z477,Z477⟩,⟨Z1239,Z4905,Z1239,Z1239⟩,⟨(R u103 Z2021 103),(R (R Z5754 u102 102) u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3080 124),(R Z7291 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z611,Z4216,Z611,Z611⟩,⟨(R u91 Z1411 91),Z5062,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u124 Z2274 124),Z6278,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3390,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R (R (R Z7465 u16 16) u40 40) u80 80),(R u65 Z24 65)⟩,⟨Z714,Z4272,Z714,Z714⟩,⟨(R u124 Z1452 124),Z5096,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2322 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z166,Z3654,(R (R Z7684 u24 24) u64 64),Z166⟩,⟨Z993,(R Z4527 u106 106),Z993,Z993⟩,⟨Z1650,Z5272,Z1650,Z1650⟩,⟨(R u49 Z2526 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3868,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1134,(R Z4777 u106 106),Z1134,Z1134⟩,⟨Z1850,(R Z5512 u102 102),Z1850,Z1850⟩,⟨Z2787,(R Z7009 u40 40),Z2787,Z2787⟩⟩,⟨⟨Z519,Z4128,Z519,Z519⟩,⟨Z1316,Z4941,Z1316,Z1316⟩,⟨Z2151,Z6002,Z2151,Z2151⟩,⟨(R u124 Z3101 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,(R (R Z7483 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z774 u80 80),(R Z4334 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5141 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),(R Z6466 u24 24),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z192,Z3719,(R Z7742 u40 40),Z192⟩,⟨Z1021,Z4568,Z1021,Z1021⟩,⟨Z1712,Z5334,Z1712,Z1712⟩,⟨Z2574,(R Z6817 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z383,Z3992,Z383,Z383⟩,⟨(R Z1169 u24 24),Z4813,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1867,(R Z5566 u106 106),Z1867,Z1867⟩,⟨(R u113 Z2927 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u91 Z555 91),Z4150,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1347,(R Z4972 u106 106),Z1347,Z1347⟩,⟨(R Z2212 u47 47),Z6102,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,(R Z7521 u64 64),(R u1 Z89 1)⟩,⟨Z907,(R Z4388 u102 102),Z907,Z907⟩,⟨(R u93 Z1527 93),Z5197,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2478,Z6578,Z2478,Z2478⟩⟩,⟨⟨Z263,Z3763,(R Z7800 u40 40),Z263⟩,⟨Z1039,(R Z4655 u106 106),Z1039,Z1039⟩,⟨(R Z1786 u39 39),(R Z5385 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2613 113),Z6863,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4032,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1196,Z4853,Z1196,Z1196⟩,⟨(R Z1947 u40 40),(R Z5633 u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u124 Z2987 124),(R (R Z7195 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4190,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1394 91),Z5015,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2243,Z6190,Z2243,Z2243⟩,⟨Z3333,(R (R (R Z7431 u16 16) u24 24) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R Z7622 u64 64),(R u65 Z127 65)⟩,⟨(R Z957 u27 27),(R Z4442 u106 106),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5229,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2509 113),Z6753,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3827,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1102,Z4752,Z1102,Z1102⟩,⟨Z1821,Z5438,Z1821,Z1821⟩,⟨(R u49 Z2687 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z486,Z4082,Z486,Z486⟩,⟨(R Z1249 u120 120),Z4910,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u103 Z2025 103),Z5774,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z3084 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z615,(R Z4226 u106 106),Z615,Z615⟩,⟨Z1425,Z5067,Z1425,Z1425⟩,⟨(R u124 Z2278 124),(R (R Z6298 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3395,(R (R Z7447 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,(R (R Z7469 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z720 u80 80),(R Z4278 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u124 Z1457 124),(R Z5106 u102 102),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2329,Z6358,Z2329,Z2329⟩⟩,⟨⟨Z175,Z3671,Z7690,Z175⟩,⟨Z1003,Z4532,Z1003,Z1003⟩,⟨(R Z1656 u80 80),(R Z5292 u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2531 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z343,Z3882,Z343,Z343⟩,⟨Z1139,Z4785,Z1139,Z1139⟩,⟨Z1854,Z5532,Z1854,Z1854⟩,⟨(R u103 Z2829 103),(R Z7021 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z539,Z4133,Z539,Z539⟩,⟨Z1322,Z4946,Z1322,Z1322⟩,⟨Z2158,(R Z6026 u64 64),Z2158,Z2158⟩,⟨(R u126 Z3195 126),(R (R Z7402 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4349,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1490 93),(R Z5150 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z6510,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z207 1),Z3733,Z7751,(R u1 Z207 1)⟩,⟨Z1026,(R (R Z4596 u102 102) u106 106),Z1026,Z1026⟩,⟨Z1731,(R Z5343 u102 102),Z1731,Z1731⟩,⟨(R u49 Z2578 49),(R Z6838 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z391,Z3998,Z391,Z391⟩,⟨Z1174,(R Z4819 u106 106),Z1174,Z1174⟩,⟨Z1871,(R Z5599 u102 102),Z1871,Z1871⟩,⟨Z2946,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z560,(R Z4155 u102 102),Z560,Z560⟩,⟨Z1352,Z4981,Z1352,Z1352⟩,⟨Z2223,Z6126,Z2223,Z2223⟩,⟨(R u124 Z3309 124),(R (R Z7419 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3585,(R Z7538 u64 64),(R u1 Z99 1)⟩,⟨Z923,Z4401,Z923,Z923⟩,⟨(R u93 Z1531 93),Z5208,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2485 u80 80),Z6630,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z267,Z3771,(R (R Z7816 u40 40) u64 64),Z267⟩,⟨(R u29 Z1044 29),Z4733,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1791 u39 39),Z5418,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2617 113),(R Z6868 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z465,Z4055,Z465,Z465⟩,⟨Z1200,Z4863,Z1200,Z1200⟩,⟨(R u103 Z2007 103),Z5711,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R Z7200 u16 16) u80 80),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4200,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u91 Z1401 91),(R Z5024 u102 102),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2249,Z6218,Z2249,Z2249⟩,⟨Z3351,(R (R Z7435 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3635,(R Z7643 u24 24),Z141⟩,⟨(R u91 Z967 91),Z4448,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5238 u102 102),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2513 113),Z6759,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z305,Z3842,Z305,Z305⟩,⟨(R Z1117 u24 24),Z4757,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1828,Z5458,Z1828,Z1828⟩,⟨(R u113 Z2714 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z497,(R Z4088 u102 102),Z497,Z497⟩,⟨(R Z1253 u120 120),Z4915,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u103 Z2029 103),(R Z5838 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3089 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4231,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1438 u27 27) u60 60),Z5075,(R (R Z1438 u27 27) u60 60),(R (R Z1438 u27 27) u60 60)⟩,⟨(R u124 Z2288 124),(R (R Z6309 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3417,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33736 ok33736)
