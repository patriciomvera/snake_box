import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s35234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 1153052362060709992) (lf 57349)) (node (lf 1515687) (lf 13690830872) (lf 1515687) (lf 1515687)) (node (lf 127008023044231) (lf 137998104789004) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040927463) (lf 6125057700878335901710) (lf 16040927463) (lf 16040927463))) (node (node (lf 1188963496369373188) (lf 3195235) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16174669997) (lf 12214501430) (lf 16174669997) (lf 16174669997)) (node (lf 130306155323533) (lf 17181925408) (lf 130306155323533) (lf 130306155323533)) (node (lf 925807) (lf 7305649325995941199894) (lf 925807) (lf 925807))) (node (node (lf 46731190542357) (lf 13422362691) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322663) (lf 963865983540641816) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134471) (lf 1062977065811017832) (lf 14430134471) (lf 14430134471)) (node (lf 1135041812513980596) (lf 1071971067906097184) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 85837127663780156267462668) (lf 878307491057238046) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 8855256906177794457646) (lf 12685058221) (lf 12685058221)) (node (lf 193520556802080) (lf 7674728314962298044424) (lf 193520556802080) (lf 193520556802080)) (node (lf 3195139) (lf 8707800052675719594040) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 123155772080156) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 1062934733740933134) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145189) (lf 8707800029585975410702) (lf 16175145189) (lf 16175145189))) (node (node (lf 7453250302387237781643) (lf 3539315) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 138551887888456) (lf 16308953267) (lf 16308953267)) (node (lf 7449698319) (lf 1130517866820010022) (lf 7449698319) (lf 7449698319)) (node (lf 62129856913489) (lf 8560181045397803286550) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30238650343447) (lf 16107044931) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543157) (lf 1135012667535654936) (lf 4362543157) (lf 4362543157)) (node (lf 15034138824) (lf 1130537662861443182) (lf 15034138824) (lf 15034138824)) (node (lf 135805928259766) (lf 7305658340891777351716) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 999886538786652302) (lf 900818886352986164) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516127) (lf 7896107283534492270646) (lf 516127) (lf 516127)) (node (lf 1892581) (lf 8781587002582412951560) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 9002902928456405270596) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 11074084997) (lf 11074084997)) (node (lf 11611234445) (lf 98967589650476) (lf 11611234445) (lf 11611234445)) (node (lf 15638012101) (lf 137998775877654) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930667) (lf 7674674278363839266836) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7527046286980775231620) (lf 3359103) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322573477) (lf 774704900767711256) (lf 134702322573477) (lf 134702322573477)) (node (lf 132506252353741) (lf 1130538758749208632) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347177) (lf 1153056754604359702) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 819742003734659206) (lf 109955994902552) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11584834534455200006170) (lf 7084369465202851627036) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827019) (lf 1153002877594271752) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 8560226089090658467876) (lf 2056435) (lf 2056435))) (node (node (lf 10625756967207516209176) (lf 918844288233209928) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575609) (lf 698136016694919176) (lf 12953575609) (lf 12953575609)) (node (lf 1876069) (lf 1153002877862707212) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 1153055658179723332) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3408215) (lf 4764852231) (lf 4764852231)) (node (lf 61026049810471) (lf 117659421818926) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 138001863180320) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823949) (lf 9002947938064399990804) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1204243) (lf 13087522846) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 1080950779503951896) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327672045637) (lf 1130531063107223622) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577896691) (lf 140749836845088) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330428900450345598996) (lf 810737553593761820) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227824150015983770) (lf 864777995511398430) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 1107960283042938888) (lf 6241820701) (lf 6241820701)) (node (lf 210014640652350) (lf 9002947947960004640806) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 8412526040113556504708) (lf 138549404860500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 1130512367248523272) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 8559955861018387841038) (lf 15906676933) (lf 15906676933)) (node (lf 3260711) (lf 1153055658313941062) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1153052362329145452) (lf 1106053)) (node (lf 1515685) (lf 16107044888) (lf 1515685) (lf 1515685)) (node (lf 8486466154191170060422) (lf 882790748511567884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 7674584203072756809742) (lf 16577847527) (lf 16577847527))) (node (node (lf 1188989885655097350) (lf 3211625) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1581229) (lf 138550679928886) (lf 1581229) (lf 1581229)) (node (lf 8707854109071898132676) (lf 1130512369127571492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960495) (lf 7305658333195195957270) (lf 7449960495) (lf 7449960495))) (node (node (lf 83418980840614172431630340) (lf 13691805772) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 864790088797028376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716439) (lf 1130538761970434152) (lf 16577716439) (lf 16577716439)) (node (lf 2023543) (lf 1062977062656868384) (lf 2023543) (lf 2023543))) (node (node (lf 990878240020267148) (lf 963877533244899358) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091053) (lf 9298023799943902789678) (lf 16980091053) (lf 16980091053)) (node (lf 17248821471) (lf 9002893888271801679880) (lf 17248821471) (lf 17248821471)) (node (lf 3318163) (lf 1153035866164822072) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 95668115193886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512069) (lf 137998641659924) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 9076861011850404134926) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997285959254020) (lf 3424633) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638579221) (lf 131955086458956) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712209) (lf 1130534359494672422) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138960) (lf 8707800033984021921814) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 47832447049751) (lf 16913031292) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 1135017065582231576) (lf 106115288719541) (lf 106115288719541)) (node (lf 1835208) (lf 140753864188020) (lf 1835208) (lf 1835208)) (node (lf 1112522164304265398) (lf 7305739405685070168100) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 18144022470681) (lf 100066497560630) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819292335) (lf 918844280784126024) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 8707908112678497615880) (lf 1876131) (lf 1876131)) (node (lf 3162383) (lf 8707800059272789360708) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 112161729380396) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399305) (lf 1130531059885998102) (lf 14027399305) (lf 14027399305)) (node (lf 62129722662989) (lf 7305793440084505690132) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 2080497675) (lf 3473791) (lf 2080497675) (lf 2080497675)) (node (lf 101716973625493) (lf 918820090991050776) (lf 101716973625493) (lf 101716973625493)) (node (lf 131956429430988) (lf 936856485035114564) (lf 131956429430988) (lf 131956429430988)) (node (lf 17248952557) (lf 1044925280483049504) (lf 17248952557) (lf 17248952557))) (node (node (lf 963870386419851398) (lf 13086916632) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548443) (lf 6420241643651337650206) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 7674521149379438624776) (lf 2056403) (lf 2056403)) (node (lf 1711436585663037500) (lf 9076734923155465437220) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1351843) (lf 963882476215304259) (lf 1351843) (lf 1351843)) (node (lf 17248559289) (lf 1130485978969063432) (lf 17248559289) (lf 17248559289)) (node (lf 7047258149) (lf 1107962482066194444) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 8781587036667273412678) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 100067638165556) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344237589254090412032012) (lf 138002668584992) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057627309) (lf 9076843000750429503508) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3422740499) (lf 11678277678) (lf 3422740499) (lf 3422740499)) (node (lf 30239992635415) (lf 819749693805658136) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544200348022960848916) (lf 1130537660177088582) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880243) (lf 1062957271447273504) (lf 16577880243) (lf 16577880243))) (node (node (lf 237595) (lf 85767544659996) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 9298059819944828796958) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 1153011673687425032) (lf 15101305037) (lf 15101305037)) (node (lf 141304224686305) (lf 1153049059096592422) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10847144907794593103878) (lf 1135024762163740739) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115941660810297348) (lf 1130531058946473992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 8781325797102559870990) (lf 15369543845) (lf 15369543845)) (node (lf 3391789) (lf 9003056057440805912656) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1153055660998295662) (lf 1597573)) (node (lf 1515657) (lf 95667980976156) (lf 1515657) (lf 1515657)) (node (lf 57729259987013) (lf 140747891376140) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 9076536752677232869390) (lf 16577781927) (lf 16577781927))) (node (node (lf 109960357789828) (lf 3359083) (lf 109960357789828) (lf 109960357789828)) (node (lf 131954281660588) (lf 117660629778496) (lf 131954281660588) (lf 131954281660588)) (node (lf 8707854107422429315212) (lf 1062939682415673380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080995317913796782) (lf 9076626829067826954262) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 85771907383428) (lf 14362001443) (lf 85771907383428) (lf 85771907383428)) (node (lf 1515577) (lf 864791188308672536) (lf 1515577) (lf 1515577)) (node (lf 16577650839) (lf 1071986464089030764) (lf 16577650839) (lf 16577650839)) (node (lf 974935) (lf 1099008059235991584) (lf 974935) (lf 974935))) (node (node (lf 1302559) (lf 1135014319085289502) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 1135002771931168814) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474257) (lf 8560181037701221892104) (lf 141302345474257) (lf 141302345474257)) (node (lf 3482023) (lf 9076861034940148318264) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964941) (lf 109961766567966) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035271) (lf 1130517865612050452) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 1153056754067488782) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093899) (lf 3219847) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864357) (lf 16107044948) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 1130511270958104632) (lf 6510223433) (lf 6510223433)) (node (lf 132507192107217) (lf 8707908120375079010326) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84023517546408279848181766) (lf 89620801110040) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105565532897460) (lf 131948912214040) (lf 105565532897460) (lf 105565532897460)) (node (lf 680011) (lf 1152998479547695112) (lf 680011) (lf 680011)) (node (lf 7852597305) (lf 7674728330355460833316) (lf 7852597305) (lf 7852597305))) (node (node (lf 53328528793625) (lf 963877534855512118) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 8855401035659521736776) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 9003074032256896827400) (lf 1892515) (lf 1892515)) (node (lf 3211543) (lf 1153035866970128452) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12684992653) (lf 131952938975276) (lf 12684992653) (lf 12684992653)) (node (lf 630859) (lf 1130538756467507222) (lf 630859) (lf 630859)) (node (lf 68726792429613) (lf 7674737328758622568468) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 96217938911371) (lf 1335320) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 774706000279355416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 1062957274601717828) (lf 5839167571) (lf 5839167571)) (node (lf 16175145169) (lf 140748628738080) (lf 16175145169) (lf 16175145169))) (node (node (lf 31337759301653) (lf 131952334995480) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564827) (lf 7527055295275178770462) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 1153003977105915912) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224719069) (lf 9076861023945032040484) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1351717) (lf 1135019269370642508) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 1130493675550572552) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 8707908114877520871436) (lf 7852564549) (lf 7852564549)) (node (lf 3244321) (lf 8707908146763358076998) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 10134610055) (lf 10134610055)) (node (lf 16040452263) (lf 12080283700) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323595) (lf 130852286480416) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368016167116) (lf 9003083046053221351444) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12013723795) (lf 12080144436) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 963864884028997656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1062963871671484496) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 936857579513495584) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269907) (lf 1080949679992627228) (lf 1269907) (lf 1269907)) (node (lf 8389107765) (lf 9297942734051098345516) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 1153012773199069192) (lf 14832738461) (lf 14832738461)) (node (lf 141304157569248) (lf 7674728341350577111096) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 11745419399) (lf 10469212184) (lf 11745419399) (lf 11745419399)) (node (lf 8412634141899923931268) (lf 1130534357481406472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 882783596853854222) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 9076861048134287851600) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 1044936279761125512) (lf 109961632350236) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259986953) (lf 1130504671069667342) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161895) (lf 8781478919489890746382) (lf 7584161895) (lf 7584161895))) (node (node (lf 13624254603) (lf 3408241) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 112163608428616) (lf 12282405043) (lf 12282405043)) (node (lf 5436399631) (lf 1130538757407031332) (lf 5436399631) (lf 5436399631)) (node (lf 131407344877742) (lf 8560172038198548529174) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 98966516703364) (lf 15033720928) (lf 98966516703364) (lf 98966516703364)) (node (lf 35737953558553) (lf 1080963973643681816) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804653068487) (lf 1108015258624950299) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 140753461166112) (lf 7986667575) (lf 7986667575))) (node (node (lf 10551816850933027127310) (lf 94563637682220) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4228309023) (lf 9298059832039456702516) (lf 4228309023) (lf 4228309023)) (node (lf 827459) (lf 9076689871766028861448) (lf 827459) (lf 827459)) (node (lf 3178761) (lf 1153056756886061112) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 4630683653) (lf 4630683653)) (node (lf 11068316684945203691532) (lf 123155906297886) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147913) (lf 1130537656821645332) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 1098959680723746836) (lf 16040943787) (lf 16040943787))) (node (node (lf 774704907278172292) (lf 3441021) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 138552827412566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 1062950677531951160) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194345) (lf 1153051257046138902) (lf 16175194345) (lf 16175194345))) (node (node (lf 100615985488007) (lf 98966985670680) (lf 100615985488007) (lf 100615985488007)) (node (lf 516147) (lf 1135039055815114776) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 7305577260705321746440) (lf 1810635) (lf 1810635)) (node (lf 1693418338862825528) (lf 8707755005684329529380) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 53330676293661) (lf 105558753960000) (lf 53330676293661) (lf 53330676293661)) (node (lf 11806208975238779568160) (lf 1135039055815114836) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990851) (lf 1153055654153191432) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 9003074065242245660740) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3473749) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 105564793733166) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 137999715434528) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 1153030366190682132) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95667109314694) (lf 10469531676) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857884217955877012) (lf 900806791724777496) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 140750642962500) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 1062950674377408544) (lf 7986913395) (lf 7986913395))) (node (node (lf 18143619751945) (lf 711654507528044572) (lf 18143619751945) (lf 18143619751945)) (node (lf 2056371) (lf 9297969747952281223198) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 936823494652723208) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513899808129212) (lf 1153029267886997542) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12148121765) (lf 123158389325908) (lf 12148121765) (lf 12148121765)) (node (lf 1630403) (lf 1130504670667014152) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 9076870017950147264524) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 9076861042636729712710) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 138550545711156) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 135247849324571) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 1062931982679539734) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 15944596496403) (lf 12886237248) (lf 15944596496403) (lf 15944596496403)) (node (lf 105015777091751) (lf 864786790262095896) (lf 105015777091751) (lf 105015777091751)) (node (lf 1540295949585891398) (lf 1130537660848177232) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 68727329169461) (lf 1107994367903711264) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 33537050976269) (lf 1135014318951071772) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559221) (lf 9298059827641410191404) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 8560117987306438590472) (lf 14967038111) (lf 14967038111)) (node (lf 141303352131776) (lf 8560181064089500958776) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 100617059360903) (lf 12080021528) (lf 100617059360903) (lf 100617059360903)) (node (lf 5839069255) (lf 1130538755527983112) (lf 5839069255) (lf 5839069255)) (node (lf 7449927719) (lf 1062927584633028622) (lf 7449927719) (lf 7449927719)) (node (lf 3326259) (lf 1153055658985029712) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 1153055660595642472) (lf 155653)) (node (lf 1368201) (lf 688152) (lf 1368201) (lf 1368201)) (node (lf 1035945575462789314) (lf 738675560435449868) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577798375) (lf 6789140487533087719438) (lf 16577798375) (lf 16577798375))) (node (node (lf 9740205143286557491204) (lf 3309923) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1581231) (lf 117659958689846) (lf 1581231) (lf 1581231)) (node (lf 130306960629957) (lf 1130494776941264932) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584210991) (lf 7674584207470803320854) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801155093) (lf 13423370312) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968320663) (lf 1080959575597105176) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650899) (lf 1130533264412213352) (lf 16577650899) (lf 16577650899)) (node (lf 138554908754100) (lf 1098992666072973344) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 103914386137229) (lf 89620801552414) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 9297978763947629002798) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401323032608) (lf 8560172030501967134728) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3219847) (lf 8781587028970692018232) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 131951865233436) (lf 15772000427) (lf 15772000427)) (node (lf 12101532530700077023300) (lf 1130534357884059662) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638241481) (lf 8781587005880947834894) (lf 15638241481) (lf 15638241481))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 13690896460) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449665551) (lf 1130531060959739942) (lf 7449665551) (lf 7449665551)) (node (lf 62129722695761) (lf 9076689879462610255894) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830836387863) (lf 16107724912) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639449) (lf 109956800512024) (lf 3825639449) (lf 3825639449)) (node (lf 1835222) (lf 140753461534830) (lf 1835222) (lf 1835222)) (node (lf 135805928128694) (lf 7674593222366639472676) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 999903581552459926) (lf 98966985932852) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575607) (lf 9298059833138968330294) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 9002947931467330224136) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 9076689904751377694788) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 13221568645) (lf 13221568645)) (node (lf 15906218155) (lf 100067101294636) (lf 15906218155) (lf 15906218155)) (node (lf 13490495625) (lf 1130494776001740822) (lf 13490495625) (lf 13490495625)) (node (lf 62129722712141) (lf 8781478922788425629716) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322573461) (lf 783712100156669976) (lf 134702322573461) (lf 134702322573461)) (node (lf 132506252353737) (lf 140754334187576) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 828752495148040224) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 963857191810515078) (lf 112163272884248) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564861) (lf 864776895999770652) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 6124994647185017716744) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 8707800041680603316260) (lf 2056427) (lf 2056427))) (node (node (lf 303139) (lf 1135017070347386952) (lf 303139) (lf 303139)) (node (lf 17248559295) (lf 1130481580922486792) (lf 17248559295) (lf 17248559295)) (node (lf 7315726437) (lf 1153003977374351372) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 1153056757691367492) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 2617434119) (lf 2617434119)) (node (lf 34637770711055) (lf 123156980039726) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132727140365) (lf 108862053597216) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507057823917) (lf 1153035863748902932) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1543675923) (lf 11544059948) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 1134993975837704216) (lf 31339772698647) (lf 31339772698647)) (node (lf 51132995510293) (lf 1062958374113345606) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662547) (lf 891820483057057824) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330428896601853558792) (lf 900827138327379996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548349) (lf 7527172388865490616350) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 140746615422984) (lf 8389369933) (lf 8389369933)) (node (lf 25636552766) (lf 9076734924254977064998) (lf 25636552766) (lf 25636552766))) (node (node (lf 1368103) (lf 138546787287107) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 936833943771676680) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 1153002877996924942) (lf 15906676901) (lf 15906676901)) (node (lf 3309863) (lf 1153056757825585222) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 9076897092324469669996) (lf 1138821)) (node (lf 1351817) (lf 16912449560) (lf 1351817) (lf 1351817)) (node (lf 1035945575395639430) (lf 1130517865075179532) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 8560027918612425900046) (lf 16040911047) (lf 16040911047))) (node (node (lf 1188989885655097348) (lf 3228009) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1974445) (lf 109964048269376) (lf 1974445) (lf 1974445)) (node (lf 8117504253868195217548) (lf 936838887815544859) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909415) (lf 1153012774138593302) (lf 909415) (lf 909415))) (node (node (lf 99516339626131) (lf 1335380) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 900818886352863256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967038103) (lf 140753058881640) (lf 14967038103) (lf 14967038103)) (node (lf 974963) (lf 1071984262045827104) (lf 974963) (lf 974963))) (node (node (lf 990895282651873428) (lf 1080953531370700830) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091037) (lf 8855337970971087274030) (lf 16980091037) (lf 16980091037)) (node (lf 141302345490641) (lf 9076680864566774104072) (lf 141302345490641) (lf 141302345490641)) (node (lf 3350935) (lf 9076843020541638803512) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 98966650126366) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 1130493676355878932) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 1153051256509267982) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797112474035109892) (lf 3449251) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64324987412517) (lf 138552156323916) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448841) (lf 1130537658029604902) (lf 5436448841) (lf 5436448841)) (node (lf 1657386792527921232) (lf 8781587010278994346006) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 84022336846697872777953286) (lf 89620666875928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639157) (lf 112155823800344) (lf 12416639157) (lf 12416639157)) (node (lf 761939) (lf 140754334679156) (lf 761939) (lf 761939)) (node (lf 7986913385) (lf 7674674287159932289060) (lf 7986913385) (lf 7986913385))) (node (node (lf 35736342749213) (lf 100061195821110) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819292319) (lf 9298077857433082495048) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 9003056017858387312648) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 8781587035567761784900) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3490127) (lf 11074183301) (lf 11074183301)) (node (lf 12684992677) (lf 11543412780) (lf 12684992677) (lf 12684992677)) (node (lf 15638012041) (lf 1062934734277804054) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930637) (lf 7674728321559367811092) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3154239499) (lf 3506559) (lf 3154239499) (lf 3154239499)) (node (lf 134702591025301) (lf 85767544340504) (lf 134702591025301) (lf 134702591025301)) (node (lf 131956429430984) (lf 1130517868833275972) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175177937) (lf 1107975676205760544) (lf 16175177937) (lf 16175177937))) (node (node (lf 7896026205551422750854) (lf 117658683621400) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056381) (lf 6641602572536254922782) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 8707538817509052563464) (lf 1728667) (lf 1728667)) (node (lf 1711436585662906428) (lf 1153035864822644772) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1368227) (lf 1080976068271767619) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 85221278220296) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 140746883858444) (lf 7852630117) (lf 7852630117)) (node (lf 3473695) (lf 9002947965552190685254) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134560903) (lf 3440987) (lf 10134560903) (lf 10134560903)) (node (lf 11745452199) (lf 105565196386356) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114947084) (lf 138004279394336) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 1153049057888632852) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659219) (lf 11677491246) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258007) (lf 864785690750451736) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544308438262509879316) (lf 1130538759688732742) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9224480056519836713138) (lf 1098986069003108384) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253979) (lf 107212853379100) (lf 253979) (lf 253979)) (node (lf 8389140541) (lf 1134993975838146590) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 7305658325498614562824) (lf 16980386013) (lf 16980386013)) (node (lf 141304224686273) (lf 9076861025044543668262) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10847144912192639614982) (lf 1135024766928781398) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907840344261) (lf 1062934733338279944) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 9076473702282449567758) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 9076843033735778336848) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1153056760509939822) (lf 1138823)) (node (lf 1908921) (lf 98966515908636) (lf 1908921) (lf 1908921)) (node (lf 40136939708425) (lf 140754333827084) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1153011674090078222) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 3244397) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 123158187999296) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 1130533259848810532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080995317913796782) (lf 1153022669743390742) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 98966516703378) (lf 14362001475) (lf 98966516703378) (lf 98966516703378)) (node (lf 35737953558581) (lf 900819985864507416) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164807) (lf 1130534364192292972) (lf 135804116164807) (lf 135804116164807)) (node (lf 974903) (lf 1108015258624950304) (lf 974903) (lf 974903))) (node (node (lf 18144022421519) (lf 900827139401121836) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592287) (lf 864790090139303988) (lf 4362592287) (lf 4362592287)) (node (lf 17248821457) (lf 8707754990291166740488) (lf 17248821457) (lf 17248821457)) (node (lf 3514795) (lf 9076870042139403075640) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (node (lf 33538124849165) (lf 112160789856286) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455614601) (lf 1130531059751780372) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 8707538824106122330132) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864341) (lf 16912449620) (lf 64325255864341) (lf 64325255864341)) (node (lf 7583965257) (lf 1130512370469748792) (lf 7583965257) (lf 7583965257)) (node (lf 16175194349) (lf 9076843001849941131286) (lf 16175194349) (lf 16175194349))) (node (node (lf 100615985488019) (lf 86865915133976) (lf 100615985488019) (lf 100615985488019)) (node (lf 516157) (lf 138546787287064) (lf 516157) (lf 516157)) (node (lf 1558296054108602394) (lf 639585916024897544) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 206716105818216) (lf 1153029267752779812) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 53330676293663) (lf 1080971125167358006) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356228129) (lf 9298122893429356281928) (lf 35738356228129) (lf 35738356228129)) (node (lf 1990891) (lf 9076861008551869251592) (lf 1990891) (lf 1990891)) (node (lf 3277079) (lf 8707908145663846449220) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3375445) (lf 1105927) (lf 1105927)) (node (lf 15906349229) (lf 138550008840236) (lf 15906349229) (lf 15906349229)) (node (lf 15772262603) (lf 140747554906134) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 8560181044298291658772) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96217938911367) (lf 548888) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 783713199668314136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7718215763) (lf 1130533261996294212) (lf 7718215763) (lf 7718215763)) (node (lf 17248952529) (lf 882806686598234144) (lf 17248952529) (lf 17248952529))) (node (node (lf 18143619768329) (lf 138549404860440) (lf 18143619768329) (lf 18143619768329)) (node (lf 2056383) (lf 783713202218582046) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 828737101985218568) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 7674674288259443916838) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10773132750418740527108) (lf 117658683621460) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 614467) (lf 747682759421771784) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1153049057351761932) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 9003056051943247773766) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 11208351879) (lf 11208351879)) (node (lf 12819226767) (lf 117659824472116) (lf 12819226767) (lf 12819226767)) (node (lf 114912724082829) (lf 138004682096672) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007368016167084) (lf 1153052356423565332) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161207443) (lf 12215148598) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 1080958476085461016) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 1130533262801600592) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389566549) (lf 1044943972181000224) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269899) (lf 1080971123422527516) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 7084369473998944649260) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 7231952413996934955016) (lf 16980353181) (lf 16980353181)) (node (lf 141304157569216) (lf 8560172056890246201400) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 12282290311) (lf 10603446296) (lf 12282290311) (lf 12282290311)) (node (lf 1026930679425286276) (lf 1098963530357309448) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 891790796242812942) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 1153051260938453072) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 112160655638556) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 1130512367651176462) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161893) (lf 8707745986390446866446) (lf 7584161893) (lf 7584161893))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 13422461000) (lf 12148170899) (lf 12148170899)) (node (lf 7449747471) (lf 140754334023716) (lf 7449747471) (lf 7449747471)) (node (lf 1974385) (lf 8707745990788493377558) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 918839882200645656) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 1108015261108060268) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805995245751) (lf 1108019656671526944) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551816850382935736334) (lf 1080971124496269356) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516151) (lf 7379562420672666271798) (lf 516151) (lf 516151)) (node (lf 843843) (lf 1153030365385375752) (lf 843843) (lf 843843)) (node (lf 3211529) (lf 7674737355146901635140) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856059428) (lf 131951999451166) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14027399365) (lf 1130538756333289492) (lf 14027399365) (lf 14027399365)) (node (lf 15772246187) (lf 1107966880112705556) (lf 15772246187) (lf 15772246187))) (node (node (lf 918820095354028164) (lf 3473789) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568025198314593222676) (lf 131956428636256) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12396716473473078755400) (lf 1130533261190987832) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363537) (lf 9076870023447705403414) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118208171532423) (lf 100066497314840) (lf 118208171532423) (lf 118208171532423)) (node (lf 516139) (lf 7084333436405832597532) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 7674512142180183867400) (lf 2056413) (lf 2056413)) (node (lf 206716105719864) (lf 9002902910864219226148) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 53330676293657) (lf 963877535526600768) (lf 53330676293657) (lf 53330676293657)) (node (lf 1441187619047702560) (lf 137997836312584) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1990819) (lf 1153056753664835592) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 9076861041537218084932) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3490133) (lf 4764803079) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 109962840309806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 137999849668640) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127639757) (lf 8560226080294565445652) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95668115988618) (lf 13087506460) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002857885867424645268) (lf 918821190502694936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089988771729391762) (lf 140754334285892) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679219) (lf 1071957873766367264) (lf 7852679219) (lf 7852679219))) (node (node (lf 31338296188949) (lf 878288799225069596) (lf 31338296188949) (lf 31338296188949)) (node (lf 1400987) (lf 819741999237611550) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 1044909887320227848) (lf 6510321693) (lf 6510321693)) (node (lf 9335178535360133824700) (lf 7674737338654227218470) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12148056197) (lf 131952334995540) (lf 12148056197) (lf 12148056197)) (node (lf 1663171) (lf 882790748243132424) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1153055654421626892) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 1153051260267364422) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 105565330604086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 135250333057056) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298240007367613317292) (lf 1071939182068498454) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 29139004465171) (lf 12885450816) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669479) (lf 900815587817930776) (lf 135802102669479) (lf 135802102669479)) (node (lf 1540278906820018198) (lf 1130538760359821392) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 139104664576181) (lf 140750776483872) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127537679366701088780) (lf 774706001822973982) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953559213) (lf 918828887621337132) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 8781478916191355863048) (lf 1843297) (lf 1843297)) (node (lf 1157563658807279808) (lf 9076689898154307928120) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 127005875364007) (lf 12214255640) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 140747891343368) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 1071934784021987342) (lf 7986798663) (lf 7986798663)) (node (lf 3391797) (lf 1153056758496673872) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548871) (lf 3227961) (lf 1153056760107286632) (lf 548871)) (node (lf 1908903) (lf 14362001432) (lf 1908903) (lf 1908903)) (node (lf 963880284776317062) (lf 1130494775330652172) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257863) (lf 7231862345302922264590) (lf 15638257863) (lf 15638257863))) (node (node (lf 1188989884648439812) (lf 3342691) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1974447) (lf 123157516910646) (lf 1974447) (lf 1974447)) (node (lf 121509793800333) (lf 1130504672546062372) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210991) (lf 8560027923010472411158) (lf 7584210991) (lf 7584210991))) (node (node (lf 29139004465157) (lf 13691543628) (lf 29139004465157) (lf 29139004465157)) (node (lf 7010591510958326464662) (lf 1135002771930857496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134423) (lf 1130534363923857512) (lf 14430134423) (lf 14430134423)) (node (lf 134706416615604) (lf 1107999865461932064) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 121506572181645) (lf 86867056287774) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091061) (lf 7527136368864564609070) (lf 16980091061) (lf 16980091061)) (node (lf 193520556703776) (lf 8707745983091911983112) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260675) (lf 9002947957855609290808) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 138548935098396) (lf 11745452171) (lf 11745452171)) (node (lf 12101532526851584983048) (lf 140754333843470) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16175145161) (lf 9002947934765865107470) (lf 16175145161) (lf 16175145161))) (node (node (lf 42333143932939) (lf 3375481) (lf 42333143932939) (lf 42333143932939)) (node (lf 1482805) (lf 117661435084876) (lf 1482805) (lf 1482805)) (node (lf 1504262754050588742) (lf 1062940781927301158) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 13577312605488510992464) (lf 1153030366324899862) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 47832447000599) (lf 16912769148) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543129) (lf 963880277192015896) (lf 4362543129) (lf 4362543129)) (node (lf 1753288) (lf 140754334629998) (lf 1753288) (lf 1753288)) (node (lf 1112522164304265398) (lf 8560036937906308562980) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999903581552459918) (lf 98961684193332) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 8855401025763917086774) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 9076734907762302648328) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 1153030369411907652) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 105564659515436) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 1130504671606538262) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478765) (lf 9002839851673342902292) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 864776894657298456) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080987069898653896) (lf 891820488761327684) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175177961) (lf 891802890870751264) (lf 16175177961) (lf 16175177961))) (node (node (lf 963870386419851410) (lf 10939432984) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548467) (lf 900805693018800156) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 7231799291609604079624) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 8781587017975575740452) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 112161125466188) (lf 319523) (lf 319523)) (node (lf 12953559225) (lf 698139315229851656) (lf 12953559225) (lf 12953559225)) (node (lf 7852597349) (lf 936825693675978764) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 8560226107782356140102) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3490135) (lf 4764917767) (lf 4764917767)) (node (lf 61026049777679) (lf 131953073193006) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 138001997414432) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 8707908119275567382548) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3422724115) (lf 11543273516) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508519) (lf 783720896249823256) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 1130533262130511942) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 936856480001851424) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428900450345582600) (lf 918841536836894748) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4362575925) (lf 900806792530427934) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 7674584199774221926408) (lf 6241755165) (lf 6241755165)) (node (lf 25636487230) (lf 1153035864956862502) (lf 25636487230) (lf 25636487230))) (node (node (lf 10846928735012479320070) (lf 138551552344148) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 46734412128261) (lf 1130517864806744072) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547845) (lf 6051207674188580175886) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 8707908152260916215888) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1153055660864077932) (lf 1204357)) (node (lf 1908901) (lf 86871887822876) (lf 1908901) (lf 1908901)) (node (lf 1646665) (lf 1130531059214909452) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 8781388847497343172622) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490004103) (lf 3309929) (lf 13490004103) (lf 13490004103)) (node (lf 16174817453) (lf 112163071557696) (lf 16174817453) (lf 16174817453)) (node (lf 8707800064226900869260) (lf 936838892849070116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909359) (lf 7674674279463350894614) (lf 909359) (lf 909359))) (node (node (lf 99516339626117) (lf 688195) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 98961684070424) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650887) (lf 140754334580840) (lf 16577650887) (lf 16577650887)) (node (lf 7986896951) (lf 1108013059601661984) (lf 7986896951) (lf 7986896951))) (node (node (lf 990895282651873420) (lf 1080950779504255006) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 9298059828740921819182) (lf 1564735) (lf 1564735)) (node (lf 15101305041) (lf 1153029265873731592) (lf 15101305041) (lf 15101305041)) (node (lf 3416479) (lf 1153049060304551992) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 100066161770526) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 1130504671472320532) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960491) (lf 9076870019049658892302) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887797121270128132100) (lf 3539321) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538930286629) (lf 14362001492) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510223437) (lf 1130538757541249062) (lf 6510223437) (lf 6510223437)) (node (lf 132507192107241) (lf 9076734915458884042774) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84023517438318590189256710) (lf 85766403489816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526455) (lf 1080976068271767576) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 140754334695542) (lf 761931) (lf 761931)) (node (lf 7986913337) (lf 8560118002699601379364) (lf 7986913337) (lf 7986913337))) (node (node (lf 53328528793629) (lf 107214598209590) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819226783) (lf 1080973869248577608) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 9076842994153359736840) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 9002947964452679057476) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3539279) (lf 13221666949) (lf 13221666949)) (node (lf 11611185293) (lf 117659287601196) (lf 11611185293) (lf 11611185293)) (node (lf 8560226109437932765320) (lf 1130537656955863062) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930605) (lf 8560172037099036901396) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3154370575) (lf 3539327) (lf 3154370575) (lf 3154370575)) (node (lf 103915996881045) (lf 1080949679992307736) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080987069898653896) (lf 1044942876092203076) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419314385) (lf 140748494503968) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 18143619768341) (lf 117653516083224) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564851) (lf 6715398556030482104350) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 8781325793804024987656) (lf 2056395) (lf 2056395)) (node (lf 1711436585126035516) (lf 8707908128071660404772) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1400995) (lf 1080976073842098252) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 137997836353544) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 1153029266142167052) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 9076734941847163109446) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 11208302727) (lf 11208302727)) (node (lf 11745452175) (lf 109963242962996) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939107644646129676) (lf 129752774836256) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590573) (lf 9076861015148939018260) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 13087653934) (lf 12013707411) (lf 12013707411)) (node (lf 65425170161703) (lf 918828887084204056) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544308434414017740820) (lf 140754334302278) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007157) (lf 1107993268392067104) (lf 2007157) (lf 2007157))) (node (node (lf 1286299) (lf 963877533110681628) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 6715398563727063498796) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 7674593206973476683784) (lf 15101304989) (lf 15101304989)) (node (lf 141304224555201) (lf 1153052357631524902) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 88859811120685952352403462) (lf 1135030264486920288) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878649893058) (lf 1130533257969762312) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449944167) (lf 1153003977508569102) (lf 7449944167) (lf 7449944167)) (node (lf 3359023) (lf 1153049061915164752) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1153056760912593012) (lf 1204359)) (node (lf 1908873) (lf 100066027552796) (lf 1908873) (lf 1908873)) (node (lf 57729796874311) (lf 137998239006734) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 1153012773601722382) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 131954281152576) (lf 3691421747) (lf 3691421747)) (node (lf 5436432455) (lf 1130534359360454692) (lf 5436432455) (lf 5436432455)) (node (lf 131957436268718) (lf 7305793441184017317910) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 98966046916740) (lf 14362894422) (lf 98966046916740) (lf 98966046916740)) (node (lf 31339772813337) (lf 918834384642424856) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211661586583) (lf 1099008061853302892) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 140753326932000) (lf 7986667575) (lf 7986667575))) (node (node (lf 10551681742394114621454) (lf 918841537910636588) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 532543) (lf 9298023803242437673012) (lf 532543) (lf 532543)) (node (lf 1153045214564942032) (lf 8781541966586139164680) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3547567) (lf 1153052358839484472) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723173) (lf 10603888670) (lf 59927477723173) (lf 59927477723173)) (node (lf 15638012103) (lf 1062934734143586324) (lf 15638012103) (lf 15638012103)) (node (lf 15906726059) (lf 1153003977911222292) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093893) (lf 3391869) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538661720085) (lf 123159664394326) (lf 33538661720085) (lf 33538661720085)) (node (lf 7584096337) (lf 1130517868027969592) (lf 7584096337) (lf 7584096337)) (node (lf 141303419363561) (lf 1153049058022850582) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118208171532435) (lf 94568939094040) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 1080981565829988376) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 1152999579059339272) (lf 1827037) (lf 1827037)) (node (lf 1693418338862825528) (lf 7674737337554715590692) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 35736342732825) (lf 1135007169977540662) (lf 35736342732825) (lf 35736342732825)) (node (lf 11806208975238779568160) (lf 9298239987019668127816) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925315) (lf 1153051256106614792) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 9076843027138708570180) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 1006706695) (lf 1006706695)) (node (lf 15906218125) (lf 98967723868206) (lf 15906218125) (lf 15906218125)) (node (lf 13758980235) (lf 140747891458070) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 8707754996888236507156) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 783713206178758790) (lf 1597464) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 819741997224149016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933395) (lf 1130534361507938372) (lf 5704933395) (lf 5704933395)) (node (lf 9445818464107210014928) (lf 891813885987192864) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 31338296188951) (lf 138546787147800) (lf 31338296188951) (lf 31338296188951)) (node (lf 1466539) (lf 9297942726354516951070) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 882780298318970888) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345131228) (lf 1153022670817132582) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10773348923200854310916) (lf 117653516222531) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 680003) (lf 1130494775062216712) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 9076861010750892507148) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 9076843028238220197958) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 13355835527) (lf 13355835527)) (node (lf 16040452239) (lf 123157382692916) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871749) (lf 134150821412896) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 1153055654958497812) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7748434236364146507923) (lf 12214362166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 1135001672419213336) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426781003799) (lf 1071971070926241872) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389566517) (lf 1062958370958917664) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286173) (lf 1134996726765027356) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 7527091331768779194412) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 7305739390291907379208) (lf 15101321431) (lf 15101321431)) (node (lf 141304157438144) (lf 1153029269094957112) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 15503646887) (lf 11543085080) (lf 15503646887) (lf 15503646887)) (node (lf 1026932878448541828) (lf 1130537656016338952) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986864231) (lf 936826793187606542) (lf 7986864231) (lf 7986864231)) (node (lf 3522863) (lf 9076870055333542608976) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335435) (lf 3506497) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 10469670940) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 1130517865209397262) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161865) (lf 1153029266276384782) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 123158724870216) (lf 16308936883) (lf 16308936883)) (node (lf 7449698375) (lf 1130504672680280102) (lf 7449698375) (lf 7449698375)) (node (lf 62129856946281) (lf 1153029266813255702) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 17044108140563) (lf 15033983072) (lf 17044108140563) (lf 17044108140563)) (node (lf 3825655833) (lf 105558753935384) (lf 3825655833) (lf 3825655833)) (node (lf 9076798001593970114710) (lf 1130538762238869612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805189939383) (lf 140753863868448) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 105014031999119) (lf 1135014320024813612) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 7527136373262611120182) (lf 4228243487) (lf 4228243487)) (node (lf 843811) (lf 8560226073697495678984) (lf 843811) (lf 843811)) (node (lf 3227913) (lf 8560181070686570725444) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 9463472261) (lf 9463472261)) (node (lf 11068532865973856059404) (lf 138549069316126) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035269) (lf 140747891441684) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 140747420729364) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 3506557) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740181) (lf 138553498501216) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 1130534360702631992) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248952559) (lf 1153052356557783062) (lf 17248952559) (lf 17248952559))) (node (node (lf 118209782210711) (lf 100060054863896) (lf 118209782210711) (lf 118209782210711)) (node (lf 516123) (lf 7379508363183486566428) (lf 516123) (lf 516123)) (node (lf 1810587) (lf 8559955857719852957704) (lf 1810587) (lf 1810587)) (node (lf 206715971502136) (lf 9076689887159191650340) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10625612834976808796184) (lf 1135012670153392192) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1441187619047669792) (lf 698134917183275016) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1597603) (lf 639588115048153100) (lf 1597603) (lf 1597603)) (node (lf 3440925) (lf 1153051260133146692) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543626759) (lf 3539285) (lf 1543626759) (lf 1543626759)) (node (lf 1433647) (lf 112161863598126) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 138001057775648) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639725) (lf 8707800032884510294036) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95668115988614) (lf 10940039198) (lf 95668115988614) (lf 95668115988614)) (node (lf 1499191) (lf 86867055984664) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 1130517868967493702) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896947) (lf 1098979471933243424) (lf 7986896947) (lf 7986896947))) (node (node (lf 31337759285257) (lf 774704902311346204) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056363) (lf 9297978755151535980574) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 1062924286098145288) (lf 6241820749) (lf 6241820749)) (node (lf 7986864191) (lf 1153030367398641702) (lf 7986864191) (lf 7986864191))) (node (node (lf 15369412773) (lf 131948912214083) (lf 15369412773) (lf 15369412773)) (node (lf 1728707) (lf 1130511267736879112) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1153056753933271052) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 1153052359779008582) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433773) (lf 109963377180726) (lf 1433773) (lf 1433773)) (node (lf 130306155323589) (lf 138005219033120) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 1107967979624333334) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 13087801408) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669463) (lf 918829986595848216) (lf 135802102669463) (lf 135802102669463)) (node (lf 1540295949585891350) (lf 140751448268880) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 139104664461493) (lf 1044949469739221024) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85837127663781805736280084) (lf 810737553727979550) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559197) (lf 7084369475098456277038) (lf 12953559197) (lf 12953559197)) (node (lf 193520556802128) (lf 1153022668803866632) (lf 193520556802128) (lf 193520556802128)) (node (lf 3162371) (lf 1153030368606601272) (lf 3162371) (lf 3162371))) (node (node (lf 8486322024707295297670) (lf 12885426200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 140754333794312) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798631) (lf 1107963581577822222) (lf 7986798631) (lf 7986798631)) (node (lf 3424565) (lf 9076861061328427384936) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 9076870070726705397868) (lf 77978150488493595035746308)) (node (lf 15637733513) (lf 15033171992) (lf 15637733513) (lf 15637733513)) (node (lf 1035937878814244998) (lf 1130504670935449612) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 7305649321597894688782) (lf 15638257831) (lf 15638257831))) (node (node (lf 9740205143286557491204) (lf 3178857) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16174817455) (lf 131953610063926) (lf 16174817455) (lf 16174817455)) (node (lf 130305886822541) (lf 882795697320525860) (lf 130305886822541) (lf 130305886822541)) (node (lf 909419) (lf 1153011674626949142) (lf 909419) (lf 909419))) (node (node (lf 46732801187861) (lf 13690830915) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 819754091852234776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038151) (lf 1130537662458789992) (lf 14967038151) (lf 14967038151)) (node (lf 138554908639412) (lf 140751447654432) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 846763051944411276) (lf 107212987596830) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 864786791604420654) (lf 12684992669) (lf 12684992669)) (node (lf 15101321425) (lf 8781532959386884407304) (lf 15101321425) (lf 15101321425)) (node (lf 3293443) (lf 9076734934150581715000) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 94568603549726) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 698140415546802196) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461640) (lf 1153049057485979662) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217805837) (lf 3408249) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579237) (lf 123158993305676) (lf 31339638579237) (lf 31339638579237)) (node (lf 1504262754050588686) (lf 1130533259983028262) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 1657386792662171728) (lf 8560226081394077073430) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 30238650327059) (lf 16912449603) (lf 30238650327059) (lf 30238650327059)) (node (lf 11511056563710617616408) (lf 1080973869248479256) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15034138824) (lf 1130538762775740532) (lf 15034138824) (lf 15034138824)) (node (lf 135805122822326) (lf 1153012775078117412) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 8191210140077751713934) (lf 963869287243235380) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 1135012667535818816) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 1153035862943596552) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 8560226106682844512324) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3408207) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 109962706092076) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638077641) (lf 1130512368188047382) (lf 15638077641) (lf 15638077641)) (node (lf 59930564993069) (lf 1153022669609173012) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 25840603750411) (lf 3441023) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702859493557) (lf 900805692213133336) (lf 134702859493557) (lf 134702859493557)) (node (lf 131955422757064) (lf 1130512371275055172) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419347153) (lf 936838887815544864) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 963870385950048390) (lf 5637693464) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548459) (lf 8855337961075482624028) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 7305586267904576503816) (lf 1728715) (lf 1728715)) (node (lf 1711436585663037532) (lf 9002947946860493013028) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 417827) (lf 112163272949836) (lf 417827) (lf 417827)) (node (lf 17248559293) (lf 698140414741495816) (lf 17248559293) (lf 17248559293)) (node (lf 7047258181) (lf 1062926485121400844) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 8707800060372300988486) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852390) (lf 138550143057966) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114947140) (lf 114359611818016) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091565) (lf 9003056024455457079316) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5570207763) (lf 13087637548) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508503) (lf 810742494416699416) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262509879364) (lf 1130534361642156102) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880275) (lf 1044942872669356064) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269787) (lf 89620667334684) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 7896107270340352737310) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 8707601867903835865096) (lf 8389369885) (lf 8389369885)) (node (lf 210014640652350) (lf 8707908129171172032550) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10847144912193109418018) (lf 1135024764781297750) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681079912863791333380) (lf 1044920334828765192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 7674521152677973508110) (lf 16443547813) (lf 16443547813)) (node (lf 3375405) (lf 8781695128555888640080) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1153056760375722092) (lf 1335429)) (node (lf 15637880997) (lf 94568469331996) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453701) (lf 1062934733606715404) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 9002749776382260445198) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490004101) (lf 3342697) (lf 13490004101) (lf 13490004101)) (node (lf 1974465) (lf 12885590080) (lf 1974465) (lf 1974465)) (node (lf 8707854109071898132620) (lf 1130531060825522212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131957436268774) (lf 8781478923887937257494) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 810733704834072708) (lf 1597524) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 1135006070465789976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430036119) (lf 1071986461069115419) (lf 14430036119) (lf 14430036119)) (node (lf 974951) (lf 140753058463776) (lf 974951) (lf 974951))) (node (node (lf 8117414155484147122316) (lf 1134993975838007326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 9298077843139431333934) (lf 4362592311) (lf 4362592311)) (node (lf 17248821469) (lf 7674737322161552801800) (lf 17248821469) (lf 17248821469)) (node (lf 3449251) (lf 9003074058645175894072) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964965) (lf 105563719991326) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027399367) (lf 1130512368053829652) (lf 14027399367) (lf 14027399367)) (node (lf 13355938164705535279146) (lf 1153052356020912142) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 95118293049483) (lf 3187075) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638464533) (lf 15033172052) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965261) (lf 140754334040102) (lf 7583965261) (lf 7583965261)) (node (lf 141303419363565) (lf 1153035863883120662) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 84023517546404981246148614) (lf 107212852920344) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526453) (lf 1135019264605519896) (lf 12953526453) (lf 12953526453)) (node (lf 761883) (lf 8707493781512778776584) (lf 761883) (lf 761883)) (node (lf 7986815033) (lf 7305793448880598712356) (lf 7986815033) (lf 7986815033))) (node (node (lf 35736342749209) (lf 963870386754863158) (lf 35736342749209) (lf 35736342749209)) (node (lf 864796144030826654) (lf 1135017065582329928) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892547) (lf 1153049057083326472) (lf 1892547) (lf 1892547)) (node (lf 3162391) (lf 9076734940747651481668) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 13221798021) (lf 13221798021)) (node (lf 15906218149) (lf 123156845821996) (lf 15906218149) (lf 15906218149)) (node (lf 1663051) (lf 1107970730551590934) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 1153029266679037972) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961448981879698046982) (lf 13086916643) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702322458773) (lf 1134992876326060056) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 1130531062973005892) (lf 1728595) (lf 1728595)) (node (lf 17248952553) (lf 1107976775717404704) (lf 17248952553) (lf 17248952553))) (node (node (lf 13745439023113) (lf 117660831105048) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564843) (lf 7084333437505344225310) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 9076473698983914684424) (lf 1663131) (lf 1663131)) (node (lf 141304224719085) (lf 1153049058962374692) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1466531) (lf 1135019264605519939) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 738675560167014408) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1153035863212032012) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 1153035867104346182) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 13355786375) (lf 13355786375)) (node (lf 11745419407) (lf 112162266251316) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082885) (lf 138004547862560) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 1153051256911921172) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161191059) (lf 12080930868) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 94563637493784) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509764628) (lf 1130531063778312272) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389566579) (lf 140750642249760) (lf 8389566579) (lf 8389566579))) (node (node (lf 1302683) (lf 1080953531236483100) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 7084333445201925619756) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 8707610875103090622472) (lf 16980353229) (lf 16980353229)) (node (lf 141303419248833) (lf 1153055656166457382) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12282355879) (lf 1135039060579942512) (lf 12282355879) (lf 12282355879)) (node (lf 918844288368394372) (lf 1071941932593037320) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986815079) (lf 738668406630514702) (lf 7986815079) (lf 7986815079)) (node (lf 3408175) (lf 9003074071839315427408) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 15637880969) (lf 105563585773596) (lf 15637880969) (lf 15637880969)) (node (lf 44535120453641) (lf 1130494775464869902) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 7674674275065304383502) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3375473) (lf 11476770955) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 138551351017536) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7449747527) (lf 1130537657895387172) (lf 7449747527) (lf 7449747527)) (node (lf 131957436235950) (lf 7674728322658879438870) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 810733704834072708) (lf 15033172003) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655861) (lf 963870381587218456) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164759) (lf 1130537662727225452) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986896951) (lf 1108016358136594464) (lf 7986896951) (lf 7986896951))) (node (node (lf 10551816850933027127318) (lf 94568939421740) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4228309039) (lf 900818887158333492) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 9002902895471056437256) (lf 843877) (lf 843877)) (node (lf 3383707) (lf 1153055657374416952) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 3375433) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 117658348077086) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512009) (lf 1071941933398343700) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 1062930883167911956) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552966797) (lf 3416479) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987297813) (lf 131955757547606) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418185) (lf 1130531062167699512) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074449) (lf 9076861016248450646038) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782145171) (lf 95660598911000) (lf 118209782145171) (lf 118209782145171)) (node (lf 499755) (lf 1135024762163740696) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 7231790284410349322248) (lf 1810643) (lf 1810643)) (node (lf 206716105818168) (lf 8560181053094384680996) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 53328528777241) (lf 1135014320695902262) (lf 53328528777241) (lf 53328528777241)) (node (lf 1441187619047702584) (lf 1135019264605585484) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 1153052355618258952) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 1153049061109858372) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543577607) (lf 3424597) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884133) (lf 100067235512366) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053954476615417994) (lf 140754333909014) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057873101) (lf 9076689878363098628116) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 86871016292486) (lf 10940022812) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002839869819446395028) (lf 864777994168942616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 1130538759554515012) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 936849882931986464) (lf 1990771) (lf 1990771))) (node (node (lf 31337759301641) (lf 138551552344088) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466523) (lf 810734799982854174) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 891787497707929608) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345000124) (lf 7674728331454972461094) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10773348927598900822020) (lf 117660831105108) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 828747552714588168) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1153051256375050252) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 1153049061244076102) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 131953475846196) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 138005084799008) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368015970476) (lf 1153056754470141972) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220629) (lf 12885426211) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 819750793317302296) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 1130534362313244752) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852433461) (lf 1071965570347876384) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143888187405) (lf 1134992876326379548) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107741) (lf 7896107278036934131756) (lf 8389107741) (lf 8389107741)) (node (lf 15101321375) (lf 7674674271766769500168) (lf 15101321375) (lf 15101321375)) (node (lf 1157563658807279808) (lf 7674737348549831868472) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 15503515783) (lf 11677319192) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 1107970729612066824) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1044913185855111182) (lf 7449927751) (lf 7449927751)) (node (lf 3309875) (lf 1153052360450097232) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597579) (lf 3522881) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 117658213859356) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 1130531059349127182) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 1153030365788028942) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624500363) (lf 3359091) (lf 13624500363) (lf 13624500363)) (node (lf 12282388627) (lf 131954818023496) (lf 12282388627) (lf 12282388627)) (node (lf 5033746447) (lf 1130512369261789222) (lf 5033746447) (lf 5033746447)) (node (lf 62129856946257) (lf 7674737329858134196246) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 17044108140551) (lf 16107462768) (lf 17044108140551) (lf 17044108140551)) (node (lf 35737953542169) (lf 1080969471201902616) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101255881) (lf 140754334613612) (lf 15101255881) (lf 15101255881)) (node (lf 135805928259798) (lf 140753998102560) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 855771350710796430) (lf 864786790262095907) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516143) (lf 9298023804341949300790) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 8707800026287440527368) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260681) (lf 8707755023276515573828) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3440973) (lf 10000343173) (lf 10000343173)) (node (lf 11611234469) (lf 95669054717996) (lf 11611234469) (lf 11611234469)) (node (lf 114912455598217) (lf 140754333892628) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 7674584206371291693076) (lf 1941613) (lf 1941613))) (node (node (lf 918828892453707914) (lf 3539325) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 99517816152213) (lf 138554572243056) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178579145) (lf 1130537659237564472) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194321) (lf 1153055655092715542) (lf 16175194321) (lf 16175194321))) (node (node (lf 118209782145159) (lf 107215269134360) (lf 118209782145159) (lf 118209782145159)) (node (lf 417835) (lf 8855247889082935050268) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 8707529810309797806088) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 1153030367264423972) (lf 2072827) (lf 2072827))) (node (node (lf 10625756950164884652056) (lf 1135014321366990912) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1441187618913452064) (lf 1130480481410842632) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 8929278100447367282850) (lf 8781289767206029213708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 1153052359644790852) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 2617368583) (lf 2617368583)) (node (lf 25841409253391) (lf 11677630510) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 107762541953056) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091621) (lf 8781587009179482718228) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 783713206178758790) (lf 10603749406) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772796967) (lf 963857187447488536) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 1044943975603830854) (lf 46734814781461) (lf 46734814781461)) (node (lf 13651122103080490516530) (lf 1107986671322202144) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 31338296188937) (lf 878296495806578716) (lf 31338296188937) (lf 31338296188937)) (node (lf 2056347) (lf 7527136360068471586846) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 1071931485487104008) (lf 8389369941) (lf 8389369941)) (node (lf 25636552814) (lf 8707800042780114944038) (lf 25636552814) (lf 25636552814))) (node (node (lf 99517413499013) (lf 131954482479188) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 891797947497889800) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 6051198666989325418510) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 9076897071433748742214) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 12953444525) (lf 112162400469046) (lf 12953444525) (lf 12953444525)) (node (lf 114912724033677) (lf 17181138976) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 140747554947094) (lf 7584211047) (lf 7584211047))) (node (node (lf 29139004497941) (lf 13423108168) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418983) (lf 95663149137944) (lf 135801968418983) (lf 135801968418983)) (node (lf 1540295949585793046) (lf 140754334384208) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 138554908754148) (lf 1062963868517138464) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85837127663781805736280076) (lf 878301993499017246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980123837) (lf 819750795330633774) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401323032608) (lf 7305793433487435923464) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3187075) (lf 8560226100085774745656) (lf 3187075) (lf 3187075))) (node (node (lf 1368229) (lf 13422362648) (lf 1368229) (lf 1368229)) (node (lf 118210990497927) (lf 85221546655756) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 140747018076174) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 1153051262549065832) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p35234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xea418251b581d6050a8d9c5a10b461a42423c68d094e20f445b8846a353204c44747e9a3521fa20eac1c3006608dc0ea51b181d604528d7c09501b146b604a80d4a357025405e47278e7e1dd2391c7230b5a1c9a8d4c8b71189469e30881fca34b2334408c341104220428d1c2f12343231c400c8ab1001467e1eb85e507e906360b6818ca33b0e94348519b812a02ea8ccc17302da02ea8cbc09501ad08860e68221004945c68b88088a32b1804347519385ca07aa8c8c0170b7d463e1eb83f10016115a8c6c60b0d1d462e1e8806707f5462613a8694a30f0a641b05185809a04428c1c1c502a60bbc040918183d645fe8268798a2fb03cc28284daa2f705644f85179a2f229e43798a70a2f31bd437b8ab2a2ef02143eac7d522eb22c43cd5173a09a221a8b8c82d115e1e62460c8c11186214a8b7c0150036035a8b6c421082a2f8261cccbf055e30e28b5c4e722d322e442bc8ab10ad459e1eb844300860fca8b2c5bf0e821b9c2a8516387a207143ee882d03d61c541fd51618882189a45ac391076d1e3645a878d10ea1602454c8b90e6e1e3e3c788a8a2bf0f3c1f3515d8fa6456e457882ca2b3070c0ea515780d602428aac9f3035627f28a9ca0513f604a44f94c27984e2f1c0a68bc4984f05640a98c26a29f180431346e38e821b8a357c6af0bbe1d3c8a78672a2a30f3c2e3841b07cd453e3b9827f0d291b8e3718550a29b0abc2e4803703ad452e0758110a293068c1d68694818711442ab8468817f02fc00580c2a27b44f42c0514782d60e640908196a28b05ac1ce80cd033144661c89118a2871c443af514186ea194c3a6513f8b0644f61dd913b90f221ec40e41a382de068a89cc5550af944de2b1864b113144d627e90cf0f911d662b78758a26712d43408ff682331cfc3ab87590dc2177c2df41138226003408c5131809a0fba3c1c0070f061e0231bc63708ad44be04c8473017944b628b8550881701e4205512b8b0644a63b29127a05621ca3dac8ab0f69102e1ec851b0c1e102a892c5db07d943fe2e481d48f5b0f6487f40dda1b2184c1ec80dd027a102a3c4c7890f59448e35f8694a2431434204511f85420d8288ec299060d446e0268114a2330dac1dd511784560a4288ac0eb028d201e44a8806a20b0f64882511387ae07240278024a2231b2c264510f88fa1b2c263510d8bd2013c1f8482990e220a2885c8b10fa944263708724a20f0a9419851058a1e10bc20251038862440630290eea1ff143c2178408a1fb03b41b050fb80960b3c08a47db8a1a1c923c5c78b0fb502860b980a0a1f3027406b50f587b21012877c3d9080d41161ec90f48f8b43bc3e247cb8f221f2a424d045109143de318868ea1eb184c20350f3839607f2878c0eb02811f062b687c0a1df230c43950ed8b661c02875c3d9081543a68698582a1cf0f64309840aa19b05b486650d98396184c0fe46698cd24362872c569097a122a3d3c8a30f4d432e0b690ca908b230c42248939146224a871c6e10dfd43862b4848aa1bf15ac1c290dd8e7e1d6286dc8b11049217e461885ea1b312fc24650d78f7621d23c8c7911091435645b87e8a1a740d443a50d190be230c459486590f62192867c78f10c5200e432887b1005430e0b690c2a19b15c4865c37d0319432641488710fb1431e2b78490a03b15c480e50c58ffa22ac3de50c38ae642f2860c8251162222285fc16f02e6035a85ec38b031942ee37a83710e9542e68158762a16f427c35350b58c1242b439050b38c06189a858c7131e2d42be2d08720a15b16b4855c5b30d1d42a62d085a30d1d429e3c988bca14b182439050a38d024264850c6a9213f230446188968f2f1e5c460876491371e4444d506786e6419a84ec763213740ac45950998d021d7a83ec36f20f942563409094a12f0edc19a82f0a12b207c3b2509386ce408a848c30f211f0d5413d508d816a0632845c1cd039e0d82844c3950d02421684283b8a10f0da48115085a03e1d92811c68120451dfe3ee877f21071e64042508188aa154283fc73f071219bc3ad47ff8f2e1ffc178507d8ace1bd43a55057871e415a83dd05f077141e640b87bb916e1eea83bd05f076d41d61b5836716f141ce06981a48ff722dc3fd507187b60f742a8506f920623fc012506d852a0ae2835c4d109d541a626884fca0cf159c326874ca0cb0a6410f838106c1418e0b4856702f9418619086f5076e1d2482fd035102d41760668a30a0b727fc0da8a18a0b306340c483830229415e14a82f0a0ab159c3a550538bb2189a828c5e507e5413e3e9904d915e1f7234bd01f07791a5634a85ab0d2d036e06d801301b9207e46683b70f2b1e5440f47f58f2a1fd2825c7971182411a824c6830e261d82823c6810e261d7a43fc77f10fe167a822c89d1191410e1d68290a0831d9481fc26911921fc644e87f0a07b1a043b2503b8d0a1d923f6c8c30fd940e60758024a06f05bc0d248998d4e1d3444c9035916e22d2819c06901ad40c640a902f91861f12816c8cb0f9b21ec3e6502b91862302814c345060d409e46088c90f2e1e4445988490e9a409629684a6a0470e543b290218776407e46088c3102940760b680b70f830e1c0c647938f261f021dfc4b50b05062e0b6818a877b0efc19983bca03705a42ad8369037205f280cc4530911405e18c838f0779) (ReplayFast.packedGroup 6 0xc3989218a43b177c90e526380f21012930c7311e8d497e299886390c622ac43552538e563d22928c2fd242948f67a4922f85ba1c8a915c72f1e914896001861f0e6217042e18f4724a23d2a90dc6110e3d484e71f802b245e021a905c74f0ce146a63d191a90c3d14668d487a28a27146428951cf881a43ba001d20b00053d0603c923c8b970f6403c851b0811101e03191ce837f0f6420340038b963d0430281bf081a0f64001840780de101a001d21b1e46359402c85cb1e82484c03c8e830006176c798802f244a3d242fe91831d8d48960df8f410b9618141ec840d2391000e7958d650b96484c03c8e8302ae486c79182e300b207147a0860507b206fc20686270d723d142fc81eb0fba1f8445788950f321ecc20184f1025e000c04052138b9606fc20691011e81172e90585ca8f5322bc3d4520b84263d028e6c05b029e038c17784f7239a48122e5cf4124a63cd40df8f4108263cc42e586d78bb6482a2e5cf3524363c8c7a08f2b2426019c71f815d0b96180c7a48e092325172e79a921b1e4648947418f41037e104c79885db1e56484c033840d0c4e1ae43628f451e8618ac04085ff00ce07141e8879b0f4222c443888810fc6464c9028f4905ba144439286d70dc2167c2e58f46a44b3d04795921300ce49740ab8e098fba22bc3cc80809013230c40483408bef1ecc44a879e837f3d042fb81bf042601e4037807b1aca014c7918f2b1d06055c17191810bf23d1435c8afb1e6200bc04387a110e21f8c9128f4a95f718149154941a2ce3cc20dfcf41037e17da3d7c38105b106fe10981be8b3b0bec39141bf842a3cd46b28f2b00a606fc03b80711e463824909920d0bfe0f448ea808704ba09943d187a11e8a204c43886b90c0220d43f183fb232648142788f4905ba1a4c2d98724837f484c79580531d0616740df8f228b3b055c92f41bf9e563a0c0ab921300a6002400a80731c123b1c0c980830f3a167445187d1094604447a28175037a06fc1d8857b1e961ae43bc47818bae18c435686748b3b38fc07180731c12181c1e880530f361e8c3cc88b1102622bc4128781106a1ebc8f28f4912821104798859d09e249822cec799115e1ebc3d18813106a1e6c458878107a20fec096859d0192001a4a0ce3f01c601cc704860700a6250492b80070dc207cc0f8872515f613c4063812ca4c338fc9308f470ba213941f452618bb21b8438286ff0e4a0a641c282d0a4bf021c8bf925d85c6481292dc03f01214966370872088730f643028439080d495e71f8f2b1e8e0b5c1598b0aa4ab38fc0a68ec68bef3d042fb9253842a3592418c3d707e51eae3d58830a4a348747a1524f915e1eba926c2e303d512161eb80490909492e28882fd028949261658704a48f09b41b05245858a0af41b05193838a464a921c62b0ca9490614380d8a47f038c097523d8c0a0f6421a91daa47716bc2d88024a473097406c523787a20bbc8f2920523ff47fc4194485890e0fc223bc48508ee1542915c5db2455144e2898550a2430f64301843522410c061368243013608a217fc2ff06020d8291ac8b11102167a919c2cb246338fc917c1591d8d48b60e28059232717f48c9408b8c6219d2044c0890002022a915c42b0c4d48a61e7802f07d1489e35686010d25482e1eb920aa43b1b843a786fe8bef3d0490e85f6a44b07140f581e50bf209747a286b50d29488e3dd87c6a443089c1b05175a2ea209290fc1c50bfa0bbc0f5521d8c0a0f6421a84068bef3cd402d8f41242602143d088710fc617dc16e92051e46486e1028f40a4333d1c907c6e10e3d482e026920ea40b07142ff81ea8bef016c90980850f46204c41a83d124163a0c8f28f490bee3c8c2ff9204a4171e6445792151e9217ec8b182051e4517de3038f4b2416485c2fb8f450d6a42b290bc3d1240b48141fd52158a221c8a909c027005e3cc4908c3d70bb6483e22083f2a30307140ab82e323020222906c15f1d8d482e1e88725214a13c47a285f707f545c68b883faa41347bc7a38731240f0844795520589e21c8a128c00900324142120c25104820d82901d0db105d48060048015059604528ffc8710fc547f60e28411079e187c34d869d1e8a47f43ef87e51162204c4408825106a0f9c1fd91e50c8613c47a4859f0c121b5c38f51fd838a07ac8f381e905ba3d2412e91fb8c1242942d98690a3f3095424380bca3ef16cc34c450b8a1614142a8418384a2060c8de51f58ce647ce2d986fea3e30a94382504580f641128f7c5e522cd47b61eb9050a3d7015c0978003010d47a60a98ec6a3cf0bbc8e951e58bf613dc1fd51e3810e478643887a0861b183c037840886170c2c1a6830ca3bf00f48d551dd80ba064c096514d838645328e9c1c523a51eae45187aaa3b7143c20451d9801a00240a051d78012050a8eac1c503d245fc04351d38be6018c0f551d187b2100a8e7c1c501c6054417181eb239b04bc3f091cb912a1eca16dc075080d0b5e16d834505ad47262868402829310f42ed8626828b052400a81448e0f0e4c89e47038e0e1694381467b803602c482c46778cf6168c33b51c78ad6130c8e2c7690b291fae44e87ea974f1bd437b8ba6a38706240759058a38317a40f051bf8c621a428dec095017146ee3708700a373179438041a586920d0c2bb81a483fb0eac1d681fca36f)) (q (ReplayFast.packedGroup 6 0x4812186c3d906190b6e1ec82da83fb072c0fe4f31839247020eac5cf03a93cae1ee917c8c6f0f6c31b47598e7e1d62791c3d722613a0e03c91049c7f0f5c89247ad80f21eb23e0c16d0f8103d60b880f48dd71d043754229839a08a222bc3db08ad061e0b68186831305b40c4418f82da063a0f0c1c903c10fbe1eb83ee87eb0f5c1fa463d8e8618f23abc73f0ead1d5639f875488130f6420442a3839e0a8a26dc3dd09b506860b781a0834f05bc0d3419f82de067a3adc73f0eb5322e1bb905487e30f5c1f843ed87ae0fb22e5c60f0b950c060e68300928301ec86c488f87ae443233dc56f20fd167623f83f087e70d541a7830683d71c4c50a400380063cd40f580670cf63c8a001c3f30006101603583d9086e143c2024003911e0fcc001806d1d0601942ce8f34911f0fcc001806d03d61676309843721dd000e2ce8002901f14cc1a0880f10d920b61ec84f10809000e7418f231e56000c03181eb07e60f9c9154825803602e23eec06f07d3182c87743e7886e0f64286830c83d70fcc0018f35105a07ac2088f3123de3d1c398872b104a3caa0f5c1eb0b3a3caa0f5c82d02360fa40018f350be20fcc64587310e5e0c747a3894123de3cc43ee8f2303d648141f38e3e8fbb1f74001482d87d23a0c92a8f3507e6000c447882c890b178424245278aee149a7a1c3a920c9203e43d880e87d33cd41f9800307d2223e20892091e610fa61f4882d87e63cd433d8f2303d6481a3f2c8130fc907ae4a080030be20f44398872f1e8e3d247a586e1243a3d0c0f58e8322e21f944098835111e0fec30f84f10d3a22547a241eb92820fcc00185f100d603ac28881eb112a22bc7a2888723d11f763978f490c22144493441eb838a0f443ee882d03d60fec8b9c2dd09e2051a179c2f306c125061f980030b82171c4a04d658c1247dc85243e98b3a0fa244ac6090e3d218e04d80d8904b49447a44629a2e6187a2cec21107e5138e04e80d887d33cac0018f3507e60fa42088f3123de49821f4cf2b1c7e000c79a85f11916167474186291e62171c33d8f23038a1cbc7a483e703d60b7490a43e780720f443ef87e51162204c412883507ce0fa41fd84e309be1144299886309f91ece00580d88cf7080c1f9462987e647bc22192568b3b38fc7958f3507e616741018f228b3b000c2f883f3246e45c43988f490fca3d1c40991ef111e3cc42e3803923fa3d0c90e8f4a880715c433d43f39aca000c2ce840d083e10647988f3507ae0fcc029805900ae3c8c741861323b50fce6b280030b3a107c79883d708323cd42068629009a0fcc2d085e51e8e100c28692528c533594001859d083e3cc420c8f35081a18a428783d724c518a66b28e3f0056482c001859d08323cd42068e8301c6053c90c84f10a1a3d24314812f0f6622543f091d3208a3c8a90cc0031aca167420c8f35083e3cc420692191e9248bc03d8f231c12479a917c0031aca167420c8f35081a107c79883d7080948661eb91c98c1e4722905cf2b1aca16742068003083e3cc420c920b1e69484e43a8855916e2152905c3d700061cc43978f471e920944286860f081147a634e861ea2c741e41da510980f2439a85ec6e30aa203cc26d505184de46ba646c07b21cd220607785508c530bbc918459d8006359431484f10b3a14347a4850f1d061cbc79582011e46479c17787dd0fc222bc44a87990f6647a48f546299aca458c314805924611e860e2826503d118a631492331d06458c6b28003191a1e847a4872b1e963d1c90980eb0596148c08a81130e06163c02290bc8f4318a42ce92331d0601e48b18d6505fa48bc93346298b3a48cc74180791aca000c3cd87a30f424864458881310e23c8c4408825111e1f8c0e285f303d60b7488a81471c7e003401591091e920f64001870d0e563d2c7a386291e6210a4828462980060f3c2e383e70b3e187c22c86290d36190c7a185df2415442603c91151c7e000c30785cb221210a47a38f310b8a4936272923d879e0fa2919cd65246647a4933523380061e8443887e324323c8c8f3923d23a548661009163a2c63caa906c1c503d5458e8b1859ca2e307142f9924ca2c7000c3978f490c1e48622cecd651e6a016c90680030be20f442ce84f107f620b44578799106621c43f191630a22499c7a4872b1e8e3d2c1e482011e4607140f582dd24660cc28b1ce831aca3cd42ce84f123d2458a180c6350601458e00185f107a2359402d91709d8f0e141b0459d9e6a48349328e830b3a3d246b2805b000617c430b872b1e8e08047919163115e1e649338ec702b238fc16580eb0a4a446c22652658b3a3d2479a920d1aca016c91b923184023c8a2cecf35241a167417e8722a45f4454918522584ba46ba2cecf35241a16747918e831aca47a4741926700061e8443887e3245e474a906c0031e564994791926b1d064834288922aa41b49947918f2b1aca016c90687a1244a21c47a487e3232548367958d65241a499e0448d64a44b071400185f10f461e844098871111e1f8c0f581e905ba499c3048f450d0a4892935cd6500b6000c2f89180a4cb3cac001922b000617c41e88d6500b6499427883fb105a22bc3cc8f2b0a2249ac74152659e56000c91592651e5549ae0ab8088a4d30c0c93351a780ee072c18191a6a4cf000c39887250dc23d1a932c6112433) (q (ReplayFast.packedGroup 6 0x48547ec51ff83ae3d42589c2111f2247fc83f8e2900be2c4c736821504163ff47a885f3229a1f4c826920d063a27fa8ffd07f1c52017c5898e6d23fe3fc41088f9124563eec01c820b1ea2175415781d70fa6413410a8ffd0be645c420881e91d6e3f6413287ad0c16401a8ffc21504223ff47c8841b23fe3eea589cb131fb201bc21b925aa43b442c18b81d6962700fc1018f6b243a496c108806b042a082c7c8830b1d6e3ff47a8887b0b921f7c8858b13082a10447f88fbb23da402c1f782b108fe075c0198dd496270b8c58981551e2548762248ff120fe1264714521589323fc2905c6d3201d10e60378438a40b12647ec507f80d2085410182111ffa3dac7c8921d24563eec917907f083610447f88fd924b639b487a8e8309e242f62038eb6a0ff48bc9158fbb04163d4410a8ffd217a375401985c904223e44101921520fe481401f8ff10d36482a917d22b1f7610340479214a45708447c8821523fe3ff290ec5f32433080c7b5521580d2024410a82031ffa3dac85e92151baa006c0348449086e3fc47ec8de51e7a208a90ad0bd1baa082c7a880330b9208447c892151fe23794415878b229a075c73682a50229485685e8dd5040608441058f51240a1a6c0198f9100d211242e4925b241739b48a687d91052457c22c84cd2413164c8075205806617247b585f31f223ce48568ff11112221c885914d03ae39b4152803f240a481e00d8114a40b00fc0348f3d1fb247f62198090a17b47f47f890bd040608441058f6b1ea217cc9028fbb0836477a902cf9123ff47bc398900aa3fb01a401e84490121479623f83eea3bf00ec2e4861f1112436c885915f22b2116411591dea24b164c265510d88fe133286cc27501b142f603486a1200e423613a91aea0ff010401f803d1ea239b46ea8de510561e2c8a682111f2141962068429085e3eec7f886a12159124e2f981e8891b123429c84929bdf413479e8f35003637ba79ec5ff00ce413491c81e89e77009409980d49e7343646f24f3787560c22095c0e302a204aa797c2a502253c961b082498492382e31a8e0a9e431fac1a04e858b021fe443a4e8185320b42708c2270b7d383e2d586708c7318e4705c0970451081e10182069c0f15c48fa4e0388be4542700c56b0ea90bd617a81469bbf018c8b848b78c1643aa103c2150422081c0018e011c16380c21b8e070e5e384445b87311bbe383a700c211040e10340018e811d0a44340018e0100063c9485e805f00063c84906919305ba000c24c87231e793c86826888709323cbc856872f0d463cf43988f3f1e72487479d4e858886081a740c437040d38162b484889c0312647904def85ba051a103c203040d379601a90649bbf1b8444a45278ba248f2186c12507f5081e1868527040e37941088e0313fe05546f7430da29e081c293800304223a02103c0031d0a0c34700806d115e081c846430d8a4e3a146f28003061a449470286d71bbe381c2ff82171c060fe4203430da11a382c83f830d23de38443958e0e9d0b080c7424f2d86860c3a794c0430bb60fc2742c2151d093b262a085949d0b453c0018ec904223a12792c5f30bfe3cda764cf21082a3c92742c003229e3cb42938e8505c63cb47428ec902aa064c4fd91e513e52b560c98ad49d8b42b425791509d0312647408ec51e523c840c982e31462479453e51f586fa062a8f4c3a7033d47961d5819e81eb0a6c07a46b58d6a189a8edc603241d47565438129156d470e2b88188a3832144413518385c629f23e7c7cf0a6545f62bb81a0a2c3024c3c1514f80de43d2898c5db1061449603788aaa21b126479b510588aa0282742ce85082a3a02848c3a9212143fe230915e8a4f01ac8ab800d0286051c1d58527206d3816703840f1c09436686090aca17b126479450ad8b8e187a796cf2d082a3ca2846ce0b082a381a83fce0b08363812839d1ff1e6941962309150a0b317841f8505787520c1a764cec9082a3b1282ad0a9229d3d2e85688949c1b15dc81b48c38ada062245bc499092e3832458c8350fca07a2457c613081122ae3028408818f031c3c148a3a0e242f2450c0572305227e02c91d4913b05b48e1470783661c1a448c16d20b11abe31886ae8b3b0f5c2ce488580ce48da441c3d123c921ee033925c90f3070c87f40c3895a030a438c5db22c105f60b4817c833305ac0cc486f8ae242320e9c1c303a5075e0e181d682ff05a40bf418182d206020bdc16902f521b61899056833705ac0cd419782d6065a0cac16b032907b60e281ec83cb07140f243fb87a20fea0f4c1c503d1079e0e281e690430eb483947cf90421f3a3e1c8210f85202e43d880a90b721ec43c484b90f6216a421c87b1095204e43d88428f6f21ec3db478590261e123d1c8130f451e1e4388786906721c44194841913a210241cc89d10711ff645587fc8ff322dc3fc47f7916e1fda41ec8b7107921ae461886a8c5f230c317480d91862032428c8a310a11f4645187d08f4b22c43d2477d915e1df236fc8a10dbd21ae44f86de8c5f2244317459f910a167a434c8830b3d14ce437853290cf21ac299480d90ce14ca405c86d0a651fe64348532868320341a047f790160d0214bc7f7052d1e163fc8296800f1e14003477d8efa001a3c3c787000d3d263a785df23e93d1e2d986729e8b182c8e84f3580ce) (ReplayFast.packedGroup 6 0x9bc06e412da4c23adc266812d1baa401c7048ffd0bda2c4c6d9888d23c24a5c714807125222c4c6d9812d1baa13349345299a3c249aa873cb131b66401c02c84cd025a37547048ffd20ca3d442e480290bda187c34d900f251e1e6c3cc910b209a21e40eb822b21cd4a5e0148055010941965898db3025a375401484cd252e1e6c86d8e091ffa4a647dd85c722be116480390650d423fc480785930d36132294cd0071c123ff483286a11fe248c62f49230a51b10ec4185065a52e478444684cd200e38247fe85ed215a187c9468fbb0b823fc4027849720ca3f6294bd2611d6e13340968dd5200e38247fe85ed162636cc94780532523016402d8f6b1fb24a447f886a11e723eec949c50f085222ba948c6130f594a3e2668b131b6604b46ea926b80520212930c4cd162636cc0968dd50052015c930926b1ea22c4c6d98057099a04b46ea90071c123ff42f6879b23c2436c446928f1fe2125c8d48de51fb217047dd804f20cb4194418528fa3c222349358f51251a1a6c904528d899a401c7048ffd0bda187c85685c11f7648c621d918ea4131e6c86d92091c123ff4265928d087648c2946c4cd162636cc0968dd500524a3a935cb131b66015c266812d1baa00a48038e091ffa17b42e491a91fe249ac30f869b201e4a343cd90db0b264a3e26484cb08b210ec8af8fbaa51b13345898db3025a375402b802924c34984043526b80ae49a60149247911a478404251a9805217b43509109a3520212266ce091ffa442475b92471ea217242665247962636cc2068e091ffa107c7dd91e58bd2463e0278830a21338247fe8b131b6610847f884191d063f62266c12d1baa2c4c6d9802900ae1334828d261010113365898db31c123ff420f8fbb08323f642108ff1081a04b46ea80291a3a346c3cd8799221641340eb84cd20a24424122846f21de16842d5918ea21311ec1f68f230bca39b415b900a899b38247fe900700f601d42665051962636cc7048ffd08323f6420690f4899b3dac9478e28848b141c2808550825b38247fe8b131b6604b42068421083e3fc47dd818380924792096cb131b6604b402a8e2900b23dac0299050825b060c7048ffd025a3d442e4824524d63f6480385ed162636cc043879b0f32478486d910b209a223443c81d70c3e08ac34d86a11fe2403c8738f6b04023e44157927f1cda402c022929120ca164c7dd84cd08b2457a873d0071c123ff42f68493241a097418b829107923e420c1ce091ffa04b47a885c9048a401c2f690e703061e6c3cc91e122164134446887903ae187c115869b0646403c7c883c925260a42873d26b1fb22c4c6d9805700b23adc7b5850f2211060e1228b13010a36ca096c245162636cc0968e2900aa021409692971c5104b60c18e6d008e0724122926b1fb20f647048ffd162636cc04a8075004a03848cb819124d2439c0438799209a493c92384f1026a04b475b50e7962636cc02b80591d6e3dac09a90e6a4d32c4c9348db2830749ac7ec9299030638a2923c07501b243ac12e86132519060e02383d9039201d404a802501da347468d919701b20eb40c19246a5332c4c6d98055048a021494bcb131b6601547048ffd200e1e6482681ff1ed64a3e1328492848b49ac7ec8b131b6600bc7dd802d1ea217a494b8ff1000238247fe9007093638a404a807501b209741228887209a124c9474245962636cc0158e6d005e3eec0168f5124d63f642f492971fe2401c24d8e29012a01d488980ed01b2465c1d68e091ffa1a8401385ed1a3a346c30f85c520160b3c38181e1071209141b05297884e167294ac14f010d4a4e100825d251b124c7b5526ba00e38247fe85ed162636cc02d928d07f613c49358ff12412148a948c43b23d94a3e1378f6aa51b49ac7f88b131b66016c41a87a3010a2c4c6d9802d005e3d447dd85e908761672945c20924e63e42944c5db087a1672940c04d23d91676024859ca4ff0ac493f50bd962636cc042808102ae057475b8e6d1e821b5c7ec84131f7538268038b131b6649ec7048dd50052084c1028f911ed617e4940840d217a38a413281e90fc6478404084a302ae3f6475b928780f2440285ec40d162636cc9438fd900ea22ac93384f11fe210747dd86d71e8242f47365287881a2c4c6d9802924f6104c7dd85db0dae39b40ae80810f3241340f4925104ba3adc03892858f6620c2940c2051ed62c4c6d98e091baa00a493d9280a50717548af5281a00e17e45898db3010a1e64826868d03d1499e3029266a4ff174c0eb50ff8baa43fa31ec4530c7949f614c8308a4f72c4c6d9805924f308147b552758bf207a2704c2131f2249cc80382051ed617e45898db300b208347a882131f2238240f4925104ba099475b92751c5138265898db3005a382293bc049226149d603891aea22f445c0e95273962636cc938c15f1e2549be2fc805904ca0214936d17f03d149ae24b9006a4d30564789526788620b6a926d24d2015499621583f0a4c72c4c6d9926182a63c4a92ed15f2182187a92bc0690121495635a900ea4a700e415781d6a4a3018c171920ca473215c4335237a216222430f523390561e2c0eb52318b8e3eea8eed1dd1e2548be23f8ff0916322c41fd46b58c021ad290cd1a50ec12c4e5899218a4571af4807507f8792403a589d07f1c522c4c21b8449242b)))) (q (q (ReplayFast.packedGroup 6 0x456c8038f6b0282051403c84f11fb217fc1fd4131962636cc7c88f1302be0ec40738e2900aa032c7dd802f010a1e743e8813102ea06f414180cd13ed04c60738b131b6638a402a80cb1f7600bc042879b221602a4098804b1ea21754160cf2f03ad04c60738b131b6638a402a80cb1f7600bc042879f100e02a48038f6b02620a94160914b1d6d0b060ab82e3064d04c608980a881cf03745898db301963eec20f8ffd0c02104c7ec840d23a213c47a08eb7200e3dac714805501ce1e649278f1302a6064c09882e304263e42073c0cb1f762c4c6d984131fb2107c7fe8f411d6e00bc714805520a1032e05490071ed62c4c6d98e2900aa34640658dd50dae3ff40738f51005a04ac042840d084248bc791412b8b9200b42f980550f361e64885904d10f2075c249920d052a0db412f826301f720243f3823c81cf02a402680cb1baa38a42f4928f252211fc90a40cb81963ff4054804d01ce47b480585c5200e3dac2f98b131b6638a4049802900aa037441883ef0b42168c2f484591ea203ec3cd87df010a07a4210825d1fe21afc34940fb962636cc01487a5221602ac0eb81751e5d039e714843b08524852065c6d7015339b45898db301963e440ae9007005638a402a80a901ce0b047f880810f36436c0958ffd04320d047dd8de501f63752095cb131b6600ac02a815d010202b43cd910b01ba18041068f51055e075c2e085d5240a3eea063c799249e41343cd81c524a20b8c071859b03ca031c0954341962636cc736802b01963e44714805502ba0b047f880810f36442c8a684991ea23f642f4804f25210b06736920b162636cc0658f9102ba00ac714805501021e6c86d82c11ea248c47dd8341041a3ff21a0cb131b6600ac20f85c722be403c22c929c85831e6c8858b131b6600ac06e82af229a075c7fe85d50c0205247dd40fb8f36442c86d8b131b6600ac07d85c10bba493420f8ffc81f7011c3cd80dd1a3a346c0f083790506083431c8ffd01f6403c0bcc3c306c103ee88590db162636cc015841f0b8e493491e81e109ca0b0480540e7851202a67368b131b66032c7c8815d200e3dac0158e2900aa0d042cb859901f63fc4040879b0f32442c82681e9241a097412f826305be02b4148822b0152116c7a840ada4560372054cb131b6639b401590071ed6032c7c88e2900aa0574040879b0f4a071468c822b049a375404980ad01521e0c22e846302f2039c40740fb868216642cb8e6d162636cc0658f9102ba401c7b5802b038a38a402a920b0862021c44f879b0f3209743d2910b209a0a44906822b08b63d4412681d91baa024c054878301f60c6c535445b855e074a218ce6d24160d045898db301963e440158e2908b63ff4435879b0f320834885904d1ea210c4157825d222d116e20685c10b8e17247dd918f1ea10d067368b131b66032c7c8815d005638a402a8081200e3dac85e8ffd0be6116c7f88e6d24162c4c6d980cb1f2200ac714805501ba19f468c879b0f3247843d2910b209a22348a6849322e248347a8825d04be098c75b82df052208ac1268dd5012602a40bc8341113644347ec84190d4e187a886c0dd0c161eb285ec45b1fe239b49058b131b66032c7c8802b1c5221ac3cd87992216413426f825d086121ae5898db300aa42f2218d0071ed62c4c6d98e2900aa07a40f285ff05c63f6475b8431250d116e7368b131b66032c7c8815d200e3dac0158e2900aa037404091e1111a116c34d86b91ffa17cc210861e88b7032c7c890071ed62c4c6d98e6d005638a402a815d01021e64826879b2216116c7fe84df04ba07941718eb709323d047ec44df8522083411591591ea1116e5898db31cda00ac8038f6b01963e44714805502ba02043cc904d0f36442c2f9914d092648347a8825d05220c5c18d81d914d5032e0658e6c856b10ec88640cb84263ff48038f6b0be62c4c6d9831100560714714805501ba19f495480850f361e6486d910b209a493c249920d04be098c0658fd923ba3fc495582e908b63eec21482b50b9218ba15ac311056a137c15b862f84123d4226fcb131b6600ac0eb91e51ea10ad65898db30056346480587370bca22944188809009e3d4415a81d688b70f3c2e3923d22be139426f845b0e6e2294317886b10fd4aae71482131ffa2c4c6d9802b00aa401c7b592a9010a1e648268493038a0c442f9920d04c6032c7ec80dd0c163adc03c9268819700ac02a80850f32456c3cd83d107f6032c3c180e301ce0394178880309f9477606e8b131b66182c21787ad23a23adc27880e3029e4772954cb131b6600ac02a80dd081a108420c8ff11fb2182c3d691d11d6e13c4071814f01021e6492791dca54f105c2098ff11f764a9635b8148a54715e481b52a1881a189a94fc3610dcb1b9415152058c4e10ac902524da49a494c7a8529d8b261322926c5c10bd2179c9268fbaa53701241f75291885220c2947c5e9009e0fd2934c50f21d549862f88419005a48262e49108a1cf08a41b05065805e021a803c0dd2456037413890068ea31c0c3a88551048a1b8c07784daa00f1a5406e4e09a3c2223406e8b131b6610642f8861f0d361336349812d8b66168c38240dd81ba38247fe9007099a41947a885c90bda04b430f86a11fe21a6c904928e81bb498475b812d21ce3dac03b8b131b66015402d8e291fb2) (ReplayFast.packedGroup 6 0x47c61468770a3bb1bdc39b51cf8dda0b528c7c7110e262e828b8c7130e6d445e3898a7ca21b114425350fb8d063ff231cc5a50c7142f637986f5172d3fc67f889fea16f199c86e507f917a216c2be50518e2638244515039863a1c4c45186f31c11403e2af90baa01740d43798746a00f0b2c3814ff1835206bc50c8a8b203a3fc27fed0b70ec91f2e3e584a69fe32a64146827f153e1a542638b8b01b6296c257905d1c453f6651881af13fd2e2e3408b8a9f770e843b1902d0331212642484a49f7311447974f918d1a1d927b5c0ff02f93d462d586269e5f1d9442484a69e271c4c379839b0ec6426c6454ec78abe1bcc3a54eb791762104235c45108d53a263798c8a9cdb1c4c8094e29a1361d2a704c7371bab1e3c4634db3a136228a409c8131195202e40588ca9ad7215c2734d438d1a1d9a5c5c68d1715347607b8d198ada47d2589c7190ec52b5681588a3873621ae3898762909b0e6c389909d21751fd63fa884c90cb1e3c45c47ef88d621043df47e790ca232a3d2c8b90f3f1e3c39e477f88ae15423a8c04d20b118e62d986708c5f046c38483088a4f15b486542798ada0632119c07921e90196119827900ce01946a14279846635ac0318d468467015c02c805b1d1108b64fb80cd13e506f62ec85db1f71052e0ae925301bb1f5404440ad8a6e228a054c0dd0152052c13c80e71fb202b42ff9278815b02b475b813181ba02a413c80e71fb2052c102821304663dac7c88799209a21ea056c0ad0c5e149c06e80a904f2039c7ec81bd0296031433e8d1900e208cc3cd8799221641348ac81d706da0814109908d1ed63e446ea8f3503d20a9c11682e1026108ce31c85270296084c1198f90815b02b413c80dd029618042e086268c730374054827901ce3f640a5860116264a9c6d9462f9ea2037413c814b0bba49522ccc071207109e60a5844104f1149e0a58b131b6600b41068f50899b17fc0f443418e0a1bfc14c8ec684f3052c3128623081a037430080a9162636cc7dd802f04ea084c1068f911ea2175434985b304661e6c885927f03ae47c48054233837a2c4c6d99273010d06f693d814b81ba2c4c6d9814b00a6015c02c805b1d6e3dac7ec860d24d1052e1198f511ffa02a406e8b131b66052c7ec860b00ea039c8e782791cda00ac0de879b21b60d047f8908d1baa37942148fba86830374054842f01cd06f65898db3010e13340de427984663d4402580a902963f6403a80dd0c1643ac0738ffd1a3a346c13c8f910e62403c8058429085e141c2f382cf21f61c143a8801b0b66115c125848c854703b41514279846618ba0a5cb131b66052c013802f005600a47dd8e6d1baa08cc7a885e904f20b24125928e84f308cc7a885e91ffa3e44398900b059e09340f0424b83c202dc089414b84663d440a581ff1ed5052e7fe8b131b6610641198f5104f21e640a5904d10f606f20a5cffd0be22c4c6d9841904663d4413c879922b60fec2788eb70a4e1e743e88341029606f61048f90829741347b58f3505ba02a40388ffd04663d4406e8d1d1a361cc4805908d0bce37542cc814b0322067478981bd1cda012c16781e1047e092c94f41bd82ee0c6c0de4599815201c400d8f3c8a4f08cc0ff8f50868308cc9458f5084f32c4c6d9928b010d08ce7fe80a9018a037433e8b131b66346401683411fb2016c20c823300e63dac2318279010d118e2e4802d0f361e64885904d10f2075c249836d043a117213cc0a900e2498c75b4233962636cc7fe83411fb210642f8805b0152118c6ea82791ed608cc3e987d9209a456c8f08f3507f6022427881251bde3ada13ccb131b66106405480dd0c1a09e41008f910a4e49c40444527962636cc2e4802d0f36442c0eb927f054a382480544638152423406e43418152037403a834101ba182c0548075239e2c4c6d9802d08c61f648f08089099a3e441008f6b09bf016404244cd815201d406e860b21d62c4c6d981570a1e3ada231c0dd015209d47fe860b00ea473c2e48b131b6600b40eb82a504663dac1008f9124fe402c05684cc84673ff45898db3005a21e411682330b92075c06e80a9018a19f468c80590efe11762f980590926483414a839702610d068468dd482631fdc3f7826881cf01d41f440cb89ca149a054c13101ce2c4c6d98e2900aa032c7dd802f010a1e6482690071ed60d0490682dd08ba3ff42e380a920fe0cc2054c13101ce2c4c6d98e2900aa032c7dd802f010a1e6c88580a9054a0b248ff445d842604c2218c2a503ad0d0609890071ed617cc1098ffc8263039c5898db31c5201540658fbb005e02143cc904d0f36442c8038f6b01ba04c41a082dd241a07942cb85f308c50d06218845d068240dc1a080a901d6039c5898db31c5201540658fbb005e02143cc904d200e3dac06e8579028e01e47ec85ff093207a47f8825d2245118e12e8ffd0d72137a22ecf91200e3dac75b82e3162636cc0ab84311c523c4c0cf8ad488633e445898db3200e3dac789815f08ba10c475b82e313f510c622e8e2901ba0d041d684631fb21264218446388ba02a407580790a1e051a22ecb131b66039c714805501963eec01780850f3241348038f6b01ba0b741d4920d0be63ff435c869488b716cc38244319fe2403c35d8694868302a407580e7162636cc714805501963eec01780850f32)) (q (ReplayFast.packedGroup 6 0x344467183d90c1601bc09390ef19a2118404789050049049e0378043270e10b42d483f0822f166c8e98cb9024e00a40b8816d037a07fc1029297192234043cd85c921b6442c0eb90ff229a0a946688c35009a045a8e9c201024d1ea624c8ce28b37126c6884127893634440de929722fe049a0dec417084210746718d0119a204c635c8afa824f024c02a8ca5093634443d48c4b038a00a494b879b0f32436c88581270932338c098920d23a6166c680878301c6084c61a8cb9037a083464841bd8952153c29e80a3091e43fc93f8cd1037a0134932413184ba00a4254854f0a7a028c24782dd05c60bbc65c8131042634046f28cd124d232449d4869b23f549a6214888e8f53126c688849919c601e4305926883cb49b494b4127838a1ea482681e903ca033c2cd81270ef94ea621085f324114e9e91d90eea74b170c30f539582e605bc03980dea6cf05b40b7939502da05bc9b353a3947206a451053a180d242fa9cfc56706ee1d329ced145273740c41dc5399884217248d453978fd6206a9a9c56726a54e569ca8a0d036628829cac1b9035628e29c9c17102da04429c8c8a3205a451a9c7cbdf082a4de49b48be2a71b4de45f3538b83262f2a9c4c5ff080d4d9e9948a92887f1784021843f26cd48de2e49236a44f18c4913538782e205cc1eb80430049302654c8a19014e291a601c17102e6300c8898c08a70b05741578b0aa70710ec1f64c09805200bc604538198be104c631537f8c0a189a876d0ed0ce54df61df92b110e53d462eb8f510ce9052636185d708fa19d42d58148a6f7413c0f44c03805a00a4601534780964d1a9bccbdf08222f6a664d379083e1084664537997c6106c5ed53758bc24dd29bbc43b08fa0fb2930c05b24c14dd623e808aa6e7016c1fd537182e205b40258110a6df0b3c08b536d8bc24d9a17dc2fb0e414dae0b8816f0a1e050a9b4c5e108764d9e23e83f0a47705c40b9923a88b71164152845aa6cb175c36184470c4d4d8e3ea808081bb03740ea536182de4d7e7ec8c6ca6bb10bc1f4535b80ae053c040535988ca107c8af5357a3c20222262c59309894a9630092a4990f321c0278043179d321e5ed8041190d48fe02b814f247d4d561c983b88cc3029c0bf46578cae19842df5353a0f61d329a8c55b1ed54d3e8618045262d4d360dc81bb13e14d2e09a813b00494d260b4855b0ff14d1e1679140a68b0f5c1ed8488a687155c23546fd8df61bf42df53419146449c2c0533f875615e499ec13d0345467e2d685a10e09197e86185730716062c02283f5233e197c3ad533b8d1a410299cc3ab0272067a99bc66509214cd686b8580a667435c2c153318bca4a04418932f816a063a996c19926571f142c05329942e06b45174d9d9f4e36742098fc481171ac40455327883a106c6d74ff19f6236342108fb69fb33f647f853258c66115a991c38b0ead4b961d092e4a5af15cc96b53178ae64c5a990c36725b145062f381e0a0ff155c83f9140a63f199424451dd8ec637548ee531d8c9e4c6e25792cea3bb0c848ee45338f2a14ca98cc71120d1218643090351d114c5e1c5818aa62b0e2c86184810eb14c4e066868d04d13fc67f88a8aa6230edc987d01f0ec54c362b3884ca347228c38991a2a6171bd437b8baea5d315ac974503f8d1a40fc3b353098d8a1b5c24453078146061a982c55921754c0e42d84b50af94c069599066a5ff0dfc86e52c3a58622e297ec3a10ec94bee3278baaa5ef0e8c1b052e3a0564b861ce903aa04f1a04813903c8feb0334253c2690fea129a8e7c0f7239d4b363b6875721ba4aee2ef845b88b619d27f8ca311fe24aec97089ff03622a7497192cca5d31db486e52e38ada0df4523864d25c61db455052cda5c23fc451892bb13fe06c454e852706fa15b452392f7259a2a841ba92b325d14b363b690dd09024b3297bca470d362a6497b8aa10eda4be626392cca5ef0dd42b192f5a5661d32979c5630e994b869708a30a5e30de41e552bb94624aec97052ef8e224bb64548c8aa5d71cdc6ea8762a5cb40b40cd52bb9fe228c49728a9f148e0a1c52d839d25762a841ba868d0eca231481a92e99d8e2a6a95dc37d0ede0a1c52d856d019a036c86e92cd0d624aea973c7131d814b9654e81b113fd4b7e96f8268a5c718fc32690dd15414b864ff81a914314b7e3e687f2a5bb426c76352db86fa0f2a96cc21d04794b5e1c590dca5ab158c8a052d386720ae2968c5750b294b3e1ca9270a59b1654965c5750a494b261db92c7902a4b16815922ea587215c27552c1902a40ac81e46638f0e21a232cc6630cb216fa95fc711257b0e543b152bb8d1a38ba95cc8bf1d113fc67f88a30a56f1f9c27e48c189a21c4427588c10ec54ad61d0922ea13b0e84388909d1d1142de1c490b6a56722cc958d02b255f0e8481e52ad83b20b42955c29905a94aa62a0848ea54f1784418486d8e2a21b294fc817076d4a2e384811b061541de1b590770e9549ee14a86f9242921962af873710ca1d2a93cc64b076e49ce82f874ca4e31a047fe52638a8e123a8d0c71905e246843b1446788a2119a92ac295242b0dc490a524d90021f2285bc56b216d48c62b6818a8f2f1e5c44b48ad8f2a22b285bc769216d48be3888762a45703340cd521585721ff4905c8b90e954816861857304aa43728ffc1d905a5) (q (ReplayFast.packedGroup 6 0x2f7c44b80830c064d925d2cd1b17de08145e98d1117be020c362854506a20d5c2a5817302de2fdc06b8071178e0c3c28e82ef09ee1a045d24d1b97de34445ef84a3178134561718b4da7162d32688c0830d8a175c21a937e9a0301d485f41318076436c885928319be116411581309973175465c4cf1a0ba296a12cc16d02e6096405c4cb9807632e2671c0cb056e48ca441c8830ce5337e01d85d522b1334687b8082999b00648c84cb9a2be43248ac4ca5992205748f187d8829717540a54c918baa494a636cc6d13f204045094c6d820e040c4f84c4b8fa6493c0974c358b8e457a610c42726d9303e874874c97d71d3c450c3c90ee5225e24b8be291071d3c5fd459b8b362f0229ec6b30a7920ae0bb8bca8f3b01349c9453d8c1a09c48df449f832627ca0f2cbc109462fba0deccdf082633320b3c5e107d904c636285d70ce904ae8aa89f0811f05c40b985b50b6e0092041c12b011e33c40f2816719c6016c0988cd10106324401d812b081a02140418c910256023c67884471a02059c67185f1026233442ea803b081a0d2429e879b23c2436c885888d247a457c0eb861f08b20a9437b869b1a2a1324381859321b9059e095808f085e33c2041c12b011e33c40de8167009630d40208beb004e04c4668812b081a016c04180cb1a2a179c3ce879922b6127c4418d1b0dc2076c382449f82ce04ac0478cf1088e3404206804117d617c43ce879922b64dcc278800902e205bc24f479d8256059c0208beb00b6009c26fc40d0109020e095808f19e2111c68085f102ce01045f5805b009630d40138009081a05c40b788231056456c3d1937309e2020c0a7849f8286312a0b3c08f19e204ac0b384471a01059e0478cf10256059c0f2c44917d5059e095808f19e2059c0dec42f19c5059e2f8813119a200bc2e3812b081a059c0de81e5252e1e6c3cc91e1093e128c86d915b111a48f48af93730c3e1574268880d112e023c35341e58be2308402d813119a200bc095840d2106016c0b7904d217e036c039825d03d232920dec4df181d04c60478cf1087604ae095800903ca33449b08131184201d40348ce317d610648988d0082631e74652936103ca33440958053011e33c40de8c4b00d601e45f58ce30832340494485db0dae303c014820d042604c20decc6d0326023c67881e519a206f4607816d02de28340bb8c35025600249c9479da6c204ac03d806d19c62fac20c82051a0107960b7935f0256002400c808f19e20d441ab81e517d6107c2098d0119c6181493280790da2084c8298cb9060a345439686271a3616943ed43e98bfa22820f2c12b00de338c20882151a0104ae1a4816d06ae04ac68081e5181e1e7466883e926c2107c5f5803f0082084461a8c9118da32e41688177055e284a1f4d0bf0f3a33440958d0102e205cc9b0841119c60f641f480251842072c652835b06a234423cec79d17d6084465c812b1a0247bc3988d148f3b1e7485f8c208f3b05cc0b883d70f3a00940e58ca5025634041ad8351018a41bc20c8ce307d23446688827b04ca23a23cec1e5181e05cc0b89113192200cc021804d17d630d48cc8459217e3084049805518da05640bb808101561e9c3ce51a98faa45328ccc04d186a0d6c0f2834902e605c4889825b1922303c0b683572332179468a82d9056e284c52080a714dd4666047938319e1300e2f2938283cb04ac680808f19e205bc0de8cd103ca00f45f5841f26bd07960958d01011e33c40f28ce307d234442f683d9037a33442e3817102da05cc91d80b924ca009416d822b194a07246108c9100be099401d926c8f53413c8ac41e5825634040b781e526bd06f602481bc83cb023c678841908222fac668803d037b11fc8cc412b811e33c40b79103042a338c5f5812b011e33c410a8beb2206338c02d816f181e081465285ff217e30840de905d03c906f60de821517d506f6033817102e6300c2098cd10dae084c88985db0263324461a834906ae32e4168815d01021e6c3cc910b209a49fc8c98d151a361b84382412ba5123344209935e811f47ec61087a923a6023c6078049025610b403793a68257023c60791d300920f5c8fd8c21235232440b38beb005a01540de9265194a4dec042926f025634440988d00a6f7474c0478c0f009206f45f584211a02176c94841bda3f606f2932c17102e6072c03d8024a3a712a429e854f091233448fd8c21235232440478c0f23a64664115803d17d6107402a85d5007645de8bb9158a3f747ec932526da6f64562932c16f24ca49a613a80daa4cb338c24b8d10a3f7023c60784a923a605cc0b7807504fa03528e9c54f02da14f40b980bf0172012424451a9811e303c02384df82da05cc12680b8837b1ea4610408f811e30840de91a90b3632920dec4df037a2fac254854f0a7a028c247840d083a223c66851a989be46a41068d00a35306f45f5802900b202143cd90db09be12a42a7853d0146123c6f2928f19a1137e0de8beb0052023c0b38c9109be340421085c923a6329402c91a908c602128e9c08f1842166e137939489bf324426f8cd10b3612a42a7853d0146123c2068e3e8b3705bc220935e89bf06f45f58029083a43fc41582050f46137c65241bd811e4e8461041278bf21a8408bc41b1e71023e254854f0a7a028c247817102e6045c5f5849b0932) (ReplayFast.packedGroup 6 0x4e6c4415205803e035a900d34b034547fe1aa834705a51bae0688024853b0a7437547b78f6e20728fdc29b004947e68a2839d25bd478e2b8818ea3a7042c012445388a6115411451cf831647240c64e11a11638441b051c9808a02f28dfc18d031601148d55199a0f20ef28c8c29d06c146062d285a10e49417682e82d8a2ab4e6c8a35135834640dc889c07101b143fe02483f4a1f7006c0a350e989923c1a86bc6ff1e3943263ca83b8a17f1e541dd508387560d82837c795112d418632592f2a0bb0d5412d503b857e096a79bc2991e6d3dae1c1818a9e731b4498440c780c6031a798c39f21f5092e022824a815b151c0564beb8d922faa794c5f32749346e02c91808807002c201498b8bca262a68ac39f2075023e2e9808e9a2312b49a14ce3836e4d42668c02b26b533262b79336821f043c9bc4cc587124812643c36f1ed52fde1c091fe85eb00cc87f40f181e20bd214bc04923f1071e0e382968f0b071c3c2466186e61982589c39b1625124e1bb849297e700ec94144cd80ce13325f7c04d25212f9e03c929297c70f648e44bdf874e3832437c36b20c120860b6886e86b705bc41042c385860d6a160c5e505812f6e1bf92e897af15cc9914bd3888a3ca2457c07b115d2f3e0278f30978f155c25c85828cc315943304bc58aca0ee483c8660977b12d49384bad8ab60dbc0db858121ae4d425d2c18d269e02f25a6c3a10ec52d1e1bb85670f7640d40be91cf19152cfe2af810106ee05f2593c1ef236d262e1f68571266125be817902b032e0b9c3b14897864a0ef2445d135032d220e091819690a315dc415c76f0b291eb62c086e5a24e1d8a30dd0371fb1166e1b58ec68927159c0bf44858cde1d62241c475090615420fec1fd03450d6e07686e48693016424942c1809a0fd212cc03b0baa48f20f2c50d0e4505262c98770826306a40d88a20821f106420f8cc4811f0adc0eb40278106009c3648bfa804f023c0988be70106043c004938f004e16ac2d085eb0292171430d8bf3168e220a0a4c08f02622f9c041810f00124e3c5ef80270b5e07940a48be305822fbc3048bf7174a2fea0f2c0530bd61f7c417888907f6187c1a48bef09461a145e081e900e62f4a087c08f004e16840988be70106043c0f2937726f10796013810f011e2f7c12c85eb02921f7c41783fb069242fc0f243498c1a18245e98bf70e2a3cd20a4c0270b5616840988be70106436c8858897029219d2087cbe3011e043c5ef425980ce01842cd8bd2821f05cc0b7849709322fbc5e0827501bd023e013808f0c162fbc1a8860f17ee184c5e9835b06ae01d403c8bc104f62f1c187826505de1a045c0408fa6d6009c30583510c1e2fdc3098357178e0c3c04790bf1781023e5e982ef17de0d6c1a8816f018a099413d8b4c804f04c45f38cd117de009c206808f17b633249c683cf05b62f043d68bc706922f3c0e1803b021e121441584090a1a09645fb482b80ba04c45f385ed010605b40b9800900f648045e98bc504ca038c0f487df22161e0c0a48093177a120406044858692009c098808f271a121403d8218890b2f5c047802702624e345f3840d081214343978bf6821f04c45f38bf3021e1cc45eb410f97e6023c5ed8349179e00ec013840d02622f9c664938d05b62f043d68bc700ba171c6688bef0bda05c40b6820117a609940f487df2216075c15282b7178a043c00490ee869308240138131011e4e345f38cc90f5a2f1c20682db178233445f7835b06a20d5c0b78bd703fe2f4c13d830504ca345212cc13117ce0d24041408f804e10340988be7011e2fcc12c8be3082a2f7c22dc25121dd0d263978bfb17d62f5a12cc083019717849bb408f804e10340418485177a0f7c0988be706920d5c376808f190e01340278bc505b20adc30e816d10562cfa047c027081a4a9c041402782622f9c6688bef0bda020c0b8816d02e605bc0658be30d422d1c22d8bf30b8a187c444888b221621440138bdb07ae178412c8bcf05824174012808f131625bc33a8ce3035a2f2a160c6a10bda187c443904d0012014c24b8bdf24ca01d45e987a1178109660988be70d4217b430f8887209a05c40b99113041207fc5eb8bd3092e49445ef8079178d009e0988be70d4217b42e2861f1112436c04182c11e722f3c5de802704b1116e0988be717de17b45f186a1168e2c9c5ed8f39215a2ef444490db22162eb422d8bce975b05b40b99347008e2f14060803908b2454222dc13117ce171c04185df0076454422d81d6964f04c45f38bef17c61a846888b26968f04c45f38083049e052491b8bce964f05b49408b47175a2f140808b269a232f8c5f78429092e2f7a671c4590975032e0418d1b17f6032c5f98d110e9e47ca065c13119c62f9a013c0270096032a82ec027009a075c15b8bc4912f11f444b4d1b82622f9c04185df17e6338e3988bd717f60f242c9936717950b0601d8ce3178a05b488582c09a23020c2ef874f0ce619c4115824f08b211f45e78cb917b5032e0658bc4974b1cac3578bf28c5318a40f4489797b611642408c35006a2ef20a4c13117ce020c1158255049e2ef45e7803310f104c604188970c021b148df827d1a222f7c44b80830d8a18048df8275178212645f1820517a6019c12e84cd0fbe08345e786310bae05245ed92a10261225e5f78ba51a22))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfa82ec3810092013482e547f8b5a136a976c6f325d951f6038807327054ca699481b9036628328fdc38302da422c8fd8360a8f7216c2c15479a0be0ef2a3bc5ad0b421bfa16fc1c9039e0b7a85fc36b217e4cda16fc5bb0b520b7a83dc59b06d641eaa3ac3930f8b160c3e28198a8e717e42034bb78ab2155c2aa8bb6a8e351c40d881bb145d51c64f981b313f951be1c9932ca7b70b543709265a7b64992a36c85b0b0951ae18d89faa8d30d9c1b58a52a8cf0dac4325465863a29ea87dc01321f5518e094819aa0f3198483c93e8a5930e5496454618b72169c38247e9a5b21fa468a5155835e4552a2fc4fd2175133e267851ca18b1bdc862545d82464f9c441545b9a2a426c83054198dea5062a2cd09b0e99511614a9444a8ab179c3804ca5805e3292a20d44128aa16fa0a0c0710285035606a8140a33700f48cd53ef80164fbaa2bc00b0012035a06ac01b002a0352a2acccd003e0352926c2950732493284ac36721294bc63408fb8a403375439d47bf865e4bc211cc579240106060b487bf047206028f1c38723c54fce1cd93f2a8a70d9415c54518c9a21baa27c81527d1513612a8290a8970dac3a654498ba64562a23d40526ed45963079164a857040c83547c9a28e1f24400942aa88b08741b687f6a8571c4c9afc295062a4d7a8fbc5ad23ed4f361d093cd245d481e00592069c174c5c9a7811485874b5c5eb838b0e7e05b41d3939521864c5c19682c305060a24705541f818a50aa979c3a903de0e8459392f3060d0aae1d1832d079508ee86a87f7055608ea242c3890909418ea0f9062a6d7226c9b554438bca1c12862c36f218a5072a20c01d002e0352a1fc6190d5150f600d801501b150ee18a82f0a2ab0e848aa42a185420c1a842c395210950e62658f06a86f1be42af8103242950d61b29420a8670da41dd53fda7fa2052a18c37120c1509e18f9163190d0cfe19f8293284d431608390c4a1db0494876542f853e0c22a0dc56728355096a128814a8430e54a10542d8cca1d529ddd02f20564ffc97e80c5277533261eb83db28063322a15c11b0e1219f484853bb8cfa09ea790c6050b7d0aa61d593ba84730abc1548f2104711efe1b687bea85307bc84853e5a7ca1ef2a10c321077146861bb94208f7f1ee43df88090fd64682a13c30703c6099a8d0c33f054e08e2876c39b23410fce2ef90ec84d709ac1f95425a05e4ffaa11c63f0919506ea0d907ca8431eec81a90630566322aa0fc2b7191550761b78561020e05f2926c12905e249340cb50c5a18a0ae2a0dc8bd0f26321aa0cc5672429505e9e78778a82b02fc6e55413870a4ecc1e553cba7962052a08c3952079503e1b3823aa81b17240eb5197a32e01d4034844ca81700240885409809a0b42a03c2d500960b4aa02c013001202f2a01c01f002202e2a00c3a1032d25be1d0896ea7ff0e840cc50a38e26428a9fec39521714fee2068bf289fb14ac27e5105844a02c488243b5871e0ed29fcc36b20451c963088724a7ef01a48cb53f58bc619ca9f9c7190ecd48863a19220827316ac3394133827204cc01242eb87362d341758196a3231d048c853f1801602429f7c00901b14ece9d98bd6a52715c41c19292a7db1b8485786fea7d71f9c27c41db870604340ed53e986ce0eea9f3c7c927cb1ed40b051d3870605b42b888210806474c7b553e38d06344a9f0c6ed01ee41aa9efc7191626134409292b68c5f0e8431753dd91663b1a317d02f205618ba9edc2d10bce0b529ecc7090a394f5e03c8146a7ab20243c2c7850b3d420e14c9082a7a70dd4763445388a60d82705ce0b06c14f4601f8110a79f15bc332875aa79b232c3e68882a79740ac5a653c9827a4e0a9e3c7bb102e4f161ca83ba828301c40a053c3a0563e461cf8f90a78315e40d353bfa0be322a9dec45f17e509a61cf868304d14ae608092b8a77715e409e81a6a773183c39050b18d0642c29dbc68523f14ed63088720a7670b2c98b53b187024c5c16593aaa75f1de486e53a78ac24e9a9d6c573262e0b2c3ad53ab8ae6430c12a875aa75315841b493a7820205f2824c39720914e96080906aa74316bc2da868ea72b0e9c1e552f38e12046c97953938e223eea9c7c37720c54e36268888aa5d30e8497492fca7171a0478c53878822363a9c1c29906094b7e1bb856725bd4dfe0d18071206d4dee1c0810d0166061a9bcd1af033d0b7e37f82d284bf0b7c12f5377807a02429b6c6030e414ae61bb90630f864ae29b5c61d0d514d9e3e688cb16994d961d08b1302524ba290cc39f245d0afe15f836084bf0e5c172825f2431350e3e688cb1a854d860358146a17f42fc45f535f82420bc29adc11b03454d461b5839526870eec40a902b1f210a6e14d80eb05a14cde1b5874aa6631c9c640532f86360ef4435c81520560e544354ad5872a0c6c56a5323a61e0ee2990c5e305b1076e0ed82d0a61319943ac4ad587722b5440a52f3969a4ba681681968c5f2d343178196a1930e5486452df8e9a429c24952a982360c22950c5352551088e3a1822306c1432645988bf12de43228f1c0b723c54a0e2b38377250605f2375c0d30dd521963798864a5270434997529180e60362941d0a7191549c699087eb0f7d49b681b80952269499637f82d4a4a7042c0868024a49f1bfc16b523ba0f20eea91bc393064a) (ReplayFast.packedGroup 6 0x82c5ec8089198217f41ec841f03ba182c65e87db100f42b434d869d0c2a32ea3edc41f005e016492341dd8e861d040e485bf03ba2212044c7410a36183c38f406584161d041a98359060a08340328bd9193a32dc62285f3100e33046238089196220b43ed93b9196520b63a090ad0d361854852882d19751f6e2f98059110e2234826915b23c23cd41fd81250fb502261058bd9041a32dc62385f300b21d0c2a6835f0a8614ec0e483d70bd245946598bcf110e2234826915b23c23cd41fd812501112f3ea858609197a150c0e483d70a761d0c2a6835f0bd24594659804f04162f641068cb7188e1d0439f8ceb197e2f3c0ec945499d717cc2e284970c3e32d434e936919752f3e5e7834b0e7e0d649a393da988f107c20c8cb11966183ca854807841601945ec8c9d00b231141068cb723ce1f8c8f08807188e103420f91e51961311e3958cbf268e30b40159294910b1d0439f872b28aa32fa403c20d00ca32dc64e8c4523ce1f7c86d820b17b20a2c127824d1976301c4038cb1188e170c64e8c4523ce413444387090be6221430f9065105b1a7465e48078052170c9ac440788ca457a032c20d0416019467591eb1946312402c85fd245a055c3f191e12a22333c0178087081a540c20e8cef100e0a9420392172282541a203c009009630cc4168406900f48b43f0880705ca1cfc19383b11a1a1b4c3b95511841a1d0439f85e926af1cb437f8d06a42f08346518059049a30340148080a3d71cbc03246158e861cfc30a50658e864632675c20d04161cbc5f44615849e4fd2032c20d06b20d4c182820b0e82019430a93b917f118563a08615277232b230ac0590c2a183c6848c511bbe055c3f191e10fb6335c0448c47881a47923edc41f20c918561ec87430e8207242df85e70c2a1f6ca8e46158e821f6c6844065841a0d641a9830504161854a8580652a06311c626c419083e331a623c20b2a422f82032c0650e82311c3908bf8988f33ac6268c4699d71d043908c50989b0b8c0ab8c4d10f6377c6704c4d8e821f843f191cb23c247ac04384f1005e1ca466b4c478e82544230ac20b00ca08341ac8353060a17ac30a8ca317aa310c64f8cad0832311c3cc915b242d311e0ab841901111856105820d0c2a18246848bf918a233ac20c8ddf02ae4d5c3f1461584160194106835906a60c1430a8c4705c631242d087410e7e1cc437f8c4c988f17ac106820b241a1f843f191cb23c220cc39184f12a4a33846238be102ae47ac206841f23ca331aa92c20b07f61034a9084192a474794a815521881a082c5f4841123ca2f72a8fccdb08262ff24d8c7111361221664e8c4519662214660536d8e824db2a82d505198254763988d26aa0b1cbca82551b8e5e32d2a8cc72f19614ca69948a39152606ac510551799861cbc69642338a1e08caa8ad515082a106c663551599ba104466555138bce1bfaa88c7211959543e3058698aa1b168438f550b8e861d040e483d70bd216faa84c5e72a0f1cb468355058e5632faa81cce1199e104c5f454e586fe5392a80c58d0489303e25c864b181d53fea7f8abf0ca62aa2a7fc64f0c9a2aaaa7ec37d030d18a62f986289a870e7c6a19144a7cb04049f293a6a9bf0e542ac94dea9f715542c0513f872644faa7cc3750c9a303aa7bc1a31fb153d618d83b4a9e715dc1d381a2a9e304848a3831527cd53be0168084a31717fc8c554ed872a4c3e98793c4a8f751ec95e54eb965a2bcc0538acca8170054a0554e986f252bc1e54239874e08e2a73c1210732520aa72c76d0ead538e2b3857d21a6322aa11c0a32845538614a90eca84b50941de54df86d616043d6887510fa40d43ca93370e5a0ee2a6ec8a9266d536e25a8681077e1a9e353889b10ed53661dc913b0b09535e1bf876b261153562bd8778a9a718148e854d1a24e1612a10c55b0aaa28729fec71106ca4ff4a1054cf86ca0c84964463d8cb618f28d2c21d234a34529dbc0cd276d4b0e80786f92585066e1d0819aa99b0e7c3d654cb8f2a0ef29d5c3892755100e0b68402a97706bca5d54638732518a9cac37d2729023e01b808e99c70dbc67154c9805a000a966c56b259937be0388dee9e7701c479d4c0f8ab2303a8eec39523b9531e1cd8b7ca97f0da4a5f5129a2521602a5bc50f296d5316169928105a1530e1ba874a8183004c00480c0a98319845b954bfa2c605faa5ec96b0de625e2853d0a725a952ee1c98882a97301dc8da54b780f21022a5ac013001202e287fc6130b7d121e24390fea0bb41741f754b386d244faa58c3850eb551eea3d88ca8dcb1b942c154af869a0d0c16954ad872a44faa55c58522760ef2a54c01b001a02f2a53c0ef0221529646a81bb11f9528e2b9875aa94311341eb83eb0b7d527e1ca912aa93b026c1b041318af604c2a4dc1b711b5420e0b79082a933494c0c5549786d205fa9e2c36b278952562ab85551545524e2b990c3012a2e928f9c5df23e619e2a48c5d90bba0b4aa43d48707dd523e1c293aca91b0e5485f548b89ce212e425881ca0bb013c82e4131826227cc0db8a0c826304c40d689f0978b0dcc5e25489870a1bf43ad5487870604340248186a65715c424451a7a656289a0fec611234e07f2995ca0d0cc228ca0cad32b032952163dd8660a1ff178487f5483a656065a9a6d34d142e06dc4fe54818bca)) (q (ReplayFast.packedGroup 6 0xd2c02386ff0ee631dca5e818b022a0cbc16950a780324812775c6811e0131d678383d91df616d42d7868f18bf125c78c49d7879a1d142d385b918ea275c2b694bd21ad275e63a83d91df6317c3a283cd0d9a16bc2d3802300320f6c2dc83dd0aa215d42bb871f0dfe050c78f8f1d1cfe13dc37989d698eb0f343a286cd18be543a631c5692689317e2c583d91902319463486bd1287125c639458b8b22240c3a283cd0d9a16d42d784bd0986250c4b289cd0ada162c347868118e5250e3a283cd0d9a12f42da85a7098619c44a1864b1245162e26185b50b5e1a3c1ec801907b60f7400f858b0aa23bec78c85770946035c6ff49439e2a31bc2c546cd82da169c2dc94bd0dfe31d22c8c3d912861b342c88c63081e19fa366c3d918ca104420786cd18d51646a878c5e8b170f6c1ee858b0b22154262fcc5f0cfd250e1eb9510879b0f3420683d907ae250c3668eeb1dc63b9c20c90a71aa93bae1e68eeb0822250c366840d0826356c853c01900220242775c3cd12861b3420683d900320044779841f0122355a366c40d0b5e169c1ec8eeb1de21b3477d4eeb9dd6104c85382151ac54ab6827927ea14f10342d785a70d9e189a775c40d0b5e169c1eb8eef1dca1b36366862698bf0f641eb8eef081e3bea4efc5af0b4e189a4ecc41f270d271e14c83812559233e853866090ef226c35243cd879a24744a1867fa8aa319c634950f1e0d19061d681a2879b250c2b3858318be271c4ec894312060f5c43a88770f7640d4a83889b0926322c9cf80a3080e174431f8823091a12fc4ef864113be233c1e686ef10fe19fca1f4c5f93b2317c43a87bb206a124c232939e98bf250c2b38582938f250c2b3858313b221d4a8389c693b3250c4ec891d121e1bcca7149d993b24f6c1eb858b0b22318462f907093b30f5c772494392864b7c1eb8eeb13b254466308eef18be543e2c7858920e13bae3a285a70b721bfc77553f58f7a215c2744eeb87ae1bcc77552df895a543a4a1d2df12864fd44ec950f8ace160443a84a907ae1eec24980a3206a4e7c31f848d12114fd625493f5138d250e96f950710ea250c2b385811239250e25493f52572250aa85c39507714fd62b493f4aa1312b448452df88c2117c96f55078f7640d49c784e51915539637680f7250530066009070a8ab164c63f85930b0e16346409070a7eb0f6c1eb9345091618fc05192dea7b70f5c77753b9999a036217cc4210b8e00bc8af917526dd0bce17c82f2a74716842d58674a6df01542108084a6b3015c9ac430da09a456c186920ca2ef016c0169176a6d3172430f5359805a055c04345cd86ea19342ac874c880f17342035357807648f29a9c56b29c94a561bb93529847126424b8c2299d306eca6f406584ea019260dc49b18352fd65fa872b19d148a639f86d31141486e30d8c72a42f1ddc67651eb8eee34928f3c0590c5133e667c872b0a3633ea306c60d0d31430670190c10be21a8c8564407806a101a24ec49d101946f602d802b02ba021a8b9d4f7190145b6369877685f71d0430882fa8e2f1c5c91a51658e7e1dc28a0c7771a3d448e686872b1a55305663984a3182943fe87f84170826332a87fcbe5081e2f72839c59320e542966328bcd08263182839c73f0d9a1dc2626cc4d17c210445ee506582624e8c5034f21a8e2281c54981af147137be9a68a07152606d45104d21a2da2f9420c8cdc99d73384667840f19dd1956315869d0ca92f663978bd899d3146c5fc41ed838a1b64177859f0fca07b2660c7430c161afc3474cbd8d0e48d265dd045061d32c663b873118b93276a7b8c6a988f00bc7014c458e861d041ec90fe808f07fc0234c1f8a2230363a0921a808f0824023451b8e82146a603c50f21e9179e3a093b88a37183c286871e8293171c20f92288113107c66540658e86543a023c20d0292022403287430e8207240238c0707b216fc2f38d07181a146c38f4c0d8e5a3422603c20d0292011ca858ca30112082c6709503179e3424a848c44979f1d0438f872109e20b746034047979e05241068ca300b201942f585af0b42311430786090a221c8c16e920d0fc647840238c0d0052082c042840d2a45011e6828ce1008e09340f08c470946307a623c24d008e0d2c29d81c900e20254a4c91bc988b052410680891a121d0439f935698331c44603d07323152f3e0a4820b041a2fa2442c5110e3d20b63a1874107b23c82403c047049a46aa0a4c08900ca1d0439f872f0e62544c3a0873f1a4e34ac28888950e3e34843078ce9092e33e436981488fb71cfc37f4615809e4dba044c065011232c430a8cb300f2143c21490f48c2b18541068cb68c2b0224658950b0bd6082c5ec8c9d00b2019420c87db100e32d430a8887111a41348f081e90932097460c8071235e49ac60346159e5232ec30a86c91985201e20c87430e7e201c7948cbb049e1b2c9fa480788320164443904d22b607a41fd825d09e2448c65e84a31bde30623edc69b0c2a32ec3518cc3196a1dde39f8148811332741058bd900ca022465985ff0826083465b8777197a128c60c880700e2104c2ff8059110e41348ad8f3d1e6a0fec00d91728eef171c1058bd9082617fc017805922121cfc34d861519761a8c6618cb50b261ddc0eec2830d2902263a1874103920f640448cb70bba3c82044cc9d00ca) (q (ReplayFast.packedGroup 6 0x15d4270885101be26042e889b11322236a4d8c59107b23bc46f9849b1ded26062708851214d17460118019028616444c08499092e37a42e88dfa9303008c00c81431302379c6fa85d18ba2264646a81a911c126060118019028616442518eab1e02064c470495b894630724a7c59107b2339c60d8cdc927f43fc66e8be1083a331a2dec3d907ae0d4c1a58c4d04260f2a2c5c3d907ae42945e5907089c3169c2dc84e10b0e1bfc1ee44e18b2a15d42bb8c4e81bf16d42d3837d0316162c27080df1c5619c206fc5bd12da15d44dd85a70b724d4c92492db074616bc39480de8b7b16d42d385b9074a09fc96d867324924d4a270c37d0316149c2d380110b72007c270858b1246006400f80d917be1a0449f85bd11d924fe2c88e2e8b7b033447044e1874a09fc96d80bd24921384631458b851a162a06fc9b10032007c06f859107b2404c7f184a31c61162e0b6893f20e2161c2938011003e02f42bb857513da0df40c585af07b616e479c858b07820e8c39495132005162e0088527003e02f42de85b50b5e0f642dc83d725b60844a5089291fe2162a49fc5270022007c2a1828d0b2a130405e45918b6a16bc9d0895b0b211aee84d92d48b231aec48e85910ada24fc4c88745129e544c1ee494f8d7a4e8249fc8d50d7624742c485770aea008c00c8143129e26442d785b90e3e24fc4df858a927f260449f81230e223b024dfc6bb123a15dc0d788e0929f1aec48e85770aea26444a7858a936f157c26881032585264635d891d259652f44df895713860e5428f89e513d61c4491788c71196433c3e690692a5a046c0928991136e15dcaa0c3ab034552f635d891d0b224e843b486b325ad4b2e35d891d0b22103449492cb12d94b7e38891dc89c3161c1eec4e107b93fc67f88fd88b234e8496f859111f9497e92f90688b231aec48e83cda97a236c1b483cd0b2224a448189bb0a3e238446a9237122952f646d81b511a937163798c01863641425ffcdc50b1a161c5ff8c008d7719f435d9541297a242447e8557072a551e98f8764aa831aeca8455259f623f3c2098da6a97b4e8496fc5b50b5e256e14386988d774e841ed83d70d76256c359932a92b71afc9d046bba742256c96f86bb2a49256eaa0867d2a8a52f42ad912b0b060ccc43a87bb12b605f2a5ed5452a8219f44bc85592256160c1998875206a52f43a549d19b1a27446cd5545aa8a236aaa0d3a107b60f5c25492df2a824cac49488db079a55160db88d4aa870dd4a2cd45925f9550635993a0aa770e4c9f45003a00654ec802872d1f1954ee39587311f31400e7cb90150e5e400a4f7cf1f1e1e1cac78e49d1882236ba4cec5b50b4e54ec33a4995932a27bc4ce864f13a14c9e0dc88fc8d4f1a9c2c24c4f91aa23842d78023003216e438f891502861c440918c4f1d823144a87877093631c4c4d84ff19f8a4c9c7f84bcb87b20f5c5e5550386661d32626cc4d2a054cce9998660aa7f40d43a3553d8b6a169c1ed83d72806122c246953b8ade19ca458c5ff00ce22c2a9cd4bb20624d52a9bc4b5124554d62ac913f86d644faa99c8e103622352a98c3cd12513f161ec83d71f8a3674208952f883236027e2c3d907ae3e6c4ec8fc4aa5b255ca5d89eaa8ab4b5c333838b26125152a95c40d0a5154a689d83b8a90b521443a5527814e372aa92c48519914e06256858297974e045e555238cca4b5aa90c16d0ae241c2a8ec3290795058607f816092cb156c2ab896493db27b486155138b4e16e437f4eb7895e3adaa88c6d109952e962b9838b25ae4c245d2550782fa1eec40b950aa9c7185c39e52df8ade4b7a5d2c667174951562b9943f803e2e928fcc21d019a47e29edc70924f911ae257846a939b273440a53578ed6199c97f5233a17633669e188b2915b22b439e49ed8022007ca6b876b017a199c96b49c18716063a16ac37905a9264e2098d5a930f1bcc83b496d8e7e05b42b9907085ab0a6419482d492d70a6419483a30609258e4b189c1014e264a4adc3cd13ca04044ab44e5873e44a2270c4e120e2139463f494993ca0f344b545d1925e25b4091895a89cb0f5c66c816d02de008c0088111187a13944c3896b03522522270c73f0b5e16e42e884e10e3e34b4379871113d513862e892330a3e0d2c0238359004600441eb8cdb09ca30fc08a82d309c21cfc2d785b90de627b44ab93570e121c8419489bf072a06ec3d653578e7e0d2c023835905a634b4389832b136d48ce39f93e30de6270a2e8c3d719b617449ed9233081a4f8a919c3d719b6011c64d803b24664d5a9f1c3d919da0f5c00c80110122547a9edc0471936008c00882a5056e4e1e08a8c3e87bb0f6c1ee8d291a5615429a2d02b21314c7e893857ca5bf0f6c1eb931ea5471a449f149bb8ad61cfc1ed83dd137538ae80e8672939b40aca0849bb82de26ea4cdc4a31c5526564ca89cd0ca6266a4cac64b0c9a26523e4c3990f9148161d392a29e231cfc3b949bb8aee15424c4c2371e21253e4a789bb035e262286bc5f924a13c46232899498ef484c27444818902430a63ac9231252193447349d78902095405e466982020f6c1eb93a702f60dcc051866913391b363798f108b170f343a285b50b4e162c4eb86cd0ad215b4338896512e6192c2578efe8d9b0f343a286cd0b16275c63a85a7004600442dc950f06b2) (ReplayFast.packedGroup 6 0x45349c346638cc620fc10a8d0c91ab00fc8ab483f808e326c661874106961cfc1ac883f187e0b448a687d3209a377c3988c571a56545c288950d237520fe0f18cc306a60d6401f915718ae0c148c14663840632ba2dad30b217a2e620bfd23b02fd05ee080817a8b2319dc2f0848a893b00348eb42a18dc20a821eccf91205a45121ebc1c30baa00ec33143cda0564afa013c58110fa1e54a194023853218ba00fc857107d006626885550afa21cc815885f0ec61d7c27c833d0939004600f891d004605b400885912a1e16d2008c01f123a008c2b6816d004e006400888fd11aa06bc4708577137641c4494834b031603dc1eb8091079a240a1ebc02711fa0e5428f890f01ae24521e6c3d70b264f8a06bc6f30abe2302011c01f123a009c1e688fc803f009c47e801f0032239c46d88ed11aa537c494896d121224542bc80d711c20e2c1ca832507b2008c4878e0b0aaa4df4a3791291246128ca2a89b11daa1b1c9d64909872a1c443d68555121d23b601394a491cf009c99388fd11aa1a9e192855b0b0244ec2dc467f86ca0c7c1dc45d1873e16f634691288b730da4a8543d787b20f5c49f45918b220f6433f894318c916d64af867e8b5f0e545e24553892e3c121edc53b0a86165205cc6f31181009e013891d07b6248c05c89090aae16bc2a985b4817316bc1ed89230172009c48e901d284209fc2dac8ed263e34522d7c3db004e54dc48e434187460d022d3c3292239154e13f80b88a133b3c78b82651bf90f6e14680b881bf4c7c45140b981be009c48e850907b6535c4b29545017212a44a743db804e247406f95450d4e009c48e80b901be154c4b995450a12500c1ed83d7099215bc248863f29b5154e013891d01be2354aa2855b0aa621d43dd88e706e64e9c4874553804e247406f9545017212a42c1450981be009c48e954501be1742270c57d224e450a25fc33320791206340914286a30dcc9d34341865249f206fc37d06a215cca1f835112da009c48e80df0aa654ca06fc37d06a215cc240875b28c225b4013816d01be16d400f84bf06520d0411485230a1209aa25fc351017225b401389ed0aa612fa1a0c5a70b720e8c1a04481817212041a844bf895224742c288732056255c2de4351804e54ac48e83510172240c2d783a706fa02e400f84bf239e14d427045afaa661b4c2d743518172037c013891d0b4e16e437f83512a421dc42658523088e14242bc953313dd220e1d0888292b703c41b045af850e16ba4abc91d09521614439902b12ae1554451937d12fd255e45189ac8d4f009c48e855b0ab202e425483db07ae500c4b2897912e6431c31f86810d4d253e46d88e719924ccc484494991461dde89391388b5f16bc2da85b90b4e51042c883d91e323bec2518dfe8cd30e7c8d245d1aa62236a2dec8a31365138614391348173138406f80b911aa009c48e9533293654842a9c5790a4502e62de84e1004e24741ed83d70172122c246895b0aa615c42b7863f1292160443a87bb206a1ddc4bc866912ad02e64a78923004e247427094d707b60f5c008801f01724cac31f85d092bf16441ec8c5f1df5253e34d8027123a54dc2c88eea8b7b240c2de895f13be253c7e2495f89c216f400c953d24b6381a4adc3db07ae122c4ce848c929f009c258891c925f06dc9d347778e9a4e7c1ba895e8b7b16f44818027123a1384a6b801107ae007c05c848d0c7e24a446d890f273e12c486991388b7b13842de89028ba3239c49483750ab21e343a645bd87b60f5c995837d0ae2009c48e80190316496c25883d907ae3f14360952489c30a3c1a8c35105062424473892311da0f763278f3085e709dc1794351804e542448e410f982a319206fc5430a7616bc06f810f088e41cc368905307b9043e1a880df0a761cfc1ed83d70b7a043c27045bd8b7a037c1a8873f0b6a169c25f8673228116f606f83510e7e16f425f8c748b7b0f6c1eb83510a7618fc270c49128060d2c00c84e10b17496c0c544e187ae0f64626890286a30d4406f84e10032007c92044e18b6a1cfc2d3867909c10d4606f873f0b6a169c1a88679051e13864ca914086a30f6406f835109c21b4c67644e187b2485a1a8c0df06a213843bb8c2489c31b4c61243518b22128c06f91eb07ae16442518cd5097e0d4420886d11a090d462a183530b22486a087c5b50b4e1b2c33940df8b220f640878cf719ba256c06f83d70e7e16d42d3853b07b6122433985af0b72007c1a8410f8e7e16d42d3853b07ae0f6c06f84890ce616bc2dc801f021e0d4614393b8821f1644611894e81bf16441ec873f004e24742da85a70cf2037c008801f017a011c1eb95090006332c4c48c0a804f16442da85a707b2009c3b7876d0b1e16242c982890ce6318c4ca808320e2037e6728d13092e33ca013c59107b2009c2c6856d0ad215ac00c801f051e043c1448283132a03647ed899b2011009e01384e117b6037c08741bd882a10846bf410f8b6a169c14782892a7a19d2013c4e117b618fc9a9837f13761cfc06f85a70b7212a42c3907106a20f2c924867f00460064013851f0892050c4c88c27125d009e109801900223f6404883d907ae009c08781bc89c313842e8858701be007c00884c101760a3426184a9003202442c585bd11b5162e5ff858b12c516f64c8816f120616f483845d18b2a)))) (q (q (ReplayFast.packedGroup 6 0x80c2ea803b060a328c03181d70fa641348c9887b1a12179c67040fb808e323c0008cb701f60abc61981e7807e024401f8015022903ee0008203189232dc1a98359060a328c1718b0702aa31aa044c05929dd001623f91aa800301949148065008e0fcc00085c90b860be45f58c9280030004032820105f602241f981e7000a0b74023826101f62224443910b22b60f2427b82ed193113de02385e70e4613c48c58c8905db00b488381d681f717cc39f80fb0c3d098638981e6800b0b740238c83194232a40e185c90d4209842f69369000a016c4448c9f0bce32b43868cbc83cf00041f9808900ca080417d80470e7e079c64a8ca9079217cc02c920d209a1dcc443869b26d1079e00083f301120194023873f0bda0bb402c920d03ce4134001888707921a8479487730d92324a176c3f30bda0004044820100ca011c3a1854d0a761cfc6418ca1005a1a849b48889111a442c8f0887926de08ac130805718860bb460281d509ee329a176c0110402305c03283c901120d2c29d809518b63f6453e88ff151604cc82d8045031509860238c83005a17b4350920883cf17b4906904d110e1cfc9b480fb8d362282000c01104220fcc044806504020bec188804717ca2f545f88bd117760f240e285f30d4217249b484971112221c5f090db221641342458bc300ea146c05180950b220014000806303ae21e45e4836d0456172c5fc80fb03ce0984176825d235a0a4409e86c908122fb42d893bd1e7601245ee42ed97361d7434483b7246a205436e880881f70db400281c505da0a5438b862d0c5603ea2c8c04717a217cc9b488892216146c03a85c9244a18a228dc04717a21d0c2a6853b0e7e2efc01981d510f22fb411584f78d921644339448b84ca017c31443f3842633bc03282fb1a0a02242a1835318d6186ca7b8071092e301c6704089842608040238089191e328c1088c6b028e2fa428d802d1a120fa41198c48811308441f983030112108420d8bdc811302245f243f39a422fd42108cf886071d0439f948085f70f2435e8f1085f3011c2e485c5192d07dea8a8cea828f34846778be9082e338203bc02d07d1019603281f71a19019603284f717f9019603b814705f632bc0328ced0be2011c64d854306a600b420c8bcf0b42182469282f926e613c439182fd22e50be60238c9b0e861cfc41788332216223443c936904561a6c34e86731a3d051e0328ced09ee2ff420c8d2d028e32bc17c82dd18310be60328ced0832011c64d802d0be2172417c8c190e2a0c0c9b9915d22b10c0e1158617224610640238c9b005a17c42e483d103861cfc38a870d26e620bc419910b246a22340eb864526d20a9468f869b07e50be639f87131745051e100807680cb00443a1874100ca051c68686050bb616fc0078830828f019428d8d2d0c2e0c0c0a38cff08422ff48f79122828f01940238c9b0b92051c61f82f90fae224c28d8d2d19823494331847f0916304a331c6171806448a245c0471936172422c847d1a3e08dc32a4147808e326c2e480650a9a14ec5f785e11e46347c22c81471826123c11b81d50fae224c32a8cc11a49051e0328f2317de1684181847f19fe10840a343038a860d4c119917285f3011c64d80370e821cfc0eb808f054a46e469540658606019417c8e8318ad0be62a18353023645ca032ccff0606122c60984f717fa0c0c0238c9b19b6175401d851b1a5a01dc1008213195e34342fe866308b20be492e8c250d42019469246638a3634b403b8201195e17f41098d0d0606336c3a1873f0cc6117c68f82550cf2177c8914663808e326c2ea803b0e7e32e45d5925d04561a6c32686771a3d122e67f8cdb0a9a14ec051846109162a6227bc21100ed0c0e66d807703ee343420f821117f907de1098076828f06fc5fe407780ee330c0a3936d1a5a1cb441f8d2a828f330c39f8d0d0e62545c9f68d2a80ef07dc0a38ced115e01dc686850d2a2d01de0fb814719da184c03b835306b24484a5b8308828f07dc0a382051a19051e66180471936051c5fe802d083217241818c5726b21e6c885866303ad0c0e0fb83032a2d07de16e8cc3008e326c0a38bfd005a0d4c1ac8caf060e0c142e58ced1e6a1f7c885927f1a56198c28881d723b6172468640779986011c64d814717fa00b41a9835903ee0b7403b84f7195e0c1409f807919da3cd43ef910b24fe34ac8ed8663281a343227bc1f303ed01de1a98359060e01dc18441f79986051c5fe87430e82150c2a486b700f601dc6768c570e5234b428e82e709ee2e840fb951f083233342ed8d0c8e531d049da46b78d6e34b439485e719d91ca665785ff0d6e34b466180471936051c5fe802d0e822384695927f0fa64134266925118ae01c42888c250e5209943048d2491c31cfc9f646b7808e051c3a188e100e201e46128ced094612646928cff04321adc8ca48e19986011c64d814717fa00b4657805323261f8c8f08c5711b7055c04048858e820d4c1ac8307060a180c442483f8e821cfc2ec86fe8cc7011c64d873f054a0ac43818d2a828f20fc10a8d0d040632bc3318cc3008e326c1a9835924b630fc8a687d3209a377c62b9157001a010c66d841119da0f9c2878307028d20fe10a8d0d040632bc3318cc3008e326c1a58359002a0024037806b19da315c208887b19b61f7c128910b05a6) (q (ReplayFast.packedGroup 6 0x233c4cb493586220e044a88983126a4ae44cb495192a24ae44ed49af839a073c6388c7306c1260ea3c90669263260c95c89308f5f073c0e487ae934f06ac46e490f8656243a4bec2d329ca0b424a5c8d7135e0e542dd85b10e3e072c0e7894b06220c84185830702360d0c1d582df12fa269c0d5922f205a50024a5c94b13ce1d0c4a949b3835616e24a5c3951366252c83d89d2929706d44a549b386d24b224d8c71129d926be4d7831b11e526be1ca89b1245e228c4d749b1872a235c1b4881e92771c4c49d49ad835e48da4d1c8d1037624624cec295286d259e9df83b892c30da48b193a892572584495894492c325844b389a2933715cc4e049958362451a4c8c7650d3e160a4c4c41b24b9260649286f511dd25fe1d3837f211524ae49c81071255259e07f896692eb26f40da897492f323e40da88d692e71eec81a91a120c63b0a4b6c1cb039e415a48ec71912390ae637682b892cb0e544b1d00f20be19fa4b0c101020625824afc95f12c6394420e8e4892c7104c20b8e4a92bf34e469b840f1a75256e47c81ab11ad255e1b781b5284d253e0b6873f0716422a3edc5a90b761f6c0b685a9001e073400b81cf003a16441b0838b2375250e3ab83bc927f15642c0492382da248a494c3430609248e1d1837d2115247614a943a922b12bc88644b1896212d454f490f83de4472484c7131509240ea7f8a4914a2192c52948ff896a282205dc013001202ea180c3a70aee4dfca798bdf02de1cfc1bf8bdb0eda0f2c180895a91fb4e6c0cb48ed88d214c427448e7875a383231ec2270c79238680e829091b7194c39348a1875a0042442c6fd116920fe19293548f6f13a407b8f6a88db15741f0846c8f530c941b392c88ebb4f0c439472986fa15b413c8729031513ae37b84ea8eaf44ec2c04743872a06d4192922f203e16e224ac495092e1fe4462875e8e5f4d8400691568e5353cc3168bde8e4f0dac93983ba8e2f0da4a83416582ca1edc1dc470d8d1a44aa37ed3c310291bae1ca81b506ca159ca1340118aee383400881a28dbb06bc1c986c1a7ce065a35bc1af2a7119e61c287568cc70e543d646598dea0c84a6e465782464e3212bc02d00b21ea49064247848e095c1b0463380aa057c040462d812a01140084629a06e0d0c0c6461b8ad615dc1c5818b04f24d3c70681a3012a0042306c07521e91826024848707ea179e2f2875a8b3318cc04c8456802300442cc4239802208e22e5c011293116fe00894888b2300448fd451b8022494a099c011026513de00891d287e70044375435980223842181c0110cb10bee008934a85f3004432b42f580221bf2110c011044104660088118853700442df4025802200920fec41d277907de02b88da828f17cc02c802d028e48340fb831d010d07de2e4921d0f35051e02c85c9005a1f7c3f1910b23c2075c1918086821f09548d540fba1de16ac22b406580b2118c044400180ca000407d810f028e45b40fb823303ee0d4c1ac83050bce07f4181829b19f6106c66b429b8536106ca8d429b860654620fec1f706a60d6418285e72a0907de1ac8d210c2e07dc8f7804306a6455c18295050e821c842d09166828f043c07d8617000201940238147043207f439f8771051e1c9a0fec59318d2316c62e872f18fa0f9c6328497179e18246394147821e03ec30b8001008e0d2c2a183530a763f6430d94f726fe08640a39157031a002c0a5828301b1052e82d8a8a828f00f492b410f8406000417d82f9021e019407d81470536052c60f95048297011c1ac834b05a2150c1a994f718822c2c5e6814f1851051e023835906960b4482287410e7e45b438083030b82177c023854306a60fcc7ec937f03fa051c642872f1931051e29d854d0912051c65a8be519ba332c618805b1949051e0a38cb3198e2f840a58c2e828f051c5ec8bf8828f1cfc8bb9261092e051c17a8d1285f70be40878065000203ec82280470e820d2c2a183530e7e0d6410182fb05a64a048b694770dfe177c27b80730c360fca27bd0f307e63f64202d33f0a490fce0238c6518b22f346308c6918de00b486042fb800203ec08782f90e7e1c0c2a1835319623f649bf81fd2a090be603280fb208a080c8b68d2085eb1d0c306410f80ca03ec822827104de45b41018d210a860d4c30d810e85db157c96142e580860fba0a3c64d25f503ee07d80650d9e00043a1873f040a3c44442883f05124db40a382ed197e32ac6938d1705ca2a1c544864d14850bb641f804706b20d2c169873f22f10b8e93f805b056f057c9b142b38632455214dc0470536321464b82b318550a6e61c82b1056e30b20a3c5d70d8219ca07dc0470002019407d82190a860d4c14d8c9d17d20a6c0a382e3199e10748b68cee85c7072c6228cb71892055c02b8047191e00b42f28d0726c649fa14dc29b0a1e22ba14dccb7028e2fa414d82e2828f45b40a3429b808e0d2c1ac829b05da4a04169911a85db011c6478cb706960d6416882ec8537011c6478cb706960a6c07582eda70a30ca171cbe9189a31ac0af89fe84c30bd48ba926a81f7000407d8203008e323c65b8ca322ae003401f80431866333c64887d3209a09849b085111a12464c033840519c10986651835306b20b741838f350b96338207dc047191e000465b834b06a60d6462480fb054a0b4c1689281199e) (ReplayFast.packedGroup 6 0x4984351853d0151031e0328ef9006e10ec2a94065885200de01592811e361cc415a8edf052e3b7c1088d6100b217cc063802b009a31ec63e8f23254e02a4032803708fe11bc23d80ef01d637242908e7d03aa037477c830d0fa5031e0158c7b18fa08446b0841908423be478280371e4603bc237847b0a4101966b080590be600b401592811e36171478286a3221100de026911b1e460444162847f08f60632015c0371dbe00ac78689bd00ca031c77c80371dbe00ac7868e3b23de35848f28419237a46a47654065818e3be403280371dbe00ac7868e3b081a110c21d8d611e0a46f43cd91e1221622348a687311d96125c78d8f1f1e2e1af419f85c30152093c7a4433f8c3e1abc35180a8818f10a406382b5a3ca3b2a0f4c2331cf9031e01b8edf00563c3406389bf1ac1031e03280371dbe00ac78681e91d9e031c0a341e988524112032c0371dbe00ac7868e3b0be217cc2f68ef91d9e3c5c21481ff17ce22bc10182711d9639f42788d611282453402b814f01c60b74625403780563c3421382971c760824765842b0422358402c8065001600240248dc9006e3c6c04787d30fb241348f081e9252e097406c8dfc806f01940248dc904123b2c21582111ac20164935802b1e1a172471d80370f364784885888d10f2075430f822b01521a6c7a48f1e80cb0824765802b1e1a10ac1088d6100b231e40328dc9056a3c6c2f28831085210ec77c8f05092e126419f926a856b016471d808f25321f6211ad1251e3d01961048ecb00563c3421582111ac201642e48e3b00ca3c6c04787d32216413444481e90c3e097434d8f1f0792513405486a31e0a164c15a406580563c342f283f5106211fc2148f051df2019411a442b84123b2c06383f184223582063c40d00563c340f180590832108477c8f05018e002c004804926ba37241f887d3209a07a412e80d90a110fc60ea80cb0151031e61080a9018e08dc0c18dc8818f3084054802b1e1a38ec01b81e310f21f4c3eb904d112607a412e842b1e2e142432a80c708b216841f8442b8d7e182c34985a31061109e2f9829784023b3a11ac4991bf9074e8228ece833b03640ce949c818f109c16d402b8056021e10a8d60805738ec04381d31e0a37f401580550426081476f8ecf052e02040638e7d1e82126477c41d3a512084c6e48edf006208546b08297041a081476582af1d9e37f402a92891b9202043cd8799221641340e981d703aa08ac2cb80a903d24dd42844087846a021c765844123c9021e04382051d9d021e2158ef924ce021c782442b8bb6021c7829289087a372421580a903aa1f4c82684cd04ba4a12215c43d221d08d62ed8009088220c2043c0651e1a08546b082131dbe021c20684171df222ac07386d70a1e13c478b8e3b28e639f2043c0651e1a08546b082131dbe0a5c0168059010e1e6c3cc910b209a49fc78d845d1c764a042158ef91e7a133404a823488bb019478682131dbe08546b0802d00b20a5c043879b22160abc0eb85970b9e227c054825d0d8a2bec77c849713750a5e0ae86d71c7508d612e84971b923c5c06e92270151019603289c11ac101960328dc9012a0a5c05486a30b92031463c802d08423ca48f38889110e0974885904d10f2075c11a822f08ba125c77c8075235d01960628c791382358402c8421273201924e0c2111dbe26fe8f789bd8e623c6a4ddd2271e2d26be00490f49353156437a88a92175268e1c594a28a43154412285870a410b9e07182e702a204ba4cbc32112951f7625a8584848f011c123417b8ac205ea32ac5c30ca9186e20d89d88a7f0c54a7040ad8a7e02b22d3c94f0c3516660da93a888f30e8c2d3446388f21662219c4330fb908ee1b6823a83030dcc0c0425f84ca097a19fc05908c50ce619c833e932b0dfc966497f82ce41722e5c3830b9525e60d9947492eb0e7c81f40ad8a9602b24a8c39926bd252ea948580837323e446b80210372246249ac9a311f1248e2db85b123391a464918691126a25e44684935923e248c47c8691210e235a491c69111ae247c49a88dd124624640d694210742252c4a889538cfa44a24a8c37f135e1a0c14188e89297247c2db85b10b760e941d1919d11d223cc39090b092471a4446b88d10eda24d446e837f0e7e07340e781a9272231fc97b88f28d23247c39f85b70b6216ec4a7894b12460e9447988e90d221a0c4a889190eda1c847364951926a23744a783a511d21cfc49188f31a2a232c3e6899511a1252e47c891f129623744a788d1035e0c949c888f3075223a434bc69725c1252e47c90c30716253c48f85b70b6216ec1d683ab11d223cc34886830e420c6c3898f93289a4eb41984945a03a241249dc2cb066124e61c29082926b05bc39f897e92631874851492b89361d923d7c8dd123206cc47c465992e6205a010c8d7001e00844a581110f5e24ac4c085a90b761bfc71c81b51276254c49c85670cb11ebe4a588d713760c444ba87af036a24ec97689448f5f235c4ba894b13760c442d485bb0dfe008400781110f5e073c0e482d90a3e20c449a8931072a41ea498c56712a213044989295284652fa498c393071e24c499f89a892eb26ec18888d70762254c1ca8975132d26ee2d4800f004216ec0e48111249d269e1d593c8932f25844f0493b836a269c99f893a93070e348454951938a))) (q (ReplayFast.packedGroup 6 0x16a4144867311c619342d485bb0e022604806410f851e043c14288e8821f015449288f906d62344192888481cf157c48540d5924a23bc4c0832120ed031e43788ee810f156439340558d220a14147828b11c6021c46e88e9003a01543b48ba512b60f6202ac691050a23a414788f90516238c04288f3010e23741c881cb0f5e4fa440a902f205650045a6811b0e120154185408791f223a404288f30756253c1d588f911d20e4400e91350d1a15dc48c8935284244a2042c36706362212032d28b169901563d7831100aa1a4447c88dd050a23a4066942480ab249447c891911ba0dac2ac8706806f15bc3ad402b806e3c340158eed00aa107c6b080d500ca3b7c02a840d00563bb401b8f0d08223be4042841f1ac201bc8228ecf24b638ec8a687d3209a49440f44065806e3c340158eed00aa107c1f8405580563bb401b8f0d010e3584017810f1e0a039c76f80550f36436c61a8c471bca11640548dc91e3e095436486770e9e26f202ac0370056021c02a810f089a3c147768d61005e3c349b78dfd00ea019402c8ecf0c26031a073c02b010e3bb46b0802f03fa491c0438d61006e00ac08781fd033a3c14776802f1e1a42b435180a91e3e01943cd90db0292039c0a340658056021c77680651ac1043e0438d61021e3be40158eed006e3c342f881851046456c9b984f121b6222402a90ad024e12f42914185806e3c340438d6100563bb40178c3508b2043c77c85f10b8e049c30f888722b64dcc27881850a45049e34d929d1e3d043e2178054818f015c875850f1cf9021e0158eed006e3c342e380870152049c78286a308be031c4c4803b01a9031e01b8f0d0be6043a043c055010e031c78b86b300aa10dc77c8499231237f2063c02b1dda082c76580371e1a17b406381271e0a045c6e491df093637f2093c44900a9031e01b8f0d00aa1a84043c4491e09015602a8f1f0b2614a2042c037010a3c3202ac0551e3d02162f981d280ab021c6b0802b1dda00dc786802f010a436c61a8f0508c2372470180a9018e11640a485c700aa3c5c2f6861f111a47849b78dfd01ce201c76540e7a21600ac77680371e1a171c0eb86f71e361d3c093405580563bb40438d61005e021486d80371e1a3c1470180a9018e08d477c85c701ce1abc6fe8f1b00aa1cc476f819d2211031e01b8f0d00563bb40438d61005e021486d8c3508b2052488585c70d36031c78284610d42380c6e48f1701523c7c12a86310d5e19d478d85e30dee075c76540c7810e358404280371e1a00ac776802f21b630d422c80c6846b00dc786802b1dda021c6b0802f010a436c61a84590be208d4856869b095e3c142628f1e846b17c4443915b26e613c4292422f848202f20fec059052d02160428f1e833b00dc2138f0c810b22243cd802b1dda00dc78685c7010a187c2f885ed1df23c5c35e81fc810b1e6c01b8f0d0d36021477c81fd1e2e1a840ce41fd80563bb40438d61005e00dc78680e71bfa4dbc0ced1251e0902163cd802b1dda021c6b0802f00b602120c2c5931e3d049e86d910b17e6337c22c822b23e5021e043810f84063b3a043c08701ab082c7654087806e3c340438ef901aa1f7c1088edf1bbe07a206ac0871df201bc0158eed007600dc78685c718f631f486d910b186a096443c81d708b208ac06a8887209a043c09380a90cee4e8c204819d1e0a37946e4803d017a02fc04c9317030a09120cec1e308660b6c6fe805f03f9049e08780371e1a00ac776803b221621e486d8c350c9e2a7a087c0371e1a00ac776803b221621e411590db186a049c054810f0ca62a82093c69b006e3c342f9802b1dda171c35986cb1e2e3c14093848b1b92477c6fe410f88b200dc786802b1dda02a470184651e0a372436992d7017d0356152822b08b200dc78685f300563bb4856869b0c9e1bdc05492bb1e35021e0158eed007600dc78685c704223b7c043882f106a442c3f281d7062e3cd2043d18b09e200dc786802b1dda084476f803b0be6021c3ef904d21b6221c61a8ec5215a116478280c78d36131a043c0371e1a3cd46ef82dd0e5e39f201bc087006e084c76f408b88a2157426e925e806f00dc1068eca80e301c40ce80d4806f0814767805900563bb40178c790baa00dc6528e3b018e1e6c3cc90db221641348ad8bf304b2337c0eb927f0aba08ac15382ad021e3c1404592671df2133479a918b043a0b842688451101d022e78d85d9045600ac7768bf308b209648ad904d040a3b3c2ea81c5079e31e46fe81fd011602a4203822f0c8e3724a0291031df217fc266918b10fe098c26888110dbd07f67678f170a1249d2087c02b1dda2fcc22c82051d9e0164017826103fa372405480450f02043c78b926f1bf9031e1028ecf00b200ac776803700cb00bc042403780563bb4206841d1e0a1b4411a402b806e3c340158086806f00dc01584431ac100ae01580650dae3c32032c0c700ca3b3a06ec8910221031e06380dd028f082476540dd81ba1e64826834904ba4784446879b2216031c2f98037081a00b443c936904561a6c78f83c90521037601b840d01ba022476540dd8412031e01b840d00563b7c0a38ecb01ba031c6e4824d268e26f206ec02b0f3241346ef87311cfa3c6c07582c1268e407430a40c780b21034935406580ca3be401b80c71e2e07fc765843b1e0a) (q (ReplayFast.packedGroup 6 0x109e1e783d5201e1be48b543c5881224020f2c1e5078a24342cb845909da248446983b1079e06bc46f84c5064a4cfc4938769262e197c5eb893b1ee90f162e2891283cb07941e283950b2e0f3c1ea8427131a24cc4c290b70ed2178c192855d12f625641b38bd707721bb4a45453387da059c2f2875489db18b446c4427881214940f28597079e0f4499f84271dde3b8c3b4850d021e2a1a213c56b0b2e116420483ed02ce16942d085e50e421d5401587690e262a1a0f2c3c508b20ec420483cf07a21494213898f12aa1964192933f136a1c4c01581e51dc63b54a438330884f102429283c5072a11642b1836b098a26144a383250772205c81a92d5266e42ec4cc86ed134a25fc1e783d1267e3b8c0f2810f1355109691c84e8878b05ac1ca8597079e0f541e98425078a15b436f880d102a214c4a384e901ee062c1b183ba878b0f142b2855d12d10f16212816b07aa0f4c40683c5102a214c4628b4d079e0f544a3892d09ce1cb42dc442582d60f541e98425084e1594299442782d60e542cb83d507a625c44b4855d084e0c944068659102a42dc1dc836712b91096204816b072a165c1e783d507a20f4c36286df101a0f142768815106e214c462867f169a26944d084e709d21cac0a784248dbf116420483cf0aba158c4ee89e30ed24b5c0b38eee8d8b10240b5859708b20f3c1ea83d30d8a2054817880d228e15742b189ab13ba278c192876925ae059c1958f748d8b0e542cb86c50aba158c4ee89e3064a42dc1dc836713311b160b583950b2e0f541e9880d078a22cc4628b4d0d8a2774192845d0772278c1b390b713311b161e983d502d62034429856d079e1eda35fc04300de024235ec63f0dda268a2cbc3950b2d1abe25b89008b2f0f441e984af0b2e40f2354c4af09491a464d783ee8cb319644bb4673836a258232cc9e30bc62552323c56d070e1f04007818a8b8b0e5430a44098b8a147c20483950c2a27544a685e3879e0f542f1462d879e0f5448688d30bc7158408093f50b31102628f85e30812237c493891311b2169c1c6861587aa0f4438893eb245d154e3fc85528a6714cc2c845e38b8a172e262890c8b8b23ec2f185bb124e172c2e2890c8bdb12bc79745e38812237a2e5c40911be23ec15a88d88b8b159c1e783d51d121bcc8b545c38aee15b42ca45bf90be214a2ddc51f060116de31f89a28b631a0479745a9a822165e34088488b230c942dc44ed82d60f541e984ec8aa72314917451b864a146a290c68125d1146e1b593548a130c9483d44fb8de642fa27bc80d27b913b63e7819689bb192c9cf44c5879e0f54379855f22d6166a22ec36b266e1cb49aa44098a3e102422e894c8917157c213445d87aa0f44388843d09f1102628f8913081210f686788c7256910ae379855f09cd109e1e783d507a61bcc6b5886688130f541e8812309f5101e1bc918687e713b429584ee84af0bbc12b43f184c2069a1e6c3cd1f6e104c7eb43cd883e10647d243c788de220488d43c587a60f543fc43c38cb608d21e0c8bd10b653ea1d9c6a9213e4bf21a4c56b0eb50cfe2bb813303450cee1b383b6861b156442642318e8a0a9437a87031db905fe19d823102fd0c0e1c5949285f70d9ca5642f9870e063217ac34d211d021e40e885b102a40ac1ca85591322021a170c87711750b7e16f82e1158e041c59142e181fe040c5a242df967a2c2c0808b96801f003c31642c5801e2282008c00f00210ad600787288473003c11c42ad801e20b2153c00f0b950a6e00785be852f003c28d4133801e04ca131c00f09ed098600783f284bf003c1814259801e0bea127c00f05f1093600782f48233003c08c4235801e0a6a012c00f004907f60d894e683d3018c90f41d38d1a47e20e7c56f285907361cf9040839708741c8933a8393126c6ff41b9a28e40c480b419d896a156444c4185843a09a20a3c0a724e21982093cd31046e36d2032d02b205e01940cb410f8e2600aa073c711005503562cd80c7879a22ca02ace292569008618b9050802f192c2b183950e4d003e087800f002e23e41e083c5028d005e0078311021e01541ca891f124a0dac1d883b7102e207481a885b002e235c0dc80210ace0efc48c4017924a0dac8308905203a238c32680e72895003e087891f00aa24940e4812711f20dac007801701aa23bc1ca80c707761934325881711c624144b9901d11ad03560e781c905a61bb4485801d8abe523200bc2df037205b447c85a90b7623bc3808981002e0c8465f8982802f23bc49280d528a2158c4a288e2801f043c48f8055124a049c47c85b70b52003c0e68017003a0d0c1a581850ce6238c148864d033a164447781cb03a623cc1c7886e83a723bc47c892512da21bc1d987db13023e3a0e5c1cd069600741a18017001e01540878127030a06742c888ef123e2494471864d0b5216dc33988f91db20c7c468419d923e2494471864d0b5216dc33988f9037200843bd8f14830b0154492812711f20dac0e4827d070e0e0447488d7037223bc32c9118824f043c09383c70786051e48f8055124a16dc2d885a905060a24474867311c6193404192a32115049e087891f00aa24942db85b10b52072c2dd812706f20f2c49183a3074e0e9447988dd288223a4341816b1eda38bc7ca825f06ea0a244714127821e247c02a89250b6e) (ReplayFast.packedGroup 6 0x508450f876b1522160443e87950b2228120d6cab9143e04142bd877507aa21cc43a902b0f7640d4451938f191641f454180f70dda06b2082c1050f022ae42428aa528420f4c55b8bc710e640ac68a8a610f1a09fc54843d3820a0f4c3d7c28114c10f4e3c08ab9020a121455284ad073e1e0455c8105155a199c2428aa52842287c2c1887310ea40ac3dd8763283a29cc3898a8307a652cc5484785895a1a34a4f4781a8421e0455b877b14c21e14548878d896a1a04a4f478584fe04123c0c785051a04160828a91072a293450f8373284244f23acc87d0f2a50d2082ca4d020a1e0455c837f0eb218fca6b8ab72842536a082ca4d020a287a3c0c77b14c21e0455b82870f0b537c5484781896a53e23bdd4210ba11d3680e8aa48e5f192ca9f4087810e0f6453042eb874205ac817902b05d62022393c37905322d1c32c46db85320cac979442b86d62b5216cc7131505041655280bf2a4d03a6a00810527fd021e0438283152229cc1b282850e51021e1d080e902da0e0c0438ab50ada28142158ab90e7e4e4454183a905323d0c9108361149a086c11286511522225c1928367102a205ca12908511fa40ac86a80c50cfa046c3b18709212207ec0fc829b049a0a5c31f82d903a2503a328c76d282510ae50283a108562a449e2836b0566205454183a9053218bc188907b155910ae502827f050e293455b83750c9a2ab42af874d116640d48178659228e2a0a043c0e902da021c55c873f0db62adc2158a910ca229347a1901d15062a945e3887310fa25bca65465188562a441d0865127d110ae21587218aaa2ab236dc08715721cfc0b683a1050e2a4432883bd27d20c6c5268f431505194640e885b29f62ab2043c651156e1b6c548808727891b6e13f8a4d0b9a22cc81a902f0cb22a0c8a38a048ca30e841438a912a6a4f1440a902f205624ac9ff40e9943e1cbc52683730ef62ad40748ab90ca22adc36d902315211b6e1c283a50eda1c841e5465181d22ae41c2872f149a0e84143876926121e02074c72f149a0a9448880e915220a1c9808ab681d3007c2b38373074205ac9f48727217e2054328864502fe40bc815880928021d8c3b280e905d61b6c2fa87848ef7287c3bd878d156d10ae1d0934129061eb42158a828f3752145e3478d8ab64df23c0caa520f22a423bdca1f0ab61cbc5268373050e1c1c548472f84fe2a441b482810e53408c55b4721865228149c88a828dbf0dc494f8371206a3b1c55646c5869e18ba082c01f0dea0174a0d907d250622f407181050f2604bc24991610f6119663e388c5169a5004215c70902360d021eac5670b010f4e14c832906f20e8c39f8bdb156a2ab4a7d887310ea40ac31787bb146e19848418a4d043e298468a828d156d0f3e1d18329004506b616a8a72803f10ac1e7855b003e0f541e981691d09007e00f842b07aa0f4c1e79349118a228c0d681b7127a4cfc4a641ad879e10ac0d688de8c5b06d42c8429d89ae0a72304c0ff064641b22f1c3a70af2182490241a78af209640d34065a7d2019440a45cb87161b7c4c58659133513a605880b50049109e04c8258884708740e643cf803e236421583cf11a6244c21185590bc6237c2bc83a7240a068c4868135084e23c42e580f7021a13a41308853278623aa2e5c579074e4dfc486842711e2098c48385590b95108e21181bb11f5108e2118ce913710f3e00f8913085623641e789270c2a237c30a86c50c5a535c49084b50e035344957462d8c2a1b1448385570c591b1646f81b111a50f3e493842b0d8a03dc47d83cf0376234a36fc04d25024a9c4d146c5a62e23621e7c90d079e0f542aa8c7729f51abe1b588848cbf1c4c0f2c95110020792274c3cf07aa157c2744659890e268a1e2c3650dee0f141dc462d87aa0f4c0b58e848c2b15e490283a721864c5c304c00f0345178e1ea83d302d606c474240f589b204d408580f48b9712b41e783d30afa41fc43a88e5107a0e1c98384688b8b0eb4130819e884f157c213406583de01922cbc5590f1a42ea253c6ed0cf5007e278801f0a450f4638883d089170e2c2b986091336013416083f50bc2268a215c01f1235108ea7d887510aa10aa204c21d094d007e00f84090a490f46191873683cb231c5a6401f803e07942b28169079e0f541e9890d0846234a0f2c01f03ca0f3c1ea8907121a234c2b0810109d221743e183d111be06a459f8351124e2394212c76d09090f46486801f11a604040ba81e5079e0f44a79933f0a1e144409a88f50e263e8c8c28e5688470404212401f8846007c25481e50aea241c46c890d0ad20ad42ca88df0eda05ac24589268847007c25481e50aea102446c86af0ada20ac490401f884623640f283cf07aa0f4c2b6852723ea028c07b890d0aba11a400f84e88847171442c883911b2241c0f2856d0aea10241e783d11202108c30e85971241171646c890d03ca15b48fa80f7079e0f5427483f30abe1bb49a989268b5315d42cbc76f09821652215c3cf07aa10aa276d10f18061d520f2c8fb03ca13b21e2c84b07e507961e285970b96079449085a90ed2249a2d4c4c10ada16542ba95230b8a27a20f2c56d02da079420483cf07a2272c4e783950c2a1da439f90c3262e4b5c4e484630ea215d42a885011f49165e25983d107a616a2262c3870f8202bc0c580b30589)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3440d98a351452407451982a3895a1ddc7c840d1814240745178a59073a033442c40a182de15e499f878b070e407405083ad043e40dc0d180d10f5e0964059937b030e0be4025853b04b60d841408639054502863c580a10af218541d381a3026a48142bd886910ce1d32434c3a726fe0364936800b022a53f2433c579074e068c09a937f02de4dec110926d219653f429d92448e9b47c49ca40a18f1640741cb81bb13ee28042ab874d267e27ec1c38579206e06841a781350276280c0508025269e02cc9bd8a0b030e27e437c80f7052a0c4c90a474d872240743a68a00872f27f443380c514b24cfc53d8397203a2162433d33f14f615e481b81a1069e2a3c0508259269e4dec54b885d14d5028605780a10a720be242ec3151339216652c87291519214ea4a8a57150e29fc428cd1509724c7a3c5c2892699167e3c5859e909b005400481149097053c72340ed803603b487348498d022cd241cc395212920de3b48dca905b0c948cc859890571bdc39e4359a12207ec1ac482583de0c3a408c3ad0b4d0f1618f810307891b9e3658f0689b702cc0124007a396001a079c6e701e6136a407c48521d1202637b810328a51c9617f86e90e490ece30e83b2900f16947a347e589824a823eec34324d911a61f0846889d313a486647838f061ec23edc5590b06434c96a44c58e82447a1ebc56d0989007e00f83d683db007c0f64007803e001a3bec01f0ef91ec600f88688f0f007c91a459f803e167a3c1c01f0f0d1d7e00f87828eab031408d917c8e4f0e1c3db4143904a050a36fd29b1e46230a322c5931ddd17ee1c187b6847b1a2c3af85fb094906b619189a8833b0ca439340118c8a06742918301152208f485b8ab70712004450281b5143e4c5c2d393ab0f6e0eb454187231276298418c87130d0606b211ec23d0a450f56389831b262108f6322819d06022a440088a05036a287c3e390430b4d06b634a8f92833b08f40ce83d50ee5067611e8a910022067450f81b5140906761ea8ab7047a2a4455c81ad156a0dac0ce8645070e15b43e085c3203a062c05980af09522a9416291370d0629821eac28b033906b60d6823d8512067655c819d152229340d68ab5047a281216cc55f130d08f61ca864506ea00440da8325143e0b6436f8a72835b1d54548419d949a2ae4322823d156e06745ef82b5018a287c83388b30fda06140d6419d949a2ae411e8ab70c9a0dd40ce8ab4847b2ae43228a4d06ea0a1c530821d0a460ad41ea8a1f154a194c053823d0fd622ec9cf419d8d020672322ca37002228140d781a903622a4450f8ab50c8a2ae43b687db0f622a0a3edc76d06fa0aaa322ca37002228140d78a910c8a2a0c0a2872302420c743898ec107923a42322ca37140a1f6c55b801103622ad40d78a910352287c29380a30c8a29cc3ee828914991f761b8864d0fd206b2322ca37140a1f6c55b8011035e2a440d88ab50352287c68c8aad0abe1bcc32288b320562d343848341297211e2322d4c30c8a1d1a3edc011035e2a44143828d14c229343e7c0cd0f971a3421147c78aee471c29247b78ada09e40c58045067d0b662b683831ed609e4556810d10ca0b6419fc3ab067e025470647b1828a048439192e68f5f4c5c00790c28eab00440dd8a048e9b0314394c68d095a3ee2390c57326ad1bc62289145019a1a343e544eb820613aa322ca4d0c961d321adc3250ce504161c081d9053225f2043d46d117900460438a37020a2ad4008830115220d6c50f85a707560eb45418a610c8a2adc68a88cd0f2a405c5024645810e28dc0828ab500220d6c50f85a7075a29841808a91216e1e04526435b940a021c51b8105156a00441808a9106d20d6c55b8325211110ae1ca90211a290d6e5028011020a2ad485b8a4d0ed2021c51b830115220da41ca856b0b220c9440c8bc5210a1e3c552867d098219943aa86d50dda538a008cab9010e28dc0828ab50856287c15a8a9106d615b4502835b149a0e1c3e0818b016602bc162801114c20eac54184bf86320b0a1adca05010e28dc0828ab50856287c15a8a910aee1e0453088e706b603440438a37020a2ad42158a1f0ada0a9c53982b515220e5455c8963155910ae55c84bf15220ddc394842b149a28143d7842b149a1bac539838106ee3e4434688c5210a0c4418c8b4705322a0a215ca05003e159c1ca837702d22444375842b0b220c9440a8967252a1c5c84286f10dde19140bf80f90d164f5225fcab9020a2ad425f872104fe2982390c087146e0e9c1468ab70d0215dc5ef837704ba3e4434a926d226a231478c809d206a4e7c830863f154a15a42c9848e897f2ae45268087146e041455a88cf154a0f5455b9067117a1e4c5028b3f15590f562b484c110a10f4e19294aa820b0f4c5488105156e0f5440e885b0fb90f4e0828ab70e421a0425a83d322550416390810485871a348424105897e04143db82c30f622a423dbc721020a12fc1618a91149a0e541b38105097e0b0c5488a05064a252a3c0c39506ce4d0a161c087146e1dac16144bf957215640828781149a12fc548878d156e1ec63d787850e9912fe3c08a4d0ab2041480e8aa5270221cc815828d156e12fc607478186ea2ab41e08ec687ab0ef41928a04820b50840828ab70d021e3425a912b15220f4e1cf81ad85062982082c1ad020a) (ReplayFast.packedGroup 6 0x1ddc47cc781149123d63bb857f003e23d42ab88f90afe23ee3bb83d291f30bec57248f58afe1ddc3c2488987224fa23c2c5570f090ed61b483b48aff2a342ab87770afe21cc815933f111123ce0808b9291e32be458d877711df155c386c39f0e1923ae1b388b48eef51c43bb81bb267e15e44fb89fb14020c6c1c887130e523e4406288c7119a068440087950236425a3bbc8eb267e1ddc0d88b4f16be155c44cc39f0d1a551a3bbcb1b15f21ddc56b488991122262475ca7b151a155c06f48e98e262c42473c8a315d12396389947a91c7198451f48df895a2a3246ec573269e0634a02809091b30f6450848d794ce033451e48d3a60a28f2468c3a32a39095e2fe82569097369c757814f1cc51dfe4258e928ea71cac7fc44c58746131232ec7530cba1dfa442c6f716d5135e26b8482901f169485743c18512007a1dfcb4d15a50dee1ff81f300f908fe00d800d287a069a0cad3ef074e15e40b781a304720274285418f8b42383a0bcc17121f902be05d9376814315642ab8b8e810f011c1bd823f02f1007e0ca818f003e028450b8a8f010e121454b83c11d11021e0c78087050202ba043c195031e007c050857b142e2a3c54a84b5010e203c54b419591a2063c00f80a12842174452c418f91a6221424283bf032a02846408c7f1e86007ca10818e910b0654140888491a70654468c28129a90656145801f2842028444294d5090a063c99f819511a21602258c57b096250e2468c87d20de08b2442c0a10af621fe3bc857b099217fc78345e587da17944bf47598ade0a6a1dfc01f01420efc5358a17151e2214a0e43bf8142007c43f8759284202841df94fb06ca2ac419082810586297a450c321113f0e544a5487f803e29c4050942129f621cc815878d1f2221fa442c7bb10ea53ea043c0871d1121fe52a828114ed214e0219058906b3fb434e8ff28f47286454d941d14d91b9e50b941d14d519c633886e70822264a373cef3083e355a338cee31dce10646aa466398da287450180ff14e117fe25a84ad155117be81a80b28947451452c40b7816e19bc24643fda8d627f21f8c32528c90be60668a5e859f0e1c0c54221825a268a039c13f026e0092038cba7172a1bcc5c9401fa03a52541f88071014215ec2c0887d0f2a007c039822110fe227ca4a85d080e71c4c331401f80e215ec437807307e2028480e94950cc61c242b9838703160be408582cb059e028c26d8053003e04fc0f9830a803f198c389858110ea20f41ca91290bea28b453f89fb265a520c34380c30e160c94064811d003e3b0a039c3f101424074a4a858110fa1e5433180730e264cfc110d43514d101ce1f8901d00e21cfc07a94950142198c384838702da4d041fe82a9075604f47a19083115e4fbc039822087fb525453f8a810f1a0a8c543828114ad0fc61f8901d151a155c03880a10af64d0453d887f015d0fc680e8a8d0aae01c439f816d01424d0453d8f43015d0e5e8238a7a84bf0f6453341df895a2802044c4db05f101c60448071203a02845db818f0552160443a9035016621cc81592fd0af61dd40ca81df085e126c78341df9df6128c97e418fa68229eca6f8a8880e315ec294901d176e0284038858110e621f4815879504fa02bc7c8889e80e301c421784350852028480e8bb7018a065403a857b0eea03d426d818f07560eb442988a11dde3c3c7838dcb0d3617bc08b418f80e210dc214818f03be0434028418f814240745db80c5032a03d4038842f086a143c1fe857900ea15ec3ba838702da0fc41109191072e063c29d908310a602bc12f839512a61b521cbc0a1203a2edc062819501ea01c42bc850f07e214343388853065649f20cac58110e621d4817903527fe02ce51a8a2f0b3628f2038c071011315ec29440718af61dd40388088815f2a3c54682a314b1022638186e680e3031480e949500e2065405980af081a15ec3ba8387014213c4044818b072e14dc29a93d8832b028408d888703290e5e05088a10e9a0e5a044c00f052e3bec73f806900e6358c76885ff2316346c41a8ee10f460b240448ecc80e301c4381857b0eea1b9e0508187a2f23c72038c387030e4074a4a80c501420be429b853500e20e5c384851d023606560ca8a2f29be28f21cbc58110e642e41d08663145d01c617c85350a6e15ec3ba80a11df64cc4085810d203a52541c3816d267e09844298397072a2214894807111a2125c37348d186aa40ea457c299061d214ea4a88a10e26214a450c663299a296244fd43514a91c6e38e871b199919fe1ca867e8ce304341c3816d00ea0ff41109191057e097c12d4223844619c215fc047057d22663b2868d11462df2446cd9d0c3654bc7cd4889873e531a443c0af110d0fc61d683f0879b0f344e8488781660962442c51d0e12198a440c01b09b21dfa26dc0af09b521fe1c3816d043e0ea426282810ef22f5c96b866d0e0921e603791fc90df2f5c4d186670ef121a6048915700d206823a6c579075a40dc0d1813504c103461868a14814302842bd80d105124ca2068c0a101a209fca3840d181a2407405087af10a20a343a681b11412280c25c913925c621ca3a6d01d0f5e155c3a64867863a414242cca3b03622822428ca29036227da3d7ca01036228ca3c5c94915111dde1ce80cd0e511d364288a3a8d7b1af479840d18142)) (q (ReplayFast.packedGroup 6 0x27dc97088c5206a1d1c3798a028f17186430e83fa8f0b0e4446d4017802e2cb459793f91635005e5048a0b002e27f23b5d04b11651d6e3408b3887330e6429581fc8e53426498188ca8e2b12d434084e087330e6438a888a84932c4c09282488e17231c86790688d4f049438c90688cc3200c83445ff86564e0a2e6c125024628b22dbc32314d5160e37b942a897308943c144ad85320cac0ec82d127c22fda22eca450cc2285a1e9d1b1285e04521cbc57b0a450dee2bd82eb800e148a124c719256d08861248220835b1c440d6417fa69e46c498b405d8e46039a003c05d000e280206fc395289e0dac86482eb02fe4e7a003c05d06f6001c19283c10376037c1b38b75072e4d0206fc1bb2a16205481588a314fd001e003857b0f4a0dec0dd93310782037c0b6805d07a615cc1c590c3239e52a411287ae87a706eca6f8aaa872f15545bd40df80ba286c02e837b01be1a9a1bdc7a500ba2a3217dc367107d077e1f290d30b9903a683e88b3205e03a206fc1b7143501761cb81df06f60e5c02e8579000e0eb481b80c5267e11444fd8a090d020e6c797405d86f615e400380df267e0f041cb83ad206e0bec181805c85f715ec1438dee81bf155c06f82fb01be11741e083970aae23945744397895a0f4c1cb442d86ce0d945204397895a0dec00383970e9a4cfc1e0842d269e155c25c907f0f162aca216c1b70aae1b921cbc70b0bfe0dec38587290b6e18542ab8a950b0621cc8158845072e10b415445b78e521c2c1bd8557000e16dc3d28a170f362a522dbc73f07822944522858310e621d481587bb0b6e1d6c8238a428eb705bc154813d080e09dc4b547298e1615ec3b890e88e1712b406fc55708ba0dec38580070e52185406f8a7a8e530f042ab858310ea40d414380df12091c2e1e0845d000e155c14388fc8dcb037c50a45b7941e321c52044b981be290a22ed33f06f70dec25c89f286f716dc22e837b09720f044fa81311412430c32780a30eb516de22e84b9078227d45048729141511761bd8785000d0dee22e84b906f612e422e85570b0621cc81592af1411117625c870b08ba0f0400381df0742155c2c1912b0dca1f1433e80c50b6e1ec4439902f2802046c43e879520561c243b5953b11d11ec61c58573239e089486194a902da1cfc3d7c7831c151daea1488e68b6f21f43ca88750f7627d4330953b158911761e0855703be0e842c186e5120221d443e90350f2a1174a9d8af489731dac3d7885903620f04513864f097204c42ab907f0afa28f443a90c3107a16da10cc1ef043110b6340842c8f5f1dac2bd887f0f4b0a0c0034785850e51c23c1c3a9230d1dde50680a7144d1dae14280068e170a1c00344c986ce2d2a216c0c508590f763d290ba800f0f7426480070f5e280499f81b7143629fc30a8aab20722a8a35fc0cd03990f761ee870b0992001c42889f70d7e0f043868a3f0c2a41fc533475ba55e204c6884729a56617322dbc0a31a210f7600385b707b91a1610e839d08a21a143fa43dd8e521c2c26483c113ea0f7442c4729800e16dc26481b10e160f0442c83dd144d05e698b873f06fa05b41d1840702f2382a1eec4b907b91c360db8a108e170a3c003405d941627ec02e89f48d7f12e4532467f82420c7436045d1873e5112264c4c914ba001c26485d10ab62edc50d861507b228ca333c8330f611326256866711de13243ed8a668ccf23bc1e08a3e8b6f481406285b68beb17d422b463b95e64b5459c46098c96193c57a416186460582264c4ad0af6132430492d72222132478346098782155c2c188750f7623bc4718a108bfb1a0453244c98af6001c3b584c90d2a16143ae8eeb14c917d631d836086f712e4504408d811a0dea2dbc39f0e5115fe1cd91a289ab0c9440441ed836a20b20dcc1af0371018e03181ec885b12b488642cd86de182215fc2cd057d0f4e0dd83d2880f0e8c20343e5836224fa08ec39b02390f8e0dd867e876b0f0400842e7885a1afa11dc3a9121d02b62a480ac83db17f40f6411d824a2472064c3890cce1d6a061c6ed0b6e08ea00fc3251285001e00f8007018606ec50040c3803e0f0400388f914b9028618c83b480bb36cc96a400791be001a00fc4ad000f1ddc1f280c9000e15fc050805d01860e4c00f94df11ea2dc2061cb5116aa1f6c00f8b4880bb2c1489f8ad2800f001c47d80c8800f001c064811d072605ac1f2877715fa24dc2ab858312f2527ca3d887310ea17d4385902f107a215457f819700ba114406180e389aa1fe2003c4f10eee0f94064811d07a60e4c57e89371586155ca3d858312f221cc43a887d205e1eec3ca81972036525c4d980e300ba0b9c01880a5000d047606483e50afe1ddc1e98ad281930f943bb8b8501922e243ed870c81930f943bb857f170a1e0c59d8b4f0742155c372870b15f2160c43a883d10aa21cc8178197023a047c89585f50f8a267c5c380c38aae032434383e308ce030c31f80a31346266c37680f709dd1e0e2ab858310ea1eec330870d803e2dba1f2c7850eee0f4c2bf87770e1a155c1ec8b5e87c70f941f187828e1b1ddc386478591e215fc3bb83d90f0a2b6a482cb9f25aa2dca480cb1b16421f6c57548fd8b0a21cc43a902b0f7623f49a08b9c91fb228ca608b4091eb0d9c19294d88aff15fc3bb801f11ea23f41e98afc91fb) (q (ReplayFast.packedGroup 6 0x2cba053c389056a076414680bf01721dbc99f81951416029c50186f3069e4fb46ed434f869e27ea0cacbdf0e7e0a1c2b5819483b3280405c8389079a0ad499f8bdf018a28244f889fb141612bc325837703b10e26500846901720e242ba846d141627c45018e89116640ac7c8828713ed11b614390b717b60ecc06d822d13ee02fc05386b10d1a36fa234c0b907121dbc2ba856d0a4e0a1c28f859501463f642548a03045a27dc228884708d10e265008389141202e41e68a0b0c96158c4f989f106ee4bd21e6c575070e0eca1c4ca0101720e2450489f314060e841e643898ada15d41c443cd8aba1db481e8a0b118a1bcc39743898b2a0e1e28f84c68173280405c83cd00220e1c2368a03051a0e24a79811b09cf1c4483490d11d8d11b605c83cd070e280c00889f3213a27c21c3c011050e0ad41c38a02879b02e450582870602280c008838793e627dc0b583a108a21a341e640b9817228020a3c6771d710306388886120d102e606080b9002228240a394f302361c441c389f109ba4d1445943878e221d6c599870b2285051e501855d1416192c3798747116640ac95a921905062b4a05ccd1901ee0ad4060801101720e1c13f8677028d02e65708b3116720e842ae80b8870f1e6c4f940c194020a241c3935317b6177c180876d274619d42d9871f050603021c3c76d198a149c0b6935317b6177c3b6856b06fe1cfc8e78675132a025c3188407070e2822231c7111ff5074e34681d2879b157438884d110161d9a1d9c56b0eda16521c4c37706ea2b021c3c7230d02404c065c7110d7d030634a80cb166a2b84a758b030e221a340668dd91c5a03048d640cb8d02404c38883b30712032c56f4147828e0f3459a838715c10f360a385630c120f3457888492a862b7a1e6c5630e220e1c0548ad115ba3d2c1ba84510d02343c1e64147966e2b8c599845102d60e840a343878ac60e8495a8387118a2bbc42a86848297052c4fe43cd89a213da1c3c6bb245d052e3388a07002e28041c3814b1406166c459902b01aa004499f88a313f5052e50583870aee15ac3b490b7238e165429284ed079a280c05f80a702960f846e643cd8ad61cfc0b7934f21860c0c897850b22f90e1e0958a030aba0e541e6838714150f362b6816d0e7e1da485b848b21864c5c96b8bd7280a03dc23186ed118200442ba8595238e09149bb86c3079a3f621c3c563025615b4379859b01aa22e445d801110ae210428f8fd907c2139c1f9853101ee230c0c580a3070e11b432989f488131a3406684088d7f1c4c58b4671940227f400b8a070ce2282436687850d7e0eb44fb4785895e1b341c886830eaa1e141d589fa8f0b38340628fb88eab0c6c82488cd0f2a23243f888c710021c4c45a8337066a09a43aa82f08d7f1afc70645ed88a21a042f646cd93fa28044f98a092822231441e839308a205ac09587c101461b34008851f1fb211a450146cd828e280a35fc4af018a0e5497846898dda1e7a342c6f320d519c65008a0913fa4c744fa44698aba11442558468828f15740a3463b8d06114425781d28c6b1a3435f459f8d12167a0ecc39b204d074e0668f2e819712bc3424017802e032c14680cb140e005c1438a010ede074c0ec4553832a0c0227dd33f0601074e15a89f303a60f6457241d383a627da1d9c71115e10e263888b008197005c0658281140e005c06590b707122cbc57e935116350e264fe8a07002e032c1c48563072a13ec5014389a16e282a065c017050a032a1a3c63f0fdd08961a38225239d078ea2b925683030e5496393e8828f13442a940cb940e005c1c489f713fa032c0f189f4819727d406580a7043a0e4450589f10ad61da42b28147178a18fc0c090dd070a27e2065c3b30aee05b4505873f0ed20e2c96b87c7174a471c86185c311ba032c04c89ff0d86540433843b393ea074c4f9438996362bb43c08afc83c7158c3c2408d8ac6236a00bca07002e023450481e304fe0e220f1c1e314110e263b686cc83c728042b5837f0eda2f6c9a985df0cea18c431a81e303b10d3e3898ddc83c71b341d283cb237e080413d408d802e02340f18b1f072a2bcc596834f20f22b321a7c1e315e60d3c5818781163d0d3e0f18b1f10222b841a7902f205650049ff92fd169a046c062867d0e121c4ca148b18869f0e54a278af283c70a444fe81e310220d3c8498ad0869f0e544e693e9286a0ef4573831b0db62ba20f1d02321260da456041d9814e5052046ca09140209f400b863b13fa0e243ed808d13ee27cc3db89fb0f8a4122046c7db072a0e244fb868325c21a5c21592e9118a2324188832106360cdc08d88550fe227e44fd8267039a076414c81e3018a0b4c50182d1060a1bb43a7855d01ee042c1a7906b04b6004426d808d0f5e0ecc4ff47dba0460da44f847c5919a0c6ca6547af896e27fa366c695271518ee00b83890ad6437431f863a820f2b1458e8107161118ee98d89fc802f281c50080170f5e19dc50587c515e618ec32988cf11662b34817902b056a2b84a0088a3169a046c58c870906822cc438186cc8f8b282c3d786770c961f1429380a3050627d41ba92d511761fac96c89f68f8b192c05f8dc7014f27c405389f48f5f28043d78a088f6304fc1a047af8f5e1ec415a89f28f63282c13f89f713e20ddca2d47af84fe1e6e505864b0ac6) (ReplayFast.packedGroup 6 0x3ff22fec68d0bf91cee3ad8a8e8e170d942aa89968dfb4cfc00845c58e2a0042068ca1301a22892010c6ed0041132e7c88367072a0c4c40f43e5940606c451a40f5899601741bd80d3a69a0a940fe947104c603d4949801501a64ce400885c502360f944fe8a7b0a9f4f7c54743e583760f9450145298e164afa276c7130e7512e637988a929850156379805488a7153c229445d85322c9a10fc1730971069e22e8a8c80bb069c15281fd05020dec0d38381054a07f410f857b09da1dc413f83b52662017463f878289db09fc3ac44b1a2521eb4996941f290507e61d481f9115d07ee0fd88ae834f069c152828503f9069e0d3837a87ff0174391810f162d0e5e01681d683e316842d184ec828345bc0a041a7899615ec3bc839709e2116415281fd0a5207c413181a683e31034278825d03e20ffc76888b11df5098602e8010834f15ec13084b11e0e10bc223843b08923bec7878eef1ac617c401781a68c5f192c235456f8a6e498a0aec15d0add0176278805c89cb3abc7c481511cc5132e152828303f9098647f94210b0221d43dd84b514a22ac41a88a22834f132c223843b081a11247878eef1ac630d4901937281eb0eb407a929304c244140d343e58dfa27ea1e7cad715ba035457143bf86f223420fec1fd073313c41cb41fd802207f401183c107b206c43e789f483fb07f4011801f0732001ca6b8023003e0f0451e8f91118a40d451393d314690e6651a855503be22620fec01f28e20e64011801f002251c41df81fd0aaa28d20fec3c10eae07f21dfcb610aaa1a34a3884e487330f6401141fd87224fa41de832515a1077e25a8a3a810b535c1bd402394aa007c011808481734c7c95a402386f627dc0118a2910a202e41f28873079e02e42ac81fd14ad02e6a6b8a66804721441bd89f71452008c0ef80b9076a0de41cc829906520efc43a862f14cd0e661cc8a5681730de451489f714ce15641f281fd10ea02e414c83290c5f2d1c50841df804618bc1da91e303be03dc2c0887310ea40ac42a92b516aa1a145a9462f945227dc9c880b907460a64194862f10e60efe1f28a668733048c1cc41df8ab215545c840b997062db40ef8b80804728a401189f7017250842c040b9874221cc817902b228e1d8ca00870902360d0452b402382da28a439f802315fe53ec439902b077e1c4c05c8af68047008c386d4fb14bd008e514816d0e7e21cc8179147004615545bf80b9865202e4203402390e628a401183290f09008e3c283a3004507362aa937c810b02140e644f7870a4c220e6ca59147e0d9c0e64481896a299200fc4f7003e2952151c4810021007e00f878709ee0dec4fb870d14ca004438882a314bd1c361bc85e30e1a0f0451f8a1128420dcc2c088750f7624bc52f478789ee007c52a837b29ae299c4fb87870ab21c342c08875206a1eec508938f191603dc37682d50f091e1e131878714ae40e452f4785a682295a00fc4f7003e296227bc4f70f0a15f43bd478589ee007c53583a706fa0dec86685710eff20848fa91b1109a4de200dc01b1c1505763bf815d02ae38d23b3d3ef24ad15f64fc81b7142515be6a88d7d02a2350227cc4d1151d125624a84f88a9b216c42190250af913de3b3801f0a9a13dc1bd94d70ade288c68a88cb10b612d43c2456f8a9a13dc2bd86150a4513de4fe854d06f60e7c1c284f700222a3c38892190aaa006446394cd096a433c54a9319279e053437688c089ef15ec1bd856f070a1ebc3cf84f68f5f4f3c3768f91118e1e3c99f8a7b0f4b0c748b8479f8c7e0e7c5de8a948a9b15344fe854d142e1e7c54b933f151e40e453d479f86f615c41cf8011152e3dac54780f701ad1e6e2f187a48f0f0e9c194947d267115361bd83790af615342f185228a9b15341468f91118a40d45128a0f06ea3b1c50e454d8af61dc42a64785a84215f22f1c57123ea178c0c6454d874e1efa229c54d08a51d9e1bd87670ab605d41cf868d1f22232c42d9129036e4d34a6b87848ecf1a347c888c5206a1d9c5058e8914051d9e1cf87668f0b23fc2be47678ab606dc89446cd8aaa44f2151c4b50031007e00f857b039a0d9c51f83c10a4507361ca89f7037644f42aa8a5e803f0a8c00f89f9064a0dec366878114820ed40e6867a8547007c366801f29be29e20e6c6ed0799007e00f808587820e5a00fc3b1003e06ec9a689f5043a280c34682a3010a073450089fb018a4ce4131401f803e15543ad401f8722007a3adc7811495007e89e801f06ce27d23acc56f0cde13da397c581258a21ca37ec7190e162c4a013c55b004d1b360dd89f88d171bd439b88a5114e217c81a945e873b0e7491546878d0e1a2c3c346c5868a3cb235fc0eb23091a9e35387e727e51aee388922f064a382231ec63d0eb1195e1d087110cad1ac618d87130cc119d610e871112e919c61a289288cc34f2c4d94653818a1f2a2c8c86b0b21047608e8719024a198231dc39f26251826304815f02aa3532304cd7b02a63a3a2e8c5d1118a411a211c681084514c619a87fe89ef0e149d7429d8df60a72276c66b0eb111b610e8889272e503a234c56512ad0f363888e0924310e2637e88ea869f0e7c31d414b8356052a0ecc0c50bd9052e1b4908881730d5436240a7895e119a00bc017140e052c05c8389056a4cfc0ec80a715922c5459581951e26)))) (q (q (ReplayFast.packedGroup 6 0x44003933f01a627ec4fc8313004227dc3a680b5269e470c50580f70f3e280a010c023003206ec1d883990022001c06989f9036627cc99f89fb06260f041c489f4803f533c00840198032008c0db8175269a007c1438a0911fe1a040118175269a04c41d381b70ab61384008933f0af203d401089fa803f008c0ba934d051e008c0db89f702ea282468a88c90fe21a0c9a681310ab6007c06180c5240a171200fc023036e156c1e0801111fe138200cc019003e008c01380f50af9009e0118131054a27c43a280d1267e067a00fc01f0506006401380f5010a29aa00fc019017205e40c2865d003e067e0d68010830b008c0bc81b103fa28ac5148f91118a40d480783e482f315640bc923313ed05e60fe89f88173009c00f8019010b27f404281ad00310216008933f061a29ea010c1a30afe15f200cc0190042289400c80850032285c010c57b004202e41518023147a06c450540b9952e00862bd802129ae0baa010d31701ee0e2c9a78021004e1d3400889fd06f640749e780d3148a1bb4535871106460db402ec3d1114a229c81587fb25a61d8a010c38b004e007c02e8011000e4cfc9e7802114f5017652c8027003e12044fe4027a8e2008a00cc019004650845118131096a1b9499f8715002100660118019004e0df455f8a0b06f606c48668821016228f407a823914f2004425a853f0d022a2409991e9018a14ba013ca970033009c05c865d0022017407a8179003229dc29f8a868033006438c82490a561ca200cc711096a0064540417980ba197400889fb11fe1c6400c8a0280bb4d3c861805d06f602c4099817904da47a202ec58500b9030e504818513e902e60118859017200441e080c3050603d498b80f72186028c0cf8a2b145227cc5168a271a2a0c5414a836d0fd2231431f87fb0572268a0cfc0f5004605ac0d889f513f227dc2e889fa81870a0c05c80110782017607a805c81730a0c011837b203a216405c88ff0362077a05cc0f5017228ac51489f30d7a1f1205cc02303620e8405c89f513ee14b4204405d87460e2c98b90c30e7e382c0bc822101d9009e011934f218651c41bd901d0162291401380110af21d3412c81a10ca62962013c02313fa0dec0698a6b218602c4a388a95269e14fc53d81330756067c06284b50d0214ba011c0f500ba008c061802704fe156c2c088750f760734520835114e1030e0e687ee804f01742ad8581004e21d43dd80c280bb073402e8a12804f0e5401341cd80ba0734a108756839b0174a10858110ea1eec02e802305061b9a061c6e700bb07341ca8023046a0a04061805d085a1b3453841cd839a030c02e857b14d60a8e32e8522846b08d4061805d14ee29c42aa878c846b0734061805d14ee29c453594fb0cba0a8a0e6c023039a0a04061805d14560cf4535842d0df229c20e6c0c300ba28ac53b81cd14e1030e1da80c3046a0f8c40e885b29f62054815941115610a8e439902b054508d611a8283004508d62cb8235076b0a140114235846a15ec54b8a7b0ef200845eb4235876a01741e6837b0af61de42b8816d152e2a540088bd725ae15e4096919f0cd61a3c11a913308e21b8a1e6c023145e2a3c1d0855503de12c21daca95152e030c2bd877917ae0c8c38886ed0e6e4d14452433d850e008a061c0c300ba1c92061c7ef01860cf40088a03000e19742aa94d713e64df4504433d94061554a7d84d10e221cbc4398019067a217c24a40c393fa280c1b283210aaa227a011c0c3076a008a061c3cd018514be2a688cb2285030e29783b50186007c2de83e3103a216c38645bd876a2962297c9f7076b1dec1da83cd879a030a240c37b07164f3c37687c4876b1204061801f0a5e0ed43ae94fb0e750f361bd801f054a0f32297c2a50f7e14ba240c4810186165c00f448189020dec50594d71f2223fca6844818b7a0ed424045bd8186007c2abd3fd13f912064fa878113f90f361d3857106fa1dfc86640c3879a28a41e680c303fa1204506855913e628ac99a8ce2890312041e680c303fa0e7ca108a0d147a27cc515808512ae28ba061c3cd090207f451580c3076a289c7c88781118a28bc81a808511a5030e1e6839f018628f42ac85bc81870f344f981fd14560e7c2ab80c3144d155e1da872f0aae40745194585a03a0dea011c02314222eb44fb43cd879a0f643fa8022879b0f3424094d707420f640118a5f0e162962297ca7127fa2a3a1e6c00700220e84a4a872e818708741cf921906461cbc46283cd0a5e030a240c481147628a468a88cb10b6077c2c247018f9a232c917448187b2299424087008fff03bc08a46e78dce2a3a392c72513f11fd62cb8a668e4b165c50542f58e4a0bd23f7c05d13f11fae303830a8fb7033453347c7a5520e72083c10711e603fc0818b4288db18fc23647c586460f323dfd4fb0aaa1bdc909942a8f5f0dac93c40d381a60172277c55f09dd1eb6191882a8d0b157c342479f8abe49ea392cc0d0e491e6e2b093a48cbb0df43cd40a1836a02822f1c37d0bc507f615281fc88f71cfc32e43c788f60f1a392c3550e4905c60b8888081db05c407640e9a61a03a23c3c28314c91e16451871324011d6e20f91088e0f20f442a88ec8df3155438344ef8df2403c8b484ee8eb30e842d8475786ca228238ad4210e2a288a2bfc11b062e0a542bf468d8c7e) (ReplayFast.packedGroup 6 0x44c33191791c890f0e33583c289030cac4e342e185c24e7a0a7ceb51b5e053c735442d9b4e126469a43f38d02021a1acc437229d06f61ac888d0c3606f21e6ce791aba053c71b43c59a6e34ec20d8d3c870f192c75b84dc806f4794a04803686b322341ac841d081e36421accd83082e3e72129d00920021a8c7fb422384a6088a01bd2a707de47b401b43098a723b2215fc32328b90aee2bb83b30b76131a11ac5bf20d107d6216922e82c70e042564087846a021c51d8119157e2ac40b184d103ea288c1c587b7150e092450441f582c608d40438a3b02322afc2788301152a0da415d92c882c7004411a8119157e15ac39f8087147615dc0b78163152a53cc2dd876d25fe0ecc0fa84c682c7021c51d8011267e2a1c11a8119157e0ec41c78a0902c6288c40890c3057e221c14842bf8022021c51d933f057e046455f8a87071e28240b18a232186021c51d82350aee068404a80c5102229948a485fd287a03643e58e0b00d229449d88608857f00440438a3b267e4cbc54342bb864a282214fc395264504ce964801082330a7c53b86f502322a5419081330e8a021c51d8ab10e06157c2cd8f971172215c504833128561bf214fcab11412046454a859b117a1e4c45c878f0de6021c51d8235064a166451185fb22e22a1a0b2c743002104ce08c87450ee5046608c8a770dea2824191808714760ad451180ff0ace04cc92a8a868267046453b86f514120c8c0438a3b056a288c99f92ef0021046655880871476282411a94f30236046422e8a868233021c51d8379074e08d45ef94f302de0a64194933f0022046437692ab280e0b4c099809b057d04660438a3b056a288c1bb8567046a1d2c459902b24320f32043ca0902ca0044091808702322afc118c3230901059604381650cbe2a1a0b2c087054a059454a8235046206a45118d190a4e01140c88119157e1bd419183a1074615d428f92eb23620454384851d053e32ea118c08702322afc0b28a9506460cb4118419189b204520b2c119157e021c0d789651561058e1ad8ab0823f0ea41ac4119810e046454a8ab1023b040c37b831f035e0e4c1b2943523ba1b0440b8819078a0594387811f0ff61e3c01782bb0f5a17543ad41198232004404382350eda0dfc558811d05562a1a08cc2350eda15d408c81a902c5046611a85750eda04640b1ca2307664c541c34119810e1f245438ab107460c8c1b7823526a61db42b5837f054a43149f2812d233e0a4c08d8119065a0c22043ca771412021c9c88a870db612ea043c087035e2822043c235152a058c9a98abf010e2a1c50490391561021e53b8a950652058c1bc829905a60efc0c888c5206a021c0b683f2810f08d49a98abf010e29449e98ab0832329dc1bc88a3169a2a1c3848299065211e40ff82d282c72a5453b82350322058c5a687090e262a1c1a0813f141206a4511816d0ada149c1538097080e147c000416383221bb453b88c5118e21543da878f09ea0efc5588a8702c60fce51181a91411058e38982351a32282407b851f02420c741f98a9f0e72107c0b144f591921fc44629035046a1db455f8ab11d8e4f4c19b8a5104fe18ec53241918dda0e8411a801103221db495a8abf118a40d46458a231a3203dc06b8ab0832329dc1df872323aa00443888191028a3b02270c56b0cf112ee1ec8a6489731e5c35244b58ed6419a1c8c3910ea912c608d84958e224c643f3909888bb0c7422e44818e221a2a22ec71307361bcc3d288650a62229200ec6f30039111609192b5085b1f9c98c4409865611721f1c3cd050608e21e6c28307c610241e68a2888130a0c1f28a6687c70f941418a6705060f8c14782890eda0dfc1558bdb26a64e8c92c869514ae17f473643e38506064406d828f0d2a2f6c31f856b0eda0dfc1f1865b0556295c2fe83a10e2638bc7fe9013093204643078fdc879b15ac39f83cc87cb0a0c1448a3f06ea0f8c326828f0506297c2af93d311721e3c20483e51451102637994f30236139c008933f13ee1e9452b43e58bfa516209cc5a102710f8e1478786879b154c5ef439992062f6c11081cd0c9e08d20f2c08504b20ad40ef81b70546079215ac2b507324cfc2f18615000e0a2411080b9016a07342b1825905460c7425c43c18c123b6a1dacda102a63aaa1ccc2b50a450dee80e9064838f1e240e34313862606da19ec3d904710c4e1928018861b33442fb923e85d7111402188308573268c1c58f25218507ee1d4871d03f507d6238850a802f0a641d183290e3a07d41834007800e005a151c007121109b6003891684b3001c5424239800e298a11ac007157508860038aa683fb001c25d41df800e28e20e0c007038107360038a4e8377001c51041b7800e281a03cd47720a501ae03c806b089906ce2c9844c836345e43318e74835b358c0a78e3c82f706a40bd41ab8ada3daa0cfc1ab072a05a42b3944f205e40aca0093ff169a4bf427a84a11019031e063907c830b4dac464417982f22d5c3798b5882f31bd44424131800e2a7207ac00714ea2a4c542831301a7001c53a8abd150a1e7c55740d1800e298c6a18a3881871c441d092ea80cb0e5403240b9800e2af205ac007155d02160038a74804f45f40d18343237d008e2b6857711861f740c540218ed2548a00cca93000f008c00c81bb03660ec49a689f30732)) (q (ReplayFast.packedGroup 6 0x4d4c376878f0f7240ac27d82df02764ad4592413b857604c43de87b5023205843c7813b26a61bb427d82df0f7240ac8178883255e2ec216fcad907a22d9a0b0c131011a28645948bb302c2046c09194f316d10aee09d87c3117e1ee48158131011a286415d876d20fa2ed48258a7d267e4abc5b442bb854a0234089813105be38f209dc131054a023416f811302761c0c2da8e3882770a94046811302620b7c3b790b729ae302405f8dc082331f0c45f808d20fa2862046c9ff0276046409982b51fb20dcc0998131011a15d406f8aa0823304ec0468133203a0ad47ec8a4715364f4c459902f20564ffc97e8cf10d020a1c08c413b82660ad451840df8eda4c541d940bd823608c2046c08d017a3f6415a8a8a817b04cc05e828714b60ad41ec8a30817b2a7c09880df017a0aec17f813b286229b217fc8bb108222cc05e81330a4e028c06f82ff0ac611aa17fd02b02660ad49578b62857702f409982ff000e0ad47ec80df14622a6c805819fa722196453e40bd817a2a8209dc2ff0e8e1bcc5d440bd811a02f43b68a8a826b087c90340df817a037c3b68133811a2a2a06fcaa10c962a6205ec69b0ada4be2046c08d06060e5409a930e811b0cfc384830302660e5409a8131148e28c43e7816b14b6023450c8567289e067c06f902f2056004453e93ff28021d942ba80c50942046c33e9091101a4114267408d826a0c0c5188133148e023454c813b14da27fc05e813320ea0c0c1598a7d2526098c20182bb00e607e209dc303026a04ea19fc1350266291c3c08a5b075a04c42bb81a30e261c4453e813d00210c0e05e8aa085ff157c2b18ba8820b0cac0824133817a04d45508133027727fc4b28a9a826729b4115813513fe04cc51882ff07b2296a099c3950762154c1c080bd15420dac09a81310f6e0f5c53e84bf14b502f609d8131017a0d9c04390b7148d02f609980bd026a0c0c518840507b229f436d8a5a860704cc05e8007027629b4518811d153504ce098856b07761da427b84c125a204d400893fd14d902f61ca8135026212ec40890c3269e0cfc53e813329ea1c4c40a802b20561d8405e8021171502f640883c5269e430c2bb816f0ad61cfc18180bd22fa026489644bb826a04c42c184bb017e302441b83ba897704c409d84ba8b0704ec098858309822a7a2c1c1310aee15ac8e283bb953e04ee1ca813b14324b041dd45818e2200421ddc369072a04d41dd413b8b02407409d8a468b030e5409a80072582225a202c1352722001a09dd093026b416c7ec8131026a204420241358a4a3f64098856d0aee05bc011858122fa3834314813502760d4c02280250132142a2c0cfd9267e03142c08a5b0396291a2c0c39514fa3f640988a5b080a1d5425dd0b7153d10167ec84bb080a29f225dc71306362a84a338a9a878b42dc5c54373a79a004217fc27d148d0ba6281852485bf03dc68c82de85770c941b586b7002102361c9808c84ef1ddc519426d878a09b472584211c9909b620f841d1cb5099e8f294c4847f046c22e41958aee05bc2b5873f29e60c045ed81950eda165425d8471057507963898a2c837706bc0da8a0c82671c8c8c7802a81db075411b87d711261952074c1e501a3034409980ed03be09649c881b681a303442788267047e04cc07681df037609b413b808501d202e41bf82aa81a3099c09980ed00221c441f1825d01a109de133823f077d099e05a8313003206ec09985b9102e1eec2cc81b6847f04cc07681df037608fc00c831307260da413b8267010a08fc18980ed03be00641c981bb06d204cc1dc8815205640bc3bc87750d624ad4842940104b2004433e811b03f60a042cb86650c7909de9ce823884cf06ec099823f062603b40ef801907260da41dc88170f76507405a423f87c603b40ef83d902674194076c23f037603b400c836906264cfc099423f8b0203b614781b7016a099c12c808701da2314088cd1507c503b60dd81010ac2215481a8e89017203b404285830df903b639f81bb0ac20e9c0b78407065203b4376906b00220aa44d3947d04ee218a076c32905320dfc39f83a705aa501c8a5811112d63cdc308823f0e3e16cc0f78bf701d908fe0b782a905fe08fa133c087074e06ec389839b0ec6231c3c78267002206dc340831d016a04041419171047e1a5437b8085065e3e4c7218511281604443d993c084cf021c1f1868307361c4c3b188c90fe2231c8678169051207341b9821d0cd2099c1749319016916be066863b12ea1fcc38487cd0f8d165e99481cd037600642d782208b0b15b4461818b26ee01a40d2455b8ab629da1c3c567070d032606481b68b0300640dd8369062609641c782a326210326043857f0172006406481bb06d237bc12c831900320a8c14f40c9803209641c783190ae60a8c97592bd0dda233406487950676073204fc09f06c115fe14780868afb049443642ff84ee0bfa2bdc1531a7d15c62d2950c8ab71bd437b8bb88ab306a4a0d4555a5ca4aba230c4611bca47040fe455394322a6c1ad8a8a8a9b17e43d0453994b206d450845318baa075a297c15902a638d2296cd41029a3542295ca8f036a2872291c3ed02ce179a27aca25143a117450a44dd87e22aac54694671545094e12988350d3e1a847ff44d9954229f422e8a9a8977163428541b18e06044c0d844ad8e06) (q (ReplayFast.packedGroup 6 0x3ebc7e682f31b49026604c83fa880b3bf400b8ee487fb0ff4202440f9b2e0bac6d1440d9be60c046fb44059aaa356c1788d5688071ba438f43fd87fa3b9c1798ef287fb0c0400b8ee287f711cc22b4081810245fc0f443f9897a001a19ec4df0a320cf21f2c00910610f8600381af14650f6638984dc87a3054c78743c18c120f046af81571cf50db691780d7118a03dc81a8d1906da3b1a1e2cdab1fd20bfc7e943c39b423f9c1808fc88777046ca7940558abe01520a1c49d296a050a1dbcd1d141d0e6645d884105350e260b0817b0d550dee6db84971b350db61bb8375141d0d5e54789fd003215d400887110aee28bc091843d20d10d462b187ae867f05ec043433d881a187a0fec40d03f90ce6206923c864f10348af431f881a0fea00bc41f002d0c662598016862f12ac00b4313883a005a181c41b002d0c0620c801685ff105c00b42f5882a005a179c413002d0bc6208801685d7103c00b42df8842005a166c35705e90aee297852c857318fc1cc4037870a00da083c175020d0a8e2208e3e853f106c230429b8ac618ba0fac39503e9017e02f854c8527194400c428d82620a6a079c51701e50a062ed82ea84db138400c4259826252c2127c66f08f508e60d480ff29e108960bb89f0838317d42a841858aba1c1a094c2250d02001c09484bd002e12a40e08185208d04a6094851f044a070400b84b3126104a60e080110e320ad416e81450e4627cc0948ead162604a446388cb219e1f3427f849928c50706003901d13ea08e415282250d021a6c15a817507620a0c19780db045a1a5470c8dfb064e20143e881c0847327e4112852701460db411c8a0b0c9a1fa41f24239844a149c051837d17b61db431f82ab05061fa457b40d781ae1a14379855f0666215c9054225810e001c2b685a900220ad4143822d203a27d433a89f680f7184c03d857521d50886456943483bf0c942db41cd864a2a320dec16d02de06ee0dd81b7945e06a450b419f8a96151c2898515061d05ee30e801682d7467c8774161896e005a09dcda11e02056472f4133802e09b4455895e826315ac00c411987f2005a087c5770031034e28f801881a3135c12740c98982006205cc3ad016b383400c409b87e20ff2046c7692611021622681bd002d007e1f080168033023400c8085019202d400f80b901aa1bf200fc0d1010a007c06483ab011a00641ca831305320e0c0b6873f2106034c37680e925d6004438482a9027a026c93e830f05e64a42069c0c9010a034400f83830e7e420c1d5808d053221bc5eb8779279e15cc39f816d044a0ae2064c08d00320e540db8313010a077c79080c9266203dc05a907b0d8202e408d80d307520cf2069c0d12186023400c83950626007c0428299070605b41b0809701a61bb416593db25d5034e0688573011a007c1c1886f17ae505c8e740c9811a0c4c00c80d103be3c841c99317016a41ec05c408d810a0e8c00f832901a20e0c1e5829902da0234146877122ca0904861408d821e0f8a042c0b5010a02e412c9039036d021612c87450192021434d81b700320c641cd80d10e261de45eb86ed25d5021612c839b01a215cc00f82b503be06dc1518121063a2d3446288c721964354400878f01460bc419a87a50dda52c414182890c7e08e496c81cc803f0464042808d003206dc05a8103063e007c05c80d3136e1bf200fc131010e046400f80d10e8a05fc70590c301920a0400a83ab26f104c60468019010a06dc18f8365072a0edc04689cd00310466042808d003206dc18f836503be3c849aa88152562023400c80b5010a06dc08e81de81eb1bb4074c71125d5007e0468019010a007c0468019010a03440db831f06ca0e5407480f502320ee440a902b205e02d409881df169a4bf415993ff02fe1c2433e8259018a50a2098c085011a034400c81b7063e0d941ca80e901ea04641dc88170ff61d141d69085053e1a0438480c9027a1354149882482333c849a7874c81eb023400c81b7010a02e405a896502063c8499f80f481d3073411c808d003202140db831f071102360748239011a043e0e6821d01a20ad431a81de811b03a411c808d010e034415a81df010a1c8405c810f2176158c110837b07b1043e0748cd9047103a60468287010d023604280e9016a1bdc0db80d1056a077c1d0832325d61c240468289039902361d180d1056a077c1b6832d07c605ac34192e10cd223243f8833880bb0c8c388805c802f04cc098808d1432005c7ec819515420ddc087801129e6046c2738a9a821f04c400b8fd9074e15e4a7b811b267e065426c89fe802f04c40878017023202343d14017946204ec4ff83a102624d4c37d8bdb0eda04640468a19153604041a8817b0cae19fc53e8161090a0f0c00b8b7682c302341448c08827728c40468a19027605840ce8a7c82c3023450c813b06ee4e4445192dd164504ee08c808d14322ca45d793a706a20cdc5bc827f171a0a349db8bb4823304c409d8119032a28c208cc11914da1ee481587bb169a196488b413b827627fc08c87bb011a28640b092b916ca067c5cb4161827627fc08c87bb1732067c5b4413b8262043ea798525267e14440878a7c82330aec3de878f0ffa1ed4098808d143204640b093530dda04ec1808a7d231e0b7c18b82cd249a2c9209dc1310f7a1ed415d811902c2) (ReplayFast.packedGroup 6 0x15dc8cf812d241e110436a869904e2050c095830f07fd031e278841b020e2c745998b0d018e2b2a083c4f10836134410681c116122c8408382ec838303540e0420d89e2106c56780d51589070696f8b0e837f01d404240ad805a1ad203dc37900320ca414c807b015a147c0df40ad803201ec28f807b00320efc3b6828f089a0a24056850f0a1a0d0203dc07b05aa0ca41bc8e8100320efc3b68299074649940ff82a0815b02b400c407b80f61492056c677120602b20dfc88f298902b62c982b080f700641df858f05120de4143832907460a641478019077e1db419b82230cee240c041807b037e083410581ff270611e4205928f0365027e04f81c080f70a641bc83a306c20efc19482c1069e096c2d1857106820c1c13580ad0452080c04f807b03650d3e10291db08f1096e14c83a3077e1db419490e3060e080c64681b2844700441af874106ba011c16982230cee240c38880a90ae21bfa111c25b0bbe088a19bc289017d0a1e14182870922006429380a3056a0cdc5198a3d14520e7c3b2828f118a021c41e829a866f0e8419b8a5f154603342f6857e866f0a1c24880190a4e028c26a832907460a64147808725fa231441e9035069e0a6c7638a5d066e16ba1a7c34f155513561438491056a001c2bf84d520722aac51e834f869e299a26aca7f145a0d3c52b44918032001c2938d19056a0a4c3b693b307460a3c6628695280a3c647ca90f102aa3af2143c287051e17f2143c28707e509b637680870ed209b2243d4110d024282013c56d0aee009a20fc5930031101e243808485c700b431342b185620b8c7e882eb1fc90b8e18182f11f8d0ac67d98f9f05ea3ea213dcfbf04cb3f741798db683ef01bc92d41bfa3fe101a016c2050059018e2a68ee480bf13546d0402d8bba14b401680030426176c2eb85d90c42188c2d080631f023ea47f78f5f007649fc3e9904d03ee06fc16d8e212152017a0fbc52d005a175c03185db0c4608542a940638c4242a403140679ee23ddc10a81f680c71774296802d0006084c2ed85d90c4616842e08067037e0b6c943849300c6099402f8e171c46435c6f342659ea63d845f182e280bf017c6d08f83245a2f8c7fa40638fbe442c0eb87e323c209ec7c28f531f06385c746862b04ca018c5f18f8684f70ac46d18e250c663c0a033c5dd0a5a084c2ed85d90c46019c3ef910b042a09ea033c2130a5a176c3118215083e019c12e441f8ae635b2033c0671b1e3f2402c922d0bf248341fd925105ba107c74f406780ce21ec79a919305ba0fec8c085111a920bcc74b441f8a224602171c72d1ec50ade20f8fb084f7000c249840f24fe09767b88f7703ef0bcc6bb402d842a081431195110b2618842d082130c46544426385690bba176c2eb85d903ee0b6c24883e9005a36346cd8d7d1ad235c401d927f0fa6413443d84cd04ba3542016c27b1eea3ccc7d28645005a0b8a13dc583005e0bcc02c8f7d1e7e3bec15b927e83ef188410986232a2217742ed85d903ee09ec1f4c57b1b7109ee13d85671eea3ccc3228e1d005a0fa22b3c02f05e6387c7be8f3f1df60fa693f87d50c6509ee6c68d9b1afa35a469a8d71007649fc2b3857883ef176431085a10426188ca8885db250e43bc2eb8e01098e17740fb8be320aa09ec8bc8db91f823c7475f9015005e0fa213dc2d723fe52bca74940b04f623820fbc5db1eb235c43119287042617742ec802f1ede3d547938e8b24fe1f540fb45839eba0bcc6b8425d84ba444a248c09d012a12422bdcfc105e63f822bccd7d1b6e36e46c68d6900be00ec95645678fa641342b345538aa63ea22b9cf5705e63d6a26ac4d51f55159e266825d2365141e28391d08a2f145c78345539f8e0bcc6cf454d9ab20bcc778454b9d523bfc0a98d9e87bb1bd41ee452d8c4214b4043452f9aaa0bfc771452d8c460c6228cce231e02064c75545179d5e054c6d345159aaa0c0c6ad45138ad64b4227fc51309fe0c4c1818d788a273dc46bb80171efd13ee6a984fb1dad13fe6b982df1ee513ee1898ed289c335f47ba83131f1113761898ee689b3007c7d344d7872619ca26ac2f306263f22267c71b03f11326a6784c92591130e1798e9e89833fdc6db900105fe534c7ee44bf897e0bac17f8d8c897f366c1898fa4881f103c7e58da305e63eb225dc303002e368a25bcfe5062636a2259c303002e367a255cd631dde0bcc77d44a19b6a3f6c1798fbc813f027c2a844938006532401d8d80881f103c7d082ff1b11103e189840e85870c941614485a81644521e6c3cd090a05640a68d4a890b15ec719447b88520fba230c17b1e1d10162028d58889b0ca41bc829929220a3c859843d840a11e2210ceef1e0e0bac77d421d9dde3c3c1818f06838f10840e38ee705d63bca0e3c30305ea3b8a084c2f31af903962b680188063222410e881706ee05a43dd90350fee4e3c2498c8b1d1200c407281090dde071a212cf7105e23dda211d207239d10867788ee505e23bf220fcda705e63f3a20dc28f0032106ca79841f0506021c116842313ed107e00c841b29e604a400389f5084a00444f989f114164274501441b8836004220ec14521f60e9c2bb91348837021c08d8419892a280a20bc6e128851056003901d0255104e2618018803b2c34584801d161d02f605e81a28823362c1758d9887f7))))) (q (q (q (ReplayFast.packedGroup 6 0x192c2b2816908a24abc2578681070e426411e8f91122a119c40686a5094a029417884f300c2033c3d5831e806303d45378031151a0a1c50d80bd155603fc53f88a3118a40d47448aa281ff03d4537803100f62a3205ec0f514de00c454680190eda02f41df8a7e817b03d45378031151a02f4519828714361c4c5a688cb0f9a001c0d49146806302f4519810914360da407f80f514de00640188aab070a1ac453f811f06221b6c5518a5d0ac210ac9e3817d010e03dc3b490b71d02437c52481d108d9047e0848a1b017a28cc1b480ff26aa205c3dd8aa3274e001a018c109143603fc05e8a3307260ec407a8a6f0d62064453f81cd0db6041452e80311491042607a8a6f0032001c0b680ff017a28cc192939114fe0644555873f021220549aa8367149242dc7a180870d2e2972084c0f514de001c192819115561cfc05e8a3301fe4e4453f8299279a00441c1816d205e40aca0093ff257a4bf408d80c50e1219f414e8109043e1e0c0fc822703f6047c14b824d26420a32084c0bd146603fc817810927fd064607f80bd14660e4c83d8aa281ff02f41f040f5817a03d454683e1154603d40038a8d06420d9405e8a33210a1a0408e40f5832202f4519800701ea286c07f823914fe0e8c1108aab0742074c15f8010844302f42ac8a3281eb03d400c4191803202f451980070352286c07ac16d0ada149c68c804501ea15d4152819104420a24147808700322aac1b885270146292415c87e907c5088639f8bdb0766154412a912e81eb02f45198019000e0e841918011024608c455580f526a502f61118a7f267e00441108a6f000e006405e8a8d29e6046c0ca82311555088e1108a6f000e0c5414a80bd151a0ad450d80ff00320654a0c8aaa844302f4546801900f629fc0038195155653cc08d845d154502f6003825b14de02f41d583ad14fe08a452e40bd817a2aac11180110032169c3a18a1a817b088c008825b14de00642bb8007044229fc1d580bc8447096c537933f14fe088c5558221000d088e99f8a7f04b629bc00c822314ba20440038a1b036a08fa12dc0070762006412d8a1b0bf6098c1ec8a7e84c7006412d8a1b0bf629fc4088a5d10ce0e44136425b876207341ca8673154508fe2c8800684530884555822380320e442658087216e2922110c85d154508360af815b02aa366c72c88d51d4907c613e85fc839f0c8c37a8357018603a41188223145d04d64fa819d148a0c9410681c10022006409a81af036a289c507933f14861c4c525946714a61da44088087072228fa09ac19d148a0e5419281350442294a09ac20d0452289c9c88a43033a291419280190ed2021c34b8a3f072a07040088a4b0ce6283c1c58a4b003215ac39f9317026a473c28f81f114821bdc0e741f1a69e01cc1c5816d07520a6415381f12442133a114c19d148a0e54192820d003208a45298769010e292c3398a0f071620443db8a3f0722290a114c19d148a0e541928221a0f6292a106ca4b033a29141068a5328d2070400889f51d8e22fc3ca88b90f1e1bcc19283950f4a0ee452181af267e289a106c19d148a08345078a4b03da27d2106c19d148a27d40e08011041a006428f8325003215ac968931507162f5c4c58a4b1492007c9d98f74841b292c5eb92d70bbe00644fa816d0ad60704008857514821c1409681030dc608342388a490916147c00f8457240e393a106c5130031073e192822102f604720cec019038200442ba81cf033a294c5ed820d0a4e34649a782930766481c4eb420d80320704008819d14a627d40ca8a27141e06a40e781d386fe00643b683cb051e147c1098461010d06760e080111496083451381d3148608a4507823f033a06a44fa423f941e292c1068a27148215644fa42298382004400c8a4b041a289c0e98a430742157c3798229116640ac3b187090a4e3464022823f039e0cb41e9423f850e1ec41314229839e322c85d8a0f14820a1c14c832904c604fc0f98304841b006499f94f3148608fc4fa41cf94960a3c1d18a43010e073c52981d3a07227d20e7c3a7144e0e9451f92e1118e1e3c1d18a4300324d4c37687a513e907060e08a45149613440e780190eda294c1b683330742139c1dd8a26839f073c52083bf148609244fa41c183a629041068a43257e232c3e681c1144e52ec4fa41c1803217ec0e0420d93ea4f7c52541d393ea074c529836500320704106857d14860e2c3db89ad144d083640088c7257d074e37a81cf148a0c841ca80e8839f27d419181cf0032074c52981950186289a0e9c1cf00320dc4191805d25de0eda0e7c0190dda1bd49a98a528383283c3a189f4834f033452b41438946488c0d34109819a2972083c1bb000d02361d0845103a500867be81091ee9007628f841b002200840a1808d020e155c00e410782860ffc2fd8106811b147c20d80110042050c1ff808d020e15dc1d581a30236070458e89b11665070610681f501822c82010c00700421da427b808c8287280c20d8011038210541e792b5118a40d40a18b2127a62baa0e0c41b00221c442bb81c11642035c07b81cf116640ac42f87632632088e1c6935a839f403c7448b0903562b120e0c011028703545054107883600441ff83cf2726031e36d822c811b001c278841b0826031c04690b70ed219948e383450686073c1848e050fca) (ReplayFast.packedGroup 6 0xc5c28780331e460f340034033862e47946b385c90a1e352c28680a90a020a745f6808308ee34bc82280331ade07a43ef910b03ae0a943958db104a205aa070c26b062e038416f80830a1e04bc139854a825f3c8c1e640e185be020c0038273062e13c4286850f23ca02a475480032992411402b85c91ebe0bbc0f487df0fc2442c8e581d7247e04bc1528e5d01c2446a18bd0f523a216841f2427384c60a54237813b0a0243d48e8801528fd09ae16f8fa9083e3ef20b3c1671f6636141808f9e82cf059c00b82f11b25097674d8ee902a63612127c04308f5091e1fb82151cb607c402192570932378211cc2f105ea392c8f782111cc21cc472041f183e20bd41818e4883e3394c1758e4c830707c40c18221049e0c0c17a8fa28443060c0f8841f1f860bc47f14183844207c48f781831fbe08443988f7a830708840c181f105ea00ac11c82111f0d08e6021815522ae3ab20c1c2210086098c20f91570086024400a802b030622449e88e77029a3b02110c1f1044208e46cc82df1f99088620f8fe3083e0c046dd41f19faa07c46d682f305fe3ed47f582630056054c0ac8eb31cd21afc02680eb030622420f8cfd503e23acc015815504223e2a0f8c1f11fd60bac7da804322ad07c620f900481f711c407d41c79f863f8c1798dba83870fec208831305fe3e8a0decfd705be366a0c6c41f0941059e7e882f31b51056e6f982f11bed053e30282e281e303c47eb8fa5002e366a078c0f105e20c046c6413b8aa204ce1a5818c81e336bc1798fb6811304c486e40679d3a0bac757405180fe212c16f814e801b0224119800d0112455c364816120b2107c04285d721660b8c1fd818f0e9e103c04282130e5a019a006c6c9001a0a341448676801b0224119841f001a1b240b081c6801b097400386c90112107c0b0800d0ea2012c0228003038608cc04285d7216602b47a882e307f6017c11582210bd6063c3a7840f04fa174c36c83b50b3e14e2006c25d000e0024364808904d6107c09d8051001a059c04284ff0a1e056c0994051a62e0b3c33b400d800e06f409581f1001a059c028400d801200349478085296e143c9eb93a301e20eac12341f184aa02fa09dc6c904ba001c0568f510d92058420f81f10275097610a8089046600fc42980070d92107c108816104ba10940ad831684bb396c0ad8f7e839f2a5c0e78a6a81131b24044423d862e396a0f1c2f51d3105c65148a5914ce297c1c985088113022420f8161047a078c0b885d721663d44171818f0e9e09cc1fd840f0e5a084c12e43b5892651240014273a0b209f49f741e3847a0a5c3b382730346078a127cfcd1fd60bc47d7423d82c2022420f823d038f093c4298215038d093e778854d1ab23b9418082a31df908f60038161083e08f40568f5104fa17f41da8eab042e05547c1423d852e0684044841f02e208f412782550441093e144812a847b19dca23828d218604aa0b8c167010902265f1841f01120044348914f29a61c4411e4089800209ac14b807502c2107c0b380070112004c037840105c61014992824502da502c613408982ce14040b0829704d6107c000910121de16ac0c793a302e20a34044812b18ce10149f8824e80eb05bc15881a300ea18341d684e304890c5e72882f11c9506ee18b8030825706ec09543bb85560e8c81443b78b9e075411b87d30fae413444984cd0d06490a18cc319010d05ce12d81732101027604384af0061006604e8018804f009c00c43b3a1be00621d3ce010031007600e8018874b107400c439f8e4e006206fc0df003104a609480188723438400c43879c0a00621b6c585003106560ca801886c34b4400c435f8bf600620d5c1ab003106ce0d980188047008c00c435d8dbe00621a9c3b300310d3e1c8801886930f5c00c4345902200621a1c64500310cde3db80188667170c00c43298c8e0062191c34900310c862d38018858b0b1400c431f87b6006218acd1900310c3ea79801886134d4c00c4307aa020062176cbdf00310b365ed8018858342dc00c427984f2006215fc52700310ade4ca8018856345f400c42a1918600620d2c1a500310a762ba8018852f162400c42958b0e0062149c76900310a363b6801884e312f400c426d8b2a0062135c58f0031098e2c6801884b715a400c424d86d2421211fc0190ad2180491390190d2508f611e823f1b4a0c0c6d6423f802e0c4c7f5423d9f6a362c16f8fae84730bd41808da4831b063411c80010032164c22484bd000e044c5fe8c3f02b2320211cc019031a164c000851f0892111c25e800704720efc391823d0b022fe211ec0110e2200ac0ac8153187612146284239800e150c1a98c8117fa041c0af815903464dfc6618c3f222a0b2c89182fd1a59063600c853b0316063400083f90032164c1a9873f19020004224844717fa054c0af8c571986003c80391231c1a492c69642318ffe1542114c4db0441089e918801884473a5c74f82f11d4d05860b0803084431f0400c41fb9b6a3fcc17f8fda83f30bac6a34119823200420e9cd511ac605546be41d19e960b320e6c12502462d7406b8b5a832301d487c409d813a0254872417da25e142a0b0c161010d047e01681090fd6189a084c02d216503fe25f82b681eb02f42bf40cf86460f7205ec031014b0ddc83088bb1136210445988452056)) (q (ReplayFast.packedGroup 6 0x36520e8d0c3269e03940b684270a15072e2878074837b285407a8a88834f08d43cd41a582da11fc13c82a107060f1a0bec00f067d056e08c81f0828727f44fb822d0395023e0478f34824f1c4427380d702a22192082d2770add03be1758d8681930c2c8db867103a1006600c9032817f0f2413640bb84f204aa019c25b006502d6a05925a816717241cb40af874e0ecc20b40999ac63c3c1808efa811b018c0a781bc80931a54024407f8cee240c05440498bfa3fd420f901280670d842924027801e021a002c0e502da00cc0248227059e062400281a48047131c007c41f08261b44013800f00fe03c4046810f02de032429283ed01de4cfc40781a3011a0eb415893ef004e104c0648007021e08842c0851d07de151c011402784c604cc046810f082608cc03a40238826149413181330046003c03f808d021e05bc06480070276142c12282b107fa4fbc0a98159294e0ed41c940238046023415a84130192001c007807f083e02640ef8027056a0ac405a8233075602ca013c023011a0ad420980c9000e003c0ef8099083e04cc03f80bb004e08cc05740bb856a03940878329073e01d4059c3310041008e04680e50192104c0d5810b021a224429280bb0209003e04680b3001e0a14011400f817e003c14293ee801f02fc04680b30192003c082c28b004d003e072800f113902fe209808d0166039408780b9056218a401180450a4a02ee09980e502de221c0be403f86da00fc46a9257056102ce20986cb051e1b4c059821104160a143b3808d021e0324003841304c6068405a81a511aa0d3486e82d107b902ce369828f011a1b2c06480070826149499f83f11afa08241458d69017e049c09a40af8da203c204cc0c908260d72046c2850192001c2548031013202bc14781af011a2962057ca290192001c1478a2f1f22231446690350f2a0c944758a27058202ca04cc099015e0a3c51740af813228a43c0828b144d02660648031051e056c05d8007020a02bc06480310132039420984a9052614cc1a1801f0de2297a082c0c900620a3c0ad800727fe40bc09a881505f502ee05d82c127fe40bc40a80c9000e146c12f40bb85820a3c0648007015f03340b840998192026401883f9015e0a3c1d080bb0286056c08288d882b712a43788a58820b1f6c1bb80c9000e1bac15981a702b6041452a415b819200c425486f08287026405780c907f20a3c1d080bb0fb600c425488d9119e1bc451f40bb8062001c1608143026a0c945e288d8815f28340578a2f06d2032451483f90586001a057c0c907f2075c0648031141a159422884a905820b3413b8347234d026606483e502b6036c0648413055a37c41728dbd017602bc8818099002e37da172c41301920ab46f8803108ca37e43638dfe82b70a3c095815b01b6032420982e51a6638fc20643f981920f920adc15b01b6032420983e51b7a37cc6f880af05e634ca0adc0db019200c40ad83e5851e041a0adc4131be211940ad86c31bf102665e08bc3082643bc87a85ab01320c1a1f1c4991bd50f865598a5f0d5e2a3a1eec1df09590f6e1ab81af099101c603886b702f10f662b1855d15650f5e51780d514690f4e1458134878b103c89883c502cf059c18082f51b45059e6cb82df1f95018e0b3806283e33f3c7eb83031f49078e0f1814d03e106f620281bd0a290f366c682df1f6d0f2e20d808714163c1c78789fd06d61a8484243b5876a0bcc1808e4c876b34f41788d3687273a846a380171d290d2e3ce8032841b08347be43179d5e0c0c75a42ef821e5502111c0f7044d078e11182ef03c63a52186c04310d10126024804d054107e60fc8e97098635220fcc1f905fe0c4c74a406780ce3a92135c0e504d50bbe18182eb1d4109ae18a837d109a162a0f1c1e3044508f62fe8eba82d705ac11e8f7705be3de211ec30105fe3dfa080cab3020228920f8c1f1047907e60fc8d44837b101416f84dc831b09ac0de818d05fe36ba135cfed1f9e0c046d3418d85ea06f20b5cd771aea0bd46bc41678a5e0bac1898d56825f3b4c1758ed48053020c014812f1b26367c17a8da8825f04bc16f82ff1fa104be7f283011f8d020e014812f02d6059c1778007010600cc0c682ef04d6032423f91c3010e0c3418082251ba10c360bd8fd08067098c14a803285df09ac1318295010605640c680339e4611fc2378033027509ae77a83011e11063673283011ca905ae014816b031909764fe82cd1415075e51e80f5141905ae94486d70542107c097816b1e2a39bc0bb917a82d74a2420f8dd6825f107c6da40ef84c60a541f783ed001616942d18f2b08ae04ea019c04d01de2244a534029805200cc097841f1b6a005c20f8ffe825f00cc01484b3096d00ce30280330d9e0b8a019c0330c0a1b441714033a9a60a74278928722024114014826d17c60394054940b1b6a0c4c7af8ea91cba0bbc186402982d600cc135812f04ba0d2c8228f67010608cc5f18eb101520bbc0f487df0fc2442c8e5831709e20a74280923f08ee47947328dd11e9a2fbc01485c10b42075c87782a510990d2e070825d80663ecc30282db1c364a1c74d82b11dd2097424f416b80660ab47d9928702d50ab61f7800921de16841f6426b9a06334c2ed82ac82d70974003408fa09e023a097c0331b0a36a4070c5db07ca4402019c0e11b0a) (q (ReplayFast.packedGroup 6 0x5c078860b005b1a0480040178006003c043814f0159005600485a10b5a000c007800b00520054020814f0212415430384ab038e09ec0a98d8d03a635c41079249038a07a46b483e90fbe175436c8686802b000c01480090b4216b40058617002e03c40e9860f249200b46dd40098006098c14a800f0002002c171802f01e20b6c0d0803d0052010400b8bfb098e47448778307002a0024a0584731121005e00b8153068501061e88dae807b003c043817b1e1e127c713402f8006003c171829500020d2c0148007010e11fc0d2802f007305ec73582251ba500be04c8c7f04e500a600582bb0359000e0018617031a00a40178da70606363430b818d0a4a14346dd90ef04a200b2017c01705be3ec45f18ffb0e56116c7fc40298006185c0c680010c1e00bc00b82df1f6233f47fd80290ea500be30b818d0c1e00046d38bfb1b760c0c6c68029005b1cac6dc40298b4216b48cf86ff0a4a0fb409883b308ea0912001c0031b4e36bc0148003005a06ec6d3402d800636bc0178da7005a12fc36b821302b900b612d802c805f000c6d7800704b600bc01c802d1b3500e60018daf000e00bc1718bfb1b4e00041fb8119097e0a7406885db0072479493b81fb015e0a2c6b48d31046e438c57a8aef0de636e2017cda700531804302837a80070004005802919fa3fb401786d71cc6212c15180e11f9e000c7fd80390c0e47347b2403981c221c408c829d01a2041428e4003800233f415180e11f9e176c301810902320a74068850308ee47947f980af1b9e0a2c001823721c62bd457786f31ff100be0058fb101fe00bc8228be31eca3fec01c8057010100e607f8be31ff641147b291011f6200bc0058157109607a4270884d0fbe083c152910b0a62000a014c029007203fc0a7860506260b6c70e849b0d723efa01cc00b06320bfc01c86b91fba1b5c72c82051eba17e41098cd11efa1e648269250807338fc12d8605005b141c136402986260f3401480071e460142014c313079a063400580290c1a3d14713849b098100a6685818d00020a74286850108ee479480284831ba63d3c82280291ed2173c11b8256801700e4757800f007a09c40058eb5005a053c752402d80163ad401c8eaf007a09c422c800f00823544179802d1d3a4a24438847d20aa4a346e1860701063af40278e8b076e3a1a020c00b042a3ad2005c0391d5e00f41388c57052a39fc0058ea505e20c0474e8d5123de010c23e81a5251a0c3475f83a7025617a48bc832f29d1002e01c8eaf007a09c422c8c5518ae02dc219806f10f2453c75e9377001601041838dc31d0e03ec0768eb8807b00e47578053007a3ad40078c5518ae0a541318449000e39fc6a882bb02be3a4c0268e870592012c903823108ae4c9431b812d1d720e9c75e8ebf0d3a156a026c067000e00e47578e7f00a6112415d804d1d3a003c034920700b2337c11591c91b86430c0ea814680b300e47578053089235442178ea500b6013474e802f00b101a602980391d5e11246a8803d1d6a034c00880071cfe057c74982bb009a3a7462982a5059602cc75f87d90e5620a40a4808b27f5019e00380391d5e39fc02984491aa2057c749842f1d4a016c0268e9d005e0aec01e8eb502260a941648e87016601663ea84de80a700e40118eae807b00e4757800f088e131a01cc0391d3a00f402985db00b23a9417f91671aa10166029803d0072038474e4053807a00e474e8eb505be0bd46a88ea523de0f9c75f872b1d8100f601c804d1d3900e601e803907be12a418980670872354201ec039086a3a9424b8ebd007a0f7c25484991bda1ae413a823e807b016401c844b01ba016201cc03d00b212a418b8437007a3ad475285f1013a1a6c01c81171b8500f6029803d0071014e254831701a6116475a83df1b8612341c880351bca0a7c22a8823104e1a843d38ebd0a7a3a2c0e2809500a601a46f6809301561df406c8175281638d206cc0f901fa280a034c069037d025645b8ea5093243646f6403d9d6a1a8475e86a31d7212a418b825501a600f4a5a88b7211a3a9424c8dec807b12a418b83df09520ccc75a86a31d721a6c3508ebd0c62465c6f68499231a3a9201cc4a9062e0f7c0778039012a466c1999196807303bc75a85c709520c5c1ef845903fa213c86d8327007238d4254803d012b37b424c84371d4900f601e8069012a465c16280d881df12a418b8eb51aa20164017845922a247040fe40599aa200bc18983df095200c422f8eb901a6027434d80ef1d6a02142e38c8d1d1617cc02c833c81df10d43568ea5092e3af206ec4a901ba093c74e8215062d03762548ea500ce0bd45e98eb4809b034c2218e7f009a00745018011092a021a026c4411d6a10a4752843b1d5e354415d815f009a3a4c077825b07d612641368ded021e0744203916f01b9074675792a11d721a8c9308e870592092a077d28f07ea3a1c2f092610d463ae205bcd5118aa10bc00b8e9d016e09cc00382bb1cfd02de217834b002e3a72054c0a9200a1a74809408da2ae235401e82a0804f06941ae402181e2042417181c728ee0fa4109872d0041001614e80e5007e00040e5808d0666009c00280f1015b4154340827a811b0ad4000829d01ca072c01f841f0ee6172c1a2808d010a02b40e881f901de001c05b829081df17f40a9805f01de) (ReplayFast.packedGroup 6 0x2a241478a97064a00a499f8ab309ae28f2014c00b051e2a5c0b28a0a80370a3c020831b0016006c505871328ce280a00dc0410036004401485248037010418d838f05ba002c0218ab30e2619cc51281b9147a006c8bc88668037002407280d3001e00040e5803f00162acc0d5810d0e9a299c7c8801b119a40743ca88eb0269006e018835d003e018c00d81c31aca054c01c404380820c6c1c782dd0086012ca33867303d5012e1b5852b15a9010e020836b00160c6c02182b3146a30048bc81ab021a1d343578a5e80873714020c00b13fa2a5c81c8a8e805b2a3c22e8a968053007409281f500160e3c559836b07a9006e0fc85110385002e004800f02620a4c13640098052002c00d8087005a00240208681052e0efc33181131ce50106004837d0052002c14b82aa805b07740044029853a004200dc28f0011004e37683088017002414e810f0081002600482850016013c004800b053a004400d8013256a232c3e6819b02360a5c00e800280370a74021400980160a74008800900520a74004872300221c44029802a801300b40298051009a006c00583a100122d3446587cd032e046c025405380160a7400880870026064c20c40518016013e14e8011021e08b400993cc805b002c02693670036002c1d080090332066c009811b005a012e0f7829d0191006e08780db04de006c14e810f02820314005800900220c2c025801301962d3446587cd28c627ea025c29d018a010e00583a100221c049ff4029a726002c14e810f010e004c8a9855480370a74087814128ae036c062800b00121c2439185710752006c8db86712706100c301827d03c208649fb80bb1f75006e087826f01b5004e0d783568017004c14e801100160d5a009c29d0022043c1ab89f3072a0c9407486ed00260a5c5eb4013a57e17bc4624009821e00240958311053a00441ab800b279a1c4433089f08017043c4f987431419002614e85250026002414993b300362e92004c00900261b2400980090052003c00e862506220a74008810f0d66084414280db0086002c6db871102a60d5c29483e08087043c14e8517028a0bf4231400b853a043c24b849b1a6a387c0ac81530852378c005806b236900a6007810f1e0e1acc1428f1901b60722009c00900520a5c14a804b02720a74403871f21ee00440738311053a00440878013010e0fcc0218ff680970a74008901d013a18e40c7871f08c500a614b8009053a043c9d98bd721860cc40bf8e0b233e45bc87b920f28525132004c009021e0a740a2832b001200a414b8535053a043c24e8311002246c411382cf06c6012c009c3cf00260d5a025c703053a004408780711e3a0a74008810f07b500a6a47817e80130a5c0044013a8d2280c02a8a0a8013004c13885350a82123c0588489053a004408792d7085211042218029050a1b5400e820101b647dc03e9481054e002c004812302a605e478e40298a6a1504138848908861104214829d0022043c005804b0052048c07b9007039a0cac0bc8db902a63c72025c311053a004408783cf010e0f2c0c98253040208247a592690012385470980771c61004e14a80130656001c14e853504260804025828505160a5c36a91f7112a1b14211818a8097084404e82970a2d004e003810f0a8a150c29a833103560e0c15e948f021a09e400982a7012e49141d78211050a02743b985168027043c009940504fa0ebc025404d853a1602025c5450a8608ba021c09d203a0d5c08781af1072289a016c087000e043c06d86950d0208b40168dfa80831c4400c403d951e280c3a18a1c8033006420d85cd002100660a28723051e00f400c827f00fe0a3400540198032002a01ec6950479006620d83c91d2200ac0af841f1a9e3ab410a83591d46060c221801907c500e601c8d8080771c4c54040399b0e125c6bf403381822a3a017c0cd14b100b6470812a802f034c002401588a21aa2004c42d1b35000e01780170012000c00580331f6e3e3410582031e9e3da42ea803b002a14947eb84f1271221ec73587df03ce442c2184015802a000c00b8033001e021c219802c806705f400a402f8422000a00bc215000500560048003002a001c12d836106b208540ad4015800600240058017029a05540178217006601bc92d80148067078c292836101ca02d2017ce471eea3e2492d82eb00de083200bc421043a01bc10b925b1dc2054471e40159c9e398c1818e6a8013000c10880030086024403682e70012002c017801509e20a048f680170066091c7b493891f1900ce001800b05ea08e47c493891ec90056017800300860244036925705ce0054004800b040e47bc16b80110066139409280391cb20bd4123403982a23df47cb808f1ea900ce08c8e591efa0abc4fc402f9e46002401940179efa3f5c3988fe0802b082c00140098006010c1f7800300860a541a591ef087e0004005847f034a08540048015182230f463f8177029a27c200ac46f04c60a54174813a8013003c94685a10b461a3c00780870d0202a4800872b2021000e0058003001e00242d08015069616740148087002e00bc952814f0212181c3408e731eda3f7480991cd1b6d00be007808704c60d2c0c480391e1d005e0be8002802b000c13182950002002c00a80170c2e03c403a803d0c1a34040c88306802f000c00780870012)))) (q (q (ReplayFast.packedGroup 6 0x840028013203a005c292827104da1dcc1a28290802f002c00b401380160ec404380130022034c99f809b004a06d400e8a14804b002c1d8809b010e27ec00ed4111baa0152009c00b0762021c01e801d0832046c009401d8016021c0da86810d4e07d400e8a14800b00940058001004e034c01080050762021c4f88681049a4cfc04d40258016000401380d3004a021c0bd83252126504409a88c70d1219ea013c011004a008400083b104c20eac1778321023600e2012c025026a4074000802714162acc0f68a24804f002c000836b2046021a012c00b010e424c000402180160084043817b00020c6424340218002034c0088021030204d41d88029004a27cc1eb8325147a129c07440258002034c008802127fa4d949c993cd13f2031c4fd402181a6004400083b1025640740e0836707621ea4501804d299e07d40a189fb13f2046c204401393e20da41d882ef01364b22000c00b010e004c0128001002227f45478445145e12c4177400181a6004c99f80090016004c012802d13fa00040438a2f083e00ac00181b70a1e009c98a808d004100b60058009002600944fe825b04da4cfc3b98a2f0016021c009802502f62a3c34092af0632231c464878f11361eb43528a6b0c7e0a6412c86ed0e7a1ccc1888709006e08ec1c3802f089e1d62012c009005a09c412d80bf001200b41388353004a106c008828900120e8c12d813500a21bb48bc82d506f20a64141845305a6011c9b881ff0aa20c14079847880a31c440288ab3088a28f417782b50236069c51240518016021c32683750e9222cc8158110805b1494012c00b010e034c0bd80530252034c000802d051a107c012805080a7002c04380d3000205ec016828d083e0094028800b065a0a0c2fe8695078209ac101896a80a3002c069832d023e0cb4069803b06f20a641a0896b04ce143410180848077198c02840258012107c0698137027e144428284e902e60094146828900a6198c01d805080a7002c19683a306f20a6411d940704ce114c7a4838680a345e438181131ccd00ee005828d20aa01e421e828322f2044c2fe8e70805b002c06983bf000604dc09f851109d2044c3318e6b05c6181c025402b8006046c29040138016021c00980510016021c02b801901a605ec01d8003051a01640158713005a28b44fd901d00a604d202cc00b010e042434090b51e1500ee08d80590e2600ea02cc00b010e14845164057861e065415a8261005a00ee288802a805b00ec38981eb15124ae44fd4013802600b4005830f02360ad40ca808700ae2a2450a868100b205ec18c82e10c9a0a240ce40598016021c0698011092a2a0202bc30f00ae034c02c405785da0c3c0b7805700b30a0c1d24057801600041cd80c504b6021c02b844f0a15015e00583190b6101560058057010d00b60058a7b005a021c82388c70f1e002c53d8059010d00b606989fd0a9e0042009c013005a015453d40598136015e0bd84ec80ab002c52c8087145e4b8446587cd073a04844fe402d8016002400c80d301b61a542fe802d00aa0d4c02b8e23045a235c02c8519145a40e451a4059a3b208cc8ab83c32422017a02ac41f08de000c7df8e8323b2455c132402d8032034c000825b005a107c0018d230a1500b6004801901a6000412d802d0aa2142c28180570a3207947fa402d80ae33d2009c013203a09fc09540138016021c016812b0d02006409a80d300260e8497e88c9113601540bd80570d4a18fc326825d0352289202bc00b063101560048353059a12a434640138016021c4f98a0d145a12d41cd831d0e2628f400992ea805b00240058087026a00b45178a2d01be00648238681147a034c464864d063205ec43b402d80160024043802d01be01464fe8a7b151e4f7c028801101a605ea016c0090016096c016827101a609b400c8772805b04d4016812900a7002c1d0808702f60144544864d0d020c6425c4051863a1e12016c9fd14f60484016404f8e7e24e200cc581003101361cd83d480670ea4019404b865a0eea01fc549007d010e0988522808304cc18f403f8a6e067a019c1ef070617fc1958299043e076c039402987420e54517400f824e003c06b401d82360bba00dc22704f2011408a400f86c6088a005c0090036002c0078029003a27ec14783f114f600cc50a80e5072a2a0406a859b0de641ec00888b9035e034c3c78a2d00021cf40e5803f0c2e059c042816b0e060b1c4c540338052006c00e828f14f627ec0da92b915010076147801d006628bc4fe800b0052003c54786f30abe111400880d3008229ac3818103019e13bc18184bb03ce3982020c28f003a00cc5178041116640ac5a6870904763e4452c404180524f4c1e94033805200cc501859b116640ac1428f9113ed00ce014801d072a0c9401981af05b228d2019c029003a0e541b583b920f6205451a902f050a0be49ff401d8012002c147933f0756068c08d8011005200744fe81cf06be00cc50b401d80120a3c99f83ab0346046c008801d007307d401e401d872a002c99f801106be14948bc86bb003900a600d800b15120a3c54b8029144a00e451e835f267e29e400892df156500e6005800f00522894505801b15120a3c54b83250d3606bc9e6801101a62acc08e8a7906560e0c0d582991dae099c27d81f7025d00a60058a0b0036) (q (ReplayFast.packedGroup 5 0x190409e8a7a8027002c00280010062021c547855d00262a5c32580a5142e0e0c13c80a3053620ec420902b1176540c81e4013801600040028a8f010e1a0404e800f00220e14069800b000200c4043802302f6007c0218fa720aa3eaa007c00b0002001401880870e22003c50b81690aca114484c88c509f21fe2007c00b000a003c54b8001000e1c44018808721860e2c051801314d6077c29f8a7b066e28bc09192b50186231446386ed107a433c191863f09fa11aa009c0050002001c547844527be28bc1af8a7a801f001400080070026285c0078a8e8027002c0008031014a021a002c00500560e5401040058016000404380310026002c3a28005002e2a0439f8001000e0c9404383b10062007401e8a1d0a5600442b2814b0c5a1c5c51a88150cc605bc15487ed009e3d0c062821b04d2297a00ec00b0e8a001400b8a810002001c1928087073e28d40d7869704fa297a00bc00b010e000400b809d259d005e00580010062021c32781350c96001431f801d00220e3c003832503721c4c013838100560c8c3768a35002e28740508815103240ac3c780248057001455940278016000400381b90062021c3258005003a00441c78a71146a11a400b8a1c804b1cd434e8760803b000400e80068043002c0008007064a021c1a88030803b0c9487683350099001601080050002001c19280310aba0ec4014801d147a009400884d1257e092496f88c5119a28b451588550f2a058c19d8134804b034c005931701ee430c0518001000e0c94043803102c2007c0bd8185102e229c19d873d026a1bb49d5401d8002001c0d78373001600740128001000e002c0d78325010e4e4434b8a56804b000400383b1000a00a401080270dda009400581af064a021c34b92eb0e1200ac52a83650bfa4212015c32507620cac015848101ee042c36e811b061607cc114402b80160a42012c00b00120ea40108001000e001401380250716122c39f81af02da03941928087006207bc019827d25760ef409a8089102a206c32780652776226c1c4821304220d540d9803f013d00960d78325004a1b6c38140278016000400381af0042001419283b1004e1dcc01286db030d009e0008bd71346034c0064025801606bc1d880870d2e05c2010c00b000a00040038325010e0ec4083802906b6283434b8a11001600760008087006209f4009d31d02690016002801300120eac0d1933f023607d400840138016000400380870062004c1ca81d90171004e0058087072a0d6c50a834f14210016002813506920e7c00b85810e46002c000809d00910016005808700024c7401840018012002c00083b104b6) (ReplayFast.packedGroup 4 0x2403d83a301a60044020870322f21c44694901503620afc1be92db00360bdc12094a88013000c0698011000200140038019061e065415a811b037a13d49ef80f51565000e0048001000a000c011835280071494005800102c200c4043817b0006003420f8013001e38fc82a8015003e2acc05e8a1c802b002c04386811f55003e005800102c2001401880871fca192c15c8ab3001e1362009c00b010e05ec0008161000a0c5415f8287008a1c0c8bc826b1fd2053c1e24003800a0004001850f0a22004c18a837d050e03ac00d40138016021c0bd80050002001c00982e31c7e181c02581bd063a1c4c7cc8217038d004e0028001200a00ec389807b0379003e000835d1c7e179401d400580020014018800f0aba2a3a007c00b000200c404380050d0200744648791122a005403088c70f1e231442a80070026003c53588f7002e19243218a8f09d61eb4269878b0c32199a00bc00b000200c404380050d0200744648791122a0054030889b118a20f40078017152e114404e88f7014e11ac35280a3006a024c17885c70f16430c4178a1721b61d7c0b480e3067100760058009001e00440028087207a411c1c68029267a29ea00bc00b001200140098a6b010e1a040078011000200c4325856328620dc4459945b28b240ac52c8a2f208e))) (q (ReplayFast.packedGroup 2 0xa1c051917907321d1a004c005001a0a340018001000e2acc00482b5147a1114007c0d300210026002800d051a289400080070202000c0698009002201ec8bc8a7906de0172006c00b000a0004004807b001a0b34184837f056e19b48cf870504fe090c66290ab0bfa13143318113186d003600080050006) (q (ReplayFast.packedGroup 1 0x40038031010e0f64004864b017a004450e86f30e8e22e43c787a5037a01ec33180d7001d004600580010062021c004864b000a003414683d9057e) (ReplayFast.packedGroup 0 0x160014006828d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35234 : (runProg 6 (evenMask 217) (s35234,get4 s35234 0) p35234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h39 h60 h63 h64 h72 h76 h80 h84 h88 h103 h106 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s35234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R Z7839 u64 64),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R (R Z4742 u8 8) u72 72) u76 76),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1811,(R Z6044 u80 80),Z1811,Z1811⟩,⟨(R u113 Z2602 113),Z7082,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3767,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u88 Z1231 88),(R (R (R Z4842 u8 8) u72 72) u106 106),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1966,(R (R Z6348 u64 64) u80 80),Z1966,Z1966⟩,⟨(R u63 (R u39 Z2795 39) 63),Z7311,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨Z472,(R (R Z4011 u8 8) u72 72),Z472,Z472⟩,⟨Z1404,(R Z4973 u76 76),Z1404,Z1404⟩,⟨(R u108 Z2217 108),Z6654,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2994 u124 124),(R Z7464 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z696,Z4212,Z696,Z696⟩,⟨(R u93 Z1531 93),Z5528,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z6840,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,⟨Z3319,Z7707,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R (R Z4763 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z6150,Z1837,Z1837⟩,⟨(R u84 Z2667 84),Z7147,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z244,Z3841,Z244,Z244⟩,⟨(R u93 Z1293 93),(R (R Z4866 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1993 39),Z6420,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2846,Z7364,Z2846,Z2846⟩⟩,⟨⟨Z518,(R (R Z4035 u8 8) u72 72),Z518,Z518⟩,⟨(R u60 Z1426 60),(R Z5010 u76 76),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 (R (R Z2290 u76 76) u106 106) 108),Z6692,(R u108 (R (R Z2290 u76 76) u106 106) 108),(R u108 (R (R Z2290 u76 76) u106 106) 108)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7492,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),Z4431,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5666,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2506 113),Z6859,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,Z7738,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1124 88),(R (R Z4800 u8 8) u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u108 Z1858 108),(R Z6236 u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2736,Z7240,Z2736,Z2736⟩⟩,⟨⟨Z298,Z3880,Z298,Z298⟩,⟨Z1342,(R Z4906 u76 76),Z1342,Z1342⟩,⟨Z2070,Z6528,Z2070,Z2070⟩,⟨Z2877,(R Z7397 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R Z559 u76 76),(R Z4081 u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5127,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2319 109),(R Z6763 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7540,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z803 u8 8),Z4556,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u88 Z1637 88),Z5958,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2522,(R Z6916 u64 64),Z2522,Z2522⟩,⟨Z3456,(R Z7767 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1161,(R (R Z4820 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1937,(R Z6312 u80 80),Z1937,Z1937⟩,⟨Z2772,Z7269,Z2772,Z2772⟩⟩,⟨⟨Z406,(R (R Z3984 u8 8) u72 72),Z406,Z406⟩,⟨Z1365,(R Z4933 u76 76),Z1365,Z1365⟩,⟨Z2153,Z6580,Z2153,Z2153⟩,⟨(R u113 Z2921 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z588 u44 44),Z4138,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1499 93),(R Z5261 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),(R Z6791 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7609,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z934,(R Z4666 u106 106),Z934,Z934⟩,⟨Z1723,Z5996,Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z7047,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3503,(R Z7795 u64 64),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R Z7845 u64 64),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R (R Z4747 u8 8) u72 72) u76 76),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1815,Z6062,Z1815,Z1815⟩,⟨(R u113 Z2612 113),Z7087,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3794,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z4847 u8 8) u72 72),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1971,Z6368,Z1971,Z1971⟩,⟨(R u63 Z2802 63),Z7323,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z483,(R (R Z4016 u8 8) u72 72),Z483,Z483⟩,⟨Z1409,(R Z4980 u76 76),Z1409,Z1409⟩,⟨(R u108 Z2221 108),Z6668,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z2999,(R Z7474 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z719 u80 80),Z4232,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1535 93),Z5540,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u108 Z2467 108),Z6845,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3326,(R Z7711 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1091,(R (R Z4770 u8 8) u72 72),Z1091,Z1091⟩,⟨(R u108 Z1846 108),(R Z6176 u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2681,Z7165,Z2681,Z2681⟩⟩,⟨⟨(R Z268 u8 8),Z3860,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1310,(R (R Z4872 u8 8) u72 72),Z1310,Z1310⟩,⟨Z2030,Z6436,Z2030,Z2030⟩,⟨(R (R Z2865 u24 24) u64 64),Z7372,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4044 u8 8) u72 72),Z531,Z531⟩,⟨Z1440,(R Z5019 u76 76),Z1440,Z1440⟩,⟨(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u124 124),(R Z6706 u64 64),(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u124 124)⟩,⟨(R Z3051 u127 127),Z7513,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z778,(R Z4486 u106 106),Z778,Z778⟩,⟨(R u93 Z1590 93),(R Z5754 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),Z6869,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3382,Z7743,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1131,(R (R Z4804 u8 8) u72 72),Z1131,Z1131⟩,⟨(R u108 Z1862 108),Z6272,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2746,Z7248,Z2746,Z2746⟩⟩,⟨⟨(R u39 Z315 39),Z3884,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1347,(R Z4912 u76 76),Z1347,Z1347⟩,⟨(R (R Z2080 u72 72) u103 103),Z6538,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u88 Z2881 88),(R Z7405 u80 80),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4096 u76 76) u106 106),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1487 93),Z5208,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z6771,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7544,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4599,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1650 88),Z5968,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2526 49),(R Z6944 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3463,Z7772,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1172 u24 24),(R (R Z4826 u8 8) u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1946,(R Z6320 u80 80),Z1946,Z1946⟩,⟨Z2776,Z7281,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z3994 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1374,(R Z4954 u76 76),Z1374,Z1374⟩,⟨(R Z2158 u44 44),Z6592,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2934 113),(R Z7448 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4163 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),Z5275,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),(R Z6805 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3304,(R Z7622 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R Z959 u20 20),Z4687,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1736,Z6008,Z1736,Z1736⟩,⟨(R u113 Z2558 113),Z7064,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3528,Z7805,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R Z7850 u64 64),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4754 u8 8) u72 72),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1821,(R Z6098 u64 64),Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z7093,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3801,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z4853 u8 8) u72 72),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1975,Z6382,Z1975,Z1975⟩,⟨(R Z2835 u127 127),Z7351,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4025 u8 8) u72 72),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1413,(R Z4991 u76 76),Z1413,Z1413⟩,⟨(R u108 Z2225 108),Z6674,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7480 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z724,Z4248,Z724,Z724⟩,⟨(R u29 Z1555 29),(R Z5570 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2475,Z6850,Z2475,Z2475⟩,⟨Z3335,Z7725,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,(R (R Z4774 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1850,Z6204,Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R Z7172 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z282,Z3868,Z282,Z282⟩,⟨Z1322,(R (R (R Z4885 u8 8) u72 72) u106 106),Z1322,Z1322⟩,⟨(R u39 Z2035 39),Z6496,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2869,Z7383,Z2869,Z2869⟩⟩,⟨⟨Z537,(R Z4054 u76 76),Z537,Z537⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5038 u76 76) u106 106),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2306 45),(R Z6730 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3067 60),Z7523,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z784,Z4492,Z784,Z784⟩,⟨Z1606,Z5775,Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z6875,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3424,(R Z7747 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z87,Z3691,Z87,Z87⟩,⟨(R u88 Z1135 88),(R (R Z4809 u8 8) u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6288,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2752,Z7257,Z2752,Z2752⟩⟩,⟨⟨Z340,(R (R (R Z3974 u8 8) u72 72) u76 76),Z340,Z340⟩,⟨Z1354,(R Z4922 u76 76),Z1354,Z1354⟩,⟨(R u45 Z2084 45),Z6550,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u88 Z2885 88),(R (R Z7422 u64 64) u80 80),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z568,(R Z4106 u76 76),Z568,Z568⟩,⟨(R u93 Z1491 93),Z5226,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R Z6778 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3196,Z7559,Z3196,Z3196⟩⟩,⟨⟨Z883,Z4616,Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5976,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z7022,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3471,Z7782,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1181 88),(R (R (R Z4831 u8 8) u72 72) u106 106),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1953,(R Z6334 u80 80),Z1953,Z1953⟩,⟨Z2781,Z7287,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3999 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,(R Z4960 u76 76),Z1383,Z1383⟩,⟨Z2189,Z6610,Z2189,Z2189⟩,⟨(R u60 Z2957 60),(R Z7453 u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4175,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),Z5429,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),(R Z6817 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7689,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z968 84),(R (R (R Z4733 u8 8) u72 72) u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1761,Z6016,Z1761,Z1761⟩,⟨(R u49 Z2578 49),(R Z7072 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3540,Z7810,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1039 84),(R (R Z4758 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1828,Z6128,Z1828,Z1828⟩,⟨(R u60 Z2633 60),Z7124,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3827,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1984 39),Z6396,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7356,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4030 u8 8) u72 72),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1419,(R Z4998 u76 76),Z1419,Z1419⟩,⟨Z2232,Z6681,Z2232,Z2232⟩,⟨(R u63 Z3018 63),(R (R Z7485 u64 64) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z748 u47 47),(R Z4343 u106 106),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u29 Z1565 29),Z5615,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2493 49),Z6854,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3351,(R Z7732 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1116 u24 24),(R (R Z4779 u8 8) u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1854,Z6224,Z1854,Z1854⟩,⟨(R u113 Z2720 113),(R Z7199 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3876,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1330,(R (R Z4892 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2044,Z6514,Z2044,Z2044⟩,⟨(R u88 Z2873 88),(R Z7391 u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z555,(R Z4070 u76 76),Z555,Z555⟩,⟨(R u29 Z1473 29),(R Z5052 u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z6755,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 (R Z3076 u44 44) 60),Z7534,(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨Z793,(R Z4527 u106 106),Z793,Z793⟩,⟨(R Z1629 u64 64),(R Z5848 u106 106),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2518 113),(R Z6882 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3451,Z7760,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,(R (R Z4815 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1924,(R Z6296 u80 80),Z1924,Z1924⟩,⟨Z2764,(R Z7264 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3979 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1358,(R Z4927 u76 76),Z1358,Z1358⟩,⟨(R u109 Z2122 109),(R Z6566 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R Z7439 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z576,Z4123,Z576,Z576⟩,⟨(R u93 Z1495 93),Z5245,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),(R Z6785 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3208,(R Z7596 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u84 Z920 84),(R Z4656 u106 106),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5988,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z7032,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,Z7789,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,(R (R Z4836 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1960,(R Z6341 u80 80),Z1960,Z1960⟩,⟨Z2785,(R Z7302 u80 80),Z2785,Z2785⟩⟩,⟨⟨Z460,(R (R Z4006 u8 8) u72 72),Z460,Z460⟩,⟨Z1391,(R Z4968 u76 76),Z1391,Z1391⟩,⟨(R (R Z2210 u44 44) u47 47),Z6620,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z2965,(R Z7459 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z688,Z4184,Z688,Z688⟩,⟨(R u93 Z1527 93),Z5471,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),Z6833,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7699,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z979,(R (R (R Z4738 u8 8) u72 72) u76 76),Z979,Z979⟩,⟨(R u39 Z1770 39),Z6024,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2588 49),(R Z7077 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3561,(R Z7816 u64 64),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R Z7841 u64 64),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R (R (R Z4744 u8 8) u72 72) u76 76) u106 106),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R Z1812 u103 103),Z6046,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2603 113),Z7084,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3773,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R Z4843 u8 8) u72 72),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1967,Z6352,Z1967,Z1967⟩,⟨(R u63 Z2796 63),Z7312,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z475,(R (R Z4012 u8 8) u72 72),Z475,Z475⟩,⟨Z1406,(R Z4975 u76 76),Z1406,Z1406⟩,⟨(R u108 Z2218 108),Z6656,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7465 u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z714,(R Z4226 u106 106),Z714,Z714⟩,⟨(R u93 Z1532 93),Z5530,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2459 u47 47) u64 64),Z6842,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,⟨Z3320,Z7708,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),(R (R Z4764 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1839 u44 44),Z6156,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u84 Z2670 84),Z7148,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1304,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1304,Z1304⟩,⟨(R u39 Z1996 39),Z6428,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2852,Z7368,Z2852,Z2852⟩⟩,⟨⟨Z519,(R (R Z4036 u8 8) u72 72),Z519,Z519⟩,⟨(R u60 Z1429 60),(R (R Z5014 u76 76) u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u124 124),(R Z6698 u64 64),(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u124 124),(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u124 124)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7493,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4442 u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1580 93),Z5670,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z6860,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,Z7739,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1125 88),(R (R Z4801 u8 8) u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u108 Z1859 108),Z6244,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2737,Z7244,Z2737,Z2737⟩⟩,⟨⟨(R Z299 u72 72),Z3881,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1343,(R Z4907 u76 76),Z1343,Z1343⟩,⟨Z2073,(R Z6532 u64 64),Z2073,Z2073⟩,⟨Z2878,(R Z7400 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R Z560 u76 76),(R Z4088 u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1484 93),(R Z5141 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z6766,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7541,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4584,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 Z1641 88),Z5960,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2523 49),(R Z6931 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3458,(R Z7768 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1165,(R (R Z4821 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1939,(R Z6314 u80 80),Z1939,Z1939⟩,⟨Z2773,(R Z7271 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3990 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,(R Z4935 u76 76),Z1368,Z1368⟩,⟨Z2154,Z6582,Z2154,Z2154⟩,⟨(R u113 Z2927 113),(R Z7444 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z589 u44 44),Z4152,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1500,Z5268,Z1500,Z1500⟩,⟨(R u45 Z2337 45),(R (R Z6792 u64 64) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7610,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z936,(R Z4667 u106 106),Z936,Z936⟩,⟨Z1729,Z5998,Z1729,Z1729⟩,⟨(R u113 Z2555 113),(R Z7052 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3505,(R Z7796 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7846,(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R (R Z4749 u8 8) u72 72) u76 76),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R Z1817 u103 103),Z6072,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),Z7089,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3795,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z4849 u8 8) u72 72),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1972,Z6369,Z1972,Z1972⟩,⟨(R u63 (R u39 Z2804 39) 63),(R Z7331 u64 64),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z491,(R (R (R Z4022 u8 8) u72 72) u106 106),Z491,Z491⟩,⟨Z1410,(R Z4981 u76 76),Z1410,Z1410⟩,⟨(R u108 Z2222 108),(R Z6670 u64 64),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7475 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z720 u80 80),Z4238,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1536 93),Z5547,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2469,Z6846,Z2469,Z2469⟩,⟨Z3328,Z7721,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R (R Z4771 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1847,Z6180,Z1847,Z1847⟩,⟨(R u49 Z2682 49),(R Z7166 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3861,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1316,(R (R Z4874 u8 8) u72 72),Z1316,Z1316⟩,⟨(R u39 Z2031 39),Z6440,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7373,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z533,(R Z4050 u76 76),Z533,Z533⟩,⟨(R u84 Z1441 84),(R (R Z5022 u76 76) u106 106),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2298 45),(R Z6708 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3054 60),Z7514,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z780,(R Z4487 u106 106),Z780,Z780⟩,⟨(R u93 Z1591 93),Z5759,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),Z6871,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,Z7744,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3686,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1132 88),(R (R (R Z4806 u8 8) u72 72) u106 106),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u108 Z1864 108),Z6274,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2748,Z7249,Z2748,Z2748⟩⟩,⟨⟨(R u39 Z316 39),Z3885,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1349,(R (R Z4914 u76 76) u106 106),Z1349,Z1349⟩,⟨(R (R Z2081 u72 72) u103 103),Z6540,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u88 Z2882 88),(R Z7409 u80 80),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z564,(R Z4098 u76 76),Z564,Z564⟩,⟨(R u93 Z1488 93),Z5209,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z6774,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7545 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4607,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1655 u80 80),(R Z5970 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2527 49),(R (R Z6945 u64 64) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3464,Z7773,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1175 88),(R (R Z4827 u8 8) u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1948,(R Z6328 u80 80),Z1948,Z1948⟩,⟨Z2777,(R Z7282 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3995 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,(R Z4955 u76 76),Z1376,Z1376⟩,⟨(R Z2159 u44 44),Z6596,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2942,(R Z7450 u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4164 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1504 29),(R Z5296 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),Z6809,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3305,Z7625,Z3305,Z3305⟩⟩,⟨⟨(R Z960 u20 20),Z4688,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1750,Z6010,Z1750,Z1750⟩,⟨Z2575,Z7066,Z2575,Z2575⟩,⟨Z3531,Z7806,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7851 u64 64),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z4755 u8 8) u72 72),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1822,(R Z6100 u64 64),Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R Z7094 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3813,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,(R (R Z4854 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1976,Z6384,Z1976,Z1976⟩,⟨(R Z2836 u103 103),(R Z7352 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4027 u8 8) u72 72),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1414,(R Z4992 u76 76),Z1414,Z1414⟩,⟨Z2229,Z6676,Z2229,Z2229⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7481 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z729,Z4332,Z729,Z729⟩,⟨(R u29 Z1556 29),(R Z5601 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u108 Z2478 108),Z6851,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3337,Z7728,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,(R (R Z4775 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1851,Z6212,Z1851,Z1851⟩,⟨(R u113 Z2713 113),Z7183,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z290,Z3873,Z290,Z290⟩,⟨Z1323,(R (R (R Z4887 u8 8) u72 72) u106 106),Z1323,Z1323⟩,⟨(R u39 Z2036 39),Z6500,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u88 Z2870 88),Z7386,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z550,(R Z4055 u76 76),Z550,Z550⟩,⟨(R u29 Z1468 29),(R (R Z5040 u76 76) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6733 u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7530 u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z787,Z4500,Z787,Z787⟩,⟨Z1612,Z5777,Z1612,Z1612⟩,⟨(R u113 Z2515 113),Z6876,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3427,Z7754,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3707,Z88,Z88⟩,⟨(R u88 Z1136 88),(R (R Z4811 u8 8) u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1905 109),(R Z6289 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z7259,Z2754,Z2754⟩⟩,⟨⟨Z343,(R (R (R Z3975 u8 8) u72 72) u76 76),Z343,Z343⟩,⟨Z1355,(R Z4923 u76 76),Z1355,Z1355⟩,⟨(R u45 Z2089 45),Z6552,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u88 Z2886 88),(R Z7434 u80 80),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z570,(R Z4114 u76 76),Z570,Z570⟩,⟨(R u93 Z1492 93),(R Z5228 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,(R Z6782 u80 80),Z2329,Z2329⟩,⟨Z3198,Z7580,Z3198,Z3198⟩⟩,⟨⟨(R Z904 u20 20),(R Z4650 u106 106),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5978,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R Z7026 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3488,Z7784,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1182 88),(R (R Z4832 u8 8) u72 72),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1954,(R Z6336 u80 80),Z1954,Z1954⟩,⟨Z2782,(R Z7289 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4002 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,(R Z4962 u76 76),Z1388,Z1388⟩,⟨Z2203,Z6612,Z2203,Z2203⟩,⟨(R u60 Z2958 60),(R Z7455 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4176,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),Z5443,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z6829,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7691,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z970 84),(R (R (R Z4734 u8 8) u72 72) u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1762 u106 106),Z6018,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2579 49),(R Z7073 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3542,(R Z7811 u64 64),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,(R (R Z4759 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1830,Z6136,Z1830,Z1830⟩,⟨(R u60 Z2639 60),Z7132,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z4861 u8 8) u72 72) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1987 39),(R Z6400 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2840,Z7357,Z2840,Z2840⟩⟩,⟨⟨Z512,(R (R Z4031 u8 8) u72 72),Z512,Z512⟩,⟨(R u60 Z1420 60),(R Z5003 u76 76),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2235,Z6682,Z2235,Z2235⟩,⟨Z3041,(R Z7486 u80 80),Z3041,Z3041⟩⟩,⟨⟨(R Z750 u47 47),Z4356,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5653,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2497 49),(R Z6855 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3352,Z7733,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1117 u24 24),(R (R Z4780 u8 8) u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z1855 108),Z6228,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2726 113),(R Z7200 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3877,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1333,(R (R Z4894 u8 8) u72 72),Z1333,Z1333⟩,⟨(R Z2056 u8 8),Z6516,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2874,Z7393,Z2874,Z2874⟩⟩,⟨⟨Z556,(R Z4074 u76 76),Z556,Z556⟩,⟨(R u29 Z1474 29),Z5104,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),Z6756,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7536,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z796,Z4532,Z796,Z796⟩,⟨(R (R Z1630 u24 24) u64 64),Z5874,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6883 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3452,Z7761,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3713,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1146,(R (R Z4816 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1925,(R Z6300 u80 80),Z1925,Z1925⟩,⟨Z2768,Z7266,Z2768,Z2768⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z3980 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1359,(R Z4928 u76 76),Z1359,Z1359⟩,⟨(R Z2133 u106 106),(R Z6568 u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2902 49),(R Z7440 u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z577,Z4124,Z577,Z577⟩,⟨(R u93 Z1496 93),(R Z5251 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),(R Z6787 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3209,Z7597,Z3209,Z3209⟩⟩,⟨⟨(R u84 Z923 84),(R Z4658 u106 106),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5990,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7035 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,(R Z7790 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1200,(R (R Z4838 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1961,(R Z6342 u80 80),Z1961,Z1961⟩,⟨Z2786,(R Z7303 u80 80),Z2786,Z2786⟩⟩,⟨⟨Z465,(R (R Z4007 u8 8) u72 72),Z465,Z465⟩,⟨Z1395,(R Z4969 u76 76),Z1395,Z1395⟩,⟨(R (R Z2211 u44 44) u47 47),Z6624,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z2979,(R (R Z7460 u64 64) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z693,Z4195,Z693,Z693⟩,⟨(R u93 Z1528 93),(R Z5474 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z6835,Z2435,Z2435⟩,⟨(R Z3316 u124 124),Z7703,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z980,(R (R (R Z4739 u8 8) u72 72) u76 76),Z980,Z980⟩,⟨Z1789,(R Z6026 u64 64),Z1789,Z1789⟩,⟨(R u49 Z2589 49),(R Z7078 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3564,(R Z7817 u64 64),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3583,(R Z7842 u64 64),(R u1 Z11 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R (R Z4745 u8 8) u72 72) u76 76),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R Z1813 u103 103),Z6052,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2604 113),Z7085,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3774,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R Z4844 u8 8) u72 72),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1968,Z6360,Z1968,Z1968⟩,⟨(R u39 Z2797 39),Z7314,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z476,(R (R Z4014 u8 8) u72 72),Z476,Z476⟩,⟨Z1407,(R Z4977 u76 76),Z1407,Z1407⟩,⟨(R u108 Z2219 108),Z6660,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7466 u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z715,(R Z4227 u106 106),Z715,Z715⟩,⟨(R u93 Z1533 93),Z5533,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z6843,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,⟨Z3323,Z7709,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R (R Z4766 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1842 u44 44),(R Z6168 u64 64),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u84 Z2673 84),Z7149,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z256,Z3858,Z256,Z256⟩,⟨Z1307,(R (R Z4870 u8 8) u72 72),Z1307,Z1307⟩,⟨(R (R u39 Z1998 39) u47 47),Z6430,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R Z2861 u64 64),(R Z7369 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z522,(R (R Z4042 u8 8) u72 72),Z522,Z522⟩,⟨(R u60 Z1432 60),(R Z5015 u76 76),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u106 106) 108) u124 124),(R Z6700 u64 64),(R (R u108 (R (R Z2292 u76 76) u106 106) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u106 106) 108) u124 124)⟩,⟨(R Z3049 u124 124),Z7495,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4443 u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),Z5694,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z6861,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3373,(R Z7740 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,(R (R Z4802 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1860,Z6252,Z1860,Z1860⟩,⟨Z2743,Z7245,Z2743,Z2743⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨Z1345,(R Z4910 u76 76),Z1345,Z1345⟩,⟨(R Z2077 u103 103),Z6534,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u88 Z2879 88),(R Z7402 u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4094 u76 76) u106 106),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1485 93),(R Z5150 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z6769,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,Z7542,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4594 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 Z1643 88),Z5962,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2524 49),(R Z6938 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,Z7770,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,(R (R Z4822 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1943,(R Z6316 u80 80),Z1943,Z1943⟩,⟨Z2774,Z7278,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3991 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,(R Z4952 u76 76),Z1369,Z1369⟩,⟨Z2156,Z6584,Z2156,Z2156⟩,⟨(R u113 Z2928 113),(R Z7445 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z591 u44 44),Z4156,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u29 Z1501 29),(R Z5270 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z6798,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7611 u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4668 u106 106),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1730,Z6000,Z1730,Z1730⟩,⟨(R u113 Z2556 113),Z7054,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3506,Z7803,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R Z7847 u64 64),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4751 u8 8) u72 72),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1818,Z6080,Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z7091,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3799,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u88 Z1242 88),(R (R Z4850 u8 8) u72 72),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1973,Z6370,Z1973,Z1973⟩,⟨(R u63 (R u39 Z2807 39) 63),Z7345,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z502,(R (R (R Z4023 u8 8) u72 72) u106 106),Z502,Z502⟩,⟨Z1411,(R (R Z4984 u76 76) u106 106),Z1411,Z1411⟩,⟨(R u108 Z2223 108),(R Z6672 u64 64),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u60 Z3003 60),(R Z7477 u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4239,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,Z5549,Z1553,Z1553⟩,⟨(R u108 Z2472 108),(R Z6847 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3331,(R Z7722 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1101,(R (R Z4772 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1848,Z6192,Z1848,Z1848⟩,⟨(R u49 Z2694 49),Z7168,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3864,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1318,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1318,Z1318⟩,⟨(R u39 Z2032 39),Z6444,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2867,Z7375,Z2867,Z2867⟩⟩,⟨⟨Z534,(R Z4051 u76 76),Z534,Z534⟩,⟨(R u84 Z1444 84),(R Z5025 u76 76),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2299 45),(R Z6712 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3056 60),Z7516,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z781,(R Z4488 u106 106),Z781,Z781⟩,⟨(R u93 Z1593 93),(R Z5770 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),Z6872,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3418,Z7745,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1133 88),(R (R Z4807 u8 8) u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1867,Z6284,Z1867,Z1867⟩,⟨Z2749,Z7251,Z2749,Z2749⟩⟩,⟨⟨(R u39 Z320 39),Z3886,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1350,(R Z4917 u76 76),Z1350,Z1350⟩,⟨(R Z2082 u72 72),Z6546,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2883,(R (R Z7410 u64 64) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z566,(R Z4099 u76 76),Z566,Z566⟩,⟨(R u93 Z1489 93),Z5223,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z6775,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7552,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4608,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1659,(R Z5972 u80 80),Z1659,Z1659⟩,⟨(R u49 Z2528 49),(R Z7000 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3465,Z7774,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1177 88),(R (R Z4828 u8 8) u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1949,(R Z6330 u80 80),Z1949,Z1949⟩,⟨Z2778,Z7285,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3996 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1378,(R Z4957 u76 76),Z1378,Z1378⟩,⟨(R Z2160 u44 44),(R Z6600 u64 64),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2946,(R Z7451 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4168,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),Z5419,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z6810,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3306,(R Z7629 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z962,Z4704,Z962,Z962⟩,⟨(R Z1759 u106 106),Z6012,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2576 49),(R Z7067 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3536,(R Z7807 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R Z7852 u64 64),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4756 u8 8) u72 72),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1824,(R Z6112 u80 80),Z1824,Z1824⟩,⟨Z2626,(R Z7106 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R (R Z4855 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1978 39),Z6388,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7353,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4028 u8 8) u72 72),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1416,(R Z4993 u76 76),Z1416,Z1416⟩,⟨Z2230,Z6678,Z2230,Z2230⟩,⟨(R u60 Z3009 60),(R (R Z7482 u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z746 u47 47),Z4336,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5606,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2485 u80 80),Z6852,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3339,(R Z7729 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1113,(R (R (R Z4777 u8 8) u72 72) u106 106),Z1113,Z1113⟩,⟨(R u108 Z1852 108),Z6214,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2714 113),(R Z7187 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z291,Z3874,Z291,Z291⟩,⟨Z1324,(R (R Z4889 u8 8) u72 72),Z1324,Z1324⟩,⟨(R u39 Z2038 39),Z6504,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2871,(R Z7387 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z551,(R Z4062 u76 76),Z551,Z551⟩,⟨(R u29 Z1469 29),(R Z5043 u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),(R Z6747 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7531,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z789,Z4507,Z789,Z789⟩,⟨(R Z1627 u24 24),Z5784,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2516 113),(R Z6877 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3434,Z7757,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1137 88),(R (R Z4813 u8 8) u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1906 109),(R Z6290 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,Z7260,Z2757,Z2757⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R Z3976 u8 8) u72 72) u76 76),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1356,(R Z4925 u76 76),Z1356,Z1356⟩,⟨(R u45 Z2090 45),Z6556,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2887,(R Z7435 u80 80),Z2887,Z2887⟩⟩,⟨⟨Z571,(R Z4115 u76 76),Z571,Z571⟩,⟨(R u93 Z1493 93),Z5233,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),(R Z6783 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3205,(R Z7587 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z906 u20 20),(R Z4651 u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5980,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z7029,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3489,Z7785,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1184 88),(R (R Z4833 u8 8) u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1956,(R Z6338 u80 80),Z1956,Z1956⟩,⟨Z2783,(R Z7291 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z455,(R (R Z4003 u8 8) u72 72),Z455,Z455⟩,⟨Z1389,(R Z4964 u76 76),Z1389,Z1389⟩,⟨Z2205,Z6614,Z2205,Z2205⟩,⟨(R u60 Z2959 60),(R Z7456 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z671,Z4182,Z671,Z671⟩,⟨(R u29 Z1509 29),Z5445,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),Z6830,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7696 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z971 84),(R (R (R Z4736 u8 8) u72 72) u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1763 u106 106),Z6020,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2586 49),(R Z7074 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3543,Z7813,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3618,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z4761 u8 8) u72 72) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z6140,Z1831,Z1831⟩,⟨(R u60 Z2645 60),(R Z7136 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),(R (R Z4863 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1989 39),Z6408,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2841,(R Z7361 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z513,(R (R Z4032 u8 8) u72 72),Z513,Z513⟩,⟨(R u60 Z1423 60),(R (R Z5005 u76 76) u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2241,Z6684,Z2241,Z2241⟩,⟨Z3045,(R (R Z7487 u64 64) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z767,Z4364,Z767,Z767⟩,⟨(R u29 Z1567 29),Z5654,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2498 49),Z6857,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3353,Z7735,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1119 u24 24),(R (R Z4782 u8 8) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1856,(R Z6230 u64 64),Z1856,Z1856⟩,⟨Z2731,(R (R Z7201 u64 64) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z296 u72 72),Z3878,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1336,(R (R Z4896 u8 8) u72 72),Z1336,Z1336⟩,⟨Z2067,Z6520,Z2067,Z2067⟩,⟨(R u88 Z2875 88),(R Z7394 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z557,(R Z4075 u76 76),Z557,Z557⟩,⟨(R u29 Z1475 29),Z5117,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2317 109),Z6758,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7537,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z798 u8 8),Z4546,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R Z1631 u24 24) u64 64),Z5954,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2520 113),(R Z6886 u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3454,(R Z7762 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3715,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1148,(R (R Z4817 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1928,(R Z6308 u80 80),Z1928,Z1928⟩,⟨Z2769,Z7267,Z2769,Z2769⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z3982 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1360,(R (R Z4930 u76 76) u106 106),Z1360,Z1360⟩,⟨Z2144,Z6572,Z2144,Z2144⟩,⟨(R u49 Z2908 49),(R Z7441 u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z579,Z4131,Z579,Z579⟩,⟨(R u93 Z1497 93),Z5256,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),(R Z6788 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u63 Z3229 63),(R Z7604 u64 64),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4659 u106 106),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5992,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7036 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,(R Z7793 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3764,Z139,Z139⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z4839 u8 8) u72 72),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1962,(R Z6344 u80 80),Z1962,Z1962⟩,⟨Z2787,(R Z7305 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z466,(R (R Z4008 u8 8) u72 72),Z466,Z466⟩,⟨Z1396,(R Z4970 u76 76),Z1396,Z1396⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6626 u64 64),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z2990,(R Z7462 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z694,Z4202,Z694,Z694⟩,⟨(R u93 Z1529 93),Z5521,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R Z6838 u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3317,(R Z7704 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z988,(R (R (R Z4740 u8 8) u72 72) u76 76),Z988,Z988⟩,⟨Z1799,(R Z6028 u64 64),Z1799,Z1799⟩,⟨(R u49 Z2590 49),(R Z7080 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3566,Z7835,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3585,Z7844,(R u1 Z18 1)⟩,⟨(R u84 Z1025 84),(R (R (R Z4746 u8 8) u72 72) u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1814 u103 103),Z6060,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),Z7086,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3793,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1236 88),(R (R Z4845 u8 8) u72 72),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1969,Z6362,Z1969,Z1969⟩,⟨(R u63 (R u39 Z2801 39) 63),(R Z7319 u64 64),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z478,(R (R Z4015 u8 8) u72 72),Z478,Z478⟩,⟨Z1408,(R Z4979 u76 76),Z1408,Z1408⟩,⟨(R u108 Z2220 108),Z6664,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7467 u64 64) u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4228 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5535 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u108 Z2466 108),Z6844,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3325,Z7710,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨(R u93 Z1083 93),(R (R Z4769 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,Z6170,Z1845,Z1845⟩,⟨(R Z2675 u124 124),(R Z7162 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z267,Z3859,Z267,Z267⟩,⟨Z1309,(R (R Z4871 u8 8) u72 72),Z1309,Z1309⟩,⟨(R (R u39 Z2001 39) u47 47),Z6432,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7371,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z524,(R (R Z4043 u8 8) u72 72),Z524,Z524⟩,⟨(R Z1434 u20 20),(R Z5017 u76 76),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6704,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7500 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z776,Z4446,Z776,Z776⟩,⟨(R u93 Z1582 93),(R Z5736 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),(R Z6862 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3375,Z7742,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3682,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,(R (R Z4803 u8 8) u72 72),Z1128,Z1128⟩,⟨(R u108 Z1861 108),Z6260,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2744,(R Z7247 u64 64),Z2744,Z2744⟩⟩,⟨⟨Z314,Z3883,Z314,Z314⟩,⟨Z1346,(R Z4911 u76 76),Z1346,Z1346⟩,⟨(R (R Z2079 u72 72) u103 103),Z6536,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2880,(R Z7403 u80 80),Z2880,Z2880⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4095 u76 76) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1486 93),Z5153,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z6770,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7543,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4596 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1647 88),Z5966,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2525 49),(R Z6941 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3462,Z7771,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1170 u24 24),(R (R Z4824 u8 8) u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1945,(R Z6318 u80 80),Z1945,Z1945⟩,⟨Z2775,Z7280,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3992 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,(R Z4953 u76 76),Z1370,Z1370⟩,⟨(R Z2157 u44 44),Z6588,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2933 113),(R Z7447 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z618,(R Z4162 u106 106),Z618,Z618⟩,⟨(R u29 Z1502 29),Z5271,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),Z6801,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7618,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R Z958 u20 20),Z4686,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1735,Z6006,Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z7060,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3527,Z7804,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R Z7848 u64 64),(R u65 Z22 65)⟩,⟨(R u84 Z1030 84),(R (R Z4753 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1819,Z6082,Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z7092,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3800,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R (R Z4852 u8 8) u72 72) u106 106),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1974,Z6380,Z1974,Z1974⟩,⟨(R (R Z2834 u103 103) u127 127),Z7349,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4024 u8 8) u72 72) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1412,(R Z4989 u76 76),Z1412,Z1412⟩,⟨(R u108 Z2224 108),Z6673,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7478 u64 64) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z722,Z4247,Z722,Z722⟩,⟨(R u29 Z1554 29),Z5557,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2473 108),Z6848,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3333,Z7724,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1102,(R (R Z4773 u8 8) u72 72),Z1102,Z1102⟩,⟨(R u108 Z1849 108),Z6200,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2705 u61 61),(R Z7169 u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z281,Z3866,Z281,Z281⟩,⟨Z1321,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1321,Z1321⟩,⟨(R u39 Z2033 39),(R Z6448 u64 64),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2868,(R Z7376 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z536,(R Z4052 u76 76),Z536,Z536⟩,⟨(R u84 Z1450 84),(R Z5027 u76 76),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2301 45),Z6726,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3061 60),Z7522,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z783,Z4490,Z783,Z783⟩,⟨(R Z1604 u127 127),(R Z5772 u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2513 113),(R Z6873 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3422,Z7746,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1134 88),(R (R Z4808 u8 8) u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1871,Z6286,Z1871,Z1871⟩,⟨Z2750,(R Z7256 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R Z321 u8 8),(R Z3946 u106 106),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1353,(R Z4919 u76 76),Z1353,Z1353⟩,⟨Z2083,Z6548,Z2083,Z2083⟩,⟨(R u88 Z2884 88),(R Z7421 u80 80),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z567,(R Z4100 u76 76),Z567,Z567⟩,⟨(R u93 Z1490 93),Z5224,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z6777,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3195,(R Z7556 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4615,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5974,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R Z7015 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3467,(R Z7775 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1180 88),(R (R Z4829 u8 8) u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1951,(R Z6332 u80 80),Z1951,Z1951⟩,⟨Z2780,(R Z7286 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3998 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1380,(R (R Z4959 u76 76) u106 106),Z1380,Z1380⟩,⟨(R Z2162 u44 44),Z6608,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z2947 60),(R (R Z7452 u64 64) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4174,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),Z5420,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),Z6813,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3310,(R Z7631 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u84 Z967 84),Z4716,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1760 u106 106),Z6014,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2577 49),(R Z7068 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3538,Z7809,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1035 84),(R (R Z4757 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1825,Z6120,Z1825,Z1825⟩,⟨Z2628,Z7120,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1278,(R (R Z4857 u8 8) u72 72),Z1278,Z1278⟩,⟨(R u39 Z1983 39),Z6392,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7354,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4029 u8 8) u72 72),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 Z1417 60),(R Z4996 u76 76),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2231,Z6680,Z2231,Z2231⟩,⟨(R u63 Z3012 63),(R Z7484 u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z747 u47 47),(R Z4342 u106 106),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u29 Z1564 29),(R Z5610 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z6853,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3341,(R Z7731 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3652,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R (R Z4778 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u108 Z1853 108),Z6218,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2719 113),(R Z7197 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z293,Z3875,Z293,Z293⟩,⟨Z1327,(R (R Z4890 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2042,Z6512,Z2042,Z2042⟩,⟨Z2872,Z7390,Z2872,Z2872⟩⟩,⟨⟨Z554,(R Z4065 u76 76),Z554,Z554⟩,⟨(R u29 Z1470 29),(R Z5045 u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),Z6754,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7533,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z790,Z4508,Z790,Z790⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5800 u106 106),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R Z6880 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3437,(R Z7758 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1139,(R (R Z4814 u8 8) u72 72),Z1139,Z1139⟩,⟨(R Z1920 u103 103),(R Z6292 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2763,Z7263,Z2763,Z2763⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3978 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1357,(R Z4926 u76 76),Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z6564,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,(R Z7436 u80 80),Z2893,Z2893⟩⟩,⟨⟨Z573,(R Z4116 u76 76),Z573,Z573⟩,⟨(R u93 Z1494 93),(R Z5240 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),(R Z6784 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3207,Z7589,Z3207,Z3207⟩⟩,⟨⟨(R Z907 u20 20),(R Z4652 u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5986,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7030 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3491,(R Z7786 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,(R (R Z4834 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1957,(R Z6340 u80 80),Z1957,Z1957⟩,⟨Z2784,(R Z7292 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z459,(R (R Z4005 u8 8) u72 72),Z459,Z459⟩,⟨Z1390,(R Z4967 u76 76),Z1390,Z1390⟩,⟨Z2209,Z6616,Z2209,Z2209⟩,⟨(R u60 Z2962 60),(R Z7457 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z682,Z4183,Z682,Z682⟩,⟨(R u29 Z1510 29),Z5467,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2412 109),Z6831,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3314 u127 127),Z7697,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u84 Z972 84),(R (R (R Z4737 u8 8) u72 72) u76 76),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1765,Z6022,Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R Z7076 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3560,(R Z7814 u64 64),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3619,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),(R (R Z4762 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z6148,Z1834,Z1834⟩,⟨(R Z2651 u20 20),(R Z7144 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3833,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1292 93),(R (R Z4864 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1990 39),Z6416,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2843,Z7362,Z2843,Z2843⟩⟩,⟨⟨Z517,(R (R Z4034 u8 8) u72 72),Z517,Z517⟩,⟨Z1425,(R Z5008 u76 76),Z1425,Z1425⟩,⟨(R u108 Z2273 108),(R Z6688 u64 64),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7488 u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),Z4377,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5661,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2505 49),Z6858,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3355,Z7736,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3674,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1122 88),(R (R Z4799 u8 8) u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1857,(R Z6232 u64 64),Z1857,Z1857⟩,⟨Z2734,Z7207,Z2734,Z2734⟩⟩,⟨⟨(R Z297 u72 72),Z3879,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1341,(R (R Z4899 u8 8) u72 72),Z1341,Z1341⟩,⟨Z2068,Z6524,Z2068,Z2068⟩,⟨(R u88 Z2876 88),(R Z7396 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z558,(R Z4080 u76 76),Z558,Z558⟩,⟨(R u29 Z1477 29),Z5123,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z6759,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7538 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z799 u8 8),Z4548,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z1632 u24 24) u64 64),Z5956,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z6897,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3455,(R Z7765 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1160,(R (R (R Z4819 u8 8) u72 72) u106 106),Z1160,Z1160⟩,⟨Z1936,(R Z6310 u80 80),Z1936,Z1936⟩,⟨Z2771,Z7268,Z2771,Z2771⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3983 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1362,(R Z4931 u76 76),Z1362,Z1362⟩,⟨Z2145,Z6578,Z2145,Z2145⟩,⟨(R Z2916 u61 61),(R Z7442 u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z582,Z4132,Z582,Z582⟩,⟨(R u93 Z1498 93),Z5259,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),(R Z6789 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7607,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z926,(R Z4660 u106 106),Z926,Z926⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z7039,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,Z7794,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨(R u88 Z1229 88),(R (R Z4840 u8 8) u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1963,(R (R Z6346 u64 64) u80 80),Z1963,Z1963⟩,⟨(R u39 Z2793 39),(R (R Z7306 u64 64) u80 80),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨Z471,(R (R Z4010 u8 8) u72 72),Z471,Z471⟩,⟨Z1401,(R (R Z4972 u76 76) u106 106),Z1401,Z1401⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6628 u64 64),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7463 u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z695,Z4208,Z695,Z695⟩,⟨(R u93 Z1530 93),(R Z5525 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2457 u44 44) u47 47),Z6839,(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,⟨Z3318,Z7706,Z3318,Z3318⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R (R Z4741 u8 8) u72 72) u76 76),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1800,(R Z6042 u80 80),Z1800,Z1800⟩,⟨(R u49 Z2591 49),(R (R Z7081 u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3572,(R Z7836 u64 64),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35234 ok35234)
