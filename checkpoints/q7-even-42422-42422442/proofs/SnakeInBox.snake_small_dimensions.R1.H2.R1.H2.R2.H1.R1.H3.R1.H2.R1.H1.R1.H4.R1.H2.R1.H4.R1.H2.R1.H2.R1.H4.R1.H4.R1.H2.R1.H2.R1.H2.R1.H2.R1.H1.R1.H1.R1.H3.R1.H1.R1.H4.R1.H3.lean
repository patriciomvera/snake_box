import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s38741 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522861) (lf 107763280150566) (lf 57349)) (node (lf 1351717) (lf 13423370312) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 7527136367765052981292) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942040) (lf 138005219033136) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 4899151881) (lf 3178857) (lf 135255903092846) (lf 4899151881)) (node (lf 101716168319113) (lf 7379481339386699038744) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964805) (lf 8265042170506912530496) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 1130538762373087342) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435924489) (lf 963853888912908312) (lf 1108004263508508720) (lf 5435924489)) (node (lf 35737416622125) (lf 98966515908636) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472097415308) (lf 137998105182220) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856913489) (lf 891787498379329544) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48929945346069) (lf 11275624488) (lf 140751984590928) (lf 48929945346069)) (node (lf 35737953542185) (lf 112160789856286) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288921) (lf 14496235547) (lf 6510288921) (lf 6510288921)) (node (lf 210014103650366) (lf 90169483231246) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1597587) (lf 3473729) (lf 16375513136) (lf 1597587)) (node (lf 6641602578041397330052) (lf 14362894422) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047669808) (lf 8265105209906579554348) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 107762542051396) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3482023) (lf 1098968476816900132) (lf 1006739467)) (node (lf 11745452171) (lf 8855301930079440338968) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 123158724870216) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976939) (lf 675614716265152520) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 878300893853155356) (lf 1071957873766563896) (lf 7748434236364146507923)) (node (lf 7717953587) (lf 8265060165114212745244) (lf 7717953587) (lf 7717953587)) (node (lf 6510223437) (lf 137998239137806) (lf 6510223437) (lf 6510223437)) (node (lf 132507124990184) (lf 1153049057083326472) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 119307280507017) (lf 11544059948) (lf 1153055660595642472) (lf 119307280507017)) (node (lf 106115288703145) (lf 8264916056523206393896) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827037) (lf 747687708499165220) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 82473304375316) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 129755526299716) (lf 13221568645)) (node (lf 15503581351) (lf 7895909108658213191704) (lf 15503581351) (lf 15503581351)) (node (lf 1663171) (lf 7896107279136445759534) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1130531063107223622) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093899) (lf 3359103) (lf 1044926379994775590) (lf 112710479093899)) (node (lf 103915460010125) (lf 6346391615862070296604) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044945627757707400) (lf 1130493675550572552) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057873101) (lf 7969732104954111623176) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 702645114753925252) (lf 1080949679992627228) (lf 8560181070686570725444) (lf 702645114753925252)) (node (lf 93091568025198314593337364) (lf 6420241643651337650206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 1130493676355878932) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706416615604) (lf 134149814779916) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1269907) (lf 918841538044854318) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 105564391079976) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 140754334023716) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 1153056754470141972) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 15972810832) (lf 4764917767)) (node (lf 31338833158153) (lf 7084306412609045069848) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026932878448541828) (lf 8265006135112823734324) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986864231) (lf 17181139024) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603750407) (lf 783709902542848024) (lf 1062950674377408560) (lf 25840603750407)) (node (lf 91276186993368266130636814) (lf 6420241642551826022428) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344237589254090412032012) (lf 1130537656016338952) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584210991) (lf 1044909887320358920) (lf 7584210991) (lf 7584210991))) (node (node (lf 10671562903) (lf 10940039198) (lf 1153049061109858372) (lf 10671562903)) (node (lf 12416606359) (lf 7527082316872943042590) (lf 12416606359) (lf 12416606359)) (node (lf 135804116066455) (lf 16845668388) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852466233) (lf 7969822179145682452492) (lf 7852466233) (lf 7852466233))) (node (node (lf 10551960982613777399830) (lf 900827140743299136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 8855446054063609479208) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 1130538757541249062) (lf 15101321431) (lf 15101321431)) (node (lf 3522847) (lf 1153049058022850582) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 130853024677926) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 1080973869248479299) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516127) (lf 8855301941074556616748) (lf 516127) (lf 516127)) (node (lf 876647) (lf 1130512370469748792) (lf 876647) (lf 876647))) (node (node (lf 110511187370119) (lf 3244397) (lf 17181884534) (lf 110511187370119)) (node (lf 828755251310133384) (lf 8264925054926368129048) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874311) (lf 8855355995265201438784) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047028777) (lf 5534653800828964536328) (lf 7047028777) (lf 7047028777))) (node (node (lf 1225023080049508360) (lf 1080971123154092056) (lf 140753326932016) (lf 1225023080049508360)) (node (lf 4362477615) (lf 7379562406379015110684) (lf 4362477615) (lf 4362477615)) (node (lf 16040648847) (lf 1130533258238197772) (lf 16040648847) (lf 16040648847)) (node (lf 62129722695729) (lf 972852292208951304) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 31337759285257) (lf 783720904101576748) (lf 1108013059601662032) (lf 31337759285257)) (node (lf 3825639465) (lf 123155906297886) (lf 3825639465) (lf 3825639465)) (node (lf 119311441666201) (lf 16846225512) (lf 119311441666201) (lf 119311441666201)) (node (lf 17248944320) (lf 9530114062) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 108863999754296) (lf 1409359877)) (node (lf 1368103) (lf 16107724912) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 98967723868206) (lf 106115624304824) (lf 106115624304824)) (node (lf 8929278100447367282850) (lf 1044942876092203076) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3424633) (lf 9002839860469435924516) (lf 11476787339)) (node (lf 26941055082509) (lf 8265042148516679974936) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125765) (lf 131955086458956) (lf 119310502125765) (lf 119310502125765)) (node (lf 9224444023324234301610) (lf 101164197019656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465157) (lf 900805692213452828) (lf 9002983986652628320312) (lf 29139004465157)) (node (lf 16308936883) (lf 131951865233436) (lf 16308936883) (lf 16308936883)) (node (lf 7584096337) (lf 891797947900542990) (lf 7584096337) (lf 7584096337)) (node (lf 7986913395) (lf 7969660049559096819724) (lf 7986913395) (lf 7986913395))) (node (node (lf 119309428007061) (lf 963864889196724268) (lf 119309428007061) (lf 119309428007061)) (node (lf 864792845361676440) (lf 7379481348182792060968) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810587) (lf 1130504672546062372) (lf 1810587) (lf 1810587)) (node (lf 3178761) (lf 101165002326036) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 17181474884) (lf 11074183301)) (node (lf 31338833174565) (lf 6346391613663047041048) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953832472922519257092) (lf 7896125293534955274286) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443613413) (lf 1130538759688732742) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835717) (lf 3473791) (lf 882796791798988838) (lf 112711552835717)) (node (lf 1062952877763674276) (lf 86871887822876) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12175328511995280900106) (lf 137997836484616) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057823917) (lf 1153011673687425032) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 810733705035423876) (lf 774708756708950046) (lf 1044942872669454404) (lf 810733705035423876)) (node (lf 103916265447573) (lf 7527046288075924013086) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215052822) (lf 1130511268542185492) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974951) (lf 6789140486433576091660) (lf 974951) (lf 974951))) (node (node (lf 10478164998020038606868) (lf 864790095440904244) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564827) (lf 7527172394363048755240) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 882796796832153638) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 10066984982) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 127557845188696) (lf 11208302727)) (node (lf 57728186064937) (lf 8264898033328603856920) (lf 57728186064937) (lf 57728186064937)) (node (lf 12027736542807803314182) (lf 8265042163909842763828) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 1130534362850115672) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911367) (lf 878300893584719896) (lf 972885277557686320) (lf 96217938911367)) (node (lf 96218744414351) (lf 7895981168451274506268) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 698139315498287116) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194347) (lf 7231952413996934955016) (lf 16175194347) (lf 16175194347))) (node (node (lf 14429659287) (lf 963877533244899358) (lf 1098987168514834502) (lf 14429659287)) (node (lf 16577405079) (lf 8855247890182446678046) (lf 16577405079) (lf 16577405079)) (node (lf 9076770979996205891734) (lf 1269808) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693418338057388088) (lf 7305793435686459179020) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 999886538786652302) (lf 12886237248) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499765) (lf 7527055302971760164908) (lf 499765) (lf 499765)) (node (lf 14967038111) (lf 138001863180336) (lf 14967038111) (lf 14967038111)) (node (lf 3309861) (lf 107763145932836) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3506485) (lf 12348489776) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 13691805772) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564847) (lf 8855337969871575646252) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 1130531062167699512) (lf 1990885) (lf 1990885))) (node (node (lf 110512261111941) (lf 3211631) (lf 8560036937906308562980) (lf 110512261111941)) (node (lf 1044936279962468488) (lf 98966247473176) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259986953) (lf 8265105220901695832128) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388457) (lf 7969624018563054534664) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1543675923) (lf 756694358065217564) (lf 7969876246530466807864) (lf 1543675923)) (node (lf 62125695672361) (lf 8265006121918684200988) (lf 62125695672361) (lf 62125695672361)) (node (lf 130855441318030) (lf 1130538755796418572) (lf 130855441318030) (lf 130855441318030)) (node (lf 13577312605488510795824) (lf 1098953083654373384) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10330428896601853558792) (lf 864785697394393132) (lf 1099009158747635792) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 8855446048566051340318) (lf 4362543129) (lf 4362543129)) (node (lf 119311374549144) (lf 16846274670) (lf 119311374549144) (lf 119311374549144)) (node (lf 3162371) (lf 135249460641806) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 129754720993336) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 5829873772398985314328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441922744) (lf 7379562416274619760686) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258181) (lf 1130537660042870852) (lf 7047258181) (lf 7047258181))) (node (node (lf 1946263563) (lf 3219847) (lf 1153030367264423972) (lf 1946263563)) (node (lf 90671650296583557193433100) (lf 8265060162915189489688) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119310502125705) (lf 131955757547606) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129722662957) (lf 118756383326216) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 86321931657363) (lf 918841536836894748) (lf 9076843020541638803512) (lf 86321931657363)) (node (lf 31339638579237) (lf 6346436652957855711262) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 1044920335231418382) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 91268860657676) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878684850667668) (lf 1080958479508570156) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516147) (lf 8264925063722461151272) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 1130512369127571492) (lf 1826971) (lf 1826971)) (node (lf 3375377) (lf 17181081620) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1006706695) (lf 3211601) (lf 129755660517446) (lf 1006706695)) (node (lf 26940786663433) (lf 7379409281792660979736) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840344261) (lf 123156980039726) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 138003205521488) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891447050372) (lf 878287699444989976) (lf 1098969576328790054) (lf 918828891447050372)) (node (lf 1062952877763625100) (lf 6420223628153316507676) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925323) (lf 1130512367248523272) (lf 1925323) (lf 1925323)) (node (lf 1080994218402152620) (lf 7969741112153366380552) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 84023517438318590189256710) (lf 864780749256523806) (lf 1107993268392165444) (lf 84023517438318590189256710)) (node (lf 134702322458773) (lf 7084333437505344225310) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 1130533258775068692) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986913385) (lf 828739301008605196) (lf 7986913385) (lf 7986913385))) (node (node (lf 846763051944411276) (lf 12080930868) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056371) (lf 112161460944936) (lf 2056371) (lf 2056371)) (node (lf 14832738461) (lf 91269867634726) (lf 14832738461) (lf 14832738461)) (node (lf 3473693) (lf 17181098006) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 129757942218856) (lf 13355835527)) (node (lf 89464347826477860678582280) (lf 7084324427007554584600) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15503794375) (lf 8855355988668131672116) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 1130534363923857512) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206178758790) (lf 918817891967852568) (lf 118753162035248) (lf 783713206178758790)) (node (lf 131404458745999) (lf 7084333436405832597532) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793800333) (lf 738675560435449868) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194287) (lf 8707691939896383438856) (lf 16175194287) (lf 16175194287))) (node (node (lf 10671546503) (lf 878296496611885096) (lf 1153040265150922822) (lf 10671546503)) (node (lf 16577257623) (lf 7896071241543333707806) (lf 16577257623) (lf 16577257623)) (node (lf 53332287348809) (lf 13153894427) (lf 53332287348809) (lf 53332287348809)) (node (lf 208914994790492) (lf 8560181039900245147660) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 303139) (lf 1008911880586788928) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 8855220876281263800364) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348696) (lf 16844980272) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309863) (lf 127554355527716) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 14496235568) (lf 1204363)) (node (lf 99517145063557) (lf 1008918473160097859) (lf 99517145063557) (lf 99517145063557)) (node (lf 11806208975238779568176) (lf 8855355984270085161004) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 1130538758749208632) (lf 1990887) (lf 1990887))) (node (node (lf 900812293645844612) (lf 3342703) (lf 828752495148138532) (lf 900812293645844612)) (node (lf 90068884478223274941366282) (lf 7527136356769936703512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745221) (lf 7896125307828606435400) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461608) (lf 666607514862911496) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14161191059) (lf 783712101566103580) (lf 7969885253729721565240) (lf 14161191059)) (node (lf 4362477609) (lf 7896107269240841109532) (lf 4362477609) (lf 4362477609)) (node (lf 53331750395977) (lf 1130493675953225742) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363565) (lf 9002983960264349253640) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330573028832560971784) (lf 900827139401121836) (lf 1153049062452035672) (lf 10330573028832560971784)) (node (lf 12416622745) (lf 7379472340983537303592) (lf 12416622745) (lf 12416622745)) (node (lf 761939) (lf 16846340214) (lf 761939) (lf 761939)) (node (lf 3260675) (lf 1153030365788028942) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 108864805060676) (lf 4630814725)) (node (lf 96218610196615) (lf 6641530511643681980440) (lf 96218610196615) (lf 96218610196615)) (node (lf 614467) (lf 8265006131814288850990) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 138001997496390) (lf 7315693605) (lf 7315693605))) (node (node (lf 5167620109) (lf 3441021) (lf 1153049058962374692) (lf 5167620109)) (node (lf 90673421238059478307602444) (lf 131951596797976) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595131529) (lf 1130485978969063432) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693645) (lf 17180983304) (lf 7315693645) (lf 7315693645))) (node (node (lf 99516339658901) (lf 963856087935901724) (lf 1153055657374416952) (lf 99516339658901)) (node (lf 64325255864357) (lf 7379454321087469649950) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 1130538755930636302) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443654372) (lf 9395896332) (lf 16443654372) (lf 16443654372))) (node (node (lf 237595) (lf 864786796906020910) (lf 237595) (lf 237595)) (node (lf 11584834534455200006170) (lf 7527082322370501181480) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056395) (lf 1130534359360454692) (lf 2056395) (lf 2056395)) (node (lf 3522833) (lf 1098959680724140052) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1543626759) (lf 3424599) (lf 17181491270) (lf 1543626759)) (node (lf 57727112241161) (lf 8264852997332330070040) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026932878649893058) (lf 8855446057362144362542) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449944167) (lf 130852286480464) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 756694357796782104) (lf 1153055656166457382) (lf 1171471)) (node (lf 26941189316623) (lf 92369446043676) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 1044920334828765192) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994217999302828) (lf 828737101985349640) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 87421443301523) (lf 918823944785068062) (lf 8781623064364780814404) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 7895990176750040891422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 1130511268676403222) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986815033) (lf 1098955282677366796) (lf 7986815033) (lf 7986815033))) (node (node (lf 8117414155484147122316) (lf 1008905283517022260) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 123156577386536) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 1130531060959739942) (lf 6510338079) (lf 6510338079)) (node (lf 3408159) (lf 828744800177422358) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3195235) (lf 17181769832) (lf 1122313)) (node (lf 128104447402149) (lf 8264916047727113371672) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503777927) (lf 8265105214304626065460) (lf 15503777927) (lf 15503777927)) (node (lf 16040911015) (lf 140754334580840) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288457225) (lf 10939990040) (lf 135247849717808) (lf 3288457225)) (node (lf 1071961176664260750) (lf 8264925057125391384604) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 990904631520952460) (lf 828747552983023628) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 8560172030501967134728) (lf 1974385) (lf 1974385))) (node (node (lf 7895918115861830975622) (lf 864783498371137576) (lf 1062968266563715152) (lf 7895918115861830975622)) (node (lf 1107986675349635222) (lf 109961766567966) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 48934106505241) (lf 13288824902) (lf 48934106505241) (lf 48934106505241)) (node (lf 1711431637323710524) (lf 8560262104693537964044) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1351843) (lf 918844280247222307) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 98967589650476) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490649) (lf 138004547862576) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326251) (lf 135250937036836) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155655) (lf 3359023) (lf 11140726822) (lf 155655)) (node (lf 29140078370853) (lf 963880284506996808) (lf 29140078370853) (lf 29140078370853)) (node (lf 532543) (lf 105564659515436) (lf 532543) (lf 532543)) (node (lf 140752589668572) (lf 17181138992) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 4899282953) (lf 3211625) (lf 17181818990) (lf 4899282953)) (node (lf 128105521160357) (lf 7527055291976643887128) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 112163071557696) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1130538762775740532) (lf 1908841) (lf 1908841))) (node (node (lf 5436219405) (lf 963877532842246168) (lf 1062977062656868400) (lf 5436219405)) (node (lf 3288719405) (lf 7896017197248293535772) (lf 3288719405) (lf 3288719405)) (node (lf 13624729743) (lf 972862741059141644) (lf 13624729743) (lf 13624729743)) (node (lf 62129856913457) (lf 7969885227341442498568) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 31337759301641) (lf 13087604776) (lf 1062977062656868432) (lf 31337759301641)) (node (lf 35737953542169) (lf 7896125284738862252062) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973286937) (lf 14496784472) (lf 5973286937) (lf 5973286937)) (node (lf 1720439936224313406) (lf 91268994875406) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 16509747248) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 15033172035) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187618913452080) (lf 8855401020266358947884) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925283) (lf 138001863278660) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3252619) (lf 140748494602276) (lf 2885787659)) (node (lf 15772016811) (lf 7527172385566955733016) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 131954818023496) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 90169080578056) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220629) (lf 864780749122306076) (lf 1098979471933440056) (lf 1220629)) (node (lf 11289920812058490978322) (lf 8855355975473992138780) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 7583965261) (lf 1130504671069667342) (lf 7583965261) (lf 7583965261)) (node (lf 140753663541484) (lf 78074720927756) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 119309428007063) (lf 11543273516) (lf 1153056760107286632) (lf 119309428007063)) (node (lf 106115288703129) (lf 8855211866882985787432) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810643) (lf 1130494776941264932) (lf 1810643) (lf 1810643)) (node (lf 3482023) (lf 675621311187435540) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 130855037943876) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 8264843990133075312664) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 8265042160611307880494) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1130533262130511942) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835723) (lf 3383707) (lf 1098969576328527910) (lf 112711552835723)) (node (lf 130304812884133) (lf 6641539521041959993372) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044953874296258696) (lf 747682759421771784) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057873069) (lf 8560027915313891016712) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 810733705035423890) (lf 1080971123422527516) (lf 9002902928456405270596) (lf 810733705035423890)) (node (lf 101716973740197) (lf 6641602572536254922782) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 1130494775867523092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443539636) (lf 135249326424076) (lf 16443539636) (lf 16443539636))) (node (node (lf 1269899) (lf 1008901984982138926) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 7896071247040891846696) (lf 2056381) (lf 2056381)) (node (lf 794717) (lf 91269867372582) (lf 794717) (lf 794717)) (node (lf 3277079) (lf 10066722838) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 16375513168) (lf 4765048839)) (node (lf 57728185999397) (lf 7379454317788934766616) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 8855301945472603127860) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 17181925456) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911371) (lf 878297595049787416) (lf 1071957873766367280) (lf 96217938911371)) (node (lf 91277957943850287122169894) (lf 7084324429206577840156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827885064449117683724) (lf 1130538755527983112) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960495) (lf 1062924286098276360) (lf 7449960495) (lf 7449960495))) (node (node (lf 118208171548823) (lf 10603749406) (lf 972886377069412422) (lf 118208171548823)) (node (lf 12819308711) (lf 98966650126366) (lf 12819308711) (lf 12819308711)) (node (lf 9076798002144061571270) (lf 11141341222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7047159865) (lf 8560117989505461846028) (lf 7047159865) (lf 7047159865))) (node (node (lf 10551960982613777399822) (lf 918839882200645667) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 532541) (lf 6641611587432091074604) (lf 532541) (lf 532541)) (node (lf 1843423) (lf 140754334040102) (lf 1843423) (lf 1843423)) (node (lf 3178789) (lf 91270471270436) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3326259) (lf 134151559610406) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 1080973874818842696) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581247) (lf 7527172396562072010796) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 101165472284728) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261111943) (lf 3309933) (lf 747687701318516772) (lf 110512261111943)) (node (lf 1044936279962468516) (lf 8855220865286147522584) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120453641) (lf 117660629778496) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807456308923179341512744) (lf 76974940848136) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1225023082331226124) (lf 734173611149213724) (lf 140753863868464) (lf 1225023082331226124)) (node (lf 62126769446959) (lf 7527136358968959959068) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040845455) (lf 1130534357749841932) (lf 16040845455) (lf 16040845455)) (node (lf 62129722499121) (lf 1044909887320621064) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 48929945329673) (lf 878297596391964716) (lf 140753058463824) (lf 48929945329673)) (node (lf 3825639449) (lf 131951999451166) (lf 3825639449) (lf 3825639449)) (node (lf 123709622395033) (lf 15838961772) (lf 123709622395033) (lf 123709622395033)) (node (lf 17248813248) (lf 127552879132686) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 12348686392) (lf 2483101701)) (node (lf 25841275035655) (lf 1008923970718318627) (lf 25841275035655) (lf 25841275035655)) (node (lf 1153027620231151800) (lf 7896017207143898185774) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 1130531062973005892) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3449251) (lf 7305793448880598712356) (lf 13624270987)) (node (lf 59926672416805) (lf 8855337958876459368472) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147973) (lf 8265105227498765598796) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 107761266884616) (lf 1941613) (lf 1941613))) (node (node (lf 83417800140907063963435012) (lf 900827138327379996) (lf 9076770962947600744504) (lf 83417800140907063963435012)) (node (lf 1466515) (lf 8265105201110486532124) (lf 1466515) (lf 1466515)) (node (lf 12396716473473078755400) (lf 85221681266702) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16577896691) (lf 82472767504396) (lf 16577896691) (lf 16577896691))) (node (node (lf 119309428007049) (lf 1008900880973791267) (lf 119309428007049) (lf 119309428007049)) (node (lf 516157) (lf 7527055300772736909352) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 882795697320525860) (lf 1827027) (lf 1827027)) (node (lf 3211529) (lf 118757188632596) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 13288210502) (lf 13221666949)) (node (lf 22542605918217) (lf 6420178589958019465240) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 8265060175009817395246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 140750777180230) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552966797) (lf 3506559) (lf 7969876236634862157862) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 7895918118056491204636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679563) (lf 1130504670667014152) (lf 1679563) (lf 1679563)) (node (lf 132507057627309) (lf 747672308155727880) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237015) (lf 878296495940796446) (lf 1062957271447371844) (lf 1237015)) (node (lf 101716973625493) (lf 94568603549726) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038389123694614) (lf 85222083919892) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974935) (lf 7969732107153134878732) (lf 974935) (lf 974935))) (node (node (lf 10478164998020038606860) (lf 900818886352863267) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056383) (lf 109962437656616) (lf 2056383) (lf 2056383)) (node (lf 761885) (lf 1130511269750145062) (lf 761885) (lf 761885)) (node (lf 3490073) (lf 118757322850326) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 134154915053656) (lf 13355786375)) (node (lf 57727649128457) (lf 8855193843688383250456) (lf 57727649128457) (lf 57727649128457)) (node (lf 98531217821732469624815622) (lf 8855337974269622157364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 1130537661385048152) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671480967) (lf 864780748853870616) (lf 140750642249776) (lf 10671480967)) (node (lf 131403384971431) (lf 8264916049926136627228) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 1130484879725854732) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090799) (lf 828737103596027912) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671546515) (lf 1080953531370700830) (lf 140750776565830) (lf 10671546515)) (node (lf 16577355943) (lf 7379562407478526738462) (lf 16577355943) (lf 16577355943)) (node (lf 9076798002144061472918) (lf 2056240) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693417238545760312) (lf 7969876222341210996748) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 999903581552459926) (lf 12885450816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094009373) (lf 95669054717996) (lf 4094009373) (lf 4094009373)) (node (lf 1826975) (lf 108862053597232) (lf 1826975) (lf 1826975)) (node (lf 3326245) (lf 108862657576996) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 13153894448) (lf 1204359)) (node (lf 99517413531813) (lf 963882476215304227) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564831) (lf 112161729380396) (lf 1564831) (lf 1564831)) (node (lf 1876163) (lf 1130533261190987832) (lf 1876163) (lf 1876163))) (node (node (lf 110512261243017) (lf 3244399) (lf 8781397866791225835556) (lf 110512261243017)) (node (lf 1044936279962452104) (lf 8264952076524132401176) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933703852101) (lf 8855401031261475225664) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108474212521) (lf 78074452492296) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3422724115) (lf 774708756574732316) (lf 8560172056890246201400) (lf 3422724115)) (node (lf 4362477613) (lf 8855301932278463594524) (lf 4362477613) (lf 4362477613)) (node (lf 130856783528078) (lf 10403037198) (lf 130856783528078) (lf 130856783528078)) (node (lf 13577312605488242360368) (lf 1107960283043332104) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10330573011789929414664) (lf 878307491996762156) (lf 140753863868496) (lf 10330573011789929414664)) (node (lf 3825541145) (lf 6420241649148895789096) (lf 3825541145) (lf 3825541145)) (node (lf 1008925627905540248) (lf 16375832692) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3187075) (lf 17181032462) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 134152767569976) (lf 4630618117)) (node (lf 10847144904496058220550) (lf 6198808653873847435288) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 140750441906360) (lf 7527136368864564609070) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047258149) (lf 1130538759554515012) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957888523) (lf 3375485) (lf 8560262117887677497380) (lf 24740957888523)) (node (lf 90673421238059478307651620) (lf 8855355973274968883224) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595147913) (lf 131956428636256) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584194637) (lf 127552476479496) (lf 7584194637) (lf 7584194637))) (node (node (lf 99516071190675) (lf 10940022812) (lf 1153049060304551992) (lf 99516071190675)) (node (lf 31339638579221) (lf 6420223629252828135454) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309182611) (lf 1130531059349127182) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 9395634188) (lf 16309182643) (lf 16309182643))) (node (node (lf 7969822186296669536392) (lf 1080971124496269356) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516139) (lf 8855220874082240544808) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 1044925283906158628) (lf 1728715) (lf 1728715)) (node (lf 3408145) (lf 972858889278455828) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1543577607) (lf 3244369) (lf 130855172161606) (lf 1543577607)) (node (lf 57727649128487) (lf 7526983234382605828120) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713432342661) (lf 131953073193006) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 127553751547984) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828892453707914) (lf 734173610880778264) (lf 140748629082150) (lf 918828892453707914)) (node (lf 1433647) (lf 6641584557038233780252) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 85221278613512) (lf 1663115) (lf 1663115)) (node (lf 8855504637150434525356) (lf 8560036922513145774088) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10256777031044749778962) (lf 864777994370547742) (lf 140750642348100) (lf 10256777031044749778962)) (node (lf 6936804533563976614036) (lf 7379481342685233922078) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881943) (lf 1130537656821645332) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913369) (lf 76971183046668) (lf 7986913369) (lf 7986913369))) (node (node (lf 990878240020267148) (lf 12080144436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1400987) (lf 7896125290236420390952) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 137999850012710) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 828744798566744086) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 130857453863016) (lf 11208417415)) (node (lf 89464347826477860678565896) (lf 7527046284777389129752) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13490512007) (lf 117659824472116) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 1130537662458789992) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739465) (lf 918823944382414872) (lf 127550328799280) (lf 1006739465)) (node (lf 855780147877691534) (lf 7527055294175667142684) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886822541) (lf 1130493675819008012) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 7305793433487435923464) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532423) (lf 783718705078321192) (lf 1153049061244076102) (lf 118208171532423)) (node (lf 855785096216887446) (lf 8265006123018195828766) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510288983) (lf 13154607172) (lf 6510288983) (lf 6510288983)) (node (lf 208914994790460) (lf 972854491232206860) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 319523) (lf 1008913531800387648) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 7084360466799689891884) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 138003205521456) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326247) (lf 129753378816036) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 15570108464) (lf 1335435)) (node (lf 125906229469349) (lf 1080976073842098252) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806208975238779568176) (lf 117659287601196) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 140754334187576) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793297612932) (lf 3375473) (lf 972867685371478052) (lf 7379454317793297612932)) (node (lf 11745468587) (lf 105563317338136) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 8265060189303468556360) (lf 48933166948361) (lf 48933166948361)) (node (lf 1049465172316979368) (lf 666607517010395144) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013723795) (lf 878297595318222876) (lf 972878680488017976) (lf 12013723795)) (node (lf 7583703081) (lf 8265042150715703230492) (lf 7583703081) (lf 7583703081)) (node (lf 62127843418185) (lf 747682759824424974) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363561) (lf 1153040260990173192) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84122774184073) (lf 918828892922937388) (lf 9076897081329353392216) (lf 84122774184073)) (node (lf 12953526441) (lf 7527046293573482151976) (lf 12953526441) (lf 12953526441)) (node (lf 761931) (lf 2097179) (lf 761931) (lf 761931)) (node (lf 3293443) (lf 972855590743834638) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 13153992772) (lf 9463472261)) (node (lf 11342766215) (lf 7084252369413516525592) (lf 11342766215) (lf 11342766215)) (node (lf 680003) (lf 8855301942174068244526) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 972886381565771846) (lf 7852564549) (lf 7852564549))) (node (node (lf 5167751181) (lf 3473789) (lf 1153055656032239652) (lf 5167751181)) (node (lf 95119232770189) (lf 8265105198911463276568) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 10402988040) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693613) (lf 6125057697579801018376) (lf 7315693613) (lf 7315693613))) (node (node (lf 99516071190661) (lf 963859940924637212) (lf 1153056756886061112) (lf 99516071190661)) (node (lf 64325255864341) (lf 92369580261406) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 140754333843470) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706416615604) (lf 118756651761676) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 253979) (lf 878307492130979886) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 98967321215016) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 1130537657895387172) (lf 1663131) (lf 1663131)) (node (lf 3195157) (lf 140747421122580) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 14496235600) (lf 2617368583)) (node (lf 31339370061861) (lf 8855148807692109463576) (lf 31339370061861) (lf 31339370061861)) (node (lf 918844288368394372) (lf 7527136372163099492404) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986815079) (lf 138004682096720) (lf 7986815079) (lf 7986815079))) (node (node (lf 2080497675) (lf 878294296514854936) (lf 101160438923312) (lf 2080497675)) (node (lf 61026184060967) (lf 7895963154052764991516) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 1130531058946473992) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 882780298319101960) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 918821190502998046) (lf 9002983993249698086980) (lf 10268893331)) (node (lf 9002857884217955877012) (lf 8264925058224903012382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 85222218137622) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986683961) (lf 140746883989516) (lf 7986683961) (lf 7986683961))) (node (node (lf 1302559) (lf 1080962877555081268) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 131952670539816) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 1130533259983028262) (lf 778327) (lf 778327)) (node (lf 3440927) (lf 972859988790345750) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4899020807) (lf 3228003) (lf 134156257230956) (lf 4899020807)) (node (lf 101716168335497) (lf 8855211858086892765208) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466154191170060422) (lf 7527172407557188288576) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 1130534364192292972) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435940873) (lf 10201096216) (lf 17180524592) (lf 5435940873)) (node (lf 1071961176664227982) (lf 8855220867485170778140) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062962225558880396) (lf 1130504670935449612) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946281) (lf 9002893888271801679880) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 900827139132686376) (lf 1071975465952673872) (lf 1253401)) (node (lf 1107989974287171734) (lf 7896107270340352737310) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 5973401625) (lf 16845946950) (lf 5973401625) (lf 5973401625)) (node (lf 210014640652382) (lf 8707836057283482812428) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1368227) (lf 918844286085726280) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 7896017206044386557996) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474265) (lf 130852286480432) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375405) (lf 17181212708) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 118758396592166) (lf 77978150488493595035746308)) (node (lf 24741763391493) (lf 1080973869248479267) (lf 24741763391493) (lf 24741763391493)) (node (lf 4228243487) (lf 7896071249239915102252) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668568) (lf 17181925424) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 79791760605869319544422404) (lf 3309929) (lf 135256305746036) (lf 79791760605869319544422404)) (node (lf 128104447385737) (lf 95667712540696) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 7896125303430559924288) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 140754334679156) (lf 7584161865) (lf 7584161865))) (node (node (lf 5436219401) (lf 1080947480969109528) (lf 1071984262045827120) (lf 5436219401)) (node (lf 62125695688749) (lf 8264952078723155656732) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040681615) (lf 1130522263121756172) (lf 16040681615) (lf 16040681615)) (node (lf 62129856716849) (lf 8560181037701221892104) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48929945346057) (lf 1008913530189774888) (lf 1071984262045827152) (lf 48929945346057)) (node (lf 4362543157) (lf 8855355976573503766558) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509769) (lf 16846094424) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303419248833) (lf 9529851918) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1089541) (lf 3522881) (lf 2097200) (lf 1089541)) (node (lf 8412526037914533249156) (lf 15033983072) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744825) (lf 8855446056262632734764) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990851) (lf 972885282054144068) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3375481) (lf 8560118002699601379364) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 109961363914776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 117661435084876) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960523) (lf 91268592222216) (lf 7449960523) (lf 7449960523))) (node (node (lf 15944596496403) (lf 864776894858919964) (lf 1107986671322398776) (lf 15944596496403)) (node (lf 1482931) (lf 117658213859356) (lf 1482931) (lf 1482931)) (node (lf 6510223433) (lf 882790748645785614) (lf 6510223433) (lf 6510223433)) (node (lf 140753663541480) (lf 5534689831825006821388) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 101715094446217) (lf 13087637548) (lf 1153056760912593012) (lf 101715094446217)) (node (lf 101716973658265) (lf 6641611585233067819048) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810635) (lf 90170355744804) (lf 1810635) (lf 1810635)) (node (lf 3514795) (lf 675621313334919188) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3260747) (lf 134153572876356) (lf 11074117765)) (node (lf 1384489) (lf 8855139800492854706200) (lf 1384489) (lf 1384489)) (node (lf 42336097181701) (lf 8855337970971087274030) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241477) (lf 1130534361642156102) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049477) (lf 3408255) (lf 140748628820006) (lf 95118293049477)) (node (lf 130303739076749) (lf 7084261378811794538524) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296242312) (lf 1130494775062216712) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 130307900154029) (lf 8707601867903835865096) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 810731505810817156) (lf 756694358199435294) (lf 1153030369411907652) (lf 810731505810817156)) (node (lf 101716973740181) (lf 7084324430306089467934) (lf 101716973740181) (lf 101716973740181)) (node (lf 103366625961301253300994070) (lf 1130504671472320532) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 17181016076) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 1008913530592428078) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 8265006128515753967656) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 137999849750566) (lf 6510321693) (lf 6510321693)) (node (lf 3375385) (lf 101165136543766) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 16509747280) (lf 9597689991)) (node (lf 57727112224777) (lf 92369177608216) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736550504451858498) (lf 7527172400960118521908) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449927719) (lf 1044953871208480856) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480971) (lf 810737553325326360) (lf 1098979471933243440) (lf 10671480971)) (node (lf 91277957943850287122169870) (lf 7527046286976412385308) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 140747891343368) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927727) (lf 1098953083654111240) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268893319) (lf 13087522846) (lf 1044943972181082182) (lf 10268893319)) (node (lf 12416508055) (lf 7896017198347805163550) (lf 12416508055) (lf 12416508055)) (node (lf 8191327264458147414166) (lf 16845684774) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693418338862825560) (lf 8707691942095406694412) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 86441664369572064459407374) (lf 918839888039215168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074925) (lf 7084333445201925619756) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 138001057775664) (lf 15101321375) (lf 15101321375)) (node (lf 3195173) (lf 11006246948) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 135251071254566) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 13691543628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 109962706092076) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 138001057972280) (lf 1892581) (lf 1892581))) (node (node (lf 92919001325701) (lf 3342701) (lf 6789149506826970382372) (lf 92919001325701)) (node (lf 1044928033423917192) (lf 7084360455804573614104) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745223) (lf 123158187999296) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404873) (lf 6789032397843495747592) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1225023082331226120) (lf 711654507528044572) (lf 7305793459875714990136) (lf 1225023082331226120)) (node (lf 7583703087) (lf 105563585773596) (lf 7583703087) (lf 7583703087)) (node (lf 130856783528134) (lf 1098963530625744908) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129454063665) (lf 1062924286098538504) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48932092846101) (lf 810742501865848876) (lf 1071986461069115472) (lf 48932092846101)) (node (lf 35737953443865) (lf 8265105202209998159902) (lf 35737953443865) (lf 35737953443865)) (node (lf 123159866687688) (lf 16846258284) (lf 123159866687688) (lf 123159866687688)) (node (lf 141303352131776) (lf 130851414065166) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 118759604551736) (lf 4630585349)) (node (lf 10846892702916925472774) (lf 1080981565829988387) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1153027620231151800) (lf 8264952088618760306734) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 1130533261996294212) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 7969876235535350530084) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 112160387203096) (lf 59926672416781) (lf 59926672416781)) (node (lf 110514274869385) (lf 8855401037858544992332) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742797) (lf 108860778528776) (lf 7315742797) (lf 7315742797))) (node (node (lf 10182836929063844724740) (lf 918820090991108124) (lf 8707908139066776682552) (lf 10182836929063844724740)) (node (lf 1990835) (lf 8855401011470265925660) (lf 1990835) (lf 1990835)) (node (lf 12470512451469747699730) (lf 137998239399950) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662547) (lf 7969669056758351577100) (lf 16443662547) (lf 16443662547))) (node (node (lf 828746454143238280) (lf 1008900885470511148) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499755) (lf 95668786282536) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 1130511269615927332) (lf 1827019) (lf 1827019)) (node (lf 3293449) (lf 134150351650836) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 118760544075846) (lf 13221798021)) (node (lf 57727112241189) (lf 6641539518842936737816) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940559313576148996) (lf 8855355985369596788782) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676901) (lf 140754334302278) (lf 15906676901) (lf 15906676901))) (node (node (lf 774704907278172292) (lf 3539327) (lf 1153030367398641702) (lf 774704907278172292)) (node (lf 1062952877763674252) (lf 8264852999531353325596) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772262603) (lf 882790748243132424) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 6789149491433807593480) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 17044108140563) (lf 878297595452440606) (lf 1071964470836330564) (lf 17044108140563)) (node (lf 134702591025317) (lf 7895981169550786134046) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 137998642053140) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 9002749775282748817420) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914386137229) (lf 900818892459933748) (lf 103914386137229) (lf 103914386137229)) (node (lf 1466539) (lf 8265042157312772997160) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 891803996086911014) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 134150485868566) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134610055) (lf 3440993) (lf 135254426697816) (lf 10134610055)) (node (lf 57728185999369) (lf 6420241640352802766872) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027736550504384708614) (lf 112162266251316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 1130538760896692312) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222791) (lf 900803493190197272) (lf 108857020432432) (lf 11745222791)) (node (lf 131404458746023) (lf 8855211860285916020764) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871693) (lf 10403020812) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194343) (lf 7969822176946659196936) (lf 16175194343) (lf 16175194343))) (node (node (lf 118208171532435) (lf 1080971123556745246) (lf 8560262136579375169606) (lf 118208171532435)) (node (lf 12819161239) (lf 7527136360068471586846) (lf 12819161239) (lf 12819161239)) (node (lf 9076798001593970114710) (lf 12349300792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 8560172032700990390284) (lf 2056435) (lf 2056435))) (node (node (lf 999903581552459918) (lf 13087801408) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 499757) (lf 7895990184446622285868) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 138001997414448) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 11006509092) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 13288128560) (lf 1335431)) (node (lf 95119098552453) (lf 963882481382768716) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 7896125292435443646508) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 1130534360702631992) (lf 1876131) (lf 1876131))) (node (node (lf 756688309476966532) (lf 3285391) (lf 9002758795676143108132) (lf 756688309476966532)) (node (lf 1400875) (lf 8855247886883911794712) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 8855446067257749012544) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789159081) (lf 6789041405042750504968) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10134659219) (lf 878296495806578716) (lf 8707746009480191049784) (lf 10134659219)) (node (lf 62126769446957) (lf 7527172387765978988572) (lf 62126769446957) (lf 62126769446957)) (node (lf 130856783495310) (lf 16845488142) (lf 130856783495310) (lf 130856783495310)) (node (lf 13577312604388730732592) (lf 140746615816200) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10330573028832560988180) (lf 900814488306286627) (lf 9003056061838852423768) (lf 10330573028832560988180)) (node (lf 12953526453) (lf 6641602578033813061672) (lf 12953526453) (lf 12953526453)) (node (lf 123159866572952) (lf 16846323828) (lf 123159866572952) (lf 123159866572952)) (node (lf 3195139) (lf 828740402130911246) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 135252279214136) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 6346382606463792283672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 565315) (lf 105564793733166) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 140754334285892) (lf 7852630117) (lf 7852630117))) (node (node (lf 1946263557) (lf 3391869) (lf 8707836070477622345764) (lf 1946263557)) (node (lf 90673421184014633310388236) (lf 117657945423896) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107668906181) (lf 8855446079352376918102) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584194605) (lf 134149546344456) (lf 7584194605) (lf 7584194605))) (node (node (lf 99516339626131) (lf 10469531676) (lf 9003074058645175894072) (lf 99516339626131)) (node (lf 29140480991253) (lf 6641584558137745408030) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089988771729391762) (lf 1130533258372415502) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 101164465455116) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850667656) (lf 810743601377476654) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516123) (lf 7084360464600666636328) (lf 516123) (lf 516123)) (node (lf 2056403) (lf 1130531060825522212) (lf 2056403) (lf 2056403)) (node (lf 3440913) (lf 1153030366190682132) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2617319431) (lf 3342675) (lf 134153707094086) (lf 2617319431)) (node (lf 31338833174537) (lf 86871619387416) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907571875973) (lf 8265105211006091182126) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041038983332) (lf 138004279394384) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7527046286980775231620) (lf 711652308504789016) (lf 8560262118987189125158) (lf 7527046286980775231620)) (node (lf 26941189349415) (lf 7379454319987958022172) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 137997836746760) (lf 1679437) (lf 1679437)) (node (lf 1080994218401956012) (lf 9002758780282980319240) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10256777027746147745798) (lf 900806791725080606) (lf 8560262135479863541828) (lf 10256777027746147745798)) (node (lf 9002857885867424759972) (lf 7527055295275178770462) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 10403102742) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913337) (lf 972854491231944716) (lf 7986913337) (lf 7986913337))) (node (node (lf 990895282651873428) (lf 13087703092) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056363) (lf 8855355982071061905448) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 1130522264866586662) (lf 6510338135) (lf 6510338135)) (node (lf 3522845) (lf 82468741185558) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 134155988795496) (lf 13355901063)) (node (lf 101716168335525) (lf 94568200896536) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503909063) (lf 123157382692916) (lf 15503909063) (lf 15503909063)) (node (lf 16577847527) (lf 1130538761970434152) (lf 16577847527) (lf 16577847527))) (node (node (lf 3288457229) (lf 918817891968114712) (lf 129749620490288) (lf 3288457229)) (node (lf 1071961176664260774) (lf 95667980976156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306960629901) (lf 1130494775330652172) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911023) (lf 882780299124572168) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429708439) (lf 810740302842593320) (lf 1153055658313941062) (lf 14429708439)) (node (lf 1107989974287270054) (lf 8855301933377975222302) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332287348761) (lf 16845930564) (lf 53332287348761) (lf 53332287348761)) (node (lf 208914994659388) (lf 1062926485121794060) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 352291) (lf 1080969474624847936) (lf 352291) (lf 352291)) (node (lf 12953559197) (lf 7379508371979579588652) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457315920) (lf 127553751547952) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408169) (lf 130852890460196) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1597579) (lf 3408193) (lf 15838576688) (lf 1597579)) (node (lf 99517413499013) (lf 14362632278) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 123156845821996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 891820488761327684) (lf 1892515) (lf 1892515))) (node (node (lf 900812294652502150) (lf 3408241) (lf 1044925280483147812) (lf 900812294652502150)) (node (lf 11611234443) (lf 7896071238244798824472) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 8855355999663247949896) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110232232) (lf 82472499068936) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14161207443) (lf 810737553593761820) (lf 1044936275599687736) (lf 14161207443)) (node (lf 7583834161) (lf 112160655638556) (lf 7583834161) (lf 7583834161)) (node (lf 5436448841) (lf 1130494775464869902) (lf 5436448841) (lf 5436448841)) (node (lf 141303419347177) (lf 8707908112678497615880) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 119307280507029) (lf 918841537910636588) (lf 8781713156148537688168) (lf 119307280507029)) (node (lf 12953526425) (lf 94569274638376) (lf 12953526425) (lf 12953526425)) (node (lf 778315) (lf 2097307) (lf 778315) (lf 778315)) (node (lf 3350935) (lf 140747018469390) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 118760409858116) (lf 10000343173)) (node (lf 15503532199) (lf 7526974227183351070744) (lf 15503532199) (lf 15503532199)) (node (lf 1614019) (lf 7527172397661583638574) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1130522267014070342) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217805837) (lf 3506557) (lf 828753594659766310) (lf 42334217805837)) (node (lf 130303739125925) (lf 8855401009271242670104) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296258756) (lf 16845438984) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315497005) (lf 738665108900970504) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516339626117) (lf 963856087936163868) (lf 891820483728162884) (lf 99516339626117)) (node (lf 64324987297813) (lf 7895963155152276619294) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 10403086356) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443654324) (lf 127552744914956) (lf 16443654324) (lf 16443654324))) (node (node (lf 1286299) (lf 918829986595848227) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 7896017203845363302440) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 1130538757407031332) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277077) (lf 1153049057888632852) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 15570108496) (lf 4764852231)) (node (lf 26940786647049) (lf 6420223625954293252120) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412634141899923931268) (lf 105565196386356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 138005084799056) (lf 7047274567) (lf 7047274567))) (node (node (lf 2080497671) (lf 774708756306296856) (lf 972878680487821360) (lf 2080497671)) (node (lf 61026184060943) (lf 8264898035527627112476) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 1130533257969762312) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211051) (lf 74772159791112) (lf 7584211051) (lf 7584211051))) (node (node (lf 118207768879251) (lf 918841536971112478) (lf 1153040265016705092) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 7084360459103108497438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 1130537656955863062) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852597337) (lf 7231952416195958210572) (lf 7852597337) (lf 7852597337))) (node (node (lf 10551816850382935736334) (lf 1080971125033140276) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 8265105207707556298792) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 1130534359494672422) (lf 6376054815) (lf 6376054815)) (node (lf 3473695) (lf 1098960780235767830) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40133852209159) (lf 3309923) (lf 135255768875116) (lf 40133852209159)) (node (lf 128105521160359) (lf 6641611576436974796824) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 109964048269376) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1130537662727225452) (lf 16577781927) (lf 16577781927))) (node (node (lf 5436219407) (lf 13087473688) (lf 1044953867785797680) (lf 5436219407)) (node (lf 8781505959233624260750) (lf 7084360458003596869660) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097464460) (lf 882790748511567884) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856946257) (lf 9076680864566774104072) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13745439023113) (lf 918826693899681832) (lf 1098997064119550032) (lf 13745439023113)) (node (lf 1107989973884518550) (lf 8265042151815214858270) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510288969) (lf 1269840) (lf 6510288969) (lf 6510288969)) (node (lf 210014640652350) (lf 9002983962463372509196) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1400995) (lf 918844288233209928) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 8264952087519248678956) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 138004682096688) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391789) (lf 11140464678) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 1106053) (lf 3506479) (lf 127554489745446) (lf 1106053)) (node (lf 55528894341157) (lf 1080973872671359048) (lf 55528894341157) (lf 55528894341157)) (node (lf 516143) (lf 8265006130714777223212) (lf 516143) (lf 516143)) (node (lf 140752589652184) (lf 1130511270958104632) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 92919001325703) (lf 3178861) (lf 17181868148) (lf 92919001325703)) (node (lf 128105521160329) (lf 7895990173451506008088) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852103) (lf 8265060184905422045248) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584161833) (lf 5460866824533992112136) (lf 7584161833) (lf 7584161833))) (node (node (lf 1225005487863463944) (lf 1080953530968047640) (lf 140753058463792) (lf 1225005487863463944)) (node (lf 3288719401) (lf 8855247889082935050268) (lf 3288719401) (lf 3288719401)) (node (lf 14966907023) (lf 1130531059214909452) (lf 14966907023) (lf 14966907023)) (node (lf 62129722695761) (lf 1153030365385375752) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 48932092846103) (lf 1080956280485314600) (lf 1099005860212703312) (lf 48932092846103)) (node (lf 31339638497305) (lf 117658348077086) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622509721) (lf 15570526312) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248944352) (lf 101164599672846) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 872488965) (lf 3547567) (lf 107764488110136) (lf 872488965)) (node (lf 8412526040113556504708) (lf 16107044931) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 7379508373079091216430) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990819) (lf 1130522266879852612) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3408249) (lf 8707691955289546227748) (lf 13624254603)) (node (lf 1417261) (lf 7896107267041817853976) (lf 1417261) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 123158993305676) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040960235) (lf 9127198728) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 900809546141335580) (lf 8560262128882793775160) (lf 29139004497941)) (node (lf 12148170899) (lf 123155772080156) (lf 12148170899) (lf 12148170899)) (node (lf 7583965257) (lf 1130511268139532302) (lf 7583965257) (lf 7583965257)) (node (lf 140753663525096) (lf 81373255860236) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 119307280490633) (lf 963864884028997667) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288604825) (lf 7084333443002902364200) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056413) (lf 137999715532836) (lf 2056413) (lf 2056413)) (node (lf 3547567) (lf 9932505108) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 135253084520516) (lf 13221601413)) (node (lf 26940786663461) (lf 6198817661073102192664) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953940561512800755778) (lf 112161863598126) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638241445) (lf 1130537660177088582) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093893) (lf 3441023) (lf 8560118003799113007142) (lf 112710479093893)) (node (lf 846771849111306380) (lf 7526983236581629083676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 85221278351368) (lf 1663051) (lf 1663051)) (node (lf 132507057823949) (lf 9002749773083725561864) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 810733704834072708) (lf 878294296917508126) (lf 972885277557784644) (lf 810733704834072708)) (node (lf 103916265447589) (lf 7379472335485979164702) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 882790749048438804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974963) (lf 738667307924226060) (lf 974963) (lf 974963))) (node (node (lf 10478020865789331144716) (lf 1080959579020197934) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564843) (lf 8855301938875533361192) (lf 1564843) (lf 1564843)) (node (lf 761933) (lf 1130504672680280102) (lf 761933) (lf 761933)) (node (lf 3408153) (lf 108861718052886) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 2097232) (lf 10134560903)) (node (lf 31339370061833) (lf 7895963151853741735960) (lf 31339370061833) (lf 31339370061833)) (node (lf 12027664485213765386246) (lf 109963242962996) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798663) (lf 1130533263338471512) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222795) (lf 810731500307120152) (lf 107757508788272) (lf 11745222795)) (node (lf 91277957943850287122137102) (lf 94568469331996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114897932) (lf 140754333794312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503521126143666995246) (lf 140746615554056) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118207768879239) (lf 963857187447791646) (lf 1062958370958999622) (lf 118207768879239)) (node (lf 16577405095) (lf 8264952079822667284510) (lf 16577405095) (lf 16577405095)) (node (lf 9076798002144061571222) (lf 393243) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338862694456) (lf 9002839847275296391180) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 855771350710796430) (lf 918841539252813888) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074909) (lf 7379481350381815316524) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 107762541953072) (lf 1827031) (lf 1827031)) (node (lf 3227941) (lf 101166076067876) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 17181229094) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 13690830915) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 8265042159511796252716) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 1130522266074546232) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 3162479) (lf 7969741127546529169444) (lf 110511187370117)) (node (lf 8560118005452542083208) (lf 7379508360984463310872) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964745) (lf 131954281152576) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404841) (lf 630578719991365640) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1225023082331209736) (lf 878288799225069596) (lf 882806687403638840) (lf 1225023082331209736)) (node (lf 3288703017) (lf 7896071240443822080028) (lf 3288703017) (lf 3288703017)) (node (lf 122059348295822) (lf 1130537656284774412) (lf 122059348295822) (lf 122059348295822)) (node (lf 13577312605488510992464) (lf 1071931485487497224) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 48932092846089) (lf 878300894926897196) (lf 140753326932048) (lf 48932092846089)) (node (lf 4362543145) (lf 8855401012569777553438) (lf 4362543145) (lf 4362543145)) (node (lf 123159866687640) (lf 15973179502) (lf 123159866687640) (lf 123159866687640)) (node (lf 141303352131776) (lf 134149948997646) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 127555697705016) (lf 1409392645)) (node (lf 10847144907794660253730) (lf 1080981571400237142) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 140750441922748) (lf 8855247898978539700270) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852597349) (lf 1130534361507938372) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3187075) (lf 7969885242734605287460) (lf 1155085)) (node (lf 59926403915789) (lf 7896125281440327368728) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906183) (lf 123159664394326) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315742765) (lf 9127460872) (lf 7315742765) (lf 7315742765))) (node (node (lf 10182836931262867980292) (lf 918820090991370268) (lf 9003056044246666379320) (lf 10182836931262867980292)) (node (lf 1482805) (lf 8855446047466539712540) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 1130522263255973902) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 90169349013516) (lf 16577880275) (lf 16577880275))) (node (node (lf 972861642219094152) (lf 1008913530458210348) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499739) (lf 7895990182247599030312) (lf 499739) (lf 499739)) (node (lf 2056415) (lf 891802896575283236) (lf 2056415) (lf 2056415)) (node (lf 3326217) (lf 135249863294996) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3490125) (lf 127556637229126) (lf 1105927)) (node (lf 31339370061863) (lf 7084261376612771282968) (lf 31339370061863) (lf 31339370061863)) (node (lf 11953940561512599404548) (lf 117659421818926) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 118757658394704) (lf 16443547845) (lf 16443547845))) (node (node (lf 918820095354028164) (lf 702645109250031640) (lf 972868784883367974) (lf 918820095354028164)) (node (lf 8707709974640019669132) (lf 6346436651858344083484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 1130511267736879112) (lf 13758980235) (lf 13758980235)) (node (lf 1080994218402152652) (lf 747672310303211528) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 47830836387863) (lf 810737553727979550) (lf 1098986069003206724) (lf 47830836387863)) (node (lf 134702591025301) (lf 8264916051025648255006) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 1130531059751780372) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805928259798) (lf 747674507178983436) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 121506572181645) (lf 918841538447507508) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466523) (lf 8855337967672552390696) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 1130512369261789222) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 135249997512726) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 17181638744) (lf 11208351879)) (node (lf 89462576903014139050622984) (lf 6641602569237720039448) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14430052551) (lf 7896125296833490157620) (lf 14430052551) (lf 14430052551)) (node (lf 16577798375) (lf 1130533264412213352) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745353871) (lf 900827138058944536) (lf 140750776483888) (lf 11745353871)) (node (lf 131403384938639) (lf 6641611578635998052380) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 16845471756) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192058031) (lf 8560117987306438590472) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429642899) (lf 774711505823563816) (lf 9002983994349209714758) (lf 14429642899)) (node (lf 16577454247) (lf 105563719991326) (lf 16577454247) (lf 16577454247)) (node (lf 1777753) (lf 16845832248) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 7969885229540465754124) (lf 2056427) (lf 2056427))) (node (node (lf 8191210140077751713934) (lf 963875879145439267) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 499741) (lf 8264925065921484406828) (lf 499741) (lf 499741)) (node (lf 12986944728738600517712) (lf 10402529328) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211559) (lf 118758262374436) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 655408) (lf 1597575)) (node (lf 125905692598437) (lf 963882483530252364) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581121) (lf 8265060173910305767468) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1130537659237564472) (lf 1925351) (lf 1925351))) (node (node (lf 900803497552822404) (lf 3309935) (lf 1153012775078117412) (lf 900803497552822404)) (node (lf 3154485291) (lf 7379562404179991855128) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 112163608428616) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 81372987424776) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013707411) (lf 783715955829489692) (lf 891813886658396216) (lf 12013707411)) (node (lf 7583703085) (lf 109961632350236) (lf 7583703085) (lf 7583703085)) (node (lf 1071978770662473870) (lf 738675560569667598) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192107241) (lf 8560262102494514708488) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028832560988168) (lf 900814494413422636) (lf 9076843038133824847960) (lf 10330573028832560988168)) (node (lf 12416622761) (lf 7084324435803647606824) (lf 12416622761) (lf 12416622761)) (node (lf 778333) (lf 16510050422) (lf 778333) (lf 778333)) (node (lf 3219847) (lf 882783597659455502) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 17181376568) (lf 4630683653)) (node (lf 11745435815) (lf 6420169582758764707864) (lf 11745435815) (lf 11745435815)) (node (lf 581699) (lf 7896071250339426730030) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 108862053679174) (lf 7315693637) (lf 7315693637))) (node (node (lf 3020136461) (lf 3416479) (lf 8707908128071660404772) (lf 3020136461)) (node (lf 90673421238059478307651596) (lf 123155503644696) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502109321) (lf 1130480481410842632) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722466349) (lf 135249057988616) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 86321931657349) (lf 13087506460) (lf 9076897063737167347768) (lf 86321931657349)) (node (lf 31339638464533) (lf 7084306415907579953182) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1130537656418992142) (lf 1761367) (lf 1761367)) (node (lf 958517) (lf 107761535320076) (lf 958517) (lf 958517))) (node (node (lf 972878684850651272) (lf 878300895061114926) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 417835) (lf 7379508369780556333096) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 1130533259848810532) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 972858889278717972) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 135253218738246) (lf 4764803079)) (node (lf 57728185999399) (lf 7895918115857467949080) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907840311429) (lf 8855401021365870575662) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 138004547862608) (lf 1892455) (lf 1892455))) (node (node (lf 918828892453707908) (lf 878288798956634136) (lf 1153049059096592422) (lf 918828892453707908)) (node (lf 61026184060971) (lf 7527028272577902870556) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162629) (lf 1130522262853320712) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 1153012773199069192) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10256777031044749778950) (lf 900827138461597726) (lf 8707836088069808390212) (lf 10256777031044749778950)) (node (lf 9002857885867424759956) (lf 95668115193886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 137998776008726) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986815065) (lf 1044912086343614476) (lf 7986815065) (lf 7986815065))) (node (node (lf 990895282651873420) (lf 963869287243235380) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056347) (lf 117659019165736) (lf 2056347) (lf 2056347)) (node (lf 794719) (lf 1044926383417786406) (lf 794719) (lf 794719)) (node (lf 3359007) (lf 972859988790083606) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 135255500439656) (lf 13356032135)) (node (lf 92919941079177) (lf 7895981166252251250712) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430036103) (lf 131953475846196) (lf 14430036103) (lf 14430036103)) (node (lf 16040911047) (lf 140753058881640) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435940877) (lf 918841536568459288) (lf 130849266335792) (lf 5435940877)) (node (lf 1071952929991475342) (lf 7895990175650529263644) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472097464516) (lf 137998104920076) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080995317913796782) (lf 7969876220142187741192) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14429642887) (lf 878300894658461736) (lf 1044953867785797712) (lf 14429642887)) (node (lf 1107989974287270038) (lf 7527172388865490616350) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 5973401673) (lf 13288128539) (lf 5973401673) (lf 5973401673)) (node (lf 208914457788476) (lf 1098955282677628940) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 417827) (lf 1080969471201927232) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 7527082324569524437036) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401323098192) (lf 138004279394352) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3457321) (lf 134151425392676) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 15972810800) (lf 1335443)) (node (lf 125906229502117) (lf 14362001475) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702576) (lf 131952938975276) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990891) (lf 1130512371275055172) (lf 1990891) (lf 1990891))) (node (node (lf 900812294652502148) (lf 3457393) (lf 1062939679261065252) (lf 900812294652502148)) (node (lf 15772000427) (lf 8265006119719660945432) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 117661166649416) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080992018976014504) (lf 675614714117668872) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14161436819) (lf 810733699330375708) (lf 1062950674377605176) (lf 14161436819)) (node (lf 1466419) (lf 7896125283639350624284) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 85221681004558) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731837160) (lf 9076842994153359736840) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 101715094462601) (lf 11543085091) (lf 9076897090125446414440) (lf 101715094462601)) (node (lf 12416524441) (lf 7895981175048344272936) (lf 12416524441) (lf 12416524441)) (node (lf 12765570287955020955674) (lf 2097403) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3416479) (lf 1153049057485979662) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074084997) (lf 3408201) (lf 127556503011396) (lf 11074084997)) (node (lf 11745419399) (lf 85772107743256) (lf 11745419399) (lf 11745419399)) (node (lf 1630403) (lf 109962840309806) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1044943975603830854) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049483) (lf 3539325) (lf 91264834207782) (lf 95118293049483)) (node (lf 130303739125901) (lf 8855446045267516456984) (lf 130303739125901) (lf 130303739125901)) (node (lf 972888033719779464) (lf 738675560167014408) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110016382146554406048989228) (lf 6789140484234552836104) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6641530511650192507012) (lf 1080953531236483100) (lf 7969885260326791331908) (lf 6641530511650192507012)) (node (lf 93091568025198314593337380) (lf 8264898036627138740254) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003799) (lf 16845537300) (lf 65426781003799) (lf 65426781003799)) (node (lf 134706416615604) (lf 129751768203276) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1302683) (lf 918829992434565166) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 8264952085320225423400) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 140748495478820) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 1153055654958497812) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 15838576720) (lf 2617434119)) (node (lf 57727649128485) (lf 6641584554839210524696) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026930679425286276) (lf 7896071253637961613364) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 138005219033168) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154370575) (lf 783709901133471768) (lf 1044936275599491120) (lf 3154370575)) (node (lf 61026049777679) (lf 8855193845887406506012) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 1130534357481406472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211047) (lf 972852292208689160) (lf 7584211047) (lf 7584211047))) (node (node (lf 87421443301511) (lf 10603487262) (lf 9076843027138708570180) (lf 87421443301511)) (node (lf 12416606375) (lf 7379508364282998194206) (lf 12416606375) (lf 12416606375)) (node (lf 135804653068439) (lf 11007123492) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852597305) (lf 828739302619283468) (lf 7852597305) (lf 7852597305))) (node (node (lf 10551960965571011592206) (lf 900825489529700416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 8855401018067335692328) (lf 4362575917) (lf 4362575917)) (node (lf 778271) (lf 1130537658029604902) (lf 778271) (lf 778271)) (node (lf 3490079) (lf 140747555340310) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2751668233) (lf 3342691) (lf 17181802604) (lf 2751668233)) (node (lf 128104447402121) (lf 7084333434206809341976) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453701) (lf 7896107289032050409536) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1130537662861443182) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288440841) (lf 963853888912646168) (lf 1062968266563715120) (lf 3288440841)) (node (lf 26941189365801) (lf 7527082315773431414812) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707854107422429315212) (lf 1130511268005314572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946225) (lf 1153029265873731592) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 31337759301653) (lf 918841537642201128) (lf 1108004263508508752) (lf 31337759301653)) (node (lf 1515577) (lf 8855337962174994251806) (lf 1515577) (lf 1515577)) (node (lf 53332287234073) (lf 2056272) (lf 53332287234073) (lf 53332287234073)) (node (lf 210014640521278) (lf 9003056020057410568204) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1466531) (lf 13422362691) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 8855247897879028072492) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095064) (lf 138005084799024) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457325) (lf 101166210285606) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p38741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x183430786f6a60716bc28751cfa39e0b927bfc64b24553df67bf8f7d0ebe3de27bfc7630ec23dfa7b3c75d1ecd1e4e3c98880a30f4c0c8c391770ec24472106c1f100620abc1065303a60645f43af911aa6071d8c3ae9122a60304540a252ff814a03c297ec5e70b794bee05280d0a5f31cac39f50f7a1ea43dc37d90f2a3ef06fc8fb85bca5ef10f432584f308c14bd62e69290a5e7103492852ef8b424bba978c5e30bfe4bbe2d2850c8c0f10f42e6846083d717ac0f546058c0e168430252ed8b9e4a42975c43d0c9e1182974c2c905a20a740675249882a4922973c3690ac9075e0de81d6a5cb103437b52e38bca17fa970c0a5019d4b7e0e181bd019d4b760fe829d00454b6e8db83a7027d20ce20684288f271e4c4198468a337005431451378cd611a621b846888b310f422c512ba26e1d7c3ae912aa26f44dc3b1919aa5b310dc031846aa5af10f40208460a5ab0c941ec527f834249fa969c7550ea6449a968c1fb0cf218a2967c11d0a9e14d2966c5e30a1d4b2e13d867900d2090a964c06525114b1e45887aaa58b1a2c11892c38fda2202960c1031e814afe41988af0f514af66ff92bb8ea2380295cce5d256f1d4472f52b58946122466852b385360bca6a9ce17066e354a958c0650a1d4abe39b8bbaa53710f425b92938082117a397c6290eda1cbc2de48b58c921c64367929b09de13a427986d1255e1e2494985f90e861ce494683c907a622d2957c7190f0d4a3e3368698916b0fcc9479216915307c491982108f3f22d43cf886b0be11e863d088a8a55b170c3b8444b886a112a232c43708c94aae3f192a9915e20ca953d2a72552401c1238ff0a553097c1298fe2a54f3f9480d824d1ff94a960f8820ca547019c04b52a180ca01ac287529f87d21dca94ec66d0d2d4a6e94d87190c921b4436787870bf217ec94e81c103860f241e985bb09f2032439c86190c4a189c37b802301da0bcc03b850ea53b1c643c385fb0bf2497432484ed0e724a363b6928ca5371c6432486cf0f0e173494952999b2e360c3ab8d86a52f10d4318849508954a563248738a5271e1c948c5e30bfd4a3e1a682c6a51b1cb42de528b866e18cc01a820ea5130a6c05480f0a50f4a1c08180f51f114a1e79180fd1e71035e08a814081a7034c00480d6a3b3104c8ec459b8b3617c2934c3ff24d14a163a5877aa5070fb435e8776a50317cc2cdc41f09cf21c4439882289c706fc0f5443389c6166c27341498b8e1acc8e341438286002c0a4443183f200fc328834d0502089204fc433077610c204ec09f000e027293fc06701391e5e025845a8f2b00143cb8794a4fb17cc93dc78124f346ec43447c991561f2293bc64508b149d6319820ca4e703fc938c101202d49be2aa847aa4db0cb41ec526b864a0dd2934c3e3083d45fe0258144a24b45fc88d911d0eae44928bfd17f22ee1d6c8c4517f8ec61d648bf5267887a07e40268022a4cb192c2778460a4c70a6c16347bb91621eea447c8af111d4986329804d08b920be433882e8fcb22c43f2523b822e0f623f5c11500920d440a2479d8f3a1faa056c1c301591f5e91d87d6a4bf19dc33f82f4a4bb173492dc4cb09f1496610a80228f4f1f842f987a710e9494e92987d6a4af1b6c17c51a98b9e46a292ac0ef05f1494e4618868a4a30a6c17c524f8a12412a926d23d0be5492e1d39216a49317ac0df80ef03d948de0de9236a48f0fd42175235837a48d23dec8950f7922264518888a48b1cac39c52438b9a13e2920c8b1105548fe3e7886a8ffb22dc3fe523da38621aa91dc8c31165216e439885aa4731e8442c52378ba248d61fa81d6a46720bc43387e8a4630fcc90551ab8ba246aa917c82b1162220a8d8c60b2362221a916c73707d21dd2915c6a70da148a64608710a44f0a6c17a52258cde1a5a34fc69f0eba1d7c816469fa05e1d84834469d8d3a183434f5223a06641ac3b19074a4431e9445e521f815e1aac90548c19182230c44d489f863601fc75347a38f46227a8f7c3eb23dd48768dd88b2a437231490cd1c32405485e1f98428a4070f9c9015215874e10a2909c3a3236948461be83cd05f9483e06381d6a41b07f40ff83d8a4170a6c1665209899e16f2903c3bf05e948163a9875120d1480e2e587370ee948068f2841ca3ff20743e7c8b70f9d47f68f2841aa3f7084c8fcc3f7058d47de08e81ea901b22dc40651f58882110c2de51c5a38a1c528f9c31d083d47c635a82b6a3df172c35a8776a3db0c948f5c29b07ee0f628f4c1b90b9607228f3c3850e6e106c3b991e5a3862072547c391070a2a3a8f1c3f923c304e40ea51df83ae074c1fc8144a3bb0e7c0da51db8b961dd28ecc1bf02c207aa8ebc64f08bd47563f187ed915e1fb28e9c0df1f0920963d3882490ef1e4c43b860aa39f473c3c051d182ca06d28e7c8c9100b228440251cd85ca226c401c8c31005472e08a8022a39306fc0f651c78e221ddc8e2c89d238722dc45a51c1903646fe46187d6a37b232c3efc8730fbd46ee46188c0a3730ef41ba51b7874246d61f88428a3670fdc16451b1915e21da8d7c41f235b2304461881aa35706f406591a987f6075a3e9c3ff07c206e4180841f016e208c0e587a58f4a1f4a211c7cf116e1eca0eac1bd03a9108621183ab084117de0dd85d9080207822fac5f70b2e17d28d3c4d10a19) (ReplayFast.packedGroup 6 0x1d44969485d83e249d242ac5db250907260dc81c883bb06ec0ee41e38376078a413c5d1241d082e0f8820a842307c4108420983e20822107c1f1041d072e0dc81ca838f06e40e34447886a111a224c4350891113e21a844e83cb06ec0f241e1837607820efc1bb03bd08d60f98234845b07cc116446b886e11aa118c1f3046108be0f9822e88db10dc236444d893211323f0c8270fc11f5641387d48f73209c3dc481590e62052427c87310e12066439884e8f9721cc3e5432390320c8a14cc81905311ebe40c87ae9013219c404479b90ce1e6a41dc86710752136450884c9087228442147f791421fda3dbc8a10f6d21064558840901f22ac407480b916e202a3fcc8b70ff1212e45b884a902f230c40b4799912a1e62429c8a310a51e4645787908c1721fc305484790fa182a422c87b0c15167e432859e902f21742cf481590c6167a405c85f0b3d14b642a852c899321142644809908e13221dcc81707711fe640a83b88647202c191479990120c8a14cc7f9053100163cc80048f231e44002479b8f3600129f2c61f0da10dbe02e836ea7c7173c971533b80ea4cea998c1ab26614d96031936486f710fc1bd530d83f24c32106c63904194b3e22192cea26f018c89b528b84c64a2a3cbc43d0f2d4f862069216a4cb10f49325277887a49da8d4c1bd235104860e08120854b07f4152424383f6090a0e8c1bd03a1074e0de81d283b306f40ec422783f2089a112c1f90449088e0fc822288b710f422d4461887a1182354c76f0d5111ee21f847a8a6b110c29a422183f208820f4c1bf03d107be0df81ee83cf06fc0f351db87de476a22ec43d08b921e633d8878a4c310f493053df879a0f1c1ba53dd8046186c12142d182b2008a165c2cb077e0b429edc5a50a254f66327856aa7af1bc439053d58de21c92226c03708994f4e00c80cca58b094c96253d1896210fc2aa837aa79f1684965c5a50a1d0d263258348a3db10448f642ed83f64b2c17582ed27951fce40c87f2a67309a499c53b384ae4eca9e6c4cf09f94f2e1af83d8a793132c27e53c78cea1d3a962c1f305b61c0c96253c5a5861a2a9e1c041096e4d028d3c6a7234d4d2e32e934aa4fb175c93e53c18826079a9dfc5b30ad94ef62f593bb8996143236cc5d10db14ee62ab8590889b10d4318844ca75310dc9d453b7a6aa1d3a9dac435089908ce0f98232a76707cc32f8232a763192492253af8cba11a29d6c029031602129d5c0e700454ea629d846aa6a307cc9a848618a8621662cf8859115621829d3c6310cb21c0c34553a58d4e1b3a9cfc1a90b214ce6384868a916306949cf489180ea4ce2283c5070b7921e621f80750ac211ea28ac6e70c16224445888788a2314442d685149127228c44953a3855a18dc26e937aa73b19ac03181f305b64e729d0c1a7273f00f404d539d8d4208c444cc6e70fe6206444c53638c8a4d8a9cdc5590b21204e461881307714e660bd8590a72f0fdc1ad53958bc617f29c9c72b0e9d119e21b8466a723069c9c7c03d012d4d7e031935f26c94e360cd809aa71700f404a535d80c64d729afd35f0fe54e261f982c688bf10f422f53878cde1a629b7c5b30b5a158a415c82b1162018c9b753858cd6018c9a55383877e0bca9c0c40b06e60ef4214537f8ce609fc25c9370a6eb00dc088844d02aa20a43dfc8af0f7d0d2621e804726e90d161a4834507b14d769ae935926d14d869b08084a6fb132c289537b8d421afa0f5c1eb25fd4de60888154a67319c421f84af26714dde30d861d00454d669ac883aa6eb13cc22e529389e213ac2de47c38f862254949526f887e19bc257926e86df198c234436b86d60dbc1ec53738ce212ac9b8c6450d354dbe41a9136a6cf07cc02a9366a6c710f49b1536da69e1b3a9b5c7cf0fb14b1e963882aa6d307cc9b3c66904654d8e0259362a6cb07cc3358232a6c712d422f53618f5e4d7e40c883d226d4d7621b86670a7211aa9add24110694d2e9a587f2a6b3219c3f853578b5a13da9aac61f0ded154e2a9854f8a9e16f29a9d2a911014d4616d8230a69f187c39c534d886a18ec226534b903220f42345293886e20e4233456b887e12b494945698ad216ac2b553498e56193c31453478b2a11bc2c753458c9e4a6a8ebc43d23ad4d0e44280850f5b219c3d653418342019c04d437b8cf601ac23d437986f20f141bd533f80764bea99ec6430d354a2e0f8928aa66b07cc99a533b8c4a186499cc55708f54cde0038178a66b197c02f8232a66722543e15331850e0d7625d809c86b30d741de8358a65f06ec2eb84090efe46f40f0532d8bce11bc2b1532b8bc217fa994c5e30c054c9e01d809500220342992d3251f52062c81653258312063c7d5532387024c5a990d32126463fc4130902ea64709941368fe6a6433acc75482631d454c7e8438ffb067a3ec298ece971d6a0cf4751531b83f201141105319880217642cd531787260e3c54653158996143a3a1c7431f5640b40bf8fca8e871d0c7d481871f411d0e0c681811f891cf63a186110e791b6600c80c123bd1b5636c860f0da94c4e2e380bb25061af415b931191761ffe45087fea61f145428680ab01e120064138800a61b194c113530b814a03320f6c3c1077617940f6530981ca008a983c41106e53df631380229ecf04540bc4f639efa3d847b38f62a60b)) (q (ReplayFast.packedGroup 6 0xd02ac1c5e10c05560611f9306aaff1b243618628aab7176caad557d8e9654ce201877ea893102ca24454790b6151a2ced2290e221674a99889caaf70e6c21455798dc20522abbc5cd0bfd55d61098352aae71b843c05571864a0d5aab7c7890c0955b6325845ea3fb47f43ba556b8e8a052c1bc441b883655a68f28776aacf206426f55658b9e46a40ea8043017e04c401155638b9e0752ab0d1bb0f01557e37882f4aabb092c860555b8e961dfaaacc8b32459555e343831b0e2955568e28770aaa70fbc2e595518d561ddaaa7c13906ad55361098354aa970fcca8c55498e6a0d5aaa3d53b23b555162d19290aa87161c948554180de008aa9fc6e12451073e29a81ceaa7b148c0a4553b8e6e319aa9cc5cf2a6154de45e884f0bdd54d61a7873ca45348a43c0553390961392a98c785265154be2f291d8aa5b15cc2fa552b88121dfca94d1bd03c5549e09381c8aa4b470c916552386b654861e682c8aa3f10a41e382c8aa3b48743ba551b8f42231aa8cc40d085d545e2e79414aa2b138442687d090b7216c4654819903222f2a89c8bb109a1392a88c7cf0f8d543e32582c72a1b0a7c367550b8c921cec30f86cea36b102c1ca91b484430124110550982961d141bb5507846e0bcaa82c5cf2469540e2e781d6aa03102c1ce842ca9ff1edc3ee52bf80aa123c3358085257e11aaa54c63f295153f632394fb807e088aa7cd3fb096605a404d53fb89664feaa61c039298648cc9a641cf8086051c0de81cf0b79472e03691caa9ef197c02a8232a9eb197c319870d0d155136037944ca84b50943d454f38052126c9da54f1808a088aa65c049299553be2f491c8a9db191c94754eb84f20892a74c47d0d2d539e329804d28e55396024865106a20892a71c4f129c3011c22d54df8c6652a2a6ec653009a1182a6dc6330cb21c0ca4494a8a9b3155c25488b6a9af194c026845ea9ab15442a685bca9a718fc9da54d18c7e112c95284d5054e4beaa67c04d28e9475e02591d6a99b18f4a54547584f251d2283c5030a0d4d463329350a9970a0c32394c986960892a61c3392985531e3218696a98b18fc22554c38c7a083aa60c337176d133626686a8a97f0c941bb54bd8c8a12d434d54bb8ce6191c34d54b98ce252de257869aa96b19fc121547b868e51eaa59c70d09121a2aa58c1a1254552be20591b6a95b016c8ea9422a6b71354234935b089552ae225922f0d1552a601882a92549529e01b8337041d529625d803f050a4d02a51c05f046552863288224a93f0c942088376a93b16842b3549b87ee482aa4cc6470966525e338869aa92b0574090549382b64b72a48c067033e026aa47c285007e01a4a3a548d8c8e088aa45c40d236d52263f288830d15521e322856aa90b00e431f93b5066e520e418879d041d5206a1487e2a8ff50ac345547d84be1264a3b547b85820882a05c66d281551e601f82caa8ef18fc9529233276951d6339864728e7090c11291ed044551c63298224a8df0fcc21483c7059951b63298222a8d7010422d546980ce067c04a5467807e0882a32c5e726f9518e2f38562a8c301ac2598098a8bf17ac271545d808212e404c545b86fe0de2a2cc13907f217440ea5457807218cc345888324821f9422592a509aa0a9c99f52c38cbe4b0aa2ac65f04b208c2280c5ed0f1d13ee27d85a50a01514e335806305b64a12224c037089151463658720a89f496c26585a10a19513617790aca897008c0b580f0a7eb4fd49ba53a980c24ea2a24c39d0851511e205842aa88b17c4405886aa8870c941a942a3854618a2a20c2f9079a0a8401181210b5616cc289543f8242008aa1ec5b10b76143a1b7d35b06dd50ee30b86cea873103c21748c3881e230aa1bc66d0c821c5c34c543589ae4a5aa19c6410d3150c69e79394a85f192c23053b380be4ecaa16c40d08594b0e9f4870d258550ae4409429a55244daa13c5cd09ed4dd60199374a84b1fb4119542385b208c2a10c041283f191422e541d8de21442a0dc32506a95066337869aa82f3e047f680fd1fc950561fa81d4a827144c2659411814e033aa07c32702415036378869ca8171c6c34b540984fe501e0348098a447488c852908d04a64262a02c5d103a53fae7f5847f1fd1500e9ad846aa80316b42ff53ff8bca07a23cac0a10f294ff632593c8a76f010403593b6a7f701ac45a53f980824fde322845e899f133c0564daf9b5e36c42de5211882248429fad22f27cd4b0e96193e6a7e7206c20e53f1a7ce18c401b888327df49049da53ed8bc6164a553c5730b022a9a9f5c4d30a254fa602d82d90cbe08c29f3c6310d154f0633b847aa76f11ec306845ea7474d649b2537589b24a5a991c05d26454a169429136a69316ac2d9850ea6734c4c34e5323a26e19ac16c9284a6271e1404f52d388264b2e2f291c8a58b173c0e95285907a1fcc11852758e361a72911d223213a093c848522384ae09a484550afa522178c9ed50ad8cf2090a855d0ab215e11fc85650ab8926121c855520f8bc64c528f8c7bd0009477e0bc8413118717ac8e448b78cfe11ea45ac67108f522be94885e3259522ae0c09374914706f48ef48a18cbe4b1244ac62d267121fe0df93c090fb19d49db487b87da4c4a439c6a7116921c61f691f08d3f1a7c91148678dfe4e8a432c43d2691218e20b932290bf) (q (ReplayFast.packedGroup 6 0x594c6c5962b1bd60144012802d00561e74418c4f31ae51e760de81c301aa0b14a178daa80a335b46c581bd0386014408280cf019a373415382c510621e747f64dcd89aa5914b2b4d2989e61182028cd8b000e34a495584d500a24904b2281052cad34a602280071ada0a9c02887e510ba357a028c051106a4ebc6bc4051838606fc02b805500a2373469482ef01e14aae0de80d29bd74aac6f5562389aa13cc6f792971bcd4d6e6b68d8b054e0b1442e8da4a557015c6c581bd03864aac012802d019e13cc6f352ab9ada362c0de81c32556033c06684d509e637bc15382c51bce4a5c6d288310f3b1e7442e52ab8cba35b40de80451b4a4aac0238de72c4619749ad52ab81a60a9c42e92ab08d1595e2798e20ac8b18c422556438d4e1c6437b4e03a49a1dda6b6cd8b2c8a35b4122964304d609747018db2ac8735b41228df504ca380c6d252998bfe1e1a6b6cd6d048a380eb298dbf808a4a626b6cd6d048a370c3398dbf2c0e33926dfcd6d1b86091470186731b7e581e32096589c0719cc320824504ba380a6e1d6071b8636941258cc6997f590c65f8cd8ac8b35b465d5643ac86375c1258db2ac8709641328da0997f330c1268cbeac77192c22c560b82d206c295fc19b01294a6632682c5044535b66b68d6300d24a641228d692ca6582cb2b4d6da53235b41278d68a5330914b3f81ab257e0d9c94c81ab0b62067c2db83670ace16ec9fd9642a57f59fc0cf81ab048a16c42db9645257e1904259963b27f55916b2292beac170b14b05567facfe5a0e01d9652ad031904a5c56638382070cb31567facfa59faa1ec065287959fe1228094acfb16ec2d892a0a58f4b1c9d6567b850652e2b3cd1d5254959de1e983c1037a070c06780d3008a0b22415c82b298959d601d8098ace707040e181fb00ee008ab38c4ab28155836b0692a4acdf16ec0de85a90386034c066804709ed59b60258146acd7177c0f156698c5a09643455667820233b2b32c5cb07de1ddab30d1c1083952d603b94b4a9531ffc41052bf9ad2361c1298d62a3e347c46e1826b1bad47c612882591be904b68f8812c9ccb061429d92be9c7700e431f9661295138967128e650906126471d4e259c3a38a42468e249ccb399471f56638c2618540114e6589023992b30d23308955226a6f86332911597e24484951c39597605c8b9aacb710fc286560b807e582ab2cc71d0d31595e6af825b1ad953d6a1594f4acab070c0df80f0aca735f46b4810319d959461e983c9038606fc078850905e9593e231962aac9b0ce45ca564b8e2e1b3ab24c3a50511591e32086a70e2e1b4294ec6410e2e4a72b22c2450b7616c4b21d4370a1959063398698ac7f58fc71284971c9d58fe24d84a11c4158f616386d4aa57177ca95563ba832159a3dfc7bf02a958e6448837cac6f0cbc39e4cfd804e00b467e56358b7616c428b5633a3aa4d42b06d1d5046133c6015802719e1570e02495c299a70bcc37b4ccd999a1274b064ccd99a61254666563185de3682b17d44d06ca0a4ab16c61f0dad58ae2dd85b10a1958a603188a0a9bf097ca6f562780ae11aab12c6a725a1588e31886331bce01346d25621843a0b1a7bec1c1038618947be561f84aa063c04253778382070c9bb4e039c061a62b0ec6170dad586e9b287f1107611b2b0cc1c107920f3c0df817903460dd2701c71d1c05585e0d5809cac2b222c417844aac2704047f656118bb2494a9bcc17d26f1583e3398242ac1b128c710560b8382070c11181f90c26008ab04c4010839581eb03824704ba330ab03cda104a232fab02c25f29122172b01c14f03bd539e33f807729cd580605e81caabff08dcafec39f05211b0636086c70c51507623780ef283957ee0fe81fb05e557e62e2952682e705b40b98022abef175c0dc85c5101557d62ca8568ab870d44ae155f385420be2af8c43d088213daaf7c30f00fe043aaf6c4130bd205d427155eb8c32183439f41e98bd2058c0f455e98bd2058c27155e7882605c40f355e58b8a574aaf1c5c52ba648fc2f855e18b8a574c91f85f2abbf17d408587b98f7221d2aeec30f0106043aaedc0c703b157662d985ad0acd494e0f182b9a4a617c215ac2b9075a0ad2aebd1bb237e1024acd81e30db6036428b55d58bce4efc28b532f8e8a052c99755d387d602dc0e555d1a2923c2c2429164ab9f08dc17b55cd8c1a185cae5c6d70e415726a6a850eaa27171ca89958aab8f04e41ac55bf87be0c04adf55c580e215b2ae1c651044d08e611c8288ab830e7c11d828885f7179c23b851685ef0bec1e382f6ab2f0fe4acb55378de20be2941c5c12a6e4a0aadfc297056d56f611b8378ab771d141ba55b9846e4f7e9ef82f4ab6f161c97655b58c8e089aad9c8250b3d56c62e791e285671cdc1f686b50ee622e445d880f0ffe0acaad7d1ad0efd56b606c90aeab571e1430255a990060b82ad3c5c32459569614b830310f5568e2988120a42b103490a55a1807a0262acfc5a30acd567643c88b706e9566e20485df0f010c463438311220d566626980acab2f04e40e8554982465522acac40d24254d5630c9354ab27171c3bb559187e2546292bc0d924ad201e3ef8806876f173c99442b38622080c159833f876e0cfaac7c737253d563614b8305056d562e35e85c70ef156262e39282ab0f132c27b55858762) (ReplayFast.packedGroup 6 0x38fe1fd95649c6f019417b4e2990d217c2712c5d50b8a17c2710c391084138760ba887e9c1717342fe4dfb878e04b61dd82c88143078ca7f810c805f0284017812c9beb17740a781e09bdf17946f5c7850c05379e2f88dd7a4f21dfa2ccc4112a0d151e2cc859708061d2c2a3877e9ba3058420983729b930f341de8213059136ce17a82f9014a55026d7c3f72a420d526d5c5cb0395369626584fd1a8f351c2894da180e24bfa6c5c5d103ad360ea6b84fa9ab71e9c0f14d4b8172072a6a3d2ff00e21432698c5c10be534a602282c5044d13be27484ef0b79349632496249a3700b43188d1b010a4fbc3d54d1b8cba00b4318857b28064ed268bc41309c5343602a94548587193416182229a07012c2304cfd8382070c68d4cf98c924db2118c07510f208c2678c33d041d08c62ab961880f74f141184027804e01ec65d45b7874e0a221e4cd731b0612046bc407bad0635b46c581c1037a070c03d847d0792594c96f80cd1b42135427982a71a2e33c40fd8023087e34c42db4cf1ad06070c0de83c92ca603341538d8b25be13cc26a8da100f611f46b681bf19e24bfcb2882d31a8e16c46a54cf1aca65a0c6c58da100f611f496f84f31a2e070c0de80cd054e13546b685b799fa16c467c43c980f611f4b418d8b00d601a4032965325be368427985b7282d01eeb2996830792362c6d0834900f64ddc035806900ca505c2db8e250cda58d22dbc1c3037a033415392df09aa362c6d08d6d1a2e16c4692407b9b165a0c0e181bd019a4b7c36683491b420f2403d967d1efa026404b85b7087e59cc14583a50e76364c6c3875d1b0516de96f8d8b038606f406682a709aa36841e48d6d1c4a345c2db8db31c5216c631f8d2880f75a0c96f8d8b038606f406686cd00f50f3e31f80391a190f2667885b100d612c421f96832ce64ddc23d855727a20f3c1e4837c999b025c04c81ab051501ee03d86968b63009c65d8ccd0b62362cb41943d2ca60d246b48d032ca635b46c58da10b6d340eb2f8e3709063882666cd031b0d16c66818d6d0b7616c423e8cf1096e5a0c6ad8df51c7e33346eb850f1a6316ec2d88def0a1933366d281c3037e018c9918d31199a03c26d2c06900ca375c9918d309ab736946ad4da1837a070c6d04da59b1606f40e196531b430b140664d5baca611f46b685bb0b62345c95885b69a4b38746e493231a4916de0de81c3019e135406682a70b7616c42d485b7037e356c3188d291b5e3fb432e94b3110233e497f94292c6214326adc5bb0b6206fc70e8e211b56197438686330d16220467e942925fe3724177850c9a9738746958dc89a8f16ec2d885a90b6e36bc6d08d2b80c6352a694c0391a8d345e6d28de70072356a686d34d067a520a681c0271a0612ec65d4d039b164a74b154cfd9c4203f46924cf99fda03f468b4cf1804e32ea674c0390c7e4a9203dc1bd03860334028c6cb019d009e6c58051004e11f494e807b2c5520c60389650804f01ec0138d7880f701ec21f9673106259446958d68906335a40388d2a90570f3c1e48372804f01ec02881c1037a20ac0138029106233f46788ce926c6532c6818cf9028e0d443b08d0c9063362c028807b105600ac0168641106234a46d548319b1601ec415802d037a070c162883101a920aeb27965308c635a46c580510c8216c435387170d9e1b4426a82c51bd64c546f781051ba220acb2b4def838606fc177806f01e134ae0828d2a9bd704147f64d63802e466a6adcd6d1b1606f40e180cf019a135415382c51b4a18fc6a3c44b24664a9203dc07b1ad133361698d4a80f701ecb158051199a19cc03d8d8b0b7616c46a382ef0a1d333666681051ba1333602a807b1b1601446b68ccd2c5619b46a382d31a96041471b4d4b8cd64a12666d653008e333424284971c6d333670e848b1c4101ee003965300a201ec666926f11220f3c1e4822906f933360218047199a356c0828d4a9ab7011cb1f8055008a00946b68d5b0f56490408294d31fd9356e9d681051c9d351e3538d1f8e2e1bda3dfc6cf01921b4203dcd6300f601443389653008a010c0238d6d1b1604143df827d2c0e39823dfce211a963fb4a428e0a80f701440039653008a010c0238d1f092e362c3208d6d1ba2352c03d8081092e11f445a85372c7e3fb4448863f1ab604446a38e0b294e1efc3f14d4784fa52e268fd653008e33360828e2080a301e46c5965300a211f41a48ccd1b0d346e0fc8045004501460288d868f3b192c0238d2880a3594c6c581bd03861e740288025005a00acb2b80d5058a3fb2028c79d00a237acb2980510f3a346c21f8d1f2ce6011c7104d1f80a21e7468d8d1f0382070c6a392671fda39646f78dd10c6637326a3d6511bce03e46924d1b8f3a014468d8d1f80e2351a68dc79d00a237ac68f86310f3a01446f7965101f2346c72c8dcd80aa228268fc79d00a2594c6f5843f2ce601146b68d8b037a347c44192410fca373406982a710ba3fb26f5c5091a8f37bc695c0f91a55347e72c93a71ad11e7602896530f3a351c0238d6d1b1606f408280fb1bce347c2848dfb0cb21c049f3888324821f94b11935b01a5351e3ce96531a8e362c0de81c3020a03349ad92332c45351e96f96528f3b014421f965300f2362c012802d005600a4b3992f71b56351c3268dbf058a089c1a5829080a3)))) (q (q (ReplayFast.packedGroup 6 0x17ac37896b0add31f3c18996e3903a107ab58c0ef26f926160ff96ba85330fdc05189850f1a367414c81392d6259fc1099442ad6338148f64299930a028c14d83e32d620a624c2c3f701460a6418c96e3037a04e4192841123da549c1a9876d0ede19440fc8213130a18a43758241244d5b8e20183f707c60c94b718213046e4a741a9819b05115b8e208829b15ba312c46287d92d9a2cfc92bd59b24ae59aa14cc0a31ad60a62aa8d1c32aa15b7626e910ead630c74b3f9685165e47ec35595c78b9602bc3bb95a9a44236aa625d1c30f9e172c6d58777015e2236355949a899b22f43d28d4a853335a48f640a381465b040f7c78d2049028e05196a307c6100c20f881d0f9e312cb5183e30806107c40e91c30ffa206c8df83252d1e07bc1fc81392a4e571c1a98735169e08043ba8297056216fcb5841ef88065a8c1f1841f103646fcb47881d0f9e5bc4b5183e30806107c40d91bb064a104c6e88161045207ec1bb87450cfa1dfc3be85d30bb61b6c0f780d900de56a41218c210e9a1332051c32507ee028c09c952706a61cd4109968907c6100c20f881d23861dd42df91e281470c9437c83e3111a2be420185cb0146107cb4482992a0e048c39a96e2ac7f1dbc14f83d8911b0ffc18483f7064a0f8c20f881b103a46fc8dd91c3255658fc60b888cac7f0c942098dd102c20ddc3a2867d0efe174c2cb81ef0eea03ac39a95070485312e5f7963f2c56312ca2c8af8ab8f0fe4a2c959723c216842df87750e6a549cae383c52dd15a3e2ef968e911b59ac56642d182be0b4214cc21307ee22341a988bd1b921e9436596dc8147172c1fb82a7103a5bb43e791c31b56352c8ed8777014618d414c56b580ca0262446c3f704262232b4bcbef23de2be2934c0cb2d69305e56680df15f126be1fb83d906a6087496e44cdad460f8c1ff95a924d22bac40d881d0b96200c3e791c325565a5c17081c90eea1ddc1df8c1702461cd435584cd06b2086c4d756f38e6a541ab78cb4f2c562b32b77cbef2c562be2984c0eb261122361a983591b921cd435587728d47172c3bb42998d460a6444686beaddb207440d81b925560c7c40956eb880a078ab74d1c9008a4beab73d2ab16214eae07693aaa3d7070419391eaadcb172c1f796e3adc20722071c0e901c5576e09e95daadc348848ed56df8ffe1f42b6ecaf91a96312ab6dc21d25c1271697f800725f526be4d78629052e2712b6cc73906a95b5e95587d8ab530ffc93482972b52206ab6ac73906ad5b4e09a813d00455b4639c8358ad9f47fc20f56cd82c23df2b65d1c1083d59c634a9670ad93194439c56c7a382078ab62c38f072229a2b61c39115115b06184831d18b15afe1e683bf06a9038e0718022ad7b012411149af935a26bc3144b218f96208a354c5c70b962c82268c4d10d515aee19380229c6f01a471b56b987da172cb1592210eed5ade2658d46ad6b17440ec56b3903a1f3cb1556b1815e0762b57c13500455ab618c831317415aae2d9850cacdf16a42dd966f09f95aa602384c4ad4f0754b4f81d6ad4b04e41ad42a3a41a0a8c1ec56a386120c4c5f756a1808a4c2ab4fc04301a15a760eb81d500864beab4dc3132c565a668ff8420ad2f470c3e795891a962baab4ac3132c7d4a1e9438f33202e03dc7c25693a5124bfc8fd432986520f62b48c43d087e12f2b47c0df03c55a36b12835aad1722243f3565b8882596ab44c31906122ec2b43cd9d23d90d0e1a183d8ad0b0fdc184831d2cfe316410995c0ad071ad480e567f86320c745f0567d861249a2b39c391206d59c611b80930521588e35e9622acd30a7c266565f904a1072b2bc5dd03c5594620081e2ac9f1f3c6a5564387f6032c166563f87c6562443d88bf0766209420f5635842637241a956318d66148c8e295938d66564ab15c5cb2ba547be8f785cb2442574ab12c3cd059d588e05d82b6ac3f1ba43768628ac3304e41fc81d8ac070fe40ea56018bce144aaf7c3f7043e570614d82c8ab1702ecaf746eb8dd61bbc3144d1b8906346aab9c65f2cd1559602a961ea8fb00e4a3e54b38cba52ca9fac49527e94b0e24a92c28db3002436c554f880e55ca727c4cb1c9d33c631e8cf0aa9b1914b385549810e5702aa0c5dd2c050ace1c482b2aa4f0fe4aa7552187ce549aa83c3f72a99536e12f94daa8ef00e4a3b54fd806e4ed2553c57d154d508e02d94228a5b10ec296432383ee0c8a3ccc1f70f310a660fa8298901310e440444c9887213229b6c3eb26d94b7e2ef92dea9d7178c9be54d98bc6382a6d5c3ef1b55534e2e693c8a98b00e4a6254a78cea590aa41c037269951ee1f6958aa8db191ca755455808a51eaa1ec07529b14fa612993e8a85f103c96551e787c6479a895c6ff0cc60b7435086e6a25344ac3a887590eae44a2413c1bd104d3df62f58f7c9a5319346944d038c9e340aa10c43f2ce5505e026946ca8070a14a7e53fd8972508245bc077116d4c36026930ca78b10248df91bb27894fbe20795e8a78b177c96f81e10e8a052c2b3451f8b82147c2f9433f867e0ac29b6c5c92c014d6e2e283e70b0217c491f95f8a5ef08ec032828ca5bf10243bf52ab87de172c3e791c3039255248ed529d846e4c1a942c5db08061d2cad78e20a3370f7c18984189a9717246a54f7d882a03bc0f74e598bae17c2727d3fd09f1) (q (ReplayFast.packedGroup 6 0x27c63a2814b2de9087e183831b18b101ce10f841100e516b62d684cd817e02b21b6c3ef1a950b9e37882f6847b5d043ed4073843e08f41b18c4b2d2630e40398c950f1a0c34812407386da0fdc10f83c505ce084c1a983c723f6010c16495070e6a08f4625969313e227cc2668b11026a02fc011806f00e50db61fb821f078a0b9c1098353078e47ec02182c92a0e1cd411e8c4b2d2630e44f889f316e65c4411d8c95099a2c4409a971485cf08f41148c4b2d2630e410f83fd178a52d4183841316e6037cb47836d0fba5b9c4028a9f05ce01fc36d851100de03c498780090bce0254648814f1d3901ce039887eadcf08f462596931872087c1fe8b7301be5a3c1b687d90fba1f3c3db970b2dce06b2b8fc74b2a555c2e0918139162247a61f791e8adcf087c1e28c4b2dcd321e2388510847b312cb498c39047a5d1c1cb8bc4847b087c20983f71896087cb498c8704260a2c1e382c9051230e45b9823d01be5c447c28f83192a0b6c38b8f8c990f30e41fe8bc5060e40447fe825504ae104c753901b16e6037cb8885df2d1e02847c28c950fba01943db8d1328ba041c3658c8720255a4e205821eac431b2c39144d1aafe13443144dc1899626ba11ec0652d25087e10f972118965d2c4f889f3047a0a6c1cc8397047e2a7cb108bc50f165c9cb8f421fae42312cba589f113e608f4192823f048208dcb8f9751178a087caf7970b0f1a3702b90cc4b2e9608f4baa972104795d56b8e8b72addb10242ef96ed2b355d4e1a581d0ae970e54ba5562187ee5cd4b105751ae3e1db43b78628ae9f120c780574d8de21e1ab8ec4092e395886b108094ae974f8411e5749864a0dcaba3c30717215d063e48196847b312cba08c39047a0c1cba39024847b312cba08bc5072e08f2ba3d7410f155d1629184e4ae8722fc3bc5741872a08f2b9fc5eb2e79014602882c6ae7b138c03691c8ae770fdc09e80c503a15ce604a9735007a074216fcffd1f0a0b7c80f52719d4e49c4799573580760252b99d63f199609a466d570b87ee5ccab1fccc91bca09b46fb5493861a0c1c5f04d158d1e18a2689d28925fe0b324d7c46f0bce143211ecc4b07ee10a44f989f118725c2ca498213064a08ec11e950706a65cd41498643135e2dccb4980df1d26344c7c28d1501fe58fc1ec8f230c52010c39592dd022a0dda4d7c3252a0e084c149864307ee0d4c625842913e227cc0df95ed135e58fc648858f153e18a42bd872b0e9641b2b9acc4b29260fdcb85823b085230e413f973516e65a4c06f8f8b1f0e1d64a95573584260fdc1928353189610a44f995ed192226bc54f858f0af61e2c83749af837e0c9409991d90b5e26bab86c1051f11524eb8583f7085230e44f98bc5060e35ac6b4832507b2524c1bb867d048601bcaf38f8501be2dcaa49d011064a01cc12186732036098c1368fe51d4e0874a49970cae170fdc2148c3913e227ccb9a821305120a2c192837506e6541c1a9866f2e16019c3958643007a008c31481c32c7d5cde01d8096ae6b0fdc21489f3178a0c1c6b590111ad23ff412a832506e63a9c033970d02b626ba643c4d9190d56fe2f395beae67087c32183549b83386c73c82631b815cc6032972d01295cbe03280992e5b0024078572bae56098412a8fe2ae573a941248ea2ae53101caad572780fe339ab73c3f700f2041c05795972dcd5c361fb80672e1a0252266c5cb07de1aac3658779099a321ab55c5eb09c65aac8e4570d843a5c32b92c3f7043a04f41a95711880a5c42b91c03b058d5c8614d80ef05e51e0e3a28782ae3f47b48f581c3004e594c01186ab019259da4d7c3f707b226bc09d92dcae3b0a6c179922701b21b6cb62966aae37087c6d7571984820bd2b8bc40f08515c5605f8022ae2700440674c4b882e312ab88c6e12d1e5b168de959a994f1d1436d877c9897329c62581bd2e0e47b2b61c29b24a957be36495eea4ab105492a5689818a0b1a653c40307c6028c65388bf104a59f4b61841c994f5a241f18c4b072e0c94a8387350eea1dcc2e386ab194e032cb7e5689ad12314405183e30806107c40d91bf2d1e2e2455b95ed250a32bab60c5c709b61ddab42c0cb0ba24f22ae3d3490ac9312e5c8831d18965b04b3f9685165e0a6c8fd86ab07c6571a625cb910632028cb88971315ba0f8c2018c4b103a5b1420e571388220a6c1fb8213072e08dc16492270e2e0a2ab88c32506120fdcb448af904260e5c1f1835506a61cd409196e123d15c3eaf68abaae1b00f41a9570b864e04541a9570987c61dd2b83c78b1b3d5c165a7968f17dd49563789254ae074c248e451e18db64782b80d36b2d1d5bfe1898b90adfb084c16556ab82b24c22aeec51d2bb956feb558564a95352a4adf56fb88de12fab67d6cf1a955be610c8352ad9b048c0e380b71839549e1f08d4a81470e6405151e181b24df25c8c78b20490a66032806d035d07665a78b9123de2b32051c29901465b340de83f90272100c19284112a4e0d4c39a865103b20864acb945923c203442d382a107b107661f196ad0446107c022881d03b2470c2df8774acbf597c46656f788de1442b66c29901460f8c201832508225b3420f83132d5a08dc94e83751ba2052c3a28b4f0bbe5bd696f96eda37a0782b66c411103620748df91bb0f9e5b34b7885df2a134b7ca8481e0ad63) (ReplayFast.packedGroup 6 0x28c1f796b298b30bd41cf81d9879a4a72051d62b0f9a46fc4088ba1014607645b9966b01b2037c61c86f12b9d07665d088112c561f343ea88bf00e6102c1cd81d924065f045b341d9ac56172cbde970081475d1c0ec8c5901460e6c603c4112f8120464088073180e2c145758b1106260e14210881b23762c44201955b2cfd301e03983ef180e31845fe96b386265aca603c3ef180e5f5620197d3a4322074be8c38508395ebe195929c90232e841cd88112f5e5f443c397d315f208dc17357d380e62c1418185eb23b2290c1c59010afa30e6c04f57af902201ccbd58c74902301cc5758bfd0b9648b445e87a52e965eba3e5c7cb10215dee200841e97435dec5d057c58c9a5f12be7c23f05e55f3614d920b05925f2e02297c98c8e0892be3d1bf2cd55f1601f8224af87480c5b357c1a37e46eca8483cd24ad5efe14d921f118a1f6492b57bd8faa22fc91657bba4064874aad57b98c861a6430c873aaf6f1aac27d57b58fae48b2bd2d7a524055ece3788722af5f172cbd7577b80e62efc39b977aaf63486440e4c07af56301a90fc3ef0b961f3c8e1921ea4af102492b57afaa4258ac53c57ad86da4884ac957ab8e6e5b8290fcdab243e1ddabd4c7cf039151c60269470ae0301cc5828c2d16ce2ff42039700af4f190c39d57a5917a1e94a9057438016004c04a54a18b960fbcba18daaa9270b341648bb1808a528210fd493043e2ec2bd1c01b001a033abd0c04500860d4abcec0d31e895e6e07d8ea6ace759cc40d577d800e0502bb3c03d05115bfe008800701a15bc600e800f01995ab62ef840903c159ae204966a900f1a3423884c080e7201c9248072a9e30fe4a784819af1200fc1a940a39032301a039c073236a028c1cb96ad172127ce23e94c48147028c8da807313e65bc45a796ff16e55bc640384112f3927ce8da880708220c9403996ad2de22e244038325082201ccb56979b07da0fe403996ad100e104419289f32a1208fc40d97392e0a5df475356f1af422d3c5b996f107da5d9abd0d79b2a125e7e1f687cd103658acb828b10af37301c1f18401083e542440d40a3a36a028c5b980a3100e104419280732f362c441fc94f12f3b08dc4f9579b814601cc603880708220c94b1595090f9953c609c94f12b2d5c9e55b858319415aceb599704992b5c9c7534819a3de3252219c43310325622419c3f110655e66378937caf2711bcae3c5e72b8d0b9e07782e6ad5b5ab4bc98c06af2f1b6c06c82f6af2b19243685793861e2f12bc8d65f0f015e3e1509598af1b07f40fd82f4af034eacbc0531187da0c5c35a887126221dcabc5d0e121320abc7a85529ab3610242ef9528af130d4cbb98222af0f193436846f38de61bd431446178c2e1b42bc2c6db2b355e0e0b8816b00455e0617b95f3047e008ab51d52b15990ca63b68328984b010c022835897c330945d0831717c13096187831b1849201e03988072d460e545c8577f9d663a941268ea2aefb2a7c03f8bc4ae4f5cd401d801101995a8eb9383a12d4552a6a549776abb717441fc95daaef75b8456e485b90b6150abbcc5310b795be61fc813d2df15c0e2f591f52e055dde1ef841eaeeb206c71041dda37e200c0ee82e1029608a41b956af8fb61f240ca46d987f206f42e89459104e1b64b579602a9e35dcca788352aeaf46d43c54807aeae1e2c205880707f210a2a84c5df081246fc8dd9508aee70d4c3288356aee31d142b6575780e6027cb51902487730ee4b4756a3ad465d5c61c576f8b8e1acc3bc43b98fbe0ee2bb6c0bb0d7a0ad2bb5c0df2a5553fea7f8106aed300f40a0575786120c0c603569791961f7c6fa5673a3764b7a403c8072d2e59cab8bc22906e95bbebab8776900f0fc4b8b969715f201cc57582970606305c2058806ad2f172cb4b96ef0fa601cc60e56ef80e65a8c1f096ef2ecf1f3c40e97058806107ab6fc39300fe0662b6bc06501295b36023930a832301fc0c85697ad9a323262cd69718b15b361f88c512e2e5c1420396d706060a5cb66831f052e0fac0dc88130f9a58aab66c0b707d601cc1aa835704025b7cb6656d7864a5b5ab82d705164d59ce58880a3148659cc5885765a3ca107abb1d2ff000e4c2ab39c78b2ce55c1639a970500e65b846038bef07c25a8c1ff841f2ec347948ed575f89ae5312baec4070dc20b92badc40f23915d661c98196aeaf165c3c0575587da51ec9889622aea317ac9be574b8bd64762b82c3f12e2e5c12ba3d747080e0764b809711165d5d1e5a7971118495c161f8873500e65d2c2039747064a102cb6b8303052e5b84403c407159a27ccb478229100d5b86b70962aadaf01cc57596d72e095b7eb6f82b0ae971cd4039974aa183098c86057438faa5d0aba5caf92dc25bbab80d7012c555d1e60b80df2dc25bc2403c80705c15d067668ebb04c63b4ab93d72706060c1c5d0572797620c3c5f75723863a10828ffd1ff08395c8602192e88b3b148c18684070dc21672b8ac683051d5c4e211810eaa2354440cc567fabda2caaaaed2ff000e4b8284ed67f178a0c6c64a508bae6a00ecb89415f82be21fa75ecebd213a55747704ebd9d7a0964132908aae170594ac056f58dc241ca765c687220d3af675e824d1d955b9e1fb821d2d115a4e1fb821d2e4510b6207842c989719e437b49f38bbe102419283752e92))) (q (ReplayFast.packedGroup 6 0x2e0ab0ec6150c461b5aa7dc64d29f55256193949485731834b0e41df8bb20ae40ef5881af3603e407e8eae8013002400380f0b0ff148463d587dae563aa47f3825d20215b76b6e911eb0f715f458b587983f60a22c3bd16322ee1244784552387ee548a926c37f08393c8e2ec924c81e73c8cc3b80f31e7142962c090a4a87f06940cf943e81e703cc757587781ee03ec745587580d661ce01f80989e473e2479181011d255e6e7c2979b202d61c62ec82b903c15d0620096c6a14b15cc55a4347807e5ad21a1c347068542468489871214a09341329740b0e3424413682572e81429675f82592119424684890a504920984ba050a5a18e092c7775091a14a424412a8ec2a1ab04ec0999308a16742cc86a824d04ca3b4286acec104b2423a859d0b31e2e092c86a586f8b0215f4531586d8c9e1ce2c35c3f7008e012cb4658698cb21a2ac33d05d20561d7c8315865b0ca3ce407f8eaeb0cb040c0828e8ab0c715cc645586188f6186429a455b8ab6141ac2fc1630b121592c2ec6472831616e036806f2e9161661898b30b0af09247f2585581722b8ac29c5c32e1160ce1818c36974f60cc5d356bb87f206f490696bb07b1614616e82d92011613e42785f2974f2e9c1838303172d2e9e5f2830f174d613630c860d0e7161260fc81ff3091612e3659684aecb160452a564987c65d94b844b3784265922599cb3706120c645994b3796a20c1c59b58498c4e1854b6c509ba38656227aacf55055e426ac23c5d90802356ac22cb37061e2d12c21c581153561062029610b07f2574ac4894ab07b56945a2583b8afa31f2c1cc521179160de2908c84a4a717642009252adab16cc28b4fd786ae1cacb6a4fb39fae3b7c0be8fb2b06b213c2fa583386260c2418c8b92aea70fe4ba957738afe020429284a6adab5dccb6a55138d7a0fb4a895257a37646fc14d841124ad60c60098007028d1cfe31286130e7d1fee3fd958c96e71cdca3d4811881610ba3fdc8110ff51a8e1f787cf238636ac35180af16e55abe2bd814f2d5e37d2c17d54f243a564ac16d31b04420742c15c3d906be0bcac14c14f0479609e328873ab04b1cdc63a5817af5a605c314572d80ca5cb404b5689842a5a22c11c0c5026e0742c10c19f09c5607e01f8094b03b006400980f0b02f358c00e80f0af5f142425e57a585160a24049869683cb052c0f2551b8ba204dcc0b526982b65eba84ed51b0ed12f861fd9268843f100c1ee97a48147087c051909d2049087e5f080a3204a552c10f581b881e517a050c0df01415a3e203968eb033049c5934be181462f8481257178d6a5c5a051c2450146105c659831d1721605e06381d2b02b05d47be58138cca19a43be58118a3a43eac07c3e30eed603602392fab01714bc2de5809adfe5cda0afd30902be008a397c67b0e5d028e05198088e9b1d342b6580980e63184c03c737300b1cf484358038a3a043ac00c29707ca1fe2bffc5c724595c5e39b8772ac871b2cb2147cb81b214421a0c7cb06815a5e20496972ab527c620882370812177c94e89f106e9028e05183f508550c7e91586a72fbd0b863ec87dd0ff2201418f971705c150e61fa9438affb17ac0de920d0ba2209c26591f72e055f5611b839f1ba15f4e1f397d2af8704742de4d158d223452bdfc2c70d4e5ec632686ceaf5b006c00a80f0af4b5ec420f567f8e7a40825b9c6ab0595054e1f797ac814701cc5b98bbf15ba0f9c0a980a32f4a59fcbea8bc4acff2cfc56e8c39881a0fccbdf4b738146054c61c97a500e65fec5668b6716e659fc1f38403083a4794be157fb846e1044b8e53db8b424f6abfcc2372fef1044913579188065e42bfacf352056040c808553d863a54f2bf9c5cb2fcd528639b94a0afe303e475c57a5a492054ab51c0190016033a90cc019019d36968df91bb24ad30e6051815307e62cba60bc6db0ef51aa61ee979e82af102cabd415382a631440ab807318e9055e2038157159a305cb5183e90e6e5a3c3a587d90fbe2cac8e188cb245a1dccacd85bf0d521aac36d85e71b49055e2038b892d1e48643ec4153af4a1e2c61c400382ae000c0a957ef88de130abf5c3092d9f0f84b674c39af4a01ccbf58af9185a30e4bf6c3e12fa95fae646830920495fa61f49592afcf0e0c8ff9520afcb48841b657dd83f207ec14557a5afba2b742e58073177e103cbf2839d2f4a29a2bf2d21701455f8e01d80ceafc31acc2ce57df8c1a1bdabeec0a3081e0fccabd57db86560ddabecc40f2faf0fcc21757c78b965e92be0d7c710355e7e20197d0ae8f206cb8ad1bb2ab55ace8df91bb2cd6566c06c96b2ae0301e410097148e4f1a5439356b38db60bf2b3fc38516e54f7e06c952a97432314aad4b2f881a55ea588c6db05e910ae205839b08552c1629d81e095d719c43144811a376553a051c8111742028c5668b2f160a4f7c5758b1106265e7c8df86f12cd60364ae753df959a2c442008aeb06262be4b4791bf2f3d2c165758b0503b22b32582cacd15f2101414b8303182e01cc58283e903765a3c3ec87dd0ff2201418f82e10452102c1cd83750e8a5a8a597cba11022028c566967f15d62cbc18b86b500e62c1420481d923ce2c420ecc411046e0e6c0ec87df11964b7cacd87450db64f7a0ecc39b0812177cb3581e101b2052c0ec8598acff5d1c57c40a3983a) (q (ReplayFast.packedGroup 6 0xa04cb099651c12220c92087ed0ede16e41eb85af0b4e07e4000996732d610fc33d93d110f21cbccaf865132da372c9a68ddeb2db4fa411782db32da349c9a68d36b2db5ebc6c8596b84ee35ec0318d64b2d3374c0318e38b2cf0f441e5827705020dd2cb2c7ed1b8a37943ac8e010ec637cc9e893651bd96586140828532c237dc6f2875f1bfe19443ac92451c01658e3808ded0cee37f2cb0c881050209dc14282451c123622cafc76f0eda07e421e86530c51656e31a84d7088d391639783749c131dbc2dc83d70b5e169c0fc8e09087e529c329872f1c89529ea538dc71c0e197c9f3870d1c19529e21f876f0b721db41eb85af0b4e07e4a53872f0c5219dccad87591c65656e9d387591d01529e3268651294e197c3af8ddea94f225470ac75f1cf9382670a995b32ba382416994a71b9e372c31894b31ba5529e6958e1f27ce1c3471c4e09b2ba529c7048e070c6252cc706595d8cba197c6e754a78ede2254cae86750dee1be49f38e2d294e38d2caec7591c66392431894b31cbd656e3b7876d03f210f432986290cea391273fc7591bc1391672287630eae3862722ce451c1e38649a287511c2d39163af8e450eb239b2722d3450eb23a0a70ace151c1239149d3875f0ec6387c72393451c793856cad8e150ebe39fccae8e2f268a1d8c734595d8c6252cc72d595b8cba1c0c9d3868b0c5e656ca298dcab2b7514c6e38ddf0ec64d146ea59598c6218bc718595780d209ec04c595584a6018c03d595385564a92ca8c05b04a60b6403d4f4b85563d2aca7c069007e09dc04c4d1786ca345aca6c3f503a101ee32f807a9fc75dfc13282591fc5649e20185c3324d652e20f83ad05c96526370927cb28f10042ec92809c070fb435a8e02b28b0fcc90f59438bca103c271594187520dda454c63f1151084601a863d04212ec61a68bb0a68700b4136865d26864f9a9c6c067007a4e32c9cd93922d645142499170b27364e48ae847f230164e62318487327164fe3f69364b27b019404b52d98cd64b62c9dc2851b7d585626e80332c2a219ac9cd153090245aac9bc039042156be20185db2b5e5c12c9ad84f2a6564ce1dd83bd10f222dc1b95931983e1af465445ab8b5617f2c97c5250a423272c18d8312b4159d6c749674b25b099c130909e9baf175c6eb48a99152113ac95c06904855df6009977cb25316042fa568d87ee084cb4657b790d61f3c8e18dab2cca02bcbdb536ba3d24dac0f057c1af821082c93c3e31cb26194435887523862094c92d7090eaa1072c91c3f3289164863478720b23f566c93c85f4b23b1024aad57d187ba5f42c8dc5d50ae617c2c8cc06f2c1d15263a58548af375e6c28850b3880e61924bdd0b312f559c61cf96709a37015c68d52c384a64b0a934c39f24d110b61fa842c99e300d467855f987ce57e2bc7c0e72f1d645e1e980270d560f04166591580563fb2a20d5fb2881534601c94d09b675e346d9433f87ca0cfaae4c5e72b91575e2ef95d6a8b7052ca2d544b80da512a455c4351155380e2e18e02ab3b01d4ace498587f25b4c4c2835ab22731f42bf8a9aa3ff0f848ff591190d63962b8dc6432e35643e203894ca4f7175c93d85f0b21b155cc75590b8c26188436b58ad887e07ecc5659099dee125478b59078b022922c82c35523ae0d4ac81c3ed0ee9640600c8140b1ff0fac0e558fd87760dda571d58915c515c6500857114414f760fd93dca3ff47fc0e5549582665252c7dc5c30be1610606f9840b1f31ddc45e884f1cb163de2008df4b1eb1f3c6d580af07ee0b341e692aa9bcf17642048de6add7037cb7558f3b0f21a6ac78c5af0b72144ac77c71b0a2163b62f38564ad7f340cb5f56d58b565b52c75c07508f563a600880070199639e33f8628b10317643e687cf237e21ac0f180fd0be561ae023845caf37580423d570d881610a2749d79b31025c3474944d1b0d6116a14fc629053e1342c72c60d08f5613ec2788ca9baf375c2f958e38bae54cac70c4d30a1d637e1e283bb06a963762eb840307be4a02c6dc5d708064a02c6cc5f531af139c21058d58032002c06858d389ba3ce2c5dc1f931755b6e1fb82c92db60b32c68c4c1087a11443144ebd9d7a0d0c6fb8cc904b23712b99c40324f958feb99963eb19f309497058cd8b5e16e428658cb8946536ac64cea7203609647fe58c7893a451ac62d2ef2be15cceb99826704d63842c61d6d303a963063d3966ab17f627cc5058bd87c2072ac5dc1fd059162e63e7881d316f100c20e58598b82311ac22d84506326162b82c3e32e0962d632686d6b167309497d58b18d56009aa4ac531292962be1ef84030602107a9b6d36d0faa22fcac458ad8cfe1b02c55c1692e9162a615582a91ee960e62929838b14f498422c87970c9e0d62c52d63b0e414d3e324934f0dad628e321864706a962862eb85f2b13f14842928c96b13b4704bbb589b953615d4645589988065922c4bd2ab10d561ae026986ab12b15cc5c34e8d9d1a3b640818eeab1271704508589192de0c4c4bc58658bae379a938d86524e158b6308962ca11f17b43c54ed187f226141ab835503f25b4a760d08f1da2091c760508f84ba0944847588f8ba213dac46c5ed2ead622e2049610b1130f8cb04587983f261e2c43c9b906062642c42c31306122622562cb4526da2b12c41cb4d0d7a) (ReplayFast.packedGroup 6 0x13026a8c46331993536713821b1a9a2f4410d84d709b235446df8ceab0e7135c5e858278a723782bc3ce2b290620a495497870cfa44dc6ec57878eda1d3c29b836725b23762b64c2511bed0d2e01f834b034a589eba18144a9930124a6453598ea265f47354e799cf21d4474253438ea637fa95acde304a238126a4c2db175111ae23e8d49256a49842358e3d9c7a122c2428e229c7b335423f8cce88d7352423e92b524c211ac6688e3d1c3d4ad623e94d71c4f086c2dc85a709f236fc27b4e19a56a33542488e389a93352403285af08d616e42874e099c8238ac23f8e549a9311f410d987288d711f42358e191a92389c10d803f00d6026c9a1996703564f4470453439c3265946a44bb385b62eca713c27932ca38aa70dc27926b1386670c827908d665cc7154e1988d611f425294d70eda389c6ae97871c6535763ac87511c0e661c7184d598d421bec35f4d4988d665cc6674d238ea23382235c46b092a127423e8cd5043661d268dc1f30e52182c11ac7f3046911ae6c4827983f2191c575421b843611ac13a827903f21e4c3288d891b2a1d7c6b7421b843635ea44ac02d28691e4e3b7876d087e639a234ce071c561d7c718421b88d2086c235827919b609d4665876d0f261d7c39c8ce08f2711ac13c821b08d2336c13a8ccb0ca265ea234c46908d609e46c4446988d611a4caf867d0f261d7c3ac997f1d051fae38687011bf91e4e235846932be19f413a99791c3111a6248865d08d609d4122879308d237947038e170fd6086410988951c364f9a44ac02d11064904b2284d501fe03e467d92fb1a4511a63c9846b04ea09142348d1b110a39ac44a81831aba1d64741855926952256248805726861be4cb68e84910b1db4b6447eb8eda609a234c7931c6211a40bd8189030635243f58d5888d31e4c7188de90922197402b824508d220f441d87af110a02149398895005233fc7168d4926cf0d44694479388d609d43c9875f1c0d1e4e122846b04ea124432e80570f264d9a9a5c76d26954d9e32e93e70ebe386e37c8e1aa69719f43a74cb999723754cc38ddf266a1d446f053358eda5e1a65cc43f0ede16e41eb85af0b4e07e43ab8de10e5e194465c4e478ea2377a65cc75d1bbd11ae6b2934b11021fb410d846b1c8e4d9c122998719c21d446718369266a32e29a5c21b08d6391c66493670cbe09143b785b907ae16bc2d381f92696333c21e86532c4e661c670862f0ea21a2c671872f256a3352b13c70d19a94d2e10d846b1c8e4d9c32f934b19c21d7466b876d0ea2338c673962709063344bc3c67b0aaa1d3ab13c24527ce1be41cd8788a697661c2354e47a6ce6614723849100aa4d2a95bc76f20fa344416297869c8f66143f688810fde49049b3865f08d609143b6996332b2589ccaf8653087a1dbc2dc83d70b5e169c0fc92b70c5e391c735872f0eae3a0acacd98732b1658ecc287ed11024d9c32f846b048a07e4cc39989087a194ccaf92b70c5a18bc6ff8e471cfa03fc25483491a1d4ade95b84a30d161c34cb152b78ede16e41eb85af0b4e38e472e872f256d66262359987330a1fb444087ef24824d9c1229959b2b26624251849d1c45662632f868b331237a43868e22b313197c3458055005a59142918df11c72228407c99891cb566366f893e926a2662e72d8e393313142469659878eda589acc2d367048a53dab13c34d304d4e8e33b8e40a6cf11ac1418d88a6b337dc0828e5491df03fc6fb446bb30a36241e583d1331207e43238aeb330e35bccb7821b0ede1db4caf862908d623ba71ec4971c7123be6f681051c7111ae1e583d106ea11ac24282450eda0f0c1e5874f0a6e15640b48e3d1baa063c477869532d6378a71ed3a325b111ae122876d1b9619ac2358e330e9e14dc2ac8e3d26ca4d64b13446b9b9619ac12293670fe220ec02b874b08d6122c7115987b30a086c0fc8cdb0c8e662ccaf9987199d662e1e583d1331319bc1ba598795d63344662824526be334423f8cd495d71dbc3b6843f15d5661610d86830521660e3b785b907ae16bc2d38e331c3e10fc39759818ebe3972cbfc65332fb1db439c597b8ebe3382cbcc751309a385a70dd96d1c3565de3b786f705a634aacbac4dd089565ce23e94d6b2e34aa49d7596f87a20f2c1b9596d87860f2ccb5c4290f1138f6cb58cd71c7a1214713596bb2d6333c2478e1eb2d7120424d8cd084370f2c1e882770502086c1b95967b2ce389c24a8e50b2cf126424f8e22b2cb194c2b559619cbe1d647064e099c661d64703421b843611f4140827707960f44704995d90f20dd2704c21b1c1211f4a6b8e7f9cfe122424a8e1e9cff38e42418e229c130a146c4421b850a086c73f8e091c8139fe10d828532c209dca148dd89c13086c142824532c21fb413b8dd91bee3824699822d85b2016c1164e09850a09dc10d8df7048a65843f68dd90a1239c46a1c66505b608ba10dc28104ee0f2c1e88373048a09dc140996132ca382444192411a86195c32f821b32b9350e12299610fda659c119996704ee65849548d4308d2373a6a1c2770502371c122996132ca3824441924132d639fa10dc277087e00fc3b7876d03f2657c3148dcb0ca2086c6ef94831a86066c980596b887e1dbc2dc83d70b5e169c0fc867b0e5e657c32686511b96374c6ed995b1bbd659e122828504ee))))) (q (q (q (ReplayFast.packedGroup 6 0x220cab98dc504d632e4a53434b820a37da12cc259044633ec6a7425984b2381413c843f0446353c713846b04361db40fc8dbf0c9a5ec469d957f0f2619dc1a584d91a0e342c67b8cf50c6237321a5c1f91c0a193413c834b1aa238aa12cce051c4e086c1ea83cb03f223bc7168d110c9a1b6c3c98de904b20bd46e582db175523be7088e0504f210fc1118e271ac639bc47799729ac7088c01680791c0a09e46a78e11098a389c2358631252e20a492087ed110609646b197b11cd61be4c344d6384b2088c6b194f71bb5358e70281f90f2619446b14e119c4e11ac10d8bc904b338447028279044607e46fb8df904b219343c98dc49c23381413c843f0446389c3b681f904d609447378dd92f6234ec33f957e97ab1bf49bd42239a9e389c1a581f90446191c13c8e1f17aa384472184d7319a1dbc3b6866d0c52286c38d8e4c9c230d2c13c8e272f621c747264bd58696088c13c8ded1a9e389c37c870b2f62390a111c34b044635ea397c5b90b5e4ac2111cd4f1c4e086c0fc822317aa1cbc66e8ccf1b7e1934bd88e6b196e1e4c66486f90cb238446624e6b887e353c713821b0ede1db40fc8dbf0c9a5ec43c986290df2195c33b8d0b1bfa3774708c25327e9344621f876f0eda07e47168e2f0c9a19dc314472f9a2210fc713876d03f22214397875d0eae39f474197b11a7619ecabf472f887e1dbc2dc83d70b5e169c0fc8e671cd619343a8872f1cd9344601f821b07960f4468e4bd58446353c10d8e6f1b7e341c0818df68447088c6888d8917aa35d268ec06b09624f4404d934103560dda5eacbd51a9e135c38386ab1c4e39d410d94b50de232a25eacd4f09ae1c1c01f86ab087e389c235821b0ede1db40fc8bd50cee18a43288d1d1bbe38443ae8dd49c2312c464b4d1d80d6347412982571bfe37943ae8df3096235660d5809a9a3b197c383862d0d16220c920850932b637fc07e8d3697ab37746fe872104a62f52688c223087e1dbc3b681f919b6337c33b86290ca23384675c7510eba338c99a8cd68447088c6648d4f0446333c26b8cdb0dfa1b6c3558e2704360f541e58e110e4231345ea82f52c7e0d9ccc38d2319c5088e6a786fd0db61aac21f8e2708d6086c1e185a703f200fc0358e790c5a33ac3908d1109ae585464e84b11a3a35641118d050ca21d746874d1d97aa1b6c1ea83cb05f252d462682dd1a393446316806b0dfa1b6c21f83d507860f2c2d38d111ab20be469394b532a2372a6acc0a525c20254011813103a9344635583d507860b3467f84db055a3062675cd4f1c4e1bf436d86ab1bd21c84445c4d71951088e1a581f91aa200fc10d8223054e16bc21f81f90b4e1dbc2dc83d70e5e18b40358d4f09ae3564445882f26ea50d468880370eae4d6467584b1274139e66a786fd0d5638ac26b86db1c4e39d63908ca89c67019c95f4e1185a60b6ca5a8cc49c0b0d2c6bd4d639cfa1d4499a907c9abb094c6b24d519aba660a6a7c34b1c7209e472a8d21069638e413c8e55087e1dbc2dc83d70b5e169c0fc86510e5e661ccb04d3b8ede62d2690ce5d19cf1d443ae8e5f266a39421a5cd7f0696389c10d876f0eda07e46a88d210c8e19b46b18629001e52341128d4f251e003c1ea83c30b4e1c6c1668e0501fa34eca2692b519ce5cd48f192e09a9f1dbcb254d219aea086c69084d709b2353c7378dbf1a0d34866a8834b1c4e118c235821b1a425ec46a78e6f260637dca26870b1bb2327412784bd0982384403281ab303d353e6a88463260665646a74d219aa20d2c231821b1a4237dc07e8d33289a3764128824f19b63844032981f27e20d1a690cd511a42118c2dc85af0a1e353e1a58463043651346a780451cea37141358269198a38cc6e34e75808a0d2c231821b04b2094c12b8cc91bca38ce0329873303d353e67b825319e934866a88d750696353c08180f708d6086c3b68df91bee348431b98e7289a20a46e292a904b2095c96c8cc91bca14dc21893c72579353e6a887190c9a35441a5821b1c66378c6a782592d91353e6f1834b1c0a094c66d834b08d6086c129824f1c2210c4a648e731cf2353cbc38e74b2b3040c6b54d1d9a6634841298d1c9c67118c2dc85af1c655ec63b797b0a60716e4981587381324fc60d584bc86970d2c6ba52b780ba4eba719d44d0a1d38566ae8e329a9b19b4c6649838e3663321a5c34b0c8e3534713846b043607e43b7876d17962f444c186b30c521a345ed434b9a9a0d2c713846b0436385432e8bd10d664fc2917d435245e658a70ad8731ca935361a58e2708d61dbc70a8e570c9a1b3c37c8d4d1caa19749f84e159c4e11ac10d92b732b22f2c4c199731c2a39bacb9c21b0ede1db40fc8dbf0c9a341c314868d0d9d656610d9958a56f389c10d92b732b313645e852b78696221432e812308d6086c1e183d132b2520c3a8882927e24aa439b86f90e1a2eec95b913706ae0d9c6e252d1a5a26332cb1c65d0e0e4f9acacc21b1cfa36fc687434b869635fac73c03332e9353638e8e628697353471384630ede639c26b834b0c8e3854367871731993856323846b04361dbc3b681f91bf2260c31486730cda376ca298e7a99f704146fc434b89b2135c10d94e5069633ec10d94e51b7e384c70a8e6e99f733ec687875f1a0d0d2e10d846308d60d2c5e558e79c4e086c5e8434b8696) (ReplayFast.packedGroup 6 0x16f269dc1bd126d0f2621f843d1aa238546b983c91af211fc69d4e15887e35ec241847f069636226b9cd731aa2110422188990bf217ec2de4899887e22641a5867c9ae7354421f90591cf2120469d906e9aa3385421f843d1aea412481c8d73090e373c81e4a01887a198c81d8a010cc60d2c6a88e75890641726a8c663087e412a1a5c43f2096419c70a848508fa186c309869b0d2e502c122871d20c23abc80b905f050e0a1413f863720563fb4801803900c658cc1a54663940211f430d86131d7a198c34d4899892611fc826466394023af473c843f087a3a0c37c871b0e3a198c24b8d5108fe4144756901520a618dc143828520523fac01c82ab1cea0d2a331c2451d7a10fc21e90392026410c820848b0cc61a84755827f2002018c16d889926a13af621f843d1d7a40e4244903e9d7b11fc24a904e9d0739ac5004e79887e10f4824847f20b139ae23e861b0c261a5a691cd23087e10f47354e75ad164dea736c49d2e9d39ae7358ef3090e3bd2735c49309023c02691c49b1a45353e6a791e89c8b0c941fb95749c770e64c554e279c560db23fcc1f503ee1fe2514c5cb2ace5992500ca011452289269dcd7d1afe373c8334a299a7628a40e2800f003a033c50880b91e7128065148a010b96389c2fa85f30ba617642ea843f08862594510985f11f9389e7138a11087a5eda713ce271c7621ac3e791c31b561374b324e3b9452172cc504e2b81725452713ca291c2b10f481d4e118c3618943a74a29940238446e68a29087a28946ba90491ae6373e2fd85f923e93736514856f0b96373c6e699109b9f28a42e58dcf10d638526e7c43d1b9d386e1f8842e9c23280451485cb087a35447088a251c2a21ac6e7c7cf2386373a70ac56f1cb1384669d8a10945328a400781c5003a34ec067843d142202e46a88f36945328a45124d3b8b9a34ea702c4db208128a621e85d7145221ac3e791c31b9a373e6d59665015e1aac27d8a10945328a42e58dcf0be1285e2b98521142d373e2b98a209b9b0fbc3e791c32d8236aa514c43d087e12f425f8017001e110c2948a290d2a63b40b4809491fb160447e4d638a4225726a8c4d909ae349a6a7d2212cc9353639a81232dc934ee220843d2be213e435580af1a4f56a4b324d23887e10f4250848f2279344601d96a886c70d8c9e54d07824e2b62458c069116133ee319868a99c761e44bc4cb987ea54625d5c3ed0d6a170c3bb48ef89b238ea442c63731cd19f633e906920b6122482645398a723f1c29e90568a7314ec29c8fce8cfb19f482e848d209519f624f8487209d19366c4825f1ad511ae319825f296511a635397df0d9d0d3601c93b486970aac12d92a484b3013410d942129cd086e1a582591ca2088ccaf821b28e211ac706834d1cba1d743a9846888d71d6c3b184699cbe19bc72a434b88d209641a58e5488d3088c1ebc4b529ad0d2e1a582591c1a2214cc0434b84b2088ccaf821b28e20d341a5867d2572088ccaf834b0ce60f5a1a5c2590446657c1a5864d1ca90d2e1a582590436088c72f9471069a1d4472e43d784b239521a5c21b044651c41a6822332be19d4337867b04b211ac6f88e391cba374c72a8e5b0c5e58a213cc3ef2402599212cc2790446194c21e876f0eda15ac96882230ca609e42b598cd044653743298279253615ac12c834b32be086ca0b85af0b6a19d42b183d71cce37cc6ea8e6d0d961c34129874b17bd0f5e2d782230ca609e42b5929b0b6a657c33a856329ba09641a5821b282e10f4235876d03f223bc21884692c3e0f5a234cded1bca37142348e0091df1d7473e8dff0d960f5e3868bdb1962094cc138dce84b309e411182590972362213ccbab0436088ca3883d7069a23bc6688ce104f233ac66d43d791de088c329843d0ede16e41eb85af0796169c1e881f9175633443c98e4491df118c3b78223087a1db432992d111dd2ece2f6878691df088ccaf88ef1756118c6a68cda91df11ac4778bab1992331466f825328a52eae1a5821b020a04046fc8dbf19ed23be47781051ad523be111995f0cea086ca388ce30eb2332c1a68d228697088ccaf86570ca611ac10d85b90b5e07e4355834b11de2eac66d8cc90e0e18b45d98cd10a1a19e4662825328fd2ece6648cdb07aa0f2c3c98677198a1c8466f82f504a62eca5d5c21b0446505c35583d507860b3465c8bab0446657c10d9471009a10f42dc85af07a216d40fc850f0dea019405280f1012a499c86a82d1024132e6c668bab8436088c256987491df088ccaf864d84f23532234c25726b90d2e1a580790446657c2348e1b1a9a130c12c446984b21a0c1a580790446657c23884c28697088ccaf834b0cf2096425484b50cae086ca38846b0c9a1c1c31684690d16220495481051bda44dc6e2464d8446657c1a5867904b212a425a846b1c8237dc6ec825126bd11a603c83d507ae0f2cb1f826b1d790d2e11182590952633212cd4d70447381413c82231a9e0d2c0fc8e050c9a1e4c328821b04b209e411180791a9e389c235846909ae04146ff88ef2c7e0d9c95d48ef97921d4426293351c0122562c0992688d307e4702864d0f26194413c84690c9a0d9c70a464d84b2381413c82231a9e11ac1a587070c5a19346f48dcb32a2015469388a10a1238ba326cd4f04b211ac1118e0504f20d2c38388952482)) (q (ReplayFast.packedGroup 6 0x245682095f88cc7198c26a82f10df210fc220843d122a4d042e8988f09f21c648a9916b21f6462ca53865d0c62246c7f689371b7d252e15585b0926f09149f394ab11020004cb8491b8c6200e412f94aa8cc7110421e8663311e245650089368cc7198c17886cb0d56245446587df118a470c17885c30eee0fb44a5968f0de2262a48ac5d705e21b6cacd8781080e1bc44a6466385e21aac3658663122a1c64a1c89bb0b86246c3bb49bb85e21aac3658663122a1c64a1c88b323760bc436d85d713271e0420184070de226ea48dc3e307da264a48ac2f10db624542eb85c307da1bc43bb891b1166101cab04a1b89b2135c79f4a0b9416286c8d187552265286e3a8875f2275282e89c91a50eb246824f0c6210c261b424b4c99d231d25761ff841e8a3f40ecc69905e85e31b6c310861b087e110437b82d312d2286c28f82f112ba0a9c5088a0b144a178c2e689e10a1e1aac17794ef004e47d2505c94312da10242e2927c85e30bc44aeca1b0c42184c220843d14162572178c61b0c421bdc4b4851f12da286c6e682f105de5c726e6ca11128610fc220850f0bc628946e6935c8a3f286c30d86210dee25a4309843f0882147c2f189e10a1e0bc417786d114225c7495e54ef843610fc21e8dd332d2388c71c8df11fda19ac12380390c7e583228fca1b0c36188437b89690a3e15bc36d8a250a52175ca7b991f087a11042e884f9015e623c3558a1129de252c44e83170ffa48a41d983ab056d53de2fa88692376566c95e54ef888210f4c478a110d56252c18b8710a9cf0364b354a1b8446286a517c96d12125a5c51754db84360b2250dc787144a286c8334235846a20f2a53c43f087a454c8b58483231551ce3c39518a73b21a443591bb2386566cc1f52b384360f541e182c89423110421e85d1019613e24b4c43f088217ac077850e8a3f1b6c310861b0dee4acc28f9249044628949ce85d712d2232c4278a110b82286c2f949698446289422185d70ef6566c3a2932d10aa25a29cec6210c26110421e91ab14171b44c47451fa492088c512834b1416255c2eb959b118a232c8e1884f0a3e27f48d58bab13314ace1118a250f0e419c294939c92bb1884309843d2de21b4427d490fa566175c93e85f307561024435890f2c9e257250dc5290a42286aa31c3f5085147ce20083e123e5511e1f19592a7e30f8c2cd4ebdb1ee4704b044e759d7a10fc21e903b1cea412a468ca0111a14f2e2e283e1328d4ed62e183e3328d4e765008942a6eb280448d535d8a52149450553598a5264ba736c43f087a39b4ae8848309223bd2736c43f087a44f47369164a683110421e8717311d4b66273841ca5a316341a552bf8b1e41ba95eca01121d26de48d95f9136d4aeea92886aa1b360d445e50bba176442c12390d8a57306f42e891f4a56b0da404f52b38b8a170449840a1880a0282958c5810ae6240a94bc21b28e54a3ec5c81c889ff110421e86cb09fd49e639d92678e6e4082917c203061e3f92910c3f52e19486e8f29608a283100c8a05201872a511a829c3f120a547f61289022a2b31214759514187ba5d1cbcf50d58f1e028a84ac74b24364b7a763d0a1212a094476343a38746027a865c3f5289142ae1f191fc9b933724a835053864a0e541ab505184260d62820d23f0be94006203927a9fd71cdc4ea4fc78806619273cc14b0e8a15a227fc5d1019613fa735c5210be538563bf92790bdd384614282249367086c6db8e6f1cf63424a6d8df8933b267450d86bd1365267635986b51339373e2f085649a47103ca77489987e6547a326c40d25650d2e3268dcf090e22641a58d229b9f10f444c843f207134ee31c99529a4710fc21e8d232282127c89e4d23891a121c8a4464d8c9a10fc21e8dcf048a39e469d827f1c2a38448658e6b32721be469d871b0e3a348c9ce91569c2310f473c8d3b08fa186c30986971cf211fc7089179087a34ec21f871d3271384673c864d1b9e10f469d827f08fe433c1428e111c2a091477b993f0fc53bde1558ce89ae70abc6b94ef38b420752735cef31cd641a2779ce79090610f481e4e83b1be46da73cc43f2099373e21f8dcf20993856878847f21d1373e23e861b0c261a6c6e74e11887e10f48558fec9b9f10f469d4d7985523dea6b9c4dd133934ee69d9147090645da69dc48908fe4552691d17b08fe4562326cd230c9922a601c88a8960b10fc22194628c9b10fc21e864d1dee3c0c23f8f088c9b10fc21e864d0916125c89f464d887e10f48a3848522c5174e3c382239402188430985d3044617342e786cf1262250c1e4c6b30a46417a111ca011a76174c32683c90c2600840078625087a4a446e7858b07a20f0c11187390f1224dc0ea8145072a0d521e4c3c91256173c582843f1af6373c9484b058792188430d843f088210f422185e30b7a088c6b098cd0a1e1bdc1778d651ad6091ccbb464d9b3e34ec2208443126e173c6a845d39402174c2e789368ba74ca43268a011a761e145828d790ba52c165008d3b0c9a373c21f843d097a1c6c6b949e18b9a57c22e9cdcf079210fc2208443125627842e793e3080616f44ab85d30bc2566c5018e1111961d2c3ef906d160a415a6bcc6db1ae7178cb2d464d879210fc220843d0b5e088c6ba8d9f1af635846bf850d00721c6c38c8d890c9a48bc6c64d518bc6) (q (ReplayFast.packedGroup 6 0x1f2e2b9986488830e3c152c3190841003e3e587df1196088c51285d7001e0a9422089af2afa28823e5c92b054a10fc3e5966a9257238c4b2490986265dda007c00f13d9238eba582f191c60bc247ec31d0e29238e47e88e29207206cb0448e3801e649c4f648d78a520c74c6c48d1863a4ed23bcc4030bae1b4e2e193f08cc7171472c84e705bd18961c8831d0c43635cc94461387ba184a30dd1bf237617dc73c95328c270e0c20e451787c64c6227fd25326320b7493d42df87c262da06acdfd04ba337a010c0d905bd005e18684072a7d003e3bc800f002e088c51280d52356624a00bc01709fe088c06a840f1255005e00784ff01aa088c51282a50da64bcc06c85d7004221a443791bf0f6e005c46b896d0a525fe44a3831b00fe0432010c0d5044628945088662802f0a9406a94e725e5003e1118a250ef2003c00b88d10b864af42c08de6802f088c512800f0ef20a9421f84410bd6145c07788d10b864dd42c090b2801f186c31089690c4a184c00798170e8a1de427f82a5087e008400b844111c6250c28b85e702f21636205858c91c7242446b971111c5003e3bc89030ef225a40078745081e250c00ec39524d5003e20780d507e6008400b800f003a55ec9ee4943844628944a18529325221a443591bb0f9e26dc4c7c5d72a9d240e3a2874b120524562c089149287088c51284ff1212250c4ee89778bae4d6a4b4c0d5081a088c27f892b87e61e1c21748f78a5223a620399488da7186c31086250c26605c36948db881a489a27fc4ff0ef3648c06a473f81b21b4e152843f0a210b7ec2882de8cc70a9422085f10be64ac44d78dcc89ff088c51285c301aa0fcc20584290736088c5128663117a213c27f88e911b513fe1118a250cc622f44278017001e03541f9840b08520e6c04a91b50c26089439f86d309fe1de403f88f71243175c73548e98bae174a331c017001e03541f9840b08520e6c04a91b50cc61de403f922d11d11de68da873f1fd63ad2369c021001e04fc468807f263a28044904663a45a25da2c6c395297d15c62f3856c8abf157c84f90a704ce3b122afc55f1de20974870455fb25a096c771443da44610f412d825f048e431a21ec663049243021dcc0b71e890d2e0dd840907710356152843d01aa10fc1a596f1289d0d2e1a5855f0446289406a89a5088210f42e8988f23c627547f586ab054a11041f285c30ef226bc45e8a21109e646a2afc9a501aa0a9421f843d289e0a9421f92ef087a0354ac386ab0a224ef41a5855f0446289400b800f003a033407883f5081a15c44e0856f0b860fb4c7c4571854a10fc06a8441277a0d2c4d78a2e8abf035437c855f015e0d2c1118a250a520c5c152843f088226bc28892b101b2577a2afc43d13c213ea1a5c0d5054a10fcc6280d50ae21aac111855f004e0d2c06a89fd09ea47d42f3858c8ae30a9421f843d289d157e1118a2501aa27f4220843d1332175c2e183ed140224acc4792b90d561ddc45e884f0b8610fc22185f10ade15c4582855f31d9174e2c085f081ab088c51280d51b9a174cc85905e8ba7174c553899c8ba703541118a250c36184cc49869b13760d2c2b785d30bae17bc43591c3245a52bc4c745d38446289406a89bb069615bc309861b0d36624c35e85d70bde21ac8e1922d295e273a2c9c2af055243d206ac0d50ba6188430980d50da6285c4b440d5801e00746b180d5142e11f473a8aa70d2a500c7f68ebf0c42184c36b85931ae53afe00b800f073a02526b9c2a5087a447c7af90db2242443c31c96148b27188430986d7087a3afc2c9825b1ea635cc8734ebfa29643d47ba825b055251da73acd63001e007406a92709cdb18dcb0a4d63803a0fd4152843f25de5a9a553c2a50c42184cae54a17887e088c51282a50882624c28689af0a2217ac06c8d63142e622a4fec2a5087e63324e0d6910e3a10ba4ddc9fd0d7a26624c9c21b1fda0aac6f8497f87aa536a4bdd59b12e34874ac4494d834e0752498c25d048e097c769490fa11a42641288ebe8cc742f412690de8b2725fc35e8970885b100c1c891fe854b0a94178c22314490a9633198931382264c17886f1054a5d2c33198931cd90a9633182f1001e0074487840f226624c415280d12fae518c38d988d073627042f68613087e008400b800f087a007404a93dd044a26ec26095ed154e164c4bd42a592621884899890f081e06fc010800f003a653491a85a7028a6234beb842d054a0d12498c9c10cc60bc4007843d003a033c83387190a3e24c2487c9c10bae198c17886f90db610fc21e890f20ce35f481d904b1afe0fd438d9893208239d482e901724fa18c41fe8409080e10a44a6995505360d8c80151338de20bc2820d893273a17ca4c9c5d7132617ca736c9c10bae1b6cc27959b321e1e024f3c39d27c127062eb866305e21b6c21f84410a421bc44e084070f02232446588cd100a1f7c412968f1ac617ac28780d91cda279c184994a9cdb148433182f10de2270436d85d7080e1e0446587df2d1e358c2f588c52386373421f800f087a39b41fa9893081e138ca31842f0e361304a34922d0742273a736c5210cc624c650089309b9b148429289fc93770bc421f843d1cda1c6c8a9916b090a3c524c9c2f10db621a48dd899293170fc49004903887e110c48185e902ea15b249bc5d70ef5) (ReplayFast.packedGroup 6 0x1c0c2da8887274e246c44184d50fca1b5c10786490e6e3972443ce7f0eda339c94a8e5c8b6b086c7f6825f1c4600e41ea83c3054e0b1c42e87e511064e9c73f9967093a335401d806b0356025a234ce2304363fb43b787190b6a335424e8469054e1b5418f979509aa0b4c72e94c510521fb4686888688d3127438c821b1fda00e43b785b110ba13543f184690d9e1fb416986491a1a260e72e88878ea2280a2dac8870ede0f2c4c185b50c2a57ec91586cf0a120a9c26a8e7f0b61221e10d83d50b720f0c2d389dc90cf19546cf821b07aa16e41e185a70e1a35d424a8867110e1c6450385b513bb13e4b1e45b58e5e0f542d783cb07a216d401d898313ba4c0c17988b704f60d9c1b28d1d0acd2776007803b07a216d4052943f012d1cbe035872e910f36444fd8659092a1c3412f888690cf003c6cf81f10caa35d424a876f0b721db42d789dd020a219c66f87191a4a312c67082ef19d6143a433c21b1982097c3188867274d27ee10d8d6093bb086c1468d65092a1c341ea83cb04a62f3c38c82f517520b6c0828cde930700ec3b785af07961bdc2348677262a019432dc09730424bfa32acd750b4e16e427b81f10436260c4ee86550cb627f44fd8fed1cba265c6738e7e93f7003c4fe870904361dbc3b684d7092a32744cb89fb0e4236ec31486750ea236f24fec00f04360f541e182c90ede1db46da8e550556135c3858c0b1832266c23f8721274618a232dc00f0b4e16e427b821b07aa0f0c164876f0eda195c314865b1b6a395415584d71335196e0fd865b0cbe28046e984d713f527760f889830b4e16e427b821b07aa0f0c16489fd13ba196c32f8a011406135c60582ab1b7a0d9c6d14a039cbe0d9c6e94a01892a39fccb393351cbd27f639a821b07aa0f0c16481f106fe16bc1e58db51caa0aac26b870b1816306423f84930e421dac72086db0a1222948e491bb2b362d224eec6370b4e16e427b821b07aa0f0c164870913ba120c24a8e7f32ce12747f6899319aa00e412f885d00d606ac3f187e70fda22244fe84dd1a024cfc01d8d2d0136508c13d8dd293fb264c5cd937b04f6662ca118dd293bb1c2431b821b132e3fb426b8c0b061e086ca5580372a6a35024cbc7090c6e00e415596049307086c72b8db71cde1c3401c863f04be12544c1899727ce220c3f29637041d265e32d865f20fa0d9c6ed4983801e39bc10d876f0eda19544c186570cbe18a40fd8dda9307086c6db88878c7e4f9c433c883069b49041a641f1801e367c10d876f07aa16e43b683c30b4e260c0fd867304fa0d9c314869d2c0e4cf431586450e360b2427b899713ba07c46ba8d8d043635841558b991816097426b84dd19aa4cfc68041f18b4e16e427b81f11c4638b4500933f13fa136c67f41f1801e169c2dc84f70eda1dbc0fd86290c560d9c5018e571cba397c3948e5b04363fb40f884350d42198443b88870fc6219c77b8d0104ba4cfc66a4a03892e124c5018e672c2e3372501c4d7197a27f610d933f18260aac4f0c2ad19e5277610d8df11b4e37f46fc8de91bfe38040f880390d42135c21a86610e52211c417844e932f367c4c1827d0d3a1c6cc7849839b3e1dbc1ea83cb1306265c33885090e36334a4cbc6710b72169c501899726e6581c27b89dd1be637c46fc8de909ae124c64b49dd87aa0f2c17a86710d3618ac10d83c30592169c2dc937309ee118c06a806b2f36036499f89dd13c23fb4cc589fd1ba5278610d8a111b72377473d89e11c5e091c26b8b9a9423086c50882db13fa36dc6d684d7188d28466ed8dcb19ea124cb0a49fd848e0b6c5d649dd9ca2040c68240d587aa0f2c17a821b07860b2450080d513ba27f4728849719ad27f624d849319a9277660689dd055627f46a48dda93bb086c6d182db187d035610d83d507860b246dc80d519be39a472d89e109422e624cbca0304360f541e185af0796169c14389dd05ea0b2450b8a2119be39a472d8e7b13c21284385899714223042510ca2504363fb46e98e5705560b6c37f8a20944b086c3828105198a330466e82db055628865f889891421285e14382451be637146f88dfd199219942508a1710f238043b683972f4e4d0a50bc21b1b4e00ac02a8df31aae0614a12808494231a445754a03a66a0f441e596389403388c0828cce9307367c4c189ec93fb091c12e8cc49307260c14382451af61dbc2dc85af0a1a502c33686450dee38f41698d2b1ac927b64c1869c93c3086c6dc82ab1cf5277638e929893ab19ac031961a939f0b6c5f849c1807a019c0cd8096937718343a749b787960f44add49a58e7a54ec6ca499d823247dc1dd81d48a9f06fc2e793e30a9e138a4ccc40107c217140e587cf31025b8a4b6d67d23825a3a4b4c31d0a524a02166c00f059a0b24052925892cb003c208829b064a47b48f581c3322e5e84011985b2f9d255e1e683bf06a5251e7e28ea902fa3ea2495c92b14c20e1452f492b87160e445da48e39a0e2eea39fc00f19fa594a2b8c00b266d110e22185711ee6135c7b5457189b613748a34443a2f23dec26c9156887f632421f8eb304a2401a21fc26b04a63a92178c1392ae9003e007873f1255003e3a2800f05e210fc22181690ae1088e1cc949e801f003c11188e3128e4b444ab4947928e1cfe39f952a928f1d2c111800f25a2280a4a1c37f180d)))) (q (q (ReplayFast.packedGroup 6 0x1ec1e583d104ae6574cb7425784360f4470c868308d20f2c14593c306e501ee4c180d50d0607c410d828b00f607c406a898304ae16bc1e583d123920cec59c88cb0812177c3ef81e102960dca19dc1f101aa260c12b807b0b5e0f2c8e489b725be2ce203dc1f101aa260c12b89930ade1a0c10d833b051e219c5e685c30bae17c443491bb1aca32f46b080550c6626dcc3290b30ef60eac03d86fb09ed219e0f880d51306095c341821b06760a3c06c89930b5e0f2c4db952b1b322ce4a97939b09c513de2e198f8867707c406a898304ae264c341821b07aa16e43b683c30b4e0f44032828b27420d4c5db833b268a1cec32482c91732219c27b933e930707c406a89931306269470c89a501aa1a0c0f8821b052658fc5e549a583e2264c06a821b07860f4403489b327220d4c4d249b3930635ec2448d7e93070f4445b8555079619fcc86837680a700ac029808484af086c12b89831b51095e10d826304ae368a4c9c0d503e236143b18d6e9307098c1268dc68abf157c5fb86b317fd157e35e86b518e103566c481f11b3e086c3b783d50b721db41e185a7130627b4bd380d532da1c7416489e11366157c4e7899306764d8c27b89dd1fda383419c8e5c93bb27744fd84971c0e0ce471849fb97321cdc1558e7c93bb086c6d68db7092e135c5e4499384360f541e182c9176e2e544c98497091627741558dad26e636c24eece2d26e6390a4d9c21b1bca369c4d98cc91be209844ee49e1801e61e468a49dd976e125c2458de926e637b24e7c55f0436332c66089e12c9a33822afc21b0abe332c12d8cc08abf086c12e82671b5103566cf81f107860f2c4e780d50d2265aa06ac76d13da5e9c4e786450c821a7438d80d51be637c44d98cc90942319a06ac0d513ba06d42af49dd8436277206ad8cd01aa22dc10d816913ba157e10d83d507860b242af8a0113f6338471884971cb928067078e070936332a4fdc25b06722e5452f808113c1157e10d83d507860b244fd855f1c2638b4a618e7c93f70aac5fa8b990e6e096c70b49cf801e086c3b7876d139d27b6007821b0ede1db41e183d13146273e4e78aeb0c5219cc4f682890d3927b634789ec939f1874c7949839b3e07c46c483cb078610a42dc85af1306273c3c488910e3614324c1cd9f03e20f2c1e1842913f6260a4fec76f0c821b3a4fdcd9f03e20f2c1e184290f1216e438d85af0a1a07c41e583d127a20dda4e7c3cb078610a44c149b3843637946d383391bfd260e2d785a70bfe1e2a19dc21b130636a46dd833b1a81260e6a98339067a3512443c6410e5d219e10d89831b4e33dc1578df88fd701a413f93a08e5f1c74368467d8436097c1358cc08cb70e8439e465584f635620f8c1f11ad518b684d881c88d339fc70441f188d218b4020956d03e113f62e591fe83e311a431680410e5e13f4cab81f089fb01042d783cb3042025a0f8c67d03e211a44fd865507aa0f2c27e82d305ea0bcc36d80d90a12219c4c982ab1cde390c6ed86330e1a655227ec1f108d218b44fd872f0cfa010432a876f110e13f4c7887eb0db619dc31986f70df2196c1558d3532a2376a32dc633168e566c46587df2cd665446b244fd8b72169c284865b0e4213f44c189b318221acc60548878cfa1cbc234862d008219542dc85af0a1a143c36d80d90cb6260c433d529168d1cbe397862c8daf097c1238dd88cfb18b42dc85af2542367c0f884690c5a1b5c433827b0cfa010410d8ccc8cfb1b5c33e48678082026c0d5867c8daf01041e185af0b4e1b5c04d81ab0bfe51243c546d793f619541ea83cb04f61b5c72a8e6f1bb20aac38587eb0a121c8473882f5139d1fae72a80fd1a651b5e13d86d71ba6127c6ea9335268a391c6f046d793f609ec020865507aa0f2c36b82f331e219dc3f5886705b234b424f8d2f266a4d1469c87511a6d219e007876f0eda2624314864f10ce34b469b849f1a5e4cd43a88d3890cf03f469047eb8556363236bc3d50796142439082f50cb61b5c3f587091cad196e2d783cb0cb51b5e2dc85a709fa260c60c8bf105b639ec72d84db1a1518b6234865503e2367c10d862d0dae221c43389dd9fda041466048678436219c70c825f17320a344ee888311021f94954885d000200ac9d78cd093bb097c4ee8e571c721c2432e8cfa93bb097c386846b19f61d241b38e48910f19543b7864b0da21c64c6646d784361b5c1a488871fda33040808cf2910f0aa44ee8d008daf264c08289e08c5b11a40f88d9f04361b5c44389e10c5a36d41558e6e93c3086c66082ab19b918b66cf81f108d21b5c4438d8d1326128c135870d043618b415589e1051a368c5e799510e42142468c49e1843607ec3c9864f1b761d441b38dbc9327264c72b488788c6086c43389e11fda335412f802b110e21724f0c1051979260e10d898313c236da4c1c2ab05523422443c7e30fda221c6e981fb0f26193c4c1488780aa663236bc65504361dbc3b6864b06921b4436b8719315a0a34433888719aa03fc680488787aa0f2c17a89fd04a6221a4fec21b198a368c6ee98cb19e9221e10d888713fa330407f8cf293fb0aa44eec105196d221e5cc8b9309460b6c66f48679caa041466d465584360f541e182c7069225fa2dac719063d11a60f88d890caa367c10d876f10ce3fb471180390c7e097c2348e5b0cb2) (q (ReplayFast.packedGroup 6 0x3400d820906063ccc06681bd052e0dfc0fe81ff1b1a359c6b5897907be0ffc8cd881b237e204c19883d908265a3c4a2433183f23f940e683f91f4e0cd44ba420983f235d410480bb12060cc46b7874112e60fd41fc830312f225d46d683ff23cd0cc6481833103b65eb4057928686770c0c8e94331841202dc05d80af06620eec209890b1b162562198c209066207e44b095ed0bd6476419d839b1fce0aa4808433b841202dc05d80af0676248c49389e48677082405b80bb1aea02bc18988f3124e07ec0ff893b06760dd43a295ae9207082405b80bb066235d405784112492240c4be894912c125f60fc839b0e5e36e24a4c97d13ca2524662497d92fa248c0ff89f1073e249a4bec3df0626100420c8949903610444d44903817602bc0fd81fd1ade25f44a29237081225e48cd96b3103523ce4798a15250a279219dcd6f12760e6c1cb892322822472117d741084108261988d7512de08241cb839b131a26441ee822f067649244a48903135307ec0fe96b286770cc46ba896f04120e6c4c88397131a0f744c4988507fe106440d91bf067657b48a089a886772624b478948845f104c20889491312621406f97c084130cc411789890412104c4a497ad01be3e1a104c22f131207ec1988fff03f23f9c6ba896f0c2a07fc1ba837304121f8c3f287ed11064d948148879067626c41869010867711f437c8695067640ba104c03104124a94197863d25f240ca117c1f906623f9c0fd8fff1aea25bc311861503fe0b4c208929d06ea08bc3f787e5041a40c46e386d0845f4d9411790290cbe49cc43c902f09663aa26e3c1fb03fa5f7438b82f48e5f188c30a97dd0e5e027a198c33106fe07ec0ff8dc71ba225246e98375081610444c889892f5a62148e94dd386620dfc6e3861d0c4e1d3c3a281fb03fe37444a48169260e5dac4c44dcd830e3ac26e3c33111ba0dfc30a862703fe07e46de838b131a0fc4b6c4dbd91ba0e444c84331866207e46dccdad1fe60aa480e4dad855e0ab47f24927801a007c6d643318662249a6d6c5d11145249e05792710c4618540068015012e0254368837f06951d060578d6f1b1625f21a5c6952fb90cc605b837f03f607fc6e8874112160cc41a5930706f2245c3a2976a869735d46b780b703f607fc6e8890b03f2052c0b4893b0bba0d2c1a9819b30f10d2e05b83f112461004189989d03c10cc66ba87411ade02dc1bf81fb03fe37440fc891d1b5a024c4938331033605a40d0893b0aee3fbc19b8faa86630f94485837f03f607fc0fc93072f5a245c06f82971f020cc41a54dad9aea1d046b7837f30f11d063a080af2b2e0dfc05d81f91b5a28346dc96131d4536e60fd81ff0ba250140eb819b1b6f0eec1b94dad867227423a0c0af2b2e1854313874103f23fdc15490209aeb35d46d64db388160fd49064d89861e36226d6cdad061e36346bd4dad9af636a66c48d8d83f63ff40fc8fe503f64a9c122800d002a092c75394692662026404a946128ba3f0c80c847d034a4054809805f0a763e9c31f88aa9b1307ec0fe8319060e0c6c4c8898913621034aaf4d7b83f607e47f38fff048e40426bac1fb1ae6040c12790029ae707ec0fc98571ff935be4b780b71221358e00d8015001a07f44fd80cd03f607e479a8f2f1e620e5c1cc80951d16092c4b7969b1221355e11b926a9aa765144354d49ae3a242a6a2c2f92f1a038a6a0cda510d134e6145843d12dd34de0088007019d34d6b3081e09a67172405c91fe9a6340d48168757205d34be20083092d965baa696c40107c2231446588cd0f9e1f7c41281cb2cd603d420f4d2585ba566a690c14f0aea61c268cc6bd19bd34562908d309a1b14842e099469983105466046018f121802685d5c70a22052c36d96ec9a13190c9224d078b2a41ba682d09b10d51ee63dc810c9a03179c237931499ff15d42f84cfd87ea173ca818ce703a933de00c8013140133d62ba8e2499e7100c1c88cebaab646b416f4ce7b2862ed4a174ce18bb25baa66fc3e32ad2107a66ec3e1016e5ba4c7f4cd788de63b266ac4030c25334e14d80bf01ce5662668c869199f46ecc8e4ccb87c24a3a590c19916421072662c3132e0927f620183dd2fe525fe10d8d6b12fe35844fe825f1b1133062f292cb001e138a65bc39107c63af2638c02b04960154b3c82329897023c044802298334d249964bc984a24d425dac0a50086003a5cdd1c90776075a5c9c06527212c1618996992ba504b614d812d244d2bae02d935080a705f40294aa78d4e19dc2d74a5fa0ca3e4407d8eb6805f47a40178daa9423177c5084a2f8f9a22cc5104a178b9647fc50b8278944b114c06384f8944336acb328a17815e1aaca694a11881246fc8dd966b0f02036436d94ea940f1734301400f801e472a501c00f318528060078ed0930b003c4c2429f801e0a7a4fdc00f2d7527b600796d293c3003cbc1415f801e057a168c00f05a1277600797808de7003c37946d9801e1b624e7c00f2c3d26de00796aa9367003c9d549a5801e4c22071c00f01c50a8e00782a29327003c6d94983801e38fa433c00f2afd1bae00786ea82e7003c0b946c1801e1b023bdc00f28811bee007944a8c53003c96e45af801e18a2011c00f004511a6141985c8677197c67d42578f0e028a0f8c03f1c21035696394f280f707c406a89931306) (ReplayFast.packedGroup 6 0x23662c098fa910f175c3c041c7816e071a397c5c32c911b5e47c88d913a116de0fd81fd2abd0c562db898913720c544e345b78b6e264418589b08b6f0c0418289f485ff102c17f43358b86640a17fc6150c4e0bfc1e191b50e760cd42db842f0f0e1be43a0807b08fa188c0fd81f91b76377c6ff82a90556343c73e961d110e13542798e731c62197c48d45b785fe0f0c2178335236a185417f86230f0a1b442db86150c4e1cec3a08e7c8b6f1854313873b03f21ad44a48dbb055637fa19ad1b50c2a189c17f873b0c460e046ff8e85066a1e1436889b11cfa1c2c72e433583f246d430a862705fe1cec1c08dbb1bfe07ec6ef824712de3a1403d87870d2a0e6cbee433183f607e41988df71b4e09346e2433183f607e46ae86d71b690bfe19883f507e20bfc39787410c2a189c39d800d03f2006c4e6433185fe1cbc0fe81ff07b207e46af82ab1ad10bfe8da82ff0b6e07f40ff833112fa0f62198c6150c4e0fd4213873b070223cc19a896f074e0cc2479c00d003e069409f433583f607e485d42ff8b6e1cbc355861d0c2a003400d842907ea0bfc479833513621acc4cd8ced0d2d240e3c086fd0be50cd61f8898d07ea244c19a88f383f607e469c433583f607f40ff809f26261c6c4d6920305ea22cc2eb89892376101c67742ff88520fc40fd81fd0c4e07e419a843d013e5e9c479871b05ea240c4da82ff1215240e10181f907121cdc85448f383f207ec21e82450c3a185434c43358e5e185431381f907b60fc41fa8903122225d42e5873b066a480c51088f292071ad431397dd2f4e240c00681f9003625244e649038c4e5f74bd3800d03f2006c34a93131206247439b89cd819a23ca481c1f90b96240c4ec89cd0afa175c6d685f1247e36aa481c00d03f2006c06688f3016e240a677d5bb0efd33b625c80cd09f523ce47982af055a4282479cf4d05563d622dbc72f03fa07fc47983d911e610a40fc81fb1b8606f430a800d003e189c6af8d69055625bc8db85b725b60e0439d833186623eb2510c0af117a1e940e54a1584a63b0a493cec7124e430c1258ee493f71254a5549dba14e43841548f6493533b6412590bc8e5f009c906872f11e70fd4006801b019a49c22dbc1fb03f216da397c72f13520fd41f88d89001a006c0668d6f11e526a639783f5001a006c06689a92fba109c7a2810320cd26a61fa800d003603341f88623050e027c443862703f23cfc8188ff31b725e9c4c6833920f51cbe80e872f084e4092397c3f5001a006c066872f1e66242c6b7497d801a006c0de80cd2ca525660fe81ff07e662ecc5883d892931cdc4ed492784ba091c76a48dd8b9a4ca2167c6230c2a07f40fc97a30d9e0b3a028c3f3001a07f40fc801b00a262ea46cc127126521c67f1977f200e092c7f847bd8842582418e896a8f63188c30a91ab07f61b3cc5d42098f9e470c51041dd81be271a0e6c3e72fcd0586311861503f6003400a81ff03f2006c10481610f7a073439a88dd12920dcc0ee835514020d641f880cd03363cbc79a80970f621b4479f8dbd0f670aac79947b18d2a1d7c79e41dd83f61ef40ff894906e6249c46e807902c208240068015131a0774af68dd1012e1ec446c89b50606041c3d987fd069626344da829710e2276a46cc1610f7a249c4a4820911ba01e44c6924903b91ec600a801f01b2477a0eec1ff129e27c44a781ff136a236414b84050606041c0ee87b09293249c46e8079039a1cd43de820903f2102c209841131be27244a788d9136a263418994ff2d1d249e39b81cc92073cbc19c8f3491bb05843de987885b31d5481b41cd839a18543138738839b1ef4104800d03fa00540ff81f900363d046c990331b2a3fdc06689451402408416c83d9039a3eb419b898d0626272216cc1fb2016104c20897ad05b23e3a46cc94f01be26d23dec1610c2a189c1cb839b0f7a1cec46c902124926214c4348d982c2185431383970e761ef41cd81fb03fa236420882f50de21e2484348d983f6402cbd68f8f20420b66c4282d913711ef60b083970e831cdc4e8412f8f7a04ba1c0c73713190cc64c688dd024e244a0b0c20902c225bc6d4896f120635ec006801b019a03444b781fb002a07e4b9592212e6a2644a2c83811319058610481fd03fe249c0b08cef19da0cc44bc840b07b20fc4479433184121d040b0c9270662003400d80cd02c223624a2c1bd1b6523668088313244225e20b0c00d003603340de89270662187430a81fd002a189c0ff81f9244225e41898d6b1fca25240b0894508220a8c4fd81cd12ea0cdc7d34161801a07f400a801b082605844fd88d9070625d24a4c1fb03fe0dcc9838413128b25ccbd691d3128924ee40d9704924f0cc4187890b9ae635ea481c1fb03f23cbc79882491e690cc648183308e830c4c7994331866225cc20882090e8233bc1bf890b072a358c4bc490b84121d04479c9750c2a189c39d87371e811d0630a800d0c4e006c066874111e60fe4481897912ea0c4c93c48f3801a006c06688f312070c3c6c648f38e8206f4198861d0c2a189c0ff897912e60c4c2088d6b05451d060de861503f600340fe80150c4e07fc0fc87408663082430a81fb001a07f400a862703fe07e400d83031e6603340de83310e83102c1fa839d072a0f6404a8d611aca32f439d824b1b2a0cd639b89748663))) (q (ReplayFast.packedGroup 6 0xd0e05d95dc86671904b8d42d784360d0a16accd12a59099e2008908827f0a6cb21412da5b217c200fc161003e04fc1f998bb0d5607f40fc82c70c46185413380cb0d9e46d44a285a7025a26d44df83e90b8e1ddc45e884f2a6224844e1412d8816188c30a812d0d9d099e0fe81f907e60b1c05798bb0d56349c133891684f31e14843426780a20c3449f413f82c207f40fc813f31760b2c8d983fb070202bc49985cb2f7a36aa09fc01f02c227a409f83bb07fa0b5435586cb061226fc1f185c70eee22fc412841d06fe0e14c2489b4827f1aac16a86cb027e04b41fd8278827f07fc0fe8027137e04fc13383d907f6245a16ac30912d6271a13cc3ff12660f840dc86ab03f607e4b328279116622f41bf87a5133647a41c08333066e204c16a82d7212e1c6484942678172349a09fc07b08060c241f185c706321ddc4b988bf0d2a209492697dc825b1aac013920d03f635946cf82db0e32276200fc161003e04fc13381fb001a07f40fc834b025a62ec16583bb07f602bc17992e1124636ac3e680ef0996142c28495d712a10d2e0fd81fd03f21aac1a586cb13ca171c2d882c72f4616dc45991bf2376244492a89508b6f07fc0fc87770ee20fa439a96a5139116c62e383db07f61ddcbf2892286971aac311861503f607f40fc86cf13ea0c6c4bc834b058e0eec1fd82f512461b6c3519665113a22f43d28dab02061c3c341828d0126343a1a5c0af0196349c491426785a60584311861503f607f40fc88db1a720fcc32692b300f60b1c23e834b04ce1b3a1a5cd39256607ec46d80510e3232e209fc01f02c207f40fc813f038a0d2c47585b10faa22fcb3286ab23665f1c4e445b18b9607f40fc8dab2a4202bc8fc89c886970b4c0fd800d03fa07e446d8d3907e61934959807b058e4b8423e826789aa13cc284894f03f607e41338d2b1b4616c46e542679b6216c470f413f82c207ec0fe81f9027e103446d8d3907e6193495982c70c4618540fd86f101de1b3c0658d48827f007c0b086230c2a07f40fc88eb12460fecc5d82c701962794367813f04ce25e41a5828727aa1c64bfc434b83f607e414686950e3a277c040851d1e29099e30e81fb001a0054122807f012a099c12389312c0e3b5a133c1fb03f23b2475d871d142904fe133800d002a04fc12280951a99099e0fd800d002a07e41bf813f048a093c12d8267012a3aea09fc00d002a338c4bc834b012d007e0b086230c2a07ec0fe81f90b6e007c09f893307f662ec16386ab01961b3c36888b3237e46ec1c8891112fa234a09fc01f06fe266c50e401f8f7a007c1dd83fd31761aac13c401f8f7a071420b81fb03fa07e417a86f10b96007c3559665117a1e946d580af058e0fdc1c09521063a241a00fc1fd038a105c36b800d003e07e416591b3015e04fc1c08dab0faa22fc8ed87350f1a4c7a3dec6230c3a18540fd81fd0c4e07fc0fc8933037a0fecc5d82c701961b3c20882f505461c646cf45b782c20c640ff81f9136216dc49983e10d4620744ba837f063a1ef4bea898692eb0c7430e861503f607e4bd289868b6f07ec0fc85b70d9625d22dbc1f903fa5e8c16383bb0b6d28361d29848936307f40fc83fb058e032cc5d86230c2a1b3c20885b692fb07f492a46d1b01e171c506431592fa5822167cd252cd5077618a908303f20c547fa81fb20120eec0fe8789081e103417f901f058e0a9c3d898bb048e5eb416784f31f1a1354821906103ba149c2d843158da21e2418a46d18c46187497243158da241e40fc8ffb03f6403c1dd86230c3a18540fe9025048e0c5415382c731761b3c27984d5209253a42d84315a04a0bfc20883148da307e47fd83bb0c4618548128d5f0da241fc15587091361357e0fc8ffb03f6403c12686230c2a07f415382c731761b3c27984d52092419c24a85b09a1f1a144ef40218042343a6aec58b0c09355e6ab90c5049a441a6abc24704be435a6a6c1fb03f2243c123825d1d9925664ac82fe81ef0f8420085d92796107c07b96c69a7310344ac4d0f9f063e3416d8f8493730f744b4496b863a0c344dc41dd83ba25aa1f3c3e71a9533be0fd81f91e8e3d3c1248f5099db624418c830f132130662378c1899d716149484a21a59e16f250ec391070a23924e8c9170dc224fa4e6c19f0356159a1c0c38113910cc6c5d96070661253e1f9824503f6236c20698bb12b250dc19846d7929e1b5c1c089618c2a003400f862703f20504b68491387ee612236bc933129e100c1bf83e1083a244c40e87350f9e47a409186d7139a285c4b049a1ab3e17f24b0ca0d26da26824a7c94f13a224cc1cc837f0e820f8448983fd080257a44b049d1943a0e06499840314420e041c289d08703172c1f081f9083a244c13c91ff103a0ab435183809443100c2e587412c9128764a781fb30920eecc5549d983fa07fc6c78d9107b1266e1fb899a93af082440e46d78e821b5cb7249cd83fe07e49cb49ad872e355a4cdc1ff03f226361aa8d4d06a5253e49984030c4e18743a781fb03fe26341bf838506f20dd40a583bb082661244a789d72ab646f4b56498d943a100c67549898b9a4b8a4bec81b237e46ec48849758de204b24b7c5c312930f8c1c2921b2459247691e991a8f6736e479f8dad0f663cba48dc2a928f9244ebb0841c922359acbcb959a91f30abc85148f38bb2) (q (ReplayFast.packedGroup 6 0x10440299065079e0d3c82b84b3281a1dea1a7cfcf00b200ac8238d970f263fe431f806900a63ebc231847f09a241b425d8655069e026a268c53911550d3e6cb87931ff2014c7d78673206a06c41a784bb267a42121e7c03b0056411c6cb87931ff201a40298faf06ca40d4a7c905708fe00ac823902304b652121a7c02b208e11fc1e7825b2045014e02985370c5e3adc3f593fb20da24fc29c405380a66464b07806914bd014e832802b208e014ca658ff900720d947e786730c5e3adc45881a508fa12cc82b806108ce20d4920975f269a41f48429607069e0ea465c814280a7014c235c62f1d6d014e49f80692c1e10446cb87931ff200f481a81fb0056411c1bb832b0046014c23e90650cca3e4405290231e86096c4774053807a5022015c62f1d6e00ac83b805326fe4032029d02300a600ac83b862f1d6e12e4235938d1f9e00c47fc94cb09a240d2235c02b20ee18bc75b8351850a1afa015c3511ff218bc75b802b20ca12dc836847d1052415c32e805308d6220495493a9120e3f3c7c88247201a07ec5da902312f23d0a235c3511ff24194414905708d6408a1a8c02b0c5e3adc0298837210a340cae1835129ca46ac0498142906f00ac3178eb7096e223a414c62f1d6e521c256802b20ed1f9e3b090848d7f091c7fc46339f2203ec832462f9052408a304c0ff1e85093613590228057014c8eb90850ebe20dc81a824d00a6475c842862f009621cc3198247201a09ec8118eb700561e5cab684d520fa34ec38482ab0fce1f9444488830d7e1824345463390e6217413d86331d6d21ce4398eb70c6609345e5488f8eba41b2439c05311622176123900c849b014c122885d206a21cc7fc8265049a3adc458900c90e7194ca64485d84c620dea6b8ff88f3b183422e405380a6408a1ebc24504d22542029c0531ff2194c4da929b07ae41dc4da906d00a63fe43ce843106911e764be907686931d74842405da11221cc842405380ba3e441eb90771f5e00d41a4805320fa20dc44187e529be1e747a14837a0ee26c475b907704be18cc284883680a73adc018900d20ee097c01a82010e1234ec3f487e50f5a220c3198cfb00a619647e7962f210118ce2519064869341dc31983490fce1f94444888310ba41f438482ab111e26c682b899b88d64192447d07d00821424256908126f6135422d485d84be18cc3259065296615ac82b434984be537c42e8d3b1e860a9c83e84f3267d01761eb907700ba3fe4319825f069203e475b84ad20ae41944839353296520de84086590e0633ea1a4c05d1ff20f5c83b8faf006a0d2444746798e1a41921a4c031201a010407a8f430692415c9ec908532ae1f2a1a4c25f069241f469d87e32552266a02ec653009a0f5c83b8d9701f23adc4d8827700d2096494b90570cf20174840994f08fa4ebc07a88371e86224c6df912b20f926c607c8eb707ae41dc80693e90fe220eccb290571337241c832497d933641b2447c0f91d6d0f5e83283d71f22199607e902287af3ebc332806d00ca01c40378fcf1d6e415c80682471ff2408c01482511cca0f5a332c6651ff2223c1ebc3d720d925466ac9034911f19947fc895120ae223c81149518956535a447c6651ff2223c75b8d9712a240341288faf031600a402a848f26c1223e25c94d68ccb4194123900d20464dfc4be44ed80820262123d0230063091c82388291d6e00c482b89c31f2214248409065290e41dc02084ad00d608041148ccd111e127c836424793863e4431f803910523adc0189057048e365c6cc906502063d0c01d89c71a7633a483e82a7062e4bec26a84f509da27748408665136227ec249907720da53549fd49dd93863e44018850920ad271e4e18f910062415c3f187ed138e27662849080938f091c6a149c381fa419231cc49720c900c601886391d6e122c8324639806218e44dfd04708fe419231cc03108fa4fe431c4031905200c475b46398c7226d675b8829820a419231cc639006300c48324639a0ee12248324031848e00c4a7a9076841750aca594031848e4c8c7c8806500623d0c01d94290fc620a4a68904709720d24a2e907d050e18e469d82ab206a00d41058faf0672475c8424031848e514c84088ef208e12e4a4080310cda34eca66907d210a1c5ca6349798e1a25e24d8c24728a6415c0828eb700d61c1433280fd02063e447a1803b111e411ca2b90770966518404b8287206a26c47e794a30fde49043f294d09363066ca428fae911f01ac1008229290e12b483b8099012e18cc450828b033e017c7e7482d848a09dc1629023201a4cfc5758f908f971d7c81a444789ae1c0432c84950c62111c3508829105a4aa4447885308ca1b9c29584070b861f2a4cdc7632069261e25d897d820a3ada219c6bd086525e612f948892eb0f842cd497381fa5c122c9c5931ea515262ed85488b6310442d8450b8602142a4b5c5d11449254610d94ce929f086ca3a494580aa2f2249fc03d1c6524c61f9942c922f002c67b401d881600723f5c4bb0fd522c613d88b0920f122495b48d38c7e64da3dec64325f1084619e82108f27086ca4741f18c8e07c2387c1fb0f251b4636296688d9f086c6da4623882260aa2dbc1bf2e0516c6bc689dc8a170ffca5444d18452516a1fed63b09a10f961fc8a02853f273c14f438187ca5c5a1a5c3ed2c45) (ReplayFast.packedGroup 6 0x256469c842505161c740ee8d2713a10aa649982a90dae27a2154c1f90f1640947fd801f05520aac6934161854e0582226c313003d11263c2844787e62042218c1fd03f24e2417f43d78b02166a1e7c1392f110dbe14b975c86a3286c79b434f8a3e286c702434d9aae3fea1a4c389262d0bb62eb82bc858b46fc51742c38c2a003400a862700361ce4500896080ab46ec8df85df00aa078215ec5291c050a0e3a5800085035474c8e427b82965dc212ac58b252109361018ff6848f0fe4506420b870a42aa06ac5c319bd01768df91bb2d5a0156ab592de80a707ec0fc890f1a9a26a2019c2172b8100b60c381831d6100ae3a5955b0af64272000c02d20ee00ac8238001092a4192000c001204500c677984e2800326d4832800120fa408c019900d00623fe401f81f9005a41dc32f80d50056411c38693f500aa4b0c7a190571f22029469482c500d64cfc98584f507c9000601690770066403432f902301aa00ac82386310e121a2cca8888311023e44920942920ae4194a1a800111422762019d02301aa014c01690770056411c6cb80690066195c32e905709624194836820b00ba41f426b894b1ff209dc94b865106910176016907700a600cc32e9057096241b432c9081005a41dc3ae805c8067408c01690770cf200cc06a80530056411c01690770c621a2ca55888109aa4aa483284d727ea41f47a182470962415c4838f9128ae4cfc1628ff8848f00ac82380d5005a41dc01986310d1641949fa8f4311064904811906d0eba421431982831ff100ce01690770056411c019803700723d0c7d78ff904ee53946df908520fa091c3e540d5849a035475b424d805a093483b40d5805a41dc1a7825520fa03548068245005a41dc6cb8d99007e53ec81182c3057a09a41b1903481ab00b406a907684ab091401690770056411c811826b04a6097c1348eb7201a3fe481a82471e8603d47368f91289a4202123c431210a014c01690771b2e3664a2a82ed2102091c82b84b1111d091e832802d20ee00ac223904680a711ac0159047005a41dc318825520ae0a048118053110652cc83240538056411c1238053201a01a413d93a11f5e00b483b863124821f94a41908506a240d4218834d1ff10d46034802d20ee365c9458ff9007e1944c26929684f7014c806825520ae0a04811802d20ee1974015904704ee3fe44cb907d04f640d43af908506a2220c4cd4351a4821f94a628ce909aa0a9c9a74281805a41dc140834f9ff2097c8114281848a0954029900d00d200b483b803f204609a41eb903520da524429c8569193d0956029900d00d200b483b9023048e095412f83d7007e3fe212ac053201a0954ca78ff884ab091c029900d00d20a049d08faf296a22dc2ab902304aa3d0c01d8655206a527ca604281a046014c80682771ff209547a19065069e42042848280869f00b483b870d0056411c32c8283a8ae0a0607e8f9084ab00ac82388ef20c9091e836824700a6403413d9035005a1d8c83b4247a04641b41058053280e4032105c02d20ee00ac823803b007e3d0c48d8ff880a700b483b805301ab094c8114053a046014c82b906500ab00b483b802b208e18c41054053848e3fe481180551f22014cc3a40558056411c016907725864192029c2471ff2014c83e9023005a41dc32f802b208e18c4284908111421c0c9d38001110252ac3f684d5105a3d0c9fa906480a7091c7fc803f03f200b483b865f0056411c31880530d16220c44092410fda22147a1805520ae61d41409023206a4fa49d98f911f9e2ed4a588faf089a41b202ac02b208e00b483b865f0c6251fc029c02d20ee1c24811402d80a6403435f805501aa00b475b802b208e191c01f949920ae095483684bb05063ebc1a781ab0862026c34d908500ca19b4a418f9106de42021a7c02d1d6e095483694a500a60de2141c02d1d6e095483694a500a6532c1bc425585063ebca658254850741940168eb701aa526482b805500a640340159047226e20d4920844909ae136483e993b1e85095681a80d529ca1f9a02ac05501ab00b475b805306a2403202ac47d069e3fe43238055292e415a02ac02b137d00b6029900d0056411c12a9035005a121424d905720da408c0188ff90c8e59ea016c053201a47f412a90350056411c029900d005a18247d7862f1ff20a0c1e7805501aa18dc268462f80aa18fc12580d48c13095481a8053201a532c35f44d1a86e41f21e7c053201a47f4840802d04aa40d4029900d00aa0d3c7fc94cb1f5e4eb43d487ed0c5d00b6029900d0d7e0f3c7e78255206a014c80680550056411c01694cb05063ebc0be902304a202143d59241290642145d88608879f095481a906d00a640341e7834f1ff2191c1419023128a4204336869b130e41921e7d06d1122415c029938520190956029900d00aa00ac823802d04aa18e426887f10f5a20ecab2808520da060c7e78891079d18e60158639208d18ce0159047089653f426b84d91f5e41f49b38f4289a318cc268905700a6403428490810c5f251481144d180a6403412a9364879f44dc82b434f90ba014e029827f08d5014e23580531e86408c081906480a700ac8238d970f263fe431f80692c1e10440298faf00760d3ca2682e913265184a04809520ae11f425d815b20da3f3c03084d0869f3e4401d80692c1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100c50791ab1346160c1f18313110a048cb0189d311831cf493348b1a8b223ea455c6fb141d20562ef85cb087210ec0dd8815117a100c465877f10461dea450c5770a9118261fd91a9017e0754062860890230204758903d10e6413237dc6fb10224bb449a481180a220444ff489d904a59f2408c51d1021129e21a84370102129a420c51d13fd1bee37d8841113715bc2c3952f10b6259a447c45b08b2001cc72488581022c82420c0510b221becaf689628f6b10d421b810f094e21043da488390361fc237dc5df037610ec21c86fb1036171c40b46fb8b8e177c0dd843b0872205c37d88b3118a1dec96f48818ade161c42d8a1e90e70104035809690cf01444ff48658262057a3d4c43508721ea228dc435087225544ad890d0a361ea2431c5852add21761c88d3290b7100c2a4c43b086e216a028c549087610dc028856f0b0a100c50f885b8e96556c2ed885a90af10d421c85230d66559cac9405190ae2174431854900a221944b188672a5e2402433c549082e18143c4817508ab11bcc7695bf2b8e14bc298871b2f5e0bfc22a81fa90cb100c0dc843b0872176c4058ba090c7152442e8857085a1fc405c881d0412283a42bc05110ad217602885cb10af24d49f18962906f168c66b48298f9e0db22a4c9eb106e21742f299430296103c2e581c50372152450780b91052289c3c297d72f39152621b85cd2aee33ac2b78a1f0a92176c37d885690bb01444b1483b8f0a5f5a41bc05112c620b62d78934905310d421c85230f51204621a84392a4e1724715454b887610dc3a5854a8fe30e4416f47e184521a1c03f82708b3f06ec21d84390b3e1f840f047eb8f261f9e06c81e32a561f7c3a288cb2f0a1d06237936f135d01462ef80510e824bb449a8741037610ec21c85cb102e202c3e687d923d25ab421a8437030205f481e904d095a3ac23e5c31d0f63171c3598cde8f570e449f9453d8a7a56ba028c74100a21eac302878513d51eae028874125ea178c2ef8741037610ec21c85ff0b7e173c40b880b141e22cc46287ab0f620fa41f7891f1282233caca954f12311ec6ac98a268f5727dc3d5892480a31d0430287b10f961d0494885a50b46178c20b8789143e11bc4d7932d115e159438d86ed0dd25ebc02883690d3d1f2e3a092910b7e10041f181bb087610e42ee8817103622ccb84876108391ec62a18741086e287c237904c8f5b172c2e3892e8f571accb3247a98d6628a23c9c46f1a151dee1f1840132491d062b785850b161d0448085438bba10ec21b874b0ef6150a3a0c585143e15bc2ee87410ef748e4463991c8ec7284440d4741887610dc0a7854485af0aec16b473b85e62e9a39cc29b077a0cac164920b008a007a389c411046e0bd418a83cd06fe27c237ec86312550b3e8df91bb059d1bee21c843b10151bce20895b88dd71c4c460959a8b2701c445a4351b152164a1a7c34f06a112e602084b927ed1b66021921902811b5e2f286c18862138a35fc32f0e6e1cf4819468b88220e6cadc410d8d0e01fc1c9831b2aae1c4c0cb810d04e609c43b587690d421b7c02c863d1a3519e6205929d2b7a08dc1e68745182e0bd2332c40307c6649c2e1841d0eb61d84a8e98e28cbf17ac26585d103f619741e583c309c6003c0ea465d837a26742de46598d9648c232bc309250119562e089208ca301cc634463987f6075a31bc823109e206c8dd84030bae170c48180d48c67226c44e91bb23865bba318c5e3277508d60318235226d18be29495e08c4f319c5528127162d00360068bb48c3b00346254615801a2a9a304c00d198116de0068ce68b5f003467e4539801a2592166c00d0599003e006800e87cb00341f244f5801a261214fc00d053d113600698d0887b00344f64431801a27820afc00d02bd0b4600682d0879f00343794331801a1b6217fc00d139d092600689b683ff00342db41fd801a26ca0fdc00d1349038e00680e283f3003443341dd801a1baa0b9c00d02e5058600686c080bf00344c14053801a1bea028c00d10c9008e00685ae803f0034011401b80be4da2006c1dd001a05846c640158dfa1c1c882400d83f607740fc843d09ea187412286150d321c7400d81fd001a0e3c1c4839311ca007c475400d8036003400a81dd048a0254029401fa3660bfa00dc01b089a0cc448581dc803707ec0ee81f9066210f412286270036007c02883fb07f22644676824880a3006c19881dd048a00340ff8051079e07ec0ee81f9066210f400d801f00a226441228ced0c4e09264e497a7040610c4850405183f607740fc8331087a14e4c5d401f83f607740fc8331087a13d417f83f30f621c74c5d401b8662006c0fd81dd03f210f4122861d0c2a007c0288698803f0cc400d89130662006c153801f03f607740fc843d0c4e2724bd3843107120924854453989ea0774122861d0c2a596200dc1dd001a006c17f8991019a248c18780b719dd0cc61988539089a27a2198c4f503ba091430e82ff07e60cc427a842512b114e66c681dc89eb0584812424983ba07ec861824921c913460c0818b1d3d11ae2be9926858717b45c842a9880e473a123d5ed0b2107764c081dd0552091c1cb82c285531854313873b0e820aa2218c73713910aa6810816182c2007a0eec98103f607e415482ff08620fcc15380af31761aac00f8d6b204a) (ReplayFast.packedGroup 6 0x470c1038c21121e480c595420780a25a3c3ee88050f6e1f643fe87cf2e22101406f807318f20fa40dd8a2b06060a5cc00962b06960b941908b2b19561b943719237015e042c08382b10102081c2958853108923be485890111dd24a61fa94729203240455a492590d21952480c40d12020a6c6a088f29203240448dd0a51235248e2c095e2923f48b4581491da43e21aa48dc58f2031242e55a890b11df175c52b91b511dd24669168bbc92271cdc637490f80e631e45c6968f0fb2470c91685c7309632aa486c5291961242e2e188f310d221ac8df91bb23865a3cb5692df245a052c3a2858d18550b8620481bb2d1e037c14b952b0e8a0b82483c3951207301c4344901970e175c0ec8901072a301c43490a531f52406480830f11f62ef2480cbfb11f7170c95d88f291eb48b461548ef96ca1604476c5c30f6923ae4758bed061e2eba475c303060e2e7a473cb4d06062d62105c737041523962e7950303aa010c36b413d87f2540c2e79603027a1b5e20986d7014a4b2a470c1f90e712356205839b28c5233e1fb8213064a2632185c403061646bcaa748b1a3860e02455c5cd1bdd18861c8862091430304168489b872204b2442c81d0cc92206273866490cf0c941ca989690c3206c43488b3083a63ec3b0985290b70e541f883252556137a42cc3850629215e192839713e1212e14d841123da5c7419492b3048207e2424d1bf2376210e11b8910825346fcb5681292cd52106c168fe4907f1e1465c482d85361e566d295588c6f1e14812459f8c6e5c122a4c3951065055606594d28253014439b80592f8e480cb7288bd022204a43d281551b561e543e044df8fb2231496f96ad0e8a052c2c6443b8eb6000221cc56f0e8110de3a991da80a310dc41684df0bae01442e2843b087257dc0dc94450ade1f64462859f27de258cacd966b2d5a4b7c36d883e886f210402884df0b8a10ec21c95f710d6646c48084370812101c46a85491efa238221bc84100a2137c2e2843b087206e42eb94450afa23b4afb886b323610dc480484189be175c02885c5087610e40dc8581288910de2b78436907f03640a587450e8120b64f584df0bae01442e2843b087257dc0dc9445103a23141f0840331c61d6c20e481787fe5faa40ac7530ee9029e053801e80a3014426f45e98bd206f42658d010b7a25ac29881fa8ecf103c2f487671a4520462ed97908f5b02349348087003d1d06aec96008cbf0304063801e875f11dcc764051875e01442cfc573143d15163a9877e80a315142eb85c300a210ec21c859f13d61e2c3328d9b2b65167e21d843927de258c0dd84090b3e205c405814b11662314916877f13a61d142c64545875e160447d4437918a10d63bf87810e8a1b6c3a043b581ca197a1d7c3af09be170c50f8435076a57b42a288d4876b170c2eb8051087610e41da896327de1eb221ac5c30bae10ec21c94450b8617c44378843086a10dc6b88d811aee12a4bb989fe8f6b4aec2f847ada88a1e2c6cd47a988ee57523b3c00d09c51afe1c586be8a9305d40b488d48a8b10ec21c81bb0bb251122a1c53102da04d4a0743b58bb2150a1d7c935076a0ebc02885c30b8e28621dac3b50a89150e0dd8548876b137c2ea854312c651648d5951b13a6268c1f483b50ece27aa1dac5c3087610e41899445076a166a3b3c40f0491152621c843b0b8651120f3c41501c6079a2a2c8fb0a8a053c2a4885b0296254c37dc41328bd152e2e1891d245915260a7814b3036258a2a2c4df086e10ec2ea8545247221b4c7d44e18e96152a26fc0511445129e2c88604875f129c1da854880a30ebc50f84df00a227fc4b184091141137e270882d09bd152e1c5876689c31bec4f5805109c2152c2ed81b9087610e42e584a7101615dc46287a88a9713840dc99430296172c2a547a9b23a25522a5c43b0872176c42c854a89c30ebc50f44a7887610dc21c85db0e9621821d7c7a9141e219c3d684df075e161c2b78435087223ec253883f10961ed449a9505015e171c27047b5886a10e405c85c909c11eb602887a91082283a3d4c4df00a217344ff87a90a4e289ca9c8def126a258c3d5ca11145d1ea61d7805113fe1ea4513856f0b0e23ec253883f23861f3c04084df0f5624d4a8291ab015e268c18b87b48f57289c4ff868511f602042e5952123d236acae991db2cca274c09180af13461cd4355968d013a1a7475947a98b9a137c2f08dea8a371b2ca6943af875e137e37d89ea875f0ebc2e7932a875f10d402887ab09aa205444287850f5a220444d87a90f56220426a87ad086a014440a88850f0a226c21d84390d66215c40884df075e233c42493ef102e177c28d489b928210d421c8e26910b41bc824927708b641e402084a51d71205644087ab00a224a43d4881491031eac02885230a3a2056ad58a08902310d421b817b0b0620423d5d2f5141d1bee45586fb10ce1eac20188a1127a220440a81db113624041c88a16902b1eac43384031142259c37d87ab10ce100c45088151279220697a88aa8f57220420188ab25ea161c4b18a1111f60f8c3d5488180a201ec2f088ab0b9a220421a8437037e4bd426585bd2b925354513852f0a6207ec318903908ae0bfa440c6f9082e1e2446e88aa8df71bec440888507220e1447a88b111cd220644092ec910b23ec43385cf0df6)) (q (ReplayFast.packedGroup 6 0xc8608691ab1649043608d80d5130a0c8442987cf103a0434b3e8c48821b59f44c8405180a20432017c051005d001602880048f2301443c8484580a22112423c051108d182e028860a90ef014443b479b80a21e6a190c0d5023626144c382bf06422646b4a8bec8643171c4be84170612337cb4a83213105261e4c28ca50b8e5a545748bed07fe0c24105813d17f526164c28ca52a4e1f3c40e87f0930b313c4c28986931b25b4565498792da2e1a4c2c5151649260e656969518452606b418c1492fb10041ff8b58857f31244b68b8282372ad415f811b191525e69e9817892e7284459e496994222d32498c0c903f9046e06a8b251262046c4b0ca2f0b6f28445c3411bb28650bc20785e50b9a132c0728969015e16dc6d58d270faa1aac45f958723b6011c39a81fb2616046c8fb83f3043634fc1ad896092d34bd492e843108a616424b2d4d32ada4972498cb2501aa25943c2896912625f1cac88c6e9263259406a8b2512d20db43ea88bf0f0a1bc4aa987228d871aac013864107e624c414d88db0d8619cc011876d06c525a64b487852f8e262c63749698f0a0db43e687d5237e22fc4b489730b96262cb4788f492e70db43ea88bf2406262c5b2496981721e1420797d701a61e147a2451f8d665d121a7c34f0a3d259eb4797110fb220a46564965964a32940a98cb092c7315c0a98c4892c3049c639495380f6141a3e2c785081e5f5c57495a512a51ddea1780d912a60eb637081498d66148c18681490e220eb41d591cc8847108c08442c5858a5a3a194c415037e1b2c1fb829b2bde526c19492b3019207748f58d448c430204c0142bf81aa1884645953901aa0afc5c387772a2e048c4b081d917be4bd4508856f0f8a5b7a4b0d1ab2a2e048c97a8a110ade1f1445996df12c20e04639948b17ad25860ec8b9e9297164497a4777aa0a02bc8d587771296315c61185df01be0c0c14b82a912b3178c26586db1a8d252eb888c4e8eef2e3c5ac8b4d07da1ad4ac687fb0ffe165c45d8776857f03544ac8b872a2e048ca8285cf037a4a442b782bf195a07645ef96df0f8a1f1c8df91bb238659acacd958901b21b6c9798c22857f329420685230d6635fc82f894b0daa0afc39b93e1068a31ca4adc28701392566a8280af12aa545c09185cf252215bc4ac895b18ae5a3c3ed87c92dbe23545ef495bae22148c6244959aa0a02bc4aa951712b2037c627495980863e24a95981d001a1d142c6814492ab2e3c5c1820716b1252e82f8cf920c51a8e68880d125f64faa312d4e10f2e4b12310d24901aa16bc61b85af0bca145460295a5190a55dc2a2c4cb0b2225ac1da92d28a2b0fec47242e7a2fe4972103c5c72fc103566578515040e035454e859f157a151454396b12d860b9a2a2c5c307fe0c24b3e9649103646ec1ebc5d70a8a1de2173ca772d2a2aba06ac6a3040e252c31282e70a420354b588ca481ab035462785c306260f8c1ff85d707ad035629080d506122fb4c258c4881ab0354c258c1a81ab014429085c31892284c1ff967d0bae626406a881b0c6a46ec3c0877f0dca1b8c5ea872923610b9e4ac89552d86188418c82e7046e2e7a4aac3e30b86256c4aa8bec92b7612c31083091892220644086548c4b2434312495986261882312c6251295255618498da8b3f0c742cf46258c4a32c24a5c5151915133626984cc910b0c4cc6e46a3956a1454103894b164a492464586a30b860fbc2eb840307ad1a8e1848319175e27f461582130d4622124a9d24915ed252e592879f1835145628a8cae92831cf4835493580fe0c6c77345158a2a49241034853ac560db460a479f8bae248a28ac207156a1e7c2e185d7126a14848da90a50be2145443591ab238648b4637451587ea103c2c785151b0a214a28ac515189d24d6852891b8b1e416a3cfc5d712361e7c2e189350f9e21ac85285f08f3f170c48f85810f3d24d6afc8c72926747a48ed81230e6a414a48dd88d1315214ebfe8c1486635cfc19845158606246a103c2070a2a2aec5c68c9100e631e41c183e30802177c4b697911a6a184c62a86db0296206c4108411237e46ec3fb966b25be03643a295cf24222f74114831900fe09bc1018c210536369228ac5c30bae2e1c499840107c625a428a89351579145649985c3040e175c4298b8708020f8c4b482d3129623fc378851514ee254c2908941155d254e16985c308020f8c4b488ff0a2a29dc9da895186325fec533451580a2170c2008313198a337cb24881b0c6a1abc8dd98e32b361ca4330851492972e1c49985d7126925063c59620926b250449a88f29283170c49ec8810be524d64348875237e20944b9966a9267081c645492f88223692492c5c311e623be02883ed10d221ac8dd91c311de566a487c05107da10242e185f324fa21a443591bb238623be96f99030eee1ca433086350d5e1452429cb8711de214c8d58c4f19c225b48df89251909214e2e18853186e2bdc485c99901ee240607a8103308d214e20485c301be25b442948ef8bae2e1c1908c4f08120fb42e18d2f01be214ec4d961086970c4cc19432197da25b4602420791de081c2068b8d00e631e4190829b1872369459588b323565ffc655432198422e340398c7905622cac1fa81d917ba60b491742b180e65eac63c420798aa2e3455d807318f25c44b478cb50fb2) (q (ReplayFast.packedGroup 6 0x1442387772a5e073c57b8acb0b9a237412a878516321bac59641cf800a545c09895052b6217342f19539099609546a3807b26aa073a3bbc10b000a211c3bb885315ee2c7c56580df0f8a0eb42c58b2d16321e14c084853821600144239505015e56c41eb88830b9e54e44aa82551962177c4298c4919321bae37086850a4e1baa429c6b30a46005caaa868518811f161d695ab16591dde2d78b1f0f8a1ddc59648478216322c1f1884710a6100c43f4847991600140858847111249244498acb142224ea449c5e311124924ad888dd0f125e6406c8b8718e60e14be0488985a6492420188892b62220c1eb964890a7100c429488992722b2c1028b1e908f042c0028c8b108e100cb679705103a54bc10482be90ff5b3c65248479916042c00288472a5e21fa423c847170e25b46274847880656c413788831112082c42348898b9e1cbc1fd805f03aa004443248838b8e3292414cd4712c90b165b882c52d1e321441487d890ff263457b485393ae107a423cc2b18de56945fd484582160014ad8879b8e7a40841ebc73718e5042e3cd810b08060f5a397c3fb30450f5e1f1841f103646ec1eb872e8faf22249bd47a78e8a15bc70a46b98cbe48da32cc0bf0b46057c16881208217042c645879b000a196486592490bae2c9460d96e12c56578c3e691bb0ea64b7c5c3422f81a608bc7ad46598d720014aca87a7202e1484b61829b07e61f5c36586590592032437893d728da236a3ebcb1f18722e0a3d3d595027e59fc80b852112251ae635c879b80e6230463c46b9921a1e6c92482d3170e176435c479b800a0fcc49492492b2a24342e1879b243e21ac2f985f50bb262523cdc5c315963c8c48f46c38f36211a35cc5c30be621ac8e18c1b175628b448746a18a421a8460286090bb249245b846a18a42170cb618b710bb217cc43587cf23860db49168b0f18be06f41fd884a8c13170c68285f2821700140858c8b2e9618241ce807318f20fa4ba58b8d18aa1a84610840b05c11a860398c7923562cac90187d72d1d18260028c4f0c12432c5924609970e10de20385c301be10dc67045b7881e518a137c5eb2a3617441da887f11422e6a085c00504de042a21bd52b0fb258448e1843685fb6094b3f426f800a09bcc9180d3045e3cca137d0cb000908be11780bb01722ba2117cc15016e2c7a085cc91186e32142e18521021608a45b8410b992230dc085812f161d042ead28c050a42170cc3185f510d621bc8e187b7245a317cacb973b015e02fc08582d101b221fa114c5d90f4e3382097c36d0f9e21ac32a410d8de21c8c3618724800b001406a811b021a2abc0978a872492295c508881b2e0a0c6453397fb198a29da097c10d155e25b4b3e8a57103a08244cb8a40821b043452b88ff2d2a29dc0978a8712a208162ef84010f96171c1f18cdf2c92107c35c86ad103646eca99959b0cc205363948844825f04344b68a56821b5a5453b810d150e0c8452081532d862af2086d69514ee205c28a8a40800b035408d810d045e0014304812f0626100cbbb85b7103504be097896910350016117810d02364924097881d0f9e214c002412f88065c14309831306322fec5a68857173d001608d822f021a49241f18005063a0c4c18c8983169a2e7c3788712800b046c117810d2492100c16983e3083e206c410881f237e46ec3fb87c905fa1be437886a12d2a284c5c1966b25be5ab406c805901b61d140a5814d2b9e48445e9822900fe0e34138826f0eae080c10296df025e0012350c40307c6107c40d91bb182a269c5a685c72b364b7c66f96490d42198439486b9108b1b9c449884485fb100c1f1841f103a470c36a89832b262602117c0d50236043417e8883080646ac1f1822f0de2261420f881b103a08245088aca845f100c8d597f929d603641178a2f142e0e344b9422f95962b6c2ef8319071a08ba441d1ab05365ac40778599164a082440e970510bb0c7418c8bde8fc31144ac346218eda49b217ec11b0c120434201829b05fa188448c831910ba261c58f87e11105261e14d84112ff6369456d87cd2a4d21765c1885d15952466201829b07c6107c6b48d6b103620743f091c30b8e5b3c8f6891e8c43188418c89190b8e2e0cbfd8bd292330fec0de829b170e104442597fb1b4a22cc48c462188060a6c1f1841f103618843f0c92f17051886378840307c6107c41087f70f6e206c1fd829b0b8e337c355920b05921c8405782010c4224bc3418b7b07221a5459e807f04e50bf6201829b07c6261420f881b104246fc8dd87f7130e32b45c1959b072259ac36d80d908225fec17e87e117a5261e20183e3083e20748e195931961261618e8319171e5fec5ef4609a4920432190c5cf0c11043608d80d5021a0c844c28bed0626261c5ac897d07c61d8c20f498786265c1440e8209132e2bda4c2c5e3130a1734b3e881b12d20a5cb3e881b1006132c18483ff130e351c36d82e501be2e1a4c3c30907fe0f8c9e486ab130e337a4c2c985164a265e26585e527c6252c4b583b5262a12c4749442d863a1e248124321821a046c06a842d064122264448844885b1b2c2e693c9015e612c4cb8af70b9610b24cbd84b130a2c92190c0d5021a046c1908c57063a46ac57b8209103a38824c8c7892651261e2cb8d2f170d0c8608d810d01aa0c844c2c9d72cf9) (ReplayFast.packedGroup 6 0xd42ec872f0242478ca4a95970b8616842d280bf003e139c23b861b2bae15bc71444e78e5e5254acb80bf003e059c8d585c3081211dc27384cd0a4a14842c48c7a82431cbc1fd80350bb246ac09087a70b7e170431c81d518da02fc09883dd070a1aa400f97911036059c36d91bf237659ac96f80d90e8a1ea23d3c035024210242ec85ed0f161cf484385e70c3615bc92985f130ca49ecc3880d910ea1d1436d814b104a57542a6874505b21d544e697f10841186e39784090bb246ac2d6886931421facc4f45ad8bce17649e2861b0b4614c423b85ac8da302fc00f44cd8ad21d14a9580d92b8d04868d585c30e5e10242f6878b0da23384b3596ad186a03640a5829b099a1e6c2b7986524f61d1436d95d508ee153400f813102420f14928479ba0de1e4cc1d477787f6168c298863903aa03140a246d1a37e21a40274035abda00d43689765324d1b468d58b6d0a42057e2f681518f16419a095d22d16b902261f198da809f1954641403582be1cbc0bd91ab038a17b429b86d116c604e4a4a95970f163ec405f801f009e059c7e8811102a21f043dd812b005200d401b8eb91ff6412404492608da346ac5b786a91046213c350c655170105760ae801e8d174c3c0b395be8b5b007c05f863889cf179c2eb872f23c65254acb85a3017e007c0b384770ada1e9cc7641e9858e0b2c320950c82c718a4266415f8e5e57a41e281e902c603940af88652b450bc61fd82f0882b1034a3140138026001c0a243d7807a589a1bad0a5195d0d2e14d834527c10c56b66958685ef004c23d42d1929e0bda158d0a5257d056636880228183139c72c405f818a007a002c0c1000a0ac402f81590d16001406082b100be0564168840d0eee0e9c90a9463077a0efc93482370b320dd417a8675278e07f4308808d24e25a84bd242d191d616b415fc3a7262505660ac82d1057e0d2ca97839f046e0f5c1f18313169a215c18a838517f50f5e6028b0f16e258ac60387cc869756c416882bf02b254bc11b8c8b07c60c4c5fd885916990b4618c830f18090afe5cf8313178505661a5815880bf0014c9182b10182017c15f82d10d420c6420a84030f361ccc59e82c507ae1eac5e9479b95b65fec56546a185a2017c14d8b0f082a2dc449787cd116636ac9019665015e223462f4415a492017a168c05f05620afc31b8004858b172c69692de857f017c06082bf24920b1418e97fb171d0b1692482bf2ff62dc215fc85d17860c6c649405f818210543e2805f05a2172c15882c5061225f45ac8d2d25be0f5c3d582be87af172ca938d330faa1d5445f9708858b0b1461b405f8562030400295b100be0f5c39e80871d6a04148314415882a2f0c1848bae882b0c641838c3685a32c3c1848af68563030400282d1082a1a84206879b18420c3c5ee83a728c60ac4595479b800a030416884150d42432c92485d70f360c3c3eb95e301ea62523ebcacb03b22b6a3cdcae901ea2d323bbc777173e0c5c5ef477786360c3c61146a18d4230841818c548d43432c350974b01ea239a350cae906062bda2d6c5ad18ae0c5c5f645ad861a0c0c611441585a2648c00240f58bb2170c20498811b56040c07a98c085a303043e282d1082a16b41898ae9169a1f5c61045ad980a0d2c350879a882b03043e282d1082a322c18e83190b5a1ddc65a45ad8632170c2d686f108062114c4089011b565fe456d48458de25fe459e45ad863a2cb42d68b8e882b10541848af718aa2d643ebc5cb0b5b24044cc4415992230dc5878b710b86176467087d9237e1f3c4348dab020617ca168c7c50182105416885ad0de21a841f1831306322d343898b9e8d430b4c37c8c9113de30145b885d70b860fb4187890f08122f0c29280fd18fe078c34a87d92aa24f5a2d6c2d1082a03042d683190d421dde3998bdc8d4303042d682d1082a1f1409f829b06321a84399c6f12ff11a8659e8bd30caa24bc43445ad85a2105409f8c910d423212168c0c10696056420a87c5018200142d68309063231545ac8baf0b861764c258c490a4217cc435887523862094c2998890e6a0dfc16888f48b5b1f146488c3716e233848df886919222dc42ec85c3235660dc2f944158f8a0304399879b0eee261464542d1827241420f3c6350fad05665f68309180900c620a829b07f61cbc01881e701c60b442d691c88063056409880308f8b5d2c002479b86260c5c6494777980a0c7461147338e6630dc18e8c568e670c241868c928c6f017c39780130b631bc42d840f781ee2662117cce1237e21a42ec8d14839f18449f240c1908e030400295950f35042ea8594928183042c42381cf0b9a54c40e780c10216258408581cf0b9a001442381bf0bca103cca1973d02b208bc03d84cb0b7a14d4c3093550c6108be2c59576839f042c423863701821ccc11781cf0a4631244b38b828e67042ca978004845f315c4b38b8e839f0fbc0e7971112c5073e5ac9579170503060858005108e073c11780c116491a2e1ce9312818356c41fa95052a2e20fca8d91ab242a030498d8131003e17342f192f504aa07f498a81a9034e1a7403b909117ad08be002810b108e073c924840d108a2b2c58f868b165a1e14beb822e8d17171c35985230812177c91486db2b2a2c0c48f83e9116658c48dd86870efe2b6c3a2868a8dd71ccc29a41cf8216)))) (q (q (ReplayFast.packedGroup 6 0x1f0e306943a8f7343dc2b491830e0646322b4c6ff0e1246120b9c1730ad11ebe0e0923a8f1b34dcb9b467d8cfa336a333cfb71e1205f47ed42d1b03a00240a2415f8b7226bc03d405f8a52148462640578b12335a01ac4a509323bd2001c667211e015c001803500be1bc4b108d9d204a0b4435590670a42040c6938b0a80bf423c02b803502be170caf690670a4a175c02f85f110d246ec3c68dc10db6566c93d840716a11e366188b09086e2daa02fc0570ade610c5b7816900bd057e02b815f0a42320a38fd7072d0d199e847805720ce14a46474639897a010426142d185360fdca4d82c92db61c7c69b821d05a113e61fb8213072e5bf4b9084f88b5b340406c92528ab30bfc23a93ba89f30fdcb1a43fd88b2193c1fe44cd88de56fa02bc5ed099a13e402b86cb099f1e2cbd94057899a000c1fb95ed099e015a27cc5ed2e0e1334001878f2d0d133e48e85c5121624845c044cdabda015c2e2890b07c2133416c8b56899b17b43c580570b8a20743e798bd1046213c09098a086530c74c6d4057806a015c1948875104a000c26684cf0de26234b1044cf89f22bd2266c5ed099a1e3c2d682d308fa3704680846f05de416480787c5204913362cf84ce80af17b401a85592e0e170c194886b238621a48dd80030cce11bc02b84cd05361bc428896db0d56603a266c46f0bce175c20187810db64c3c28889af25de05dc2d985bb0c71015e2f68035099a015a345cac919c22bd2333c0350b5b61ecc9345018bda14022acc035065221d441292492cfa2bd2280c59520b513e644e8874899f59f457d44cd8a52148459143298b86133401a84cf065213e42948ac91652370468085d90de203642f88af52a560c243ad97c08653133c2668003006a62842948b291b820ca436d8af507c60c242eb99272f221d84c4c44f98be6176456444cf806a62842908b1c899b00d458b852530f617d216cc30912b90a662eb993481ef191c34b4003800600d416c86cb2bda03dc6e086f11a0203642f685c30e7a1e2c84387c10532494c3ea8e5885331cf42f6878b210e1f046808009303a051c2b784cd0532220c2d1816919ad03deaf680350bda1e2c07b44cd8ade11bcbb285d908021f9c68542d9a11e1cf401a95ed210e1f0483385210b862e042d682d881ef03dc83344658b121a2a07bc52501ee31f216ccc6d025e2c020efc521045103de58b8b7901eb03d407b4037a37e46ecb3591e12b35000e01b80030ade14042e1873d210e1f047e3873d210e162416c856f06fe235c651852520cd018603081df090645620efd04f093a3ab2030d039207e124475540578f1e419a001c0370bce00d429b850108ca1cf426685650a6241bc82c90870f82000c02b87d72049000e00185010e7a00d484387c1099a41bc23285e70aca14c4265803700c2051c0ef81af010e1a7442240618b46032403084f8899b140426641df899e07f40ef44cd88de419c29285291945119ea6b82ca88cb05a401b41df90a64092090c103204902160e0977880c3010402581ae800700dc0bd8537024211f4237850102d241647e884cd000601843e1405788fa05ec12280931d72015c233883d0f5e02149d68025028e3ec2090d3590a02419a01bc78d08de11f401a81430bda14dc090856f0f1e3ec482c95ed08ca20d441c9241266600dc75c805726f2156468080d920ce170c0ef8529171500de23e84b70976412483c9067006e1484b2245598bda1e34090878f006a0a9c23e81431f6211bc82c8465106a1ee4c0244658a6e1194233866700c215623dcd2410fca520c108904929ba3fea090c78d08de17b4af681211b821b6c3c7906f2eca1ee4b7641218bda57b42e1878f20de610cbb281210a4214a4654478d8bda165401a95ed028617b43c6906f1f62644c31385250afe2ae44688a5491074bfc9e444cf899e030c00f487f88025f420b1c9172e76058c50045e98ba217a242ec3fb03a921662ec8d5a8d1711bc3454853863a211e1848c52908b1d7483c47d786320c745ed47d590ea2094b3e8b568f8b0c646954559800215647e847c18e6e31723ddc5290a4232223dcc14b09991ea62d1949c8f4f0c941be46c58d9a1b1401144cf899e007a3cdc7b90be9133e31484ce8da316cc4d746a98a4a61fa056c5a5015916fe14d85be8c73141c31c4657a68e1d0231cd8ed0ada15bc3a28fc68c37141c2b645bf87f65a2211cc29b23f608e4b7386d084730e941098087047116b620185d707ba0e14354812d1a6a208c2b7857d0296213c266865508de325a273c3dd0cad05760b3815c8243179c2eb9733308e17cc43486db01b24f142d9960080bf60ec23784cc809f02fc02f4035806a048402785bf0b865cec20485d90bda139c92985f130ca49ecc3880d910d21d1436d814b2baa4d1c2d644e7a3560fec2b784e70b5a168c434863903aa6284c4f846f0f26003426645bfa35616fc2e085d918da0f743548d2f1036495c62345bf8bce10242ec91ab0bda1ddc27385f130ca61c4434874502964f149a3856c89cf179c2b784e7278a11bc43498be809f048401a84090bda013cc2185c330ca49ecc3896110e8a1b6c0a580d92baa4d1cc46879a809f170c02744e78bce63b49978562809f10248d585ed30861ddc027986524f661c4b0888690e8a1b6c0a580d90bce57549a393c48243) (q (ReplayFast.packedGroup 6 0x9ec9a387a92d4d198e8dd91bf2cd6036448883f503b208fcb9c8e928adb195402b886b0f9e470c2b686630a421b422b6c5d90e8210042e0856c8e831d0443591c300ae04bc571474180ae000c20688691b4a46ec8df891105d21d0249cd907324d24be3d781449253086c196492190d2195e8dd92df0e8a566c36d91bf2d5a052cb3580d90cae09ea331cac50722198a48cd589320d198e2c085d70b8217c443588750f9e20945628403083a198c48bc3df158123be9418b4491d724ac1c393168f3f1cdca8941e58bce11bc4d796f725de16cc06c81e50c35000e3cf985900061e7c4758c4d00ae0bb45f448eb8bae1be400180570f3e2fa44de8a830b0217c4af688ef16a91e7e2e180030f3e2ab2449c52921b22eaa3cfc0030b02175c2f88869237e5bacaf68b808d531aa43e647938f3e2b1a2c6c1750b1904ae3c9812a8007148400147938bae1e4a16dc58114e9000e16d80570b82000c2eb85f310d221ac8e186092b4e102c5f18395064a5424af68b408f7b10d416146d1a36a23aa280c46f04f50b6e28085c105b615bc2eb84070be61aa443442db800614042eb85f510d246ec20387810db6102c3de88d528c60b6c36888928f7b57b42eb85f510d246ec20387810db617046eb874510d6470c49087bd1232102c8da89168f7b179c23787bc924317042ec85f3053221a2475d58911d514061618500923f15f45bc491986ca0b6a48bd589242e23ae5608b43122a292216dd01720c20b6c801457f957215fc65148e7a60a502a3c9c56f2eca1e4c20487e684f746ec8df85e72bae5ab496f85b304f51d06069928688d7101c52542c38b0215f455240038e820b0c001889508d62a8a28fc5c70a3d219609b886480071354001461591ce23aa2b4d3550c290dbe3858568821b1e1408642f1874a0bc2182c30506dd08d633582348dfb105c37e49138b9e0952486c0570009242e25693b690e712b443948e980ca5cd2468c29b0b31226e20889ac8f07100469a454f8bc2153a29cc3f70a711d0616184030bae0f8cc9388610ade1aa68dd843480071484001456d87c610e62c0889a85bb176446287d910d64b7cacd96ad2cd617c43a286db0296036421c42c380061aa42e195ed0bae610c2f8886916de0a66204846f0bce46fc8dd81e303c203640a596f726921b6c3c1856c8257584493d80d911a1000e09582c32bda61640018401308e03642ec85f310d246fc0f0814b0bda0a643a297330db61d02001cb550bae18240018b40858704ac2eb8c330c12000c5f2412b8b86242c2e185d70be621a409582cf058504aeaf685d70be621ac8e185ed16da101c474927d16ea1b6c3c5812b0c120c945a290fb0e4a1c8c16e82db0d563e7486992ad323209f4b7947418e825bdc2ca490b8bae24f2480c35b0d56589247fd8ef0c7102262e1808891eb2a64ad28a7e91d723ac61d831717c923ae1868303181102b68e483c7015a2e6a473c31d06120c4c5f84615a60a1852470ce932e6e4a1a46bc03f012d0cb614d832c8dd3009c374991691a31b6cb7b48a1807e2282460d1292329228601e89572d25224e2f394b506ce0d942b6488987e6055a334c66918e1214e14d82410d8a0d8a33ec67d199120e678a8fdf02fa3eea41ad84d1415208e1f995008d4f1a9c3368d1e80af015c223800288570fcc215462380ce5e4a232c40b0c410cb611f832d0e7e0f6202bc00300ae103414d83f30bda4f84232882324624acc064883507b20cac0fe8622906b208c91880c9053610340e0974d1325208e365878688cb015c00185ed0e9a1e1c378846501ce4bca3a6c0272ca61ba6355967688cb103414d83f30de24bcc46d815f01da0f64196c32d04822382226c23f0c9909460c18fda845316849ab405784a220d4001805710722ecc114806508ca5cd4c0f82cb0e321b2c38e92a71126208a114c003176620d402b883904a211bc2f6975724e257b4004981d25fe01b4226955d045210fc38d92ef11120514a0a4229912608a2226c46f0bce3704374871b0dda1134297874c9073179caf688a080af094423788350006214c9a492871d2620e4a0a893f00ae46d41eb48938a422f42232c5e707e64fbc23287191a2522262f393ef08c91ef69df89ae886f5374b5f42518bce000c41a889311120fcc2f687872eae094493895ed25fe0024037807100da1ef421b843f0e365f2446095bf25de61f40d49414886f1494c1c984b086d1ef6449800307e620d42f688890f0e5d5caf6927125fe01b4038806f0012094429285210bce57d43a288d1087e1c74be488c10f7a5a14493873718c923462e1986f21662ea2460c71d0e365f2416596b725d110de5d48b39086e2b5245fc5250a422c54551897718c909462f68003106a224c444975724e23abc80b95ed04524bfc128806f20052286a5a944d00de4c3a44ec70320c1224e41a800307e63a4c04e85e7250e00ec04c801100ce01ac98a93cf2b8e2534bf142298bae170c2f9886b2386569c5d28229166922367ca90db01f23baa444d72f27de0272441c759000120d600183f3106a5c32429c46f279d2116922835881ef0a4407b8288907b48b46364823a02e400c41190609073179c680850f09a65f8a41ac39b0005208e23e846f28a6412a362c76d0d8a4aca3eac4bd0986010497547c5a64a3a5c754818d1d61) (ReplayFast.packedGroup 6 0x28d205ec409014725c4aad40178a46005a02ac0a3017a015422480e88773164c28943858f0a5f62074c055017a028c3c280e914e654e451e80d307710d5e1cd931286ab5b140f142798e9629da074c7851316102c923873d04f203a49b68a6e86931c8c392968125dd09e651c80e98e6e09e202ac0a301d201541a48a990dd20d54b618a4e86ab171c14d84110f2a0d4c546434986921ba41aa96c314a50d56bfd829b0822369440d98890dfa0d4e1fb884a86935b0c52a86f10536171c2088da505f2206c45980d90ef654aa02acaad00aa2a6a167c5850869015605e80e9080601541a982cf0692292c6998515146d0b3e167835392da237c52e8319040901562018055059e292c28a8a3701725f4c693835714f90b3e2018309059e145452a4343abda001202ac40312da171c4a48a7d07ee084c192839706a60d5409187352dca5c2451b88b3026a46fc02a95092cd608ec1e380d9009e566421e42cfad9e28fa14cc4030f9a1f3c16796e281d302f405180e9155a0e1453880bb07da1af49b69589147622cc45d85cf237e46ec3db87ff05320adc1878a6107ce0a861df82a12d4d0a668dd91bf052a0eccaad800507ce29841a18a970532507452743e7a4aa210c5274385ad2a29d2074caad01d229fcb4a8a6c81d303a447a8a7081d3225453a40bd814602f41c296c301d10e165588a8901d201cc54985c7080e48b445991bb2ab65c3a126d7b52d1d03a655880e9070a296439b83e90b8e0a049168abb0cae22ca05ec0e9070a03a45588a790d7a093452180bd2941093653c832f07ea1cdc46a8a69305a1cf41264385a36a2a4a074ca9f1562028c0398a93070a171c4a4922d2d2a296445e8a790f4a03a41f38a42870b2a7c0398a9307ba2a241ff83850612106440d91bf2d1e29648dd97292e1d22feb2f9532912b0ffc18085c71a311676192835a802f005c2cb859c8533177c8dd8299110b556c002483d8e0a41ca40ad14922ee126c78547938da20ea21e4c4c50ce212fa1a4ca7f071e29720a4c3491255028e05181490f0d028e05181498f26052436a83c9156629cc35a881487931e4c55c81490daa0f220a4caad15721acc2e3883d110a0524a8285af015e16745254149910a20f444a86e102a6052451880d9285d22560a98a36910b20f435985c7110a5414057859d150922160a99711146d20f635986e9107a054c44283212a2e148c44a8a4d2fd222ec3d1955711aa291a44ad3e1053610341f9948b068a25fc5234885a49228c241ec6e9053610346d288b32fd220f4a8b8a91081a518c14d83f329160d144bf8a64907b0a6c2068da5187222ccbf485491471205618b901c8f7702bca82402f822200ba3c9c79315351ed602791a88f271eec3c98ab315422afc482969514f60fec4728a5b12da2a2c10297fb063229aa3c9c7b50f761e4c54c47bb955a100c3e547b595662a84522840326da29eca9388172d9e34cc3e68a8b06320dfc5358c0711a203bc52d479382a628ea3a0cb1d024e31b2304c5c308721d0430491b519051d0600186090e821c5443591c310791d062eb8c6f0e7316043da40e988260fec0df829b01d11c562ea8cfe8cf30e5cba44665872a510a331c3952835195603f975889f30eac6a542b18bda0ac21e6c2a10da10a961c682a486af1aac27c432d879a0efc1ab416f87ba05ba179c0bb0d6e0c5c38a82b52e02043a074c0e90c421b240fc81dd2e3103a614d841307f606f490582c9256602fc19683d905e603a439c46098006148400285750bda246a2b6c4091a4102263a590b28007022400185c302562a6421cc3e30806175cc93866510c220748dd91c3102a638a001c89500ae02240958003191216043dd85f50ada3002001c003249204ac0448b6d0df2015c600800305a6278c492412b8256022421c8ab30bae015c15e8a728257000c9248057087202242eb812b170a0af45a4412b8872160430493590b8604aa304c5ed124217d22b6d23d1755139648385f0887310e40448aac8253480c09488b28873000c92485c30bae10e42c0856d0be110e600198150b861394001808900ae10e48da88bf0f2604ae204812a88732d2421c88f289cb57b404480570df2000c16985d709ca23c4529890f14e5139627299290adb21a404480030cc62e02272c08900ae000c2eb99290df20b4c21c91b52bc21394496890e89cb2b1c48a8b60887321ac8e188691692569c603839517ed02260019249011110ce1cd867882df175c2018438811302240b78433149e170402b8a490a422212219c00302de02242eb805714921484af08a3107ea139452d816f0112015c52486b7062e14842eb95e1146202ec2e0928317560fb4219887b2c6215bc45991c7076612648dd86db0efe29443a2846f265a5b542d1969c89cb148405d85c10d7a4a0cac488bb0de22134272891f098e26ba0b7c5210bb217042f689210be505461d0942c8113195402b886b238605440b789190bae14844778939062602220b7c5210ada000c0a8886f0f6e21ac8e188692376015c48c85d7081a1d041ca83250c1219e411b889b2df205bc0bb8745003e24dc1508b108c131824ac58b4a8e83175c2e09283245a2d0a304c6091661054629081508da3104496a41518bda05442b683f50006103443491bf2376015c2f696ad25be36940a587450542))) (q (ReplayFast.packedGroup 6 0x53610d86d081c308d40708609065e16b416986a90df2000c852814c825b000c2c685ee81c304b4354976501c24292096c1e5046a1be4354832f0b5a0b4c096814d8b8629542eb81bb0be221ac20491c324f66194330827907da13dc3ba87f90d5e18d40a6412d83ca1aa419785ad14aa0ba454d85c30bb217c4434840907c6250c09642e983ca1aa452a85c3065e16b42ec85f110d246ec8df840d1b4a244417582e928c907962c084e511e621a48df84090b8661943a2927b236a17b43c585ed1b3a5c1c36d85d91a0e079415844e5a36a1aa437240e188120382217c5d90b86139216dc6f11b8108d611a8003236a15f211ac5ed085e1e3c81282db20de165423e832f0b5a0ac416987e1268e370482c82ef046a403a3f0c5ed0f1e409416d906f0fc2165216dd84306260b6a3f0cd01056110be19785ad081a0fc45d9842e8a7746047ef853b22d51f4e245916c8f330c4c5d146fd84325d9c4ab46398c725b5a0a8c3f102a11aa619792490b591a2e21e81d08b5b00bc19185168afb17b447844ff8d2a130a1aad1c305b90c0602c81e081c315bc00185d901c20b0a14cc4cb0bce4eec6a3847503bf05849e440e18fce3402017d1b5005d0226c58966e805f001407088810112038401785d90a2e101427f856f0fd615f464b40e1805e145c04485c303be320a044c84300a200bc5b6851700ae60f2017c0050d16022428b805106aa1aa4180817b07c610142ec81bb0b8613fc37e81e30bee03640708d0130f60b7414c87f9005d13fe2e183e309fd0c062f6878b0bb2170c2d6890d060116b62f685ad1a0d1aa62ec945930961aa4180c2c305b634046e082970602036448346fd87c610142ec91bf10c10d5628b868b080a179c2ec85c30dfa17c4c1d8d011b82036436d83548dfb00dc43446e3814a007a345c0890a2e01440028b6f0b861b8c4868b4b315e206c8df87d30d151b96c938b6e8dc75164bb286a98996179c2e883f9037a17b4b8381d70b7a351c3c5852f0dda41bc17f81610fc216522cdc59b0dfa245a2fac5c5159117be3048a568b6f14a42f944ff880a13fa044c5ed000a015c0444517839230a227cccd1323507268da86a880b30164017c02f03910cc62e28af483df14a416a40d5831a061c9b540b38b86145a044c61503dd0146ba580d5011202cc61785d70a5229f437185ed0b0264a4437886d0f6e1fdc3d187c90f4201445d287871c0610ac5f140b38dc6035404480b285db2bec1768ae0816702cc001860915062a1c2e085210baa15cc2f7886910d60e548dd87cf0b6e556c27c8a3681670fc40598a8b0bae14a42968a370b8a219c2f940b38166245419891ab122a204c2fa433181660cc437285f58bea14a457d8cf518ad02ce1f88057016616043cc852918a51e662fa86e590d61f3c37295e517d51b9657d889315c1035604486e3185203543048a8481ab17b43cc80d50baa212c48a852d146e1b943658e2511b221aa425c5ed0f320354198884a91b30e54c7a484b8b861c54409c86b23861f3c4998af48f330fc40598a8500ae160457a85d72bc62faa372ca372bc629b2371c0890d53210c61a4543ad4249c20e5c0b9016e2fda044d74b0112044e191890c8113044c04487990a86175c0e585c511ee248c5ff411381121e642f6811314de28e419185d7080e035435495e28227160420386f90b86400437286e330ca1d1c0898b008f33210c0448c5d07ea04ac3b3c323000916362e18894864715cc1914543952a29bc8f78a388a5b17ac1fa8827076a5d6a044d74b0111132602b88de83cf171444a40898112210c0f38a9b03ce13242f6878b0562150c20386093086170caed927b0db607ecba844c98b020c8caf68b0e83cf079caf68005147e429419885c30bae5ca4465884f0bde14845564331881e0cc2095c0b302550c8e3a585c32165079e2f681e72bda03520f3c4071096170c38a41cb8bae236443491bb131e2ca2059c5d1282a1d9c0eb4089816618242eb8003011224345578a770a425782089c5d70b8a17c443587cf2bc60db42eb85c50be221ac8e1927b03720fbc27b87750ff2079a059c0b3000a02262b985c5011102ce421805701660b6c2e290b30e8a163460140b389aa0a5c1f585370b8a06e42eb84070d5249ec85985f10dc61d1c434886b10261f3c0e581c90166044c3cc8323099214b4a2246a98bae15bc16186a92bc9246e29295e0923346ac5fc4915950a15d4627490f8b0228fa483c6db0551044e0dc8113102524162ea857331f523d62b9800491e31e3c15848ef80764c2a46fc005112b646c425d71510d1210e2e184388dfb17144ba415b82b65f6a360c4130d8109b601a86fc84c752d4121806f0a210986136884304c2098c78e48439de20994896426da14e42dc1368ec4806b210c01a88149087124c24f84a11df11e967d58fa1030a3a5a3bdcf0b30ee123478046fdb2123c22361c04b08b901d603a8178853b2d3c14e8b6689a33ecc2688fa3030a3a621bac17b06e90a7e14f82ff32411ac61de8db68caf59cc16f401d872a0c94c5186992c8219bc00e402b87261a1c01543758af60dd2235c5e70109106635886c2853b080c59f4133aa920a7409941f787320c94a784133826604ec00f41f583ea07dc40943e7881211aa1e3c73707d20a021dfc46f25de33aa074c3ef07da) (q (ReplayFast.packedGroup 6 0x1f3c41295f919aa2c320b9c1c90bae075c304817b080e017c02881730b8617c438a800504661b6c44388cd104a3354c2142338bd606fc9de847703bd05ce0e48609099605ec02f8051046615bc2ba800505aa17a44d78d0112d611bc3b786f70cea03940b942d58bae644c185857e8467175cc7d81d78bae101c43491bb0f021b6c02f81c90c1217ac0df81d726fa03ac3b381dfa7761744265815f010a11d42de865f0a5e077a0f3c60b0fe608ca0ebc8692376017c02881c910ea209466a898f191d07260eb81c9080e017c0288a3f03ce07be48687372dc229d20ebd74b00bd072602f81c90256001420380ad0a5a1b4444a41c9880e175c02f8051015a170c1f481d7000a2a6c16c83090392206c3bc8525237615bc21a8aa483af017c2a5805082574fbc09541c987fe139a02fc05f0392145c0eb81131495075e02f8517025b14840f1405f8392017c2d68323121a14645a541138b86175c39c405f8392044c0968323000a5d942e185d100be101c0de927b0db60a62096c4070259044e08981e28393075c16a81c903de13dc5f541ef881207bc48642d58b8617642028ce130821f7c46582ed05aa170cc20853721490bb62e18405045d075e0eb851705da23ec54242ed8cb20bb20ebc05f08120bb42e881bd0bb233843ef88cb0f021b6c0eb80050533132c2f3815f30160a6216ac2d500090bb62e1805709f2001216ac56f0f7907be198889480bf017c0f78b8a845f13240f141ef8bae017c2e185b710d246ecaa78b5683af101467087df1196556a02fc22f18a608bc02f81ef121a001429485d90b8617cc43587cf05aa0bb42ec85170812170c4dc8c3507ea174429485f310d249f436d885901b2132c2f3850105f601ec04281d685ab078c28b95f90c5e29b2117c5c3308215bc67087df11965c4420285d9045e15fc16a843519610b562ba8ab8845f078c2b9890c80bf08bc02f80570b820b5462445c180ae1704002422f80ae037c11797112a561d2c65643b587f6013c90540c7818e0ed2056c0ad03c519668d581e280af000c02b81e28a43152c486424983c600bc5378a950c3a29320e8d205000104c62e18520815b07440988865015a004402741d18e5e09241e283fb03a219640ea40ad8bd604dc098886503f602b20ebc65f03ad1dd6c2a8c008e3f63a4b9b422180ce05e20e9d31b0442074a373c3bd31f91b9654d8c5d024e2c32369d69716b917062e084f886170f741854539873214e200ec3f10039030609c80c082570fd409540358ade00d2161c2c32e4d1b462e180548d53145c61641e582f607922d6c32f0b5918260bd86088c37179c30d46a5878625fa30ec5d905790d461a88fec8bef18748e8801e8a434aec2f941e38a425d2c5a581e30bee19868658ae68bef00bc5fc899f0a9604a22fac2bd18ed14860f190cb2e9600bc28c84f78b86176427b85c316020f1c9168355164914662fa8b6315925ef4af24335866a3d541568f4a866b42d46bc90fe83c70cd4601833503c65d2c2e185190ade618cc1d8b6f0bb2320c29085f310d246ec2fb45d58712080c187833e8b131c74bf74519866a5d2c01785c30cc21cf43e0906b0baa162428c85d90d49146628c8b6a8bab0cd433085c32e961754352cd050be1198619a81e31905146628c92830bb22dba2fbc409086917562ea85d916e117be12f825d1e1514fe0b491dc866b2204017974b03c62e044b78c6c83c7210c60185f7005e5d2c42185d70bde14fc5b785c30be2078c3e088b3066917de017974b108617bc29f8905000914fe37c85d709aa21a443591bf23761aa40dd96eb2cd65ab496f959b01b2036c36d86610d4a170c405853f0bed1a9635286e71012225a354c86b2386569c5ae45f7a8ca00122f7c8430bda1e3c01787c13009167e2cf8bfe84cf099c667881a8b37566c36d871289ef574caf187cf05ba23d21d7d1410009059e0b383ae89cb5ac4028442f8d663002194c5290b8a0f8419440b3873e56f2017c32f0166014401785d5085e170c29b989509ca17c2217c5c3085d139643491bb2e520722217c32f016600bc21781c885c30c0c170442f880a22521e6c3132b5d03061fc83a501820bae10d94428167210c05940c1874a0fe41929269079a5c2cb7c801e816702cc06041e38a0260ea059c85703c602cc17580e12b2a0384c31983b292a023c30e846f0bce07f4c7041e381c20bac0f1813907f20c941cc881883c7078c2ec80b3085e300caf18b0c83c702cc060c0e1249256545b740b3818202cc2728573000a03842ec857d08024ed41f1841f103646fc2fb81e302960364a2c856f2f26627a060c41724921394070945909ed02ce06080b30afb0c642a0c3131739030607084e502720fe420b82eb24926114060837f064a2062272c54107c613942ec840101ea15f4686841f103646fc0f180d90ae60014c3d8d011639139692485f5082e2cec1c784e48a8315042ec840101ea15f436945418bae15022bec31906262b3a2a0c417249261142fa84030b3513de5c08b6f2d2a2d2a272cac916de2c145a540c18b86030421042eb81c20e6407082eb036a17b4272906f02d223d2272c8330f150bae41982ea879b070c1e642eb8ade49242e185ed0f164094c2285d9120617c2070c0e105d30cbc2d685ed0a921e2c2a4871e846b00047e485412095) (ReplayFast.packedGroup 6 0x4e94320828c85f70a6cbdf920a85e3173c8f1812e85db1be43c442e98f2e012c4b242578b0a095a137d3e304de151216ec65d2b920eec41381fa85b719049d242d58eda1dbc01142bd857a2b3c05d8ad6857b02dcb2e40f781ee1a72099c21307ee47ec0999442856301ac23d415da5fe3a4a09cc13700620e941788139000a0c9cacb872f017e013c0ae8087035908e609b82f1064e08e2156c9db05560ab47a442a98a06535214ec5cf2c050a060018ca084db100cbdd42678e6e2d8a12bc5e12aed0926124825684c310ec6984257918244a4897875b233d092639a885f2252465c3b09130845f41ac11790748467000c17e422f8eae000201ac26d006a08bc40a849722a908be25198c683ef3b6486d81011ea107be001829c83cb223407e81051d29078e1fd8629009e0b1a0a6d0631d6a04148104137a19604be05e80f58b9e03060189543000902f6001873d304a1e2c8434031817a03d401880c103ed03d605e83f900620a6c0a640bd806203d40f180bd081a545c97a81a928c502f601880f503c60fd4a8b81372a0a485441f85af025e173c0f281d32dfe1b542af80bd12261a7404c839d04c102f659a8b95017a2ee20f2c03101ea078ca8b93e103524bb20f1c12f03c607948d581ee83cb04bc62e41e3825e03d42e7803103c60a840f2822f080649245a180a316c108be3a595af2a560c6418980d90b322e520f7c74b079a2fe20f2c1e3006204bc62d8bf32492028c2048b5c83c700c407a863701ea077e3c483b683bb325cb4a8c0c825f432c8a080f52a5e2dbc01880f5025e1cdcc8e88c523864a7c35588c70f421d2c2e792910ade1d9434193d683af1cc4377874e825f1e24c0340f5800603d48658c61000603d4018924916ce04bc1338bfc825f00c40b980ac81eb432c8a080f480e708dc62c405f880622fa018c03100e656c461480730062017c1fa85af2b6254043c284072ab623245b18c77100a037c1d68305123231b202fc05f2a5e01ca02fc0732b6200c409783e300be2d8a097d5b118b901ce018807302621aa2039d74b2196000c0188073025d04c60018072825f000c630800307c6017c5b3412d800631d208dd9310d6a1acc6094031ae9600c2070c00321a900c68a08031023654e4070403196de046c09685dd065e1f0461a8c0301be0c0c14b97551906546c018412da356320c2e383c68237432c07ac003191903860708b5701c2314c07a840917d6556c90e838081eb46ac1f480f5188d03860708b8b0236176caa788c511622d2a08dcb8b23560fa42ed982f1701038605680e12a0a101406f85dd02365c4460f8303052e028c15489591951046e1f491ab2e2232a407ac7370b8e0a02071c6b5085d0386056832f0f821cf40708615204103861f491ab191e320c18696310d0a244c63e40ad8006095a02fc5dd1a5d0146396853480630aa436d84cb1226178c414402f89c2229445391bb101a56143bf400380060ba4017400380a2038401886092d62038c2eb8003123604b420b80f500be046c018860901c202b4028812f05b62d7a097c0e3000657943e7812d082e03d402f811b0b8a0b72001c003015a2fe202fc0e30bae00c430485c500060384056856d0aea578c097403181ea02b45484003825a03d4056800300be2a42001c003015a04b407080510b86243407a8a390c1215b43658ac3256600c2096c12d0b8a10e40568c5c825f13945a1412d815a000c4218afc81eb078cc9181e301c2038c07a86cb00a217b426740f5825e02b40288c5b01ea5b0c5b0405f921a15d402f40e1815a01442eb85c301c631dc09685f50a5203845fc412d98ba0ca463b40e3815a000c58040e19aa617ca056c0ad025a03842c0857303dd0386001890e815b175c476405f80a224341f9891d1c4900c60df841105360fcc91883d90192030c19580e3089a007a001c05f000600c40f28b63015a000c30480512d2e0382056c0310006079430480ad2356167c2eb85f4815b02b400181e50062175c3048b69057a46ac5a140ad8b8600c400181e50ada2434002813118ee175c2e185290be602b4434413198c618745f9412b89964bf2089c057170d03860028057837a015a056c5e70006182426585d10a0209ec03d8477010a1ae2018c113000700c407080031521015e37880ac8007210c2eb80310b86152c00280030256569c45e884f0be25d942a580050b860d54ad340038062152c002800300ae0144098852505b62a5a0e4c30f1081015e0288057039200c40988529157104c62eb813080af46ac02b41c9a492092202bc057006217b43c382b080bf4924028403180be00c20a6c1bd029900c601884030b8608ba018c1e3235601440f181c900620a6c1fd81bd21962d740a6c13907320534a2141c980a2078c01885c325761a8202fc5c309f2017a0b9c3fb037a05ca0b7c29b082218840ee816e82e7334c378816f853610443109227048224a40fc82c8815b179ca3280ed03bd017e48681e280a3017c028816f0bae4d6c056817315e905be0b9805f2e962a12056c05f015a1824296817300a2170c0b78c34815b017c0568a8502e707242c081730392017c304852d0b8617ac20385d700a217c493d886b0db61f3c9be95f901b2163448680051b822c5c573852501020c0c3cd4173839205cc2eb805f00a2170c2e9886b10ea))))) (q (q (q (ReplayFast.packedGroup 6 0xb645478c272a5e5fec5af4613903a470caa343dd872e233a0e6c4030502105c0e682f10ef5073620183dd039a5fb458b877f0c2620748e1842d0f022dfcc2597ff16ed1e061ee842d0bbe34bc61f817319451dfe2168aab00aa294409f85df1a5e2a020e6c4030502073428a8b16839b172c0e68aa48ef75f4c58b465987c617563998004883b237402a438f8502100c1f1838f083a206c5bc91bf037a01ec20b966b01be30fc50891ed0cb10e3e20b837f09f20e441c7813d14c60c9452889f112da2a022a7cfbf1f821d447de40bb8bbe5bac11c80bb09ce0cbc2a7862f117222ec488880f0ffe08dc2ea82da8a9f2dcc27342dda7c6178c2e781bd0a9e132c16e826e8a9f132c2a7826e8ef3309c5db80e117e91dd6a938c968c4f048ca8b86268edf1eac58b45ab8b4616aa3b5c5e113411d9e3168afe8ecb18b458e80b718251d5e33a8f28878f16fc02a438387060e341c383c687070c8c1c18328885b1be420b842c8e7f535cc8247398e9656ba399c5db0e960e4402f459ba376166a398c9d718150f7e20183de899f071431391e880e7104403942c1b246133c86582c08be30fccbe694370c8217c2397c7e30421195e3a5865682534254094466587e21992396cceb00f51c563c28d5c8e0b1cdc63b46f783021e0a01bc037103517d61aa8303099117ce1c58c768be3590446d45ed8bda17cc2f885f51e051bbe59d8bd71776425456c46d38c2226ea368d5eb27251aa696f97a911890a8e16a82a28d431cf40e8400382861cf40018fac855b0ab4bc546998b9a132c6a846758cea062c0c08e888ceb3c940c28e868cbf19c4ae6465da4ee629232cc1dd18f919463168775016e2c2a31fcb17192e054c651463d861a0c7461a463bae6e51e231bd2ef265118be39b825c8ab31b1c2ac81608c5b02e405d8ae687bf0f7c316841c8c43320c05c8b0c8a1f0264b5a84770a1d06ce3cb845b008206ca30ec3971c89185e1fb964919be1cd448043c98d320f2434e460b9fc23c840be8fbc8c133f647758185223517d62f984891e2d17ce2f685f1093e121c78245f1894612843e945ed8ef661dc252848f22c917ae1d488eb128d16761fb859c8bd333ac22f45d9896a1a7210ac1430429175e23b84730b21174e2e98ff70c763fa22e9c63f0c7a41122e2d115223e13647b245c3a9aa61822e0c18f1f9516fe3d285bf02fa062c7e545bf9d62060474e45b78b4a50022d7c7a92a8516b61c596ae8b3f5f1c02a458f8a620512180c5dd06011636023941e88cf58ec23345818df2077a2bfc4012d96595a10bc585042d08f611e81e08aeb17843c28a068ae71a1c81997b9205d15b639b8bf88ad300042a5c74b000915168e2966485830b0409896e10e6e1aa2295c4cb0bc614aa296d4d50a6914ae90785690a250c562e6831529a514a630686168a4b1734ac3452190f60ecc05145198a322fc435e8c4c8a331ad43598be88a2f1ad4572450195da1af4591443d9a7a32ec0be8d5487a707041e986e91262645a1e9c1bd02e263a4b294171aca61cfc1e983c1004e1aac0b842539b865f248f88cd91986094c6634171acee0b24b37404fabda013a072c03d00766532027c40f28be0014018816b02e2477c002803102d605c435c80550b5e0394ca6804f267e163c3e2839506e903960b88005006205ac35c80550b5e039421e83758b1e0dd427289408863104c218945e89fb0a6c208953681430c3405044f9826202f227bd84d26790dbe1b787b90e0a1c348ce441b87c6106a125cea71ffa10fc1258fe52f965f2400480f28007000cc0c405580060152273c0030ca11396001982489c3000c4d544cf80062fba264c00316b511360018b888877000c55b44398006314221ac00316f910160018acc87d7000c5b343db800632021e6c00317f90f1e0018c60875b000c554435580062d3a198c00318390ca60018bbe864f000c59f432380062f12185c003164d0bf60018bd885f7000c56e42db80062f32166c0030a550b060018af8851b000c659425f8006326a12ec00318d108e60018c42845f000c60741c787d6071a10bc5df0fd507460e8822e842b0ea449588e31f510486090825f04ca3322090ccdb04ba37da070c0e12ff21ccc17d83f30f12419c0908f4481c323440528215037a0fec07082cd006605ba070c411042a0fec14d81bd0c4216fc11c88d1014a5fe411b8245042e23543c480e1086201b40bc832b0a120f3c1ec80330c96398c7268e351bc611fc9af40e1846e104433c8003042a235410b800504720154bfc86db01c20c8414682c107ba0e0c40842c1aff21b6cbfd8b7516da5fa490e8854851b1b4c20197fb16d21f2c5b04217800608dc10a88d107f608e459782c1042e0a3497b973710c6435210bc21508220fec14d81bd0c425fe410b83ce858308541fd8411053606f431097f905b600cc1e7421591a25fe410a83f307ee0b0411b8305051a0a24399830b073e0dfc34180af05fa1b6c1ed83270e6e0c8c59486b316390c9e57f953d160d0c8e00192e1008e015418283db0ee622e43d0876b0ade160c2bd80052df61e243028b1a86174b84021839f0f121b943e0873d1f7d0c1605297e285fb100c27e421591a2029414d8215059a0b2402280ce859b1aac364802702dd0856bfc88d1046e0a6c0528d372d464b84bf182cd042a) (q (ReplayFast.packedGroup 6 0x5ec475425987860baa02cc3ef00b107aeb2a81ea83ef173c962803d114503562ef85cb01aa1bdc66541e58c8a1b0a0c5c493002d0626a6b806081f73acc82e80fb1f15056603695c48273191cb5e40bb85360fcc20683d88103020400b404d80aa02eca8280550b9e33ac002804d235602bc02783f514ea295418b83ed0d6a647446287fd23860ad41c0877304022a4439a8662809b54e455c402d8c0e17a2006c6530ad649c40068259009a508433f80770ca6086c01680a5003e04e427881892d42141c299850902b106260268259001a00b409c84f100ee029406583e5261904e602a92fb02724b82016c6530ad63a4a006d4d70952096413a86530ad607dc0168189001a07948084189805a535c254825904ea194c2b5860905ba041486e81851fa5003600687c4805b07dca6b84a90ca615ac16d818b1d2600b4006818f03123eda16dc6530ad63a4ca6b84a9005a04140c79018805b00b40fbc6530ad649c20e6c1f7039a3a32016d4d70952096413a86530ad61f1401682da85bb096413a86530ad63aa216dc00d1d390b6633882a908f5072e0e58766850306dc3e2805484a306bc1e3424ba3da23aa02ec24b0502017211cc3c90069062e11c818f04a1060633382d90302062c75042d99f6e3e940c28e9a806b00d4262801680a3141c1548050848f40bc16c824721b50b66386870322410a06386889c84bf0a1434e425d89b65b72126c34f1952093480e905f0e1a41c2126c25d049900561b787b9002a407212ec7070e12405a126d03f20364174385888a8497406c41e905c848f1c0487142399e12061c750422f8c964a6a001c12d026207140bd84e5000504b6098812c840b32547994127824e2fe20f7c4011641078e9b68b4a83bb1b1c0b082d53015074ea9081272a21073608280ff1ebd072626185ed002d04de2e28f5d09ae3d7a030c4c100c2005a083d235025d01be8da88d5064e0d541fa81ef0391017680b8701203d00be1c5857b0e96176c017401780ba0a0409b81cd020e01bc00b84cf162d07365bc801710b62c5a083c1cd020e1f3c5bc84df18cd07361408137839a04dc30241cd85021e1400b81cd0b9a18fa0e6c28125c604de0378246820f0a04197806f002e189c0a1873d2a763eb2037c06f074601bc39e953b210d01be03781070f0a54bc0e6813703a6648c5a341d3802e2c5c42d8153140a04a463b41cd802e2c5c4fc8b770252216c6324137802e4db458b410780de005c58b825f32464db4117406f85021734aa1952f0f0a0e742058017162e00143a580010da648940378b7f23de2d1c9258b390d0e4f845bf8b5310fa5bd2037c76f002f005c2e8806f018201740378017017701ec97a85910bc2102c1fa88272a2e17440de84cb0d320214ae4858f0d720e54c2d406f826e0174083828d009e139c21a80bb2e2208e40ec806e817704dc02e839b017504de865805c820f01740838017009e139c1f48435026e08e4205839b05c2612c117413780ba041c02781d90869041e09881370177005c16d83ad00fe027409884e70ba246ac0e98ea3040608ba037c3ad05b6027418d807f070e3b6200bc01700bb017463e4017817654e402780bb07ea173c00b8c9d16fe01bc15396a72d3a0cec622840d2be61b6c4bd406f809e005c5bf8c9d0176545c0de8c1100de3114206829b27c2171c03d83450f2a31aa037c3f502ae013c00b8b7f01765a3c3ee87b701be0b4ca8280af179e0c1c7c2810725fe019403f806f155656c412540bb80ba0f6c0e68239081a013c21a825f09ce171c05d882d045d02ee098862f28f622cc8df91bb0175073612f805d07b6013c21a84e70b8e093200bc01700ba0f6c8da801704ba005c12f8523039a08e41869016839b005c12f86b32b1e22ec3d185232aae0b6c3ff87b704be148c02e83db01c208dc1cd82f3045d005e2c09505015e013c0e68017192e1034a8b807b037a171c0ee95890ee254ec1a58c0c83bb148ca8280af009e0fd42e786f9037a22cc45d91c3109a1e8c28f9557098e46ec03d8b2f16721a742f192df323a575c26f8745000a53543504017802e2ddcb888c3c802f005c61f41cd8d5601ec0e683fb03ba013ca8b86b316ee5c4461e840d05361ebcb8e823f0769077602e86b318f5073635986b5181506e620f881b037207d42e5821f103a1f3c8df8cb7060215fa02ec1cd03ba2de402e8b1705025a5403d82dd192d017602e84030502172c66e81e317ce59f440b873083c7077402e84030b9633749248b4683bb07744b6805d08060a045f3969512121d8c61e41dd850225b402e81dd132a078cb8282051036284460541e380ba10b460886f107c60c643898b9883bb0a0402e84031212206c50881dc839b303402ec2d9162e46ac14082d9162e0fec1f181cd00ba078c4e58bb718ca0c644728b5f0bbe34bc10241e38502105c16c8b1705e204f41c7405d85b22c5c0de807b08060a0412282df042604f48f68325072e1874b929507026a1cd41ad97092c9222cc18481e316a608ec02e435b8b8e325a16fc2d9162e073415382810a2a1de44b68b5e85b30f8c16f861307ee0c9416c881d0f9e470c6d591e92cca476c05781230d561cd41ad8d830ee90b6603d844105b21fc453185391751184e16f83e3039a100c5db83190c26107a16fc3dd07c60734140861305be) (ReplayFast.packedGroup 6 0x1eec3fd414582260c0c02d8b6f003a11343c293130742196c133910a827f016c5b7801d089a1aac35a86bd17162e043c282bf0aea1c9c253411380b62dbc00e8b57089a044c5c58785107e054456482672dc1044e02d8b6f16ae103400e844d062e47bc56495172a0a0fd402180af28c646dc90a865b04ce05146ff9311052a1eba02dc15514aa105c226839100562e2c18e842110421e8c20183af250a2b245c387890f962e0402d94d90b0a041e24282f311f9016e35586b52d0a2d2a015c1e3170200ac08381130806078c5c0815514aa00ac710881b237604fc5a5844d037a200c9428b870b9a0074122895f16ae077414b80af0a160a6435d86af0db60b8c172877d3026016c3a381e68227078c5c0815514aa00ac942811283bb11340de85e10b9a132c9e482990dda077209fc0cb041500ae189830900562d2c5ab813f1591078e00e84d503c60c4c1848b4b01c22d5a0f1c40302aa29541c8801d1c4220748e183df0b8e337c9168b4b21561aac5b18735072e37220aac417089a0bc456481e300570c4c20f8b4a803b00ac36d82051702171c00e8b6f07c62cec18c895f089a100c0f18ac905e2295403f838d054a5a54c4c8cdf1036208431a86ad23761fdc3be87290e921d4c3a8887716421cbc139402b805608145c08b3b003a2dbc18c844d02aa06f41788a5500fe0e34b4a8b4b07f6081c14d8cc90f263b62103c44d167600745b7831902aa0bc452a807f00564a145c3819104061334b7b89af001202ac029402b803a2dbc59d8319089a00ac17881068057081c1028b810b8e00ac59d801d16de0c6452a838d0806078cc4c826708362b241fc86ab2e721c8c390806b00ca63ba103c205170200745b783e300562cec22686db02aa0bc452a809d071a5e44b4a85db16962e1c37883fb0b0a5cc43119738840b2cec00e8b6f063211340aa82f114aa01fc9428b870bc20644abb4203890e3b7a0c8c585013a3a9a0aacb3b003a2dbc18c810783c62b22015c01d16de113408382f114aa2cec5c582a5103646ec40f87c908060e3403f802b16960c643e5815517021aac5f080cb19be048c92e85970322066417482cf0a7a2e1a083c02b169600745b7841f159100ae00e8b6f089a00ac52a82f108f900ae00e82a716762dbc18c817b00fe00ac56480b7040900ae22685cf005600743c4402b82f62e2c59d8935013a24d4226831109764e5200ecb3b04062d2c187801d171600ac5c3844d0f0a1484249402b889a00745c58203169600ac35e8575170100ae5a5844d00565414b5c8ac8805711342ba8b4b089a2e0406995a5107e2d5a00ec20316960fb459d830f020e295403f844d0d0e0acc35a963123de2d8c5c08ac92a0a02bc00e802b170e095c04e8ee080571a1c1c9874b005615ec1d98769056e2004456401d8df20072101cb3b089a080c5c5831b0d0e081c5ab840d05364f8412a8ac9037a545c8d58b810b8e1acc291955504ce37c41a2425584062e2c59d86870636041c52a807f089a054c80d8ea717021a7425d92f4840f080c5c58b3b0d0e041c52a8393040e2b24be38b63072a00748174207889a54148d580af040e2e02101c4490899041e226825517161e144118b3b089a09545c587150602020c3c28b4b07460c3c2268b6304060e2413987f50ffa2034133976d067e2e0405780b70b9a041c56442559676648c5a586870636113415986b507da2d8cb1895b117022b242e6854504aa1212249c8dd170111f61d78ac8883f100c23e97d316c5082e28d844c83c7082c5a581e31702100c22689d72eed082e2e58403041611f45b143af97160c741f18403089a107c3d883ae82ab11342018b8b0f9605545c0447d87c6100c22683dd16760c64b67841f075f275c5c0421f8cee63aa0b3c39d075e059c249839915922dbc59d8b630632087a0cfc4a1209e41a41c0903e82cf059c24c869d08fa06ac97a946b093a067a24fc49f0902122c82d449fa07a0cec81d449d82ce1e2224dc18b20b9067e8379049091641e20b3c49b08fa06ac24e847d0356067c94885a309321ea40b38745093e0262250c4a10792122c81c44a1a09a0e3c81e449b893211f40cf81ab0936178494885a50f52143c3a2849f80764f7c943449b800a11f41bf81ab0bba127a24cc47d03560dfc24c80050bba126c24e849f87c66224bc8881b0db646fcad69650893b0014b8f80d901be42bc3788c34893706acab7847c893311f40cf81ab092f20dc9484495892a125c8a7838122f9125e1da836f22b512568b79143031645a2249c2f108f9124661a830717810ebea97847c86470c8caf683ae891f1b4ca0c447d873a0e6405e444b88fa112a166c47d0599005e24d8016891b127400b448b8932005a041c083002d122628e8016890f160c00b44858a4e005a241c497002d120624a8016888b111400b407d80fa005a23fc4a1002d119e2bc8016886b15dc00b442d8922005a1edc48f002d0f262468016878f122c00b43c38912005a1dac487002d0eb62428016871f120c00b43818902005a1b7c47f002d0d6e25280168697128c00b433b893e005a180c689002d0bce342801683230e340c842eb8b0e16ba129c24504a509862b7826085c31c6c4734133874a04ca150c29b05410b7e25a9276820f586408342dd8bce156216dd4e108cd0ad61fc868a84eb))) (q (ReplayFast.packedGroup 6 0xfdc10995070c520dac684828a823f16842d1811e814b0294103903f06de413a103c481078640e20ffd15b09ee45520f3c5cf0261055e996836919ad047e9738562823b02040cb40e9848a15ca061c43505e643f2052d04b20760e3c82e40538876015402988dc80e301c416c4053800a1e140298055009a1d2c05292df118a082451f40a58bb6650c3c28ab900aa01345188a2f23de46ec524955b10aa0fcc1f386db08661524a7588db0be2291c52683d310a60e241234053815a013402a85cd0bc64a4402980a52492079ca69925d1c9e073c2948f7f259e0b549be83d309dd029602980550b9a2374948804d15720014061942f062a1aac0e785b50a521d3c31898eb014a12a492e80af0bb603a454287fb0dc209e474040c38b9a079ca6982070a5618c4c0e807480a7015406185cd2522014c2c880a58b9a4a44113806d2caa1a6408e825b03f605e2029c05501861734948807b044e015410d83d507e60b1c06480a500a5030e02a840d0536030c11186c4818701542e69291049e013420591b503fe15c44a5927103ce0fcc0618157085229941b28253023e014c11341ff8816173494881bf02d607fc34c859104b71734229853524ba561c308861f0f7d093e02a85cd00ce093c0b88699023a05e420592e303fe12dc01d925c849f019c04b973700824972126c1c12f8508ee14d841123da24ba08fc0bb0d32047c37542278bc6173498a852b0952561a111c6f524be18c20ebc3bb2705044e2648307064d00de01b8113149100de2f18a9b006e21fa0d3c57d04460c3c60141a3a4920b0a0c4c3a904ea40aa0aecb0d0c420fbc2118d4a827f63bca1841339d5a0e04755412982523de47b883811ed904a60948f6b071e3dba094c3c909163da207ed84d049103de0008d310eb61d64834405d81fa0c0c27c80f700ba076407e8303058213e207ec4f90816484cba590cb324613841aa812915cd017627c813100ba432c07b992301fa04cc18797ab065104ce09884e1025304a41e640fd95ce0c3c17d40f7826213e4c91974b06aa13241f5830f081a0c9c1d394632f56101202ec4f932465d2c16985f506065a3c3ec8661060613e48e199230262480c1e64045808a162c27c80450b16648c02e843906060cc202ec0450b16648c198830f008a162cc91805d2ce20bf202ec28d062e0cc2022c05d02620114c91974b219613941988303061e10e4b7082fb03b2101202ec0450b0e03dc98980fd02661b4c922922502ae46d40c483bd3266068494d929d03ae21f402e8704826700042c3854a81fb161c0028283008a03dc99c93130b0e00c4369944907e664cc07e929b2cea497436a824c81fb49c474996cd00c103de1ce8044806300c400240a9a0ba123481d404589f2161c07e80a9073e062407e80f709f20bc4054974b026601140ae84f9015203f407b81332e96011417892711d260024aae93f70b9a04fa022c691073e161c039823724d2059414494d7008a089c00f88d1015603840cec0a524850116022927082671a3c1cf858705e25d2c099815d00e6226c11b819d27260a2419685430b31057693897631d2504ce348868f05aa2cdc29c81330476057207bc0a901fa068c1cf82372bfe03dc337866d0de5068e31e8847191d06261488293116e06220a2c4e5028903fe098812e81fb02a407e81a3034e03fc75a83991d52093c5d387550ebe000475983332831093e65e8cbb23da088e2a08bc081ff068c1cc81a309f20bc407e80a901fe17ec9388e93184a4c2cc6782230d9636bca6b95868447041434e986681ff03e407f82f11f263d1446e98ce834f02a40d18083034e0e6475441a784d2093c12d8eb31d4a52ec75141a389f20bc42c380fd01525d2c13b86ef01063ad207ec0fd02621cf207ec587015203f415b8ba70e7a0c941cc970b309a4cf423d85e30de201849dd865c81fb1cf4054974b07ee03f4c26933d064a0e6439f92711d26368403040fdb09a03f40d1819d04b214e207ec5870a72088c3b6874e8153069c0d081ab015213e42c382f101fa0b8cc2682e511420264b5a806b250e483c69b42e5974e4e4c11142e386b20cb41a3994f2ae20eec1fb873a81fb02a439e827701fa3e3cb5a803b059d03f607e906284ef4abc18c87c083af411482a838f20e902a627c80a90b0e0bc40468087250e02ce2f180b32782504a059c5e3262a504496640a98b0e021c0d581a1034e5d2c05480e70f5901ce03980b303ae4a72054c0d9000a4bfc05482e30cf252fc13b86d310890b8e39e82e2815303c426980a925fe03641dd82e50c2a0b1c13b85e306f221f41bd850c85cb178c172850d04ab4f4412a42e587760f1400286ed05064e4c7eb82e3859e5c7c13342cfa582418a161c49106120c645d642bf8e0a0c743e042b7856e0c6418d830f18110ade15b8317063a2e5a15bc799178d0ace3eb8c8f06362f0214cc29908fe005c87342999db6062c76e42978126059a14ac5ab1b9d095645b8378841740fc24d9068840f0c7c9e441859d5240b40c28fc4840b136426e8f0c83cf15c4c74897883c70c0413941dd8586139439e859520d505462c2846f2861051639e8eb4827f1b2cac3405b80b62dbc0898b4b11120072089c05b16de1134089830307da04fc0a28b8b2b4a2e0497a84070dc218cc38884850b0a2e1c8f785db1592) (q (ReplayFast.packedGroup 6 0x13c1c1812d0312075c754807f06460ca20ebc8e92bce5cd20c4c04f075104ce9579032825b04b403e8055009e068c7538189075209d40808f34825b0154af6837482370ea416c407d80fa019c49f9735258901f62f293ff09c601941dd973880e317349e64033890a0bea00bc01705ca419a00bc64105ca417c34880170f11006e1a78c12802f046c1e086410c8a1a4c3488643002e0b943c385250bf6191c7f6807b003609141f881d7025a00cc10687e30fda49c4943827f00e21cdc167807c825b1a4432087870c8a149408d83f307ea034a08dc6410c8e006c34887892a3e1904321869105ca1e1c32285250f12191c7f681330036183c306812d0852075c20692e502361b8428c411ba3220ce489040338f123fb47bb8f5f06723a0c0eb40178d22190c32086450c8e006c00b80330f12149408d812d03ad046e32382e51fda006c32286430d260ce419b914f1f720c4c4e0827f270100ce3488786802f1a443c3813300360b9432286410d221a4c292910f2236005c1c0827f222e436c37f912105c21424019811a83af1e2444c855e8267006c32386430d22075c099869100360b94321832f0e0a448a00bd10f2236005c77541df8626453a0ebc6910036191c32181330c86191c1728fed0672418a099cc77025b637c8db878881f30ba481d407da17e4d9487640638266005c1ed9038808b40b47548017204d00e62438eb080370914349864505ca0a1c13e81d70c8e3fb400d80390c8201f469d87e30fda0c3c86493652279006e07c864705ca3fb40eb827d050e191432086930c56006c8a58ef521920aac3349151008a15542c8401b81f2006c32281d70c821a4c0228081040a015200dc0f900c6191c17282871fda075c32086431e1a3c4474d82ab067a22a400d812c81f3191c17282870c8a00e47f681d704fa190434886930c5609140ef80f9041e3c3469d87e9105e113c00d828d0dfe3c3c2848e92841f03e40ef8017219e45e469d87e30fda25148bd8509045a3e6a07cc1df22963bd48648d3b0fc61fb44a2914d0a1203e47cb41df83be451c77a83db2279077e0ef8017075a458a0efcf0107023c22031c1a903be083c32382e51fda09140eb82870c8a00e4349864100fa34ec3f192a900aa018c2c8407d8602452a031c53704fa0a1c17286450d2601f47808ecf00c60b8a03ec5370d260b94143864504fa01f4171904a841f190432281a90d260816292859483bf0b9434982050d2601ec10781de857f15449f6420f85ca35f2102c1a90b2a17ec83341df850e1a4c0388e9283af0b9480b403383ae00ca00dc693088a135414382e50c8e191432086430d2218ac1228fed061e0e6c00d807b0fde1f94674820f054e0d4419780af2cee034cb7f85cf116a077c18b81b283bf5354263879e80370c3c34984d5050e0b9432386450c82190c348839b03be006c10282bf20b6005c75742bf85ca0c9c80b420584fa0a1c28482050bf6091a102c4d5048a06cc18882bf074a0154102801700fa45ec9a890ce840b135478682051d1e0c0c08d4311a1a23c444a2919080371a4c187839b04fa1a4400d88310621006e122869105ca09f4187839b03be1354320831f11220c9c87a90bf1faa137400d8f5321f234dc9374327850e0b9432386410c861a4434980f311220a1c0698d37116a0c0c2c382bf0db201547dc8f1102fa3f7218fc39b0bc61a443004317857e0c4e788801722f90c4603d85930a0e156c038855d0f121daa187c69305ca0a1c1744303874a1b64a914301a2ce0eb478642e99d5e0eb482542e58d221a4c17482e505f7122465442f59d560f1c81c42e58c8a1a4417482e505190ba6349848485cb190429242e388da19ac76783ad219102a60f380a91d56120475940a9869602a216cc2e305b2120c2408eee85c7443c775848d22390b66774834b22250b4e21e82a8815340fc24180a8858346fcbba42b7856e0dbc1e38efe856f3c1c24191448533104445b959d260d09e62c3853e84d300d444781c880733fb4c8a80391de9097608a966c84b70e5c1ac4253885a3aba09bc5c504ba04da113c50115ce1adc28b41e781523aba0e8d199069646020bbc4890e8105760ae915d2302120c78d415d82ba454c23f8efe82bb062c00b8f14823f04c42e6813b023e17ec0ae817728d6088a0bbc09d072e15542ab806b271e025ca5f803f0776510a0aec247044d047e09885cd0276015408f927703a1047eaf681310276057420b820b023e027413f81770c0a1c6cab74177813a0e5c857972d327a104437e82f4823f04c40f385cd0276015408f82530b7d047e098815d0c0a079c2e6813b041606ccaf685a502ee096c1cb811f0d3a49d4338871d2f3615f494496da84b701543e282538db249c2127c489190505768da81310b9a320c09881e70b9a2c3409d80550b52169c040836d017212240ae87cd0fa203643db8e1d021e016c06f8c3523da21240d340d59906035458e41d188b21e5ca3598a70c9e16fc1b481d0848f419c2418eb8844f4124833927728d641e41a58eb884474124833836f20b1081e82490790902419a06ac40307c203520d9c29921d243c42418ede827704c42c381690b4616842b385cd073206cc2b29495036a582c035813b2b42081c111820b893e082a111c39928123424a0198df1c75081e19285a90b4e) (ReplayFast.packedGroup 6 0x3414940ab8476081416381d503120e04055836b06ed062616380ab06d608ec01a81a503360bac9d8823b0d3d02ae16381d5047608140d78381015608ec0d78297276203da055c1af052e08ec0d882c703aa0624102838106fa12f424a818b0ec202aa1c0c71d0f8650cc049801686fb15841244297858e07540c4823b02ce0a5c143820a835f08ec0b481ae86ef1c7432087c32df61a5a1b5c04b24c9062e1b58377076a062a1bbd10f0702445a1bad03d209a0dbc82d40fd8cf603f21b5d11922360dbc88840ab8156451c89f83c322a902ae0559163071e45da055c36f090245b2001c0ab000504be097800280e301c400143638a4a000a01bc03700050d5e24b8002852b0a5400141918322000a1aac715000502ce059800282a30544001413f827e000a1a8c41d0005095e12b8002809b013400141f783ee000a1a7d42700050d1e7058002868b4bc4001433fab6e000a19ed2cd00050ce634c8002866f18dc0014315862a000a175c2eb0005085e10b8002866b560c001413d827a000a016c02d00050cceaa28002866316dc001429d853a000a196c98900050bc61788002865726440014329877e000a193c35700050c8e312800286430e14001410d821a000a18fc7ab00050c5e4558002862720ec00143118dae000a104c20900050c3ead580028617218c00143078c62000a181d20f00050c06abb800285fb33ac00142fbaa72000a174c3b700050b9e50b800285cb284400142e391ba000a170d51700050b66a758002859f536400142c7aa86000a155d50500050a369ca8002851342bc001427fa58a000a13ec8af000509e6303800284ef4974001426f8bc2000a136c5f9000508ee2c3800284671614001422d8bc6000a109c58b0005083e2f28002841b1e1400142058c0a000a0ffc603000507b62ff800283bf17f400141dd8bf6000a0ebc5cf000507562e680028317062c88641c18382412c1c0903a83830ed40c59038833b412c19d904e822f0ed41e4905c80bf1d2c02f4115a5ea000a07ac00325ea0152070c0e101ea3c4c2408f1e81eb1234241918881c3457c77e834b22a1032ea698002801f000c2e783fb03aa000c007811507f60a6c20887af0f69003e001819d01ea003c1d48321019604547b380e107a20f2c9a58376822b000c07a80130289032e00183fb0b9e075400180f50026000c3da8003033a038400780f507f606f40059743022e0454208823b043665041b381c10b0a032c93141c180f608ea0cec23701c1041694880028197000c07a80cb020a01520c1d329000505369768002828b000c1fd956282631bd434040e180060fec2e780e103a904160c18104821746a400140e181c2000c08580c52351042e00180f52602000c00780f5075206f420883fb06e60f4411d400f80060fec14d81bd2a2e541420680bf018a119408597f70c9a003c2828131278e0df419581fc8217000c41f83fb23560a6c46a810b27c206f41b18d950d4a4aba098c00301ea173c0de85e10eee1cb42de40178d3a005c34b4113881646e4a24406380c63ac482683ad2079039603490ac815b22d4003941e80df52d4c8c851080bb4b2447482c6800704c402e806f0876000c185406f8262017421d813106ea13e446a806f026200bc2f384e50e7a08cc0a281dd059e0394b9a806500ce0534bc9406f80de13e405681730872037c46a802f009e0674b9881131d4d06767c28113860e0bf2037c131015a13e402783eb0e6e01bc46a8173022659fa0a6d3272dae12c498a41059d3a37340c240e1a3560382060cfc3020a3f22017c02f02621cf42728079029901261448291009256d2017c5cf005e0304026402f810201fca82951700860fd4027840b25da1614002842902f6048c1cd83950e7a4abc980802f029e3f32017cb3507d21cdc017418380f206140c185c081d31cdc07440ab815606720c4c64b25ad051eb898daa8277116403041338382007a078c1890b0e075c97a8133111209e4046839f2c16021caf695b72522034c09d8147003203c20ebc133031209e4046858725ea0e7cb0580872bda0bc4948813b028e0064b5180f1a4d203c49434133831204cc08f9542826706242c38169026606d4b0580f5306104ce0c4858725ea05a40b381af0f2e0e74175803506ce11a468481b304ee075c09981de83af00d4341873d1d824abc0ef81ff09063c6200dc7b30035068e19a844318250626098805c82fb4d8c0d641638d3a005c912413388fe062c77d412fa56a650a096d77d272103fe0be8f2c80bb0174119406f809e01ba02fc5db080646bca9940378b1601542c2805301fe46ac02f826f152200dc02a405f827a017a07fc5850b1615bc029800501fe017c2f2841309c6052c54d8a3f0806151c66e874b14ea56bc1ee81a280bf014c0028a550812176c192874b2ab65c7c00088cb119a036454d86d30fbe20941f1805f058a25b492296ad198a0dfc51f8a85029629d4ac0816281ff162c29b805315362a441368a3e818f49d400b940a817b0fc41d091b70426637c67c951e80fb01f4098807d009e02f203ec07d009e031ca2c812e818f239403e81ed018e17941dd84e307f201f4a02811505cd01f6027807d05e201f402780fe80fb01f4098813d00fb0154096807d00fe013c1d482750e7a04ca03ec07d009e068c753412d80aa)))) (q (q (ReplayFast.packedGroup 6 0xe748da90cb036e09740da4049806a01240ca8169004e058c369839d097e06dc0258280809305a40138189095606541ce86d3036e06d41b88239324646d4024419582d215a20c5c0d324e106263388027002d059e1d38166830b1cdc5804155832a0ec41a041378b92074a07fc1d5066903f611680fd06ae001408281d7030a05ec3a18fc5007a5da40a780190d82016a07ec115030a51ac0c2817b031601ac9c78742816714bc2c8400f87ca003a051c2cb055a04da01bc233004e052400283d72e86088401b827f1f523f14372814f005501ce0138055006e0c0202fc2b92c5a1d3a02cc6750eae03fc7484027804e0d54ba5805f16de01cc051817b0b960fbc2ee81bb0e96102484a991d2a56231446587cf0ff21f7c02c81e08147009c1aa82f100be0694585840900e61d2c013835505e2028ca958ae701b2037c27e8af080c710040dc405f80e60f8c02f974b02aa009c109819d06fe02cc04986950312018a059c0b301f906760ce80730cae03f20cec0270426024c34a8063073e06260c4803481fb009c1aa807305e20c642be830915a24504208971d15a608fc0b8835281675d2c03981550e960b12039c1690009018e0138213012613fa013c02700e6018c07e927102ce0a1c05940fd80e608140138169018e03f40b382b1022a186430686770cbe06b414f40c7840a164c063828881fb05a40398035022a223a013c16901fa009c0ce88b7034a4984056828f00821e7415841a580e604520cec07300c606740ea93c9060e1c64167419d83ca009e07e816900e6018c0ce8277034a00d415886190c1a19dc32f829f004e1c920d2d3fb0b2603ca07ec073034a018c0b481c1000a10d40f5803501fa0ac20f5c27727f619c40ae869b035a191c0d141c1833a06960e081a503cb01cc0b481eb27fa07920f5c1c90082117432781c38da609220d2c1c1034a0104b5a8302834b01cc0e081c9034a4dc20e0c073022a05a4447419d80e6070208bc20d0e49018e0398062816702cc08b836a80c708ec031819f022a5382059c19d2099018e031803b27ee02cc0ea81c3045207b2059c063007605a40188d37060a02ca031c1690476018c0e481eb0409018e031858d039108ee0b48031022a34dc23d88b50c1a61ac01a8305007602ca07cc1ad072901ce039823b0062084c0bd80f9010e094c93b823186ea08c2129c3a106060c1c1ba905d04a6493a07cc07b045a03e41c082f705c635f465d834b1b0e55341d640f9815222d42c980f905c607ae06383ac81f334dc079408785ea03e2039c23b0062084c03d83b503ba01cc0f582b100d6242c043925b00764dda0f5c073076a07740d0823b0062084c16c822f29ae0c0c9e48307062a01943788dfb03d50b66039821303570e84052408780d64f04485838924b60b6436588ee80e70df41da8213076e4f44052823b2e964f44109826d03560684063848f00e6021c98743b7847615a21dac1ab042608ec1da93d105624fec41a43b584260b8c1be822287430b8c0638306867f0cfc018437586ea0f1c1a5904e85ef075417b84ef2ada0e8400580070b850ece2f78edd04ca43ca118d04b04a6417210fc21f04610ebe77f834b22c10eb6265822d07720c1a009c01327210e96b9b827687474c14183407188620c44038438f808e012c13f4373b27a0c0a0b2c3070606020ca26837281c327cc91988d28107020c07093c302ca155c1c74083810605940ba823b02960e8c04086db02ca155c11d830700a90e8e04096ed148d05962c880e1278649c403d816501c2538ca70822d008e13ac22f96630c222882118d43d2676223c11882d9259e07544a943a189d258ea070d27f00c2155c00288790e9603821c6c3a907190e3e75783759d660f0c756436f871e0dd41b783c71e410e3e8c5916b085a3c521b7c3c306e90bd617a836f071d04de09b8c12803713ec00d4399841a0b8a1cac717066d0e3e2418eac871b0524754428184f204120f2c1e505010e261b184cb03aa535417b4385a3aa33c21c1c54d06710bde0658339008e117c308860d05ee14d21c0c0550476223a1bec4b728d5051601d92e1028a4cfa1bbc671059e132cb039373069d0dd68b9834b1e0d0dae83483c320b50bae3d383a8858f0b1c1758f07076a3c52175c47f07b645aa163d1811e360f1c8b842918ce2005a12ac66d002d079e03c88390696182a08dc149023506b60f3871d015658ec05240278522009c2c840ab852202ac9dc80278d56009c38e80ab0522077403d81a12c76018499d92cf0a0e3a4a055c29103ce1c74b1d82c700aa06b405581ab04aa02920d6c1e7058e0154055963b06d606b417583990e790dae01892711a6e010c97080b285d706b41cc80ab0e3a018445b95fd05d610fc95742eba08a418c2409074858f05ecb1d81e70e3a0a441638591014a11dc0bd88e0858f01ec14881dd03ce1c7435580272c76029415493990521079eb1d81e70f86005c05241e78f861b543c4888903ce0ac40b4809c83cf00cc00b963b03cd0a46b1d829104150a5e2b892a285231c743e1801683871c7410241c183820dd20d2c66d060d0266020806b095a02620d1c2cb034504ce13781a5026604aa0b4c0f108de05a200dc2cb003506be25f8062805b19140164169847605a419998ec834b07540e1920883370f84bbd41898522) (q (ReplayFast.packedGroup 6 0xe149f4411da3423e7c86b90b91f7a441c678866b295904660568041012e01a404e80e909720a2a089c373015903360568041019903a60569261008200f4066c87306e502ce122808d013902b605680b30d060dbc75c808d0d0601ec246834b22a63984066808d01d103361c185908167033479080b324ee091c77f40b3819a3c840568ce51e2a01ec08982b70c8a02ca089c0ad03aa023408940cda0ce033408c8483209104661e380ad00f6191493b81191c9602ce04683070672095405982fe8233023493b81d502270afc0ff40cd890602341d780cd01d301543cb81e6819b02b404685911cee0dbc03d8382815b0b1c0ae80ad019a03a48c5847f1e4103a61ad833b1e290336163815d015a074478d40ad815a09bc0ef81d524ed02b616780ac80a700c4029403b80866404066400b801600ec0fb40e1b0525502061c26f04660d1a025c041009615c42df4099995204dc63b4065800a009c061805501320274231846701c216440cf8285027e0194b9b810525de1c5c0d140e1813251ac061c09908c6009c116931500ca026ec9e80410749026623180990742118c04d80bb804a06ba04dd2770133118c01281c88127091403f838c80ef10441754025811a1642006c245045a009403b937303aa003425481ec801b023403d802500ee0034265822d03aa07b412280990b22535c65f94d480ef009411681d5048a496c03b806b007603a425881ec80ef01dc0068245022621c203bc24503aa0d8c012822d0ce21904a5b81ec804b0914183808d00ee0d8ca1b802480ef09141718307022a01dc38d85d880ef04541818245011a01dc006843e80ef0754474822f2791009618181d524b623a4030400d848a038403b81710019006616a845100f500360ea822d03da091407080770032047433f815b001a52d426581d509520484a6a80c280330914070867f01360d7ca5a8411045a07541b186ab1ada07b400c870f03fe009410680bb084e073c151402583aa08b40ff824501c219fc1b1802502c21e22012c24503aa08b4070809b0cfe056c0f6808d06c61aac6b680190e1e0ce41d494b523da003426594d5116e12c404984d50a664a342e981cf0df216c4166802510a2490422590131d5609ac81f401986c61b3432486110d5635b40ea925b048a038433f809b02b652d403b835f001a104404681630032002c68e81210672046406682e109ea0ea20b1c245011a0d8c3558d6d03aa496c070867f02b6003403b84cb2e6a048429683388243048433e8fe504d61b3a0adc377297252f4320836281370914070809b26e6091404d80e10cfe0d8c32094b70229026e122800d264207540708077023a496c01d808d022a12c404d411d895a13b2074c08d01350036070800d02250386181944d060d033e243811c80bb249c44f8704802b050c008d2af11c63eb2003cbd10022001c654840b0625001e01880550726001c81b4011802200c402a820d195200545dc807f0636001c1c9868700623b6486f908b03e2040a00ac0310b3d004656b803100aa0044aa58af3002a5f64563401595ae2bfc1c3807f2d1e1f6c3e482050ade1d040cc40118062015457f8387041a32a40748007863601fc75382450df2001c0bd93270daa4a1c032981f0f66304a003c24501c21be40ad8425002a46d41f9824502f6001c02e88e93036040c1b292a6800f05ec12292872e6a004400380cf07ae0b8200ac17b0df2607c01f806500d219340b181f12f8a0894982801482c71d3416b928682b7111c070c31b048a05ec37c83a9065e0bb449a809d02b60a9c76593fd097612cc87580e1051a4bbca768fe482b70bb449a831b048a05ec37c86d51826056c9939109280623e47ad415b98261be436a824502f60ea403f831b02b64c9c3438f57220602dc15782272ea63f920adc6871dc104a6a8782ca82070fcc0f4405989a20604081805882270d8c6df8276818722dc18182ef060d024e1d98fec811b00c40138789007b0b8c0138205042600cc8334031873a027c1ce8031042605a4136807b011a024c061803d0342094a01ec02702d200c4109839d04da01ec0468093018600f408983a32535044e0b4803104260e74136807b011a024c061817d0461030e10f88b710560bda049c08d006209b401e821302d2009c04781a13036024c15884cb04ee19dc6a340938062084c0d5808d82d20014018839d0426009c0bd8033011a023c0d08093046a058c0524093a0564fec1bd888320b9023e04382910151023616f837d070208c201ec031007a0b840d48414807b5124018821302d20234047839d007a10341de829902c9023e1ce808d006257fc90a823703421ac2046c40d0062084c01380170d3a09543399207242900f64f380270062084c01980d30eca3ce2018c115006208b401e4049a24a1b448c3403182d200c4c9180d2807b06240b4804902ce027c0028031004e024c046808f007e00f434e81ad059606c4089862d057a32a418d80c2822705a402481670252102ca2483bd2b39024e0b4804902ce027c0028093035a51bc08984351e75044e0b480310ec9024e024809302b606540248167004e46d439e8f63270e5904089419582d200c4c91876482b705a402481670da61834049840b02b6044c2fb978f325506260b4804902ce01049fe81ed04f24bac0e140498092) (ReplayFast.packedGroup 6 0x16401a80090de208b401380550092007435194e08093121c2bd97ef00090076004978f004e015402c8039003a0814106804908de11dc02f82b500cd017e01383a904ea449c776834b22350126004978f004e015401c8059040a083402f80ed00ce0ad413a804880cf00d4a0b8eb11e7641a47f782650579012601383a900923bb40808f6080bf0024378828880b3009c04e8039003a12b4035973504ee0154102820d08de001400493d700be069c2bd874b2201007600486f1004e007201cc0090de20d1401380390966027201cc20526e6083401c81a7036500e601382050e3a4dcc1b1805508de00142bd8119004e01540d1948d027215c402c4019840a002437880190ce20d1200cc0090de2009c00c867b003b07242888639013900660048019048204c200cc20d0032183430c822d00121bc4013867f08e211d423c809d00f600d41448503019a61b403b824880334924004c00900fa083c013801906420c5c106809f081e034c02a8d17040a386c09795ed02861cf401292710976519c2a7834d11c50066013801d003201541968008803b00745d680090032019c00e803917821fc48d6806e807300640408027013a00e200ec0190586009c03f801d013a080a00ec39300fe019c1618075054a207441087cf23861fdc00e97c71b5647a4b1591db016202d409181250e6a1d74138827303e6080410887e30f2208ac5f5859d18510076033807500120064152881f0f9219540a5801d19e6001203ac06700ea23143e7800d06da320a03ac009003230d4037c4072ab600140ba801c80db5bdc6538c1880cf002403382c3250a0d0a033c00900fa2c3200ec46f08aa0a5200cc00900fa007400c8b0c803b00645e080270166006400482c300fa01fc61a840707de003464186211a96051c3e68489237608cc442401980320f8400482c3003a0e44210881d0f9e352c033806f07fe01b2037c019003a0e44161842107c220743e78d4b00ce0034623406d8ade0e44210881f0f925b7c091807f07c220743e78d4b10421fdc03e85cb1b5602bc00687410eca33cc30b8005040208cc0f14067975a2f441ff82e6803b009c532802701650066004807d004e006402a800d146500661618019000a08cc01380810321006600c800900fa009c51f401985864a12004c009022a002408986cb03aa561c11684cb2792351c03686ed00320324033801d004a08c423b854d02650076004822d05c60034106807304660074002406d8dda1c6c9b884b5059d0026004820d088e044a004c113004e019c02a806d00de024c1fb8009017601d40568243017d024e0498214817f01bc036802700aa044c033843f003a0854002823307fa02a2056c22d0e361a9c0ff8d13279e01a6257806880eb34dc938406f80da0024013811300ce08b40de81d70216217417480c5017e1c6c38c92b300de0ea41f281350bae018411884610466184429a85bd0a0a3a4a037c00905d21c6438d8113021602fc0eb885d07f601b4013806700de0f942eb806129ba10dc164406f80ce009c1688e9280db002403382050e36044c01a82db0012019c01382050e360724a5a80552fde001421f801c8013009c03380ad00da0ca408283450512075c004981d028201d2036c13b015a009c02a8233000a01b400ecbc108060b0c00e82c11be901b6033806d0176098c21f406d822602b42578511001204fc97083fb045a4c3c03680bb00de08cc09d801d000a15bc0138055029e0304090413b815a083408b830f095e0cda056c0ad027602ec089822d040a1a6c0d6864705960cc46a340ad8276044c0338025029222442a6855500f602b40ee86e90c363a4a0a4c0bb02764dc403380868277044c033813b0152020c08b802700aa1e5c1fe85ea8277019c01a845b00120a2205dc0670c1a1bb40a480bb027611d4012826882931bb43068067190e201c0048460817708b433786710a1a144498785b300120564a0f80ba826f1bb430c820d022e1c8c34682b905ba0eb2089c113073204da09fc06724e104de033811305f6062a089c067022649c44e28e92823b09d40e64119829a034a089cba701ca00741f1977b05ca206a072c00d1781008e116962d0c82008ca5b91a6814f1cf413a90e51db201fc9574067804e0274b98822d022612c498a811d00ce029c002805500f2144419e84d30dda039408c97e3264e04dc0a7805a826f0fec2b7812116663f0a090c005004e015420485dd024200142ee81e10fb61f240c9819702460524ab8939306f1048602a837f047904660138118823b009cb98809d022612c411693cf041a07fa089c02702260274239973502335cc49434113804e5cc413e4067804e5d0c04e8067044202542378151046623fa053c2332f2501d603a8250808f16e42dd85b32526635402380a681ff18ec04b408b808e1b8a00fc0910116007a074c409042d03362b8817904f20932059c00d00a901a6448803d811a0d44056803d1fa20814111820700d64cc49c8903702fe3ec201ec03d01d202b40598041013a21cc04b993d00d204641438113023a03fc066812081ff1e5c07f939e819b02b44398295000a019429d80cd0065044e056804110e6193c089845c824345ac8b9833b22e1047608e90b11f6a43347cc917522e60484877411d823a0f0c7ce8fbb21a6464c7f690fb0243))) (q (ReplayFast.packedGroup 6 0x11e000830a80130024159403b80122b7a01bc00917b500ae046895a804f002434e401b80620132007c06b2e6d000601d802b001e006c01380052d2e1d2c000805b027a1bec62e83690d7d009e116802b03ae0bf40ff8027006e0c8c02380d91d26002c04b806b31de0292023c01b001e093c01d80810056009c7578f89001664f201bc02b03ae00da01dc22d0056075c0f6802700aa01cc01b85908057009c007801b1536003c00d8b0d045a003c00d8009004e00ec180802b07ba0e5c06986511e6a3cec0c3818d090e063c79580471d16024406b403b8b96003c00d8009004e00ac1cb83250076048c30e8c032dc2574c9b696b90e6a1f3464186ab2ae2096c1dd82192a1201c402d403b808e009c007801b005600241cb96e51a9e0f74355803b180602dc9b68f3519061d7c27d93631e79011e007801b004e00ac00483970b960fbc30e8fa92dca1cd412d82190eaa300c35480b700b60c44793402b82861b9439e87c11f59006e1938008801f08b4013800f00aa01cc0ea8301006e0092007c22d004e1964015873d009207b417e80810036050c009800f1d6a3abc0258737091231b200dc65900920bf4040802b0e7a57b400d885d04fe011c2b682670e6e25b4b4a8c6d00ae30a2023c2fd004e011c75a401b8cb2012417e802b0e7a006c0c290631f5a122401b87408093006c015873d0cb2168c0eb81d5030a0e4458e90632066421c24481dd02ad011e01b9808807f099c75a4037845a0bf402881ec805700241cb8659072240dc01581d503ba047c816803704c203f434f85610fa900ae116802b00120e5c1c88659004e07b417e80811d5204b430e80472fe900ae116839107c619640eb829d03da0bf4091856f0102100c590401b845a0f8400d8073005608cc2ea402b845a006c03983e10baa08b4180801b00e60e440e284172bda00fc01584011a66035201fc33302ae40b200dc22d038a009c024801b03da0c0408f80550286121c7d5817720b5006e0e2802700b201541c8803f00be006c03588d680370164024805f06fa009c0e2878d025a01541c8803f0aae155400d902b1f521b9ca21817680374cc4943801b0a1202ac392405f809257b41f0802700b201541c8856f010200ac0e280091d5e3aa424483970e8207ba01fc03f046249dc043403f80be0024013878d06fa64f4052803f01f20a1c051405f867a134c94397e31d2501660248051abda012c116802704a60c0c9dd86f12e59012e0ea807b004e153409585d702e101260028435004a08b40328301209a031c447820a808f020403d802701a61c7c0ea8cbb02561534129400f8462003c0434045871616b42bd814f0756055201cd7c707d20cbc39e8b1d030a2ca41c585230d665dbc45d87a32aae2b641cd88890daa44d201bc695001100d63998005046601b2016d6970009008e0128114803b04541198252803308cc18380610cda132c1a7806105ba005a007c38f0059002600780390112002411697990de24eec0ea8019003a057c154401d8012003cb58800d004e011c532400f80121bc400e800f08224942007c009003a0a6c086802700aa006407380ed00460d7400780350e3a5b6c049403580120064378822d069207fa007c00903ae003a011c00901da039c00e86e9021a5b0c013805500321bc439293d703ba1b24011800f0012009c0b783f70125008e004829b004e0154ba1938b012a5a4c0a281f7075200da00ec02700aa00642b78009006a0364077804506fe007403c809d04660014070805a803b002400c86f1003a045c0138045075200d4077802300aa01240258005087e0d9c141404b846602a4041807b0462047c3cb82d28093034c013804900a9011601180d3008a49c2024c2bd008e3cf479c8e8b04660d2a023c0052d2e016a022c019004e015400486f1003a045c01a80ef0046034c01b80ed303e4e2c1ac934f0e4100de0138093006e0272011c009006a03b407386f1003a045c013804500460ad413f938b004e047402a4023808a075c0de8009006a039c07786f1003a045c0138055003223a497d980d2d3e018401198d504b20144c59404583ae002401a80ed01ce1bc400e8117004e0f941d4403580121bc400c80270a2200d4258809c806b002400c9249004e1bc428885d7045a144c269801d022e0154079969f01a60344023829d0047046c01185ea803b009c00c80090de20d7400e93db08220be415080d301e5007600c80090de2039c076801d006a01140348336808b069c013835d00aa077493880a707ca034a01ac01d001203b4073802700320d7437883a9006a07741f2818a806b08b40ff8337095e047c2c94023846615c200ec20d00121bc43918019026e008a00cc00924920814106801900121bc4013801d053600d471b981f012a5cd4b4982cb07521c740fc869f0e5603da01ac01d0072081401a80450b1206b2022c0350012007437893d7068a0814106800900721ba4378815f004e0154125801926e611bc34d80452bde0ea201cc0090de208b4a2886cb009100d600e820500121bc411680350e3a00e4024c36326e64eea01cc205003a00d438e8005004e01542bd8039003a05cc0044039840a0834004801d0dd24acc013805504960a6c3788289205a5b6c1d4403580121bc401394510e4200d402a81050096499200ec1150072) (q (ReplayFast.packedGroup 6 0x6002840b001a0b84001800f1186606caf6816b2e7e004c00080150f8a009493896a10116034c0088007052612bc00440158002001400780130e7a606c00682e1000605ec1cd8365002a000c98d92708003004c002800f0816606c0df800d05c20fcc444842906ca0d8400b821b28e20f6415d82770001005e39e8005001a0b84001817b002b017400a40078726001a008c73d000a00341709033030a02247d491ef024d001e39e8005001a0b8400840018002001a007c00b00b5003600291b5000a0034017800b001e000c39e803e801f003c009d1b50009003e002804f001b05ec0a140038016016c0078003000a013c000800c801f003400288c3009e05ecb6b88e90082001413b8000801b0014461817b001a003c04e96d711d2027a007c00d00070014c0d88c302d6003c08a801f096e000a007c17b001d00360068005081e46dc00680051186013c1828889000a013c03f8016801b0014461804f060a103cb9f981b02f624fcc0f800d00fe004c00bc08303963cfa009c00502f6606c49f840f2e7e607c332400d800a1994003c005009e01cc0038153160100261b19647060d001602b8005001200341c88b1d00ee511c8f29722801b0014586800983ae0122002c00900260e44b91881f0f92019c0028059019d0016033801307c2001406185d4800b002c009800907225c8c40e87cf2a4e206c8dd831d07c200342e597c71b5647a4057812300b631b46798403000a185c01a80ad043a07ea009c00902a6320c00680e52f8e0f7462e400d801a004c02b807f038a034c05b80b100ca3cfa009cc03001b0fbc00483912e4620743e78d4b23de0824609400980fa0e44004969b00f1002600497c700e500261c883ef07ba002401b8421103a1f3c6a5800d00d1002e010800b00265a5c0eb82fd0009004e010801b00ce0cfc1a8400b80420cfc005805503ae0074011400b80761214010833f03b602040058537029e3abc14b8fc8801700ec2438033002e19cc05380a3060e009c1228081090a008401489d50026002a014c0a72095004e19f82e105563a940099004804300f401680e9007a00ec01481db0102010c0198027014e028c00b83070ce600840158eb880430204242817b00c2021c04b800111b600e40a18aef00425cb474b40438066029c586827b063a5dd201ec03b007a05a402a80e9016600ca01ec0290076014c002808d14760c7439c403b805200f404a833f0086001401d806d01be5c7a01dc0310086001419f806f323a45044668073104a215c220803a808703a4078403d805201dc02181d700160bf4016400b810201140058067007901160338eb880870aac17080430246075c02f802f037a05ec20591b528c601cc1bf8737008a066400287c705fa163c8e1807b06725ffc034403385e6121482e402980d6071402380290066009408a80288067045403d84cb03aa11ac04680330096094c053847729aa01c465d8d7d0116599a019c1d50e3e4f241178276805307140698033005200c402a808100c602e405b85df00d202841798be903b201d2014c029010a069c04783e10b3602d2047c1c501a6023a014c1c501a600a4047c65100c700cc79c4029881200cc0dd83e1016a066c04d91bf237607d440e882100d2304cb3596ad2b364b7c3e787b70f4602dc0e380db01ba044436e86df0e8e043c08380290831011e03581c5011e011c02b80d2808f023c0238005011e024404780cb07de071404980630ca2320c2918f38812701a405c80931e7d018e18e80628123015c03f408f812203a4029406b863e01ac047803100aa0246074802c811f0c7c05d808f1906148c0339066811f0c7c05d807c80d70c7c0358487011d01ae18f806b011f023402a4075804e0274759406b817601ac03a806b0176054c6414075810201ec0198069011e0db405c87d10f6e04243a680df23da01d2047c091013101ae018805507e607140359261011e1e34054408f810200cc757406b809600c40e2809d0f1a023c052806b01fe06b4215408f811e02aa05dc41700ce02d48df91bb2d5a59acc8e814b01b200140a8803c816b1f3440d952723e601a2038c303022a012c07980fb09e60bcc0388388813f114c13b402b8056027a059c0a7074101c665d8081012901960328070816301a46008b0b01c65ae204dc4032d9d01c603486bd00e1003e04d8873001d026e18180eb013502b60b68531281d00e63598740801f003c13b4001800200e202ec00100b9026600080988157000408140a9800204a2053c0010521028e0008254802f000400b4097800202f2019c001006502560008ab881270004c984091800217ca047c00104bd02260008704810f0004113408580021852041c0010abd01fe00086d480fb000464740798002307a03bc001165101d60008c3a80e7000463b407180023022037c001162501b60008afa80d30004654406780021e22032c6b7085d002e19f800b254501860d6905e8027000404e8013017a602200ec2fd00f606f4265811529aa572402b82e11726007202fc56f020901660a5803c80af07540244051b03606fc12b807b03aa132c2a98114803308b402884cb03aa021404681fd07a60ce4a6a852f060e0f3c727845701921c7c00c4051845a132c0ea8085037a1ae407695c8809b394ca6a404b8002023a024c0010655) (ReplayFast.packedGroup 2 0x8d0006000402a400383aa060c03380010062014c02a80510002002c0298003046600c404a807b000a0bcc2428055003202cc525830d21e500160008031012a014c001823305e6121402a81d50606132c059807b0099000e000803101e9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38741 : (runProg 6 (evenMask 217) (s38741,get4 s38741 0) p38741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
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
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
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
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h42 h60 h62 h63 h64 h80 h88 h91 h103 h104 h106 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38741 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3534,(R (R Z7413 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z883,(R (R Z4564 u42 42) u106 106),Z883,Z883⟩,⟨(R u29 Z1556 29),Z5455,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2484 u80 80),(R Z6488 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u8 Z159 8),Z3793,(R (R Z7484 u16 16) u80 80),(R u8 Z159 8)⟩,⟨Z1029,Z4969,Z1029,Z1029⟩,⟨Z1820,Z5712,Z1820,Z1820⟩,⟨Z2626,Z6696,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z366 8),Z4099,(R Z7671 u88 88),(R u8 Z366 8)⟩,⟨Z1203,(R (R Z5120 u42 42) u106 106),Z1203,Z1203⟩,⟨(R Z1976 u104 104),(R Z6072 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2846,(R Z6848 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z569,(R (R Z4286 u42 42) u106 106),(R (R Z7802 u64 64) u104 104),Z569⟩,⟨Z1424,(R (R Z5278 u42 42) u106 106),Z1424,Z1424⟩,⟨(R u60 Z2261 60),(R (R Z6321 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7068 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z32 65)⟩,⟨Z930,(R (R Z4652 u42 42) u106 106),Z930,Z930⟩,⟨(R (R Z1631 u16 16) u64 64),Z5494,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6538 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R Z7509 u88 88),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),Z5008,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,(R (R Z5769 u42 42) u106 106),Z1836,Z1836⟩,⟨(R u49 Z2682 49),(R Z6771 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,Z4140,(R Z7708 u104 104),Z455⟩,⟨(R u29 Z1261 29),Z5160,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u8 Z2045 8),(R Z6124 u88 88),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6873 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z600,(R (R Z4342 u42 42) u106 106),(R Z7841 u64 64),Z600⟩,⟨Z1450,Z5322,Z1450,Z1450⟩,⟨(R u109 Z2313 109),Z6350,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3333,(R (R Z7173 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R (R Z7448 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u91 Z980 91),Z4915,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5545,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z6580,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z282,Z3880,(R Z7572 u88 88),Z282⟩,⟨Z1138,Z5058,Z1138,Z1138⟩,⟨(R Z1867 u104 104),Z5976,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2763,Z6799,Z2763,Z2763⟩⟩,⟨⟨(R Z507 u106 106),Z4175,Z7735,(R Z507 u106 106)⟩,⟨Z1330,Z5208,Z1330,Z1330⟩,⟨Z2209,Z6180,Z2209,Z2209⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z6943 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4388,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z5366 u42 42) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),(R Z6400 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3424,(R Z7292 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u1 Z103 1)⟩,⟨Z1003,Z4941,Z1003,Z1003⟩,⟨(R Z1763 u106 106),Z5603,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2586 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z317,Z4067,(R Z7638 u88 88),Z317⟩,⟨Z1169,Z5088,Z1169,Z1169⟩,⟨Z1946,Z6020,Z1946,Z1946⟩,⟨(R u63 Z2796 63),(R Z6823 u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4226 u42 42) u106 106),(R Z7758 u64 64),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z5238,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2235,(R (R Z6296 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u60 Z3068 60),Z6985,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4516,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),Z5408,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),Z6444,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3467,(R Z7387 u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,(R (R Z7419 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z904,Z4575,Z904,Z904⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5460,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2495 49),Z6500,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z176,Z3813,(R (R (R Z7488 u16 16) u64 64) u80 80),Z176⟩,⟨(R Z1036 u88 88),Z4974,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1824,Z5721,Z1824,Z1824⟩,⟨(R u60 Z2648 60),Z6715,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4108,(R (R Z7681 u64 64) u88 88),(R (R u8 Z375 8) u16 16)⟩,⟨(R u8 Z1209 8),Z5138,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u103 Z2022 103),Z6084,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2853,(R Z6856 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z579,Z4314,(R Z7806 u104 104),Z579⟩,⟨(R u60 Z1428 60),(R (R Z5293 u42 42) u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2277,(R (R Z6328 u16 16) u80 80),Z2277,Z2277⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z7074 u16 16) u80 80) u104 104),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R (R Z7435 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z936,(R (R Z4660 u42 42) u106 106),Z936,Z936⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5514 u42 42) u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z6546,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,Z7519,(R u65 Z232 65)⟩,⟨Z1107,Z5016,Z1107,Z1107⟩,⟨Z1846,(R (R Z5798 u42 42) u106 106),Z1846,Z1846⟩,⟨Z2731,(R (R Z6782 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z476,Z4151,Z7715,Z476⟩,⟨(R u93 Z1287 93),(R (R Z5174 u42 42) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2050 8),Z6134,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u49 Z2895 49),Z6910,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z607,Z4346,Z607,Z607⟩,⟨(R Z1465 u124 124),Z5330,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2317 109),Z6360,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3351,(R (R Z7191 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨Z991,Z4922,Z991,Z991⟩,⟨(R Z1734 u42 42),Z5553,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2553 113),Z6596,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z292,Z3884,(R Z7589 u104 104),Z292⟩,⟨(R Z1143 u88 88),(R (R Z5066 u42 42) u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1894 u39 39),(R Z5984 u88 88),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2773,(R Z6805 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R Z511 u106 106),Z4194,(R Z7742 u104 104),(R Z511 u106 106)⟩,⟨Z1345,Z5213,Z1345,Z1345⟩,⟨Z2214,Z6196,Z2214,Z2214⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6948,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z694 u16 16),Z4426,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1491 93),Z5373,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z6410,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3434,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R (R Z7468 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1007,Z4947,Z1007,Z1007⟩,⟨(R Z1788 u39 39),Z5612,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2590 49),Z6640,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z343,Z4072,(R Z7645 u88 88),Z343⟩,⟨Z1186,Z5096,Z1186,Z1186⟩,⟨Z1956,Z6034,Z1956,Z1956⟩,⟨(R u103 Z2816 103),Z6829,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u91 Z548 91),Z4232,(R Z7773 u104 104),(R u91 Z548 91)⟩,⟨(R u91 Z1396 91),Z5243,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2239,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2239,Z2239⟩,⟨(R (R u60 Z3077 60) u64 64),Z6992,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4526 u42 42) u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5422,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2421 109),(R Z6456 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3495,(R (R Z7401 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3569,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z24 65)⟩,⟨Z908,(R (R Z4596 u42 42) u106 106),Z908,Z908⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5469,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2508 113),Z6512,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z183,Z3820,Z7495,Z183⟩,⟨(R Z1040 u88 88),(R (R Z4984 u42 42) u106 106),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1828,Z5738,Z1828,Z1828⟩,⟨Z2667,Z6724,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z408 1),Z4126,Z7690,(R u1 Z408 1)⟩,⟨Z1214,Z5143,Z1214,Z1214⟩,⟨(R (R u103 Z2026 103) u104 104),Z6096,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2864 u64 64),(R Z6860 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4326,(R Z7812 u104 104),(R Z586 u16 16)⟩,⟨(R u60 Z1432 60),Z5303,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6336 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3317,(R (R Z7080 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R (R Z7439 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z959,Z4904,Z959,Z959⟩,⟨(R (R Z1657 u80 80) u88 88),Z5532,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z6560,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3868,(R Z7538 u64 64),(R u8 Z249 8)⟩,⟨Z1116,Z5024,Z1116,Z1116⟩,⟨Z1853,(R (R Z5839 u42 42) u106 106),Z1853,Z1853⟩,⟨Z2747,(R (R Z6786 u16 16) u80 80),Z2747,Z2747⟩⟩,⟨⟨Z486,Z4156,Z7721,Z486⟩,⟨Z1309,Z5193,Z1309,Z1309⟩,⟨(R u109 Z2122 109),Z6146,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4354,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1473 29),Z5335,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),Z6368,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3392,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,(R (R Z7456 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z995,Z4927,Z995,Z995⟩,⟨Z1750,(R (R Z5567 u42 42) u106 106),Z1750,Z1750⟩,⟨(R u113 Z2557 113),(R Z6604 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4052,(R Z7609 u104 104),(R Z296 u72 72)⟩,⟨(R Z1147 u88 88),Z5074,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5996,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2782 u126 126),Z6811,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z534,Z4210,(R Z7746 u104 104),Z534⟩,⟨Z1353,Z5224,Z1353,Z1353⟩,⟨Z2220,Z6216,Z2220,Z2220⟩,⟨(R u60 Z3054 60),(R Z6971 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4442 u42 42) u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5383 u42 42) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2364 109),(R Z6418 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3455,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R (R Z7474 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1014,Z4955,Z1014,Z1014⟩,⟨(R u103 Z1797 103),Z5621,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2604 113),Z6660,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4085,(R (R Z7660 u88 88) u104 104),(R Z347 u72 72)⟩,⟨Z1194,Z5104,Z1194,Z1194⟩,⟨Z1968,Z6046,Z1968,Z1968⟩,⟨(R u103 Z2823 103),Z6834,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u91 Z555 91),Z4256,(R Z7781 u64 64),(R u91 Z555 91)⟩,⟨(R u91 Z1406 91),Z5262,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2247,(R (R Z6309 u16 16) u80 80),Z2247,Z2247⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7003,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4534,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z5427,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6464 u88 88) u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3505,(R (R Z7405 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z28 65)⟩,⟨Z923,Z4603,Z923,Z923⟩,⟨(R Z1627 u16 16),Z5477,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2512 113),Z6528,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3825,(R Z7501 u88 88),(R Z190 u72 72)⟩,⟨Z1065,Z5003,Z1065,Z1065⟩,⟨Z1832,Z5755,Z1832,Z1832⟩,⟨(R Z2676 u124 124),(R Z6752 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4135,Z7698,(R u65 Z441 65)⟩,⟨(R u8 Z1218 8),Z5151,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2041,Z6116,Z2041,Z2041⟩,⟨Z2868,Z6866,Z2868,Z2868⟩⟩,⟨⟨(R Z591 u16 16),Z4332,(R Z7822 u64 64),(R Z591 u16 16)⟩,⟨(R u91 Z1442 91),Z5317,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u45 Z2298 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3323,(R Z7144 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R (R Z7444 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z968,Z4908,Z968,Z968⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5537,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6572 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3876,(R Z7556 u64 64),(R u8 Z262 8)⟩,⟨Z1121,(R (R Z5038 u42 42) u106 106),Z1121,Z1121⟩,⟨Z1860,Z5968,Z1860,Z1860⟩,⟨(R u62 Z2751 62),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z497,Z4165,(R Z7731 u64 64),Z497⟩,⟨Z1322,Z5198,Z1322,Z1322⟩,⟨Z2197,Z6164,Z2197,Z2197⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4378,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5343,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2325 109),Z6388,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3399,(R Z7269 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z999,Z4932,Z999,Z999⟩,⟨(R Z1759 u106 106),Z5577,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2576 49),(R Z6614 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z4058,(R Z7631 u64 64),Z300⟩,⟨Z1154,(R (R Z5081 u42 42) u106 106),Z1154,Z1154⟩,⟨Z1937,Z6006,Z1937,Z1937⟩,⟨(R Z2786 u126 126),(R Z6818 u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z539,Z4218,Z7750,Z539⟩,⟨Z1357,Z5229,Z1357,Z1357⟩,⟨Z2225,Z6256,Z2225,Z2225⟩,⟨(R u60 Z3061 60),(R Z6979 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z722,Z4450,Z722,Z722⟩,⟨(R u93 Z1499 93),(R (R Z5398 u42 42) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),Z6428,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3462,(R Z7345 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3767,(R (R (R Z7478 u16 16) u64 64) u80 80),Z141⟩,⟨Z1019,Z4961,Z1019,Z1019⟩,⟨(R u103 Z1810 103),Z5638,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2614 113),(R Z6672 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4094 u42 42) u106 106),(R (R Z7665 u88 88) u104 104),(R u8 Z359 8)⟩,⟨(R Z1198 u88 88),Z5110,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1972 u104 104),Z6058,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2840,Z6842,Z2840,Z2840⟩⟩,⟨⟨Z560,Z4270,(R Z7798 u104 104),Z560⟩,⟨(R u91 Z1410 91),(R (R Z5270 u42 42) u106 106),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2251,(R (R Z6314 u16 16) u80 80),Z2251,Z2251⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7016,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4553,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5436 u42 42) u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2467,(R Z6476 u88 88),Z2467,Z2467⟩,⟨Z3525,(R (R Z7409 u16 16) u80 80),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3536,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u1 Z9 1)⟩,⟨Z894,Z4568,Z894,Z894⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5457 u42 42) u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6490 u64 64) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u8 Z160 8),Z3794,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u8 Z160 8)⟩,⟨Z1030,Z4970,Z1030,Z1030⟩,⟨Z1821,(R (R Z5718 u42 42) u106 106),Z1821,Z1821⟩,⟨Z2628,Z6704,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z369 8),Z4100,(R Z7673 u88 88),(R u8 Z369 8)⟩,⟨(R u8 Z1204 8),Z5121,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 Z2016 103),Z6074,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2847,Z6849,Z2847,Z2847⟩⟩,⟨⟨Z573,(R (R Z4288 u42 42) u106 106),(R Z7803 u104 104),Z573⟩,⟨Z1425,Z5279,Z1425,Z1425⟩,⟨(R u60 Z2262 60),(R (R Z6322 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7069 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z34 65)⟩,⟨Z932,(R (R Z4655 u42 42) u106 106),Z932,Z932⟩,⟨(R (R Z1632 u16 16) u64 64),Z5495,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R Z6540 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3854,(R (R Z7511 u64 64) u88 88),(R u1 Z200 1)⟩,⟨(R u93 Z1083 93),Z5012,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,(R (R Z5770 u42 42) u106 106),Z1837,Z1837⟩,⟨(R u49 Z2688 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z459,Z4146,(R Z7709 u104 104),Z459⟩,⟨(R Z1278 u27 27),Z5161,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u8 Z2046 8),Z6128,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6886 u16 16) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z601,(R (R Z4343 u42 42) u106 106),(R Z7842 u64 64),Z601⟩,⟨Z1451,Z5323,Z1451,Z1451⟩,⟨(R u109 Z2314 109),Z6352,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3335,(R Z7176 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R (R Z7449 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z985,Z4916,Z985,Z985⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5546,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z6584,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z283,Z3881,(R Z7575 u88 88),Z283⟩,⟨Z1139,Z5060,Z1139,Z1139⟩,⟨(R Z1869 u104 104),Z5978,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2764,Z6800,Z2764,Z2764⟩⟩,⟨⟨(R Z508 u106 106),Z4176,Z7738,(R Z508 u106 106)⟩,⟨Z1335,Z5209,Z1335,Z1335⟩,⟨Z2210,Z6184,Z2210,Z2210⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z6944 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4402,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),Z5367,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6402 u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3427,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u1 Z104 1)⟩,⟨Z1004,Z4942,Z1004,Z1004⟩,⟨Z1765,Z5604,Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z340,Z4068,(R Z7639 u88 88),Z340⟩,⟨Z1170,Z5091,Z1170,Z1170⟩,⟨Z1947,Z6024,Z1947,Z1947⟩,⟨(R u63 Z2802 63),(R Z6824 u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z545,(R (R Z4227 u42 42) u106 106),(R Z7769 u104 104),Z545⟩,⟨(R u91 Z1391 91),(R (R Z5240 u42 42) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2236,(R (R Z6298 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u60 Z3072 60),Z6986,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4517,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5418,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6448 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3488,(R (R Z7398 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3561,(R (R Z7420 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z905,Z4576,Z905,Z905⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5464,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2505 49),(R Z6502 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z177,Z3816,(R Z7489 u88 88),Z177⟩,⟨(R Z1037 u88 88),Z4975,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1825,(R (R Z5732 u42 42) u106 106),Z1825,Z1825⟩,⟨Z2651,(R (R Z6716 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4122,(R (R Z7686 u64 64) u88 88),(R (R u8 Z377 8) u16 16)⟩,⟨Z1210,Z5139,Z1210,Z1210⟩,⟨(R u103 Z2023 103),Z6088,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2856,(R Z6857 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z580,Z4316,(R (R Z7807 u64 64) u104 104),Z580⟩,⟨(R u60 Z1429 60),(R (R Z5294 u42 42) u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2286,(R (R Z6330 u16 16) u80 80),Z2286,Z2286⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7076 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u1 Z38 1)⟩,⟨Z942,Z4673,Z942,Z942⟩,⟨(R Z1654 u88 88),Z5515,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2522,Z6548,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3861,Z7522,(R u65 Z233 65)⟩,⟨Z1108,Z5017,Z1108,Z1108⟩,⟨Z1847,Z5802,Z1847,Z1847⟩,⟨Z2734,(R (R Z6783 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z480,Z4152,Z7716,Z480⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5178,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R Z2051 u39 39),(R Z6138 u104 104),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u113 Z2921 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z611,Z4349,Z611,Z611⟩,⟨(R u29 Z1468 29),Z5331,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z6362,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3352,(R (R Z7195 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u65 Z70 65)⟩,⟨Z992,Z4923,Z992,Z992⟩,⟨Z1735,Z5554,Z1735,Z1735⟩,⟨(R u113 Z2554 113),(R Z6598 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z293,Z3885,Z7590,Z293⟩,⟨(R Z1144 u88 88),Z5067,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5988,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2776,(R Z6806 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z512,Z4196,(R Z7743 u104 104),Z512⟩,⟨Z1347,(R (R Z5215 u42 42) u106 106),Z1347,Z1347⟩,⟨Z2215,(R Z6202 u104 104),Z2215,Z2215⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6952,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z695 u16 16),Z4429,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5375 u42 42) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6412,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3437,(R (R Z7300 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R (R Z7471 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1008,Z4948,Z1008,Z1008⟩,⟨Z1789,Z5613,Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z6644,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4078,(R (R Z7651 u64 64) u88 88),(R u103 Z344 103)⟩,⟨Z1187,Z5097,Z1187,Z1187⟩,⟨Z1957,Z6036,Z1957,Z1957⟩,⟨Z2817,(R Z6831 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u91 Z550 91),Z4238,(R (R Z7775 u64 64) u104 104),(R u91 Z550 91)⟩,⟨(R u91 Z1401 91),Z5258,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2240,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2240,Z2240⟩,⟨(R (R u60 Z3078 60) u64 64),Z6994,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4527 u42 42) u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5424 u42 42) u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6458 u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3496,(R (R Z7402 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z25 65)⟩,⟨Z920,Z4597,Z920,Z920⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5474 u42 42) u106 106),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2509 113),Z6516,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z187,Z3821,Z7497,Z187⟩,⟨(R Z1041 u88 88),Z4986,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1829,Z5739,Z1829,Z1829⟩,⟨Z2670,(R (R Z6733 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z414 1),Z4130,Z7691,(R u1 Z414 1)⟩,⟨(R u8 Z1215 8),Z5144,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6110 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2865 u64 64),(R Z6861 u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4328,(R (R Z7816 u64 64) u104 104),(R Z587 u16 16)⟩,⟨(R u60 Z1433 60),Z5313,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2293 u124 124),(R (R Z6338 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3318,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R (R Z7441 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z960 u27 27),Z4905,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5533,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),Z6564,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z255,Z3873,Z7546,Z255⟩,⟨Z1117,Z5025,Z1117,Z1117⟩,⟨Z1854,(R (R Z5843 u42 42) u106 106),Z1854,Z1854⟩,⟨(R u62 Z2748 62),(R (R Z6787 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z488,(R (R Z4162 u42 42) u106 106),(R Z7722 u64 64),Z488⟩,⟨Z1310,Z5194,Z1310,Z1310⟩,⟨(R u109 Z2128 109),Z6148,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2939 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z615,Z4356,Z615,Z615⟩,⟨(R u29 Z1474 29),Z5336,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z6378,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3393,(R Z7231 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3691,(R (R Z7457 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z996,Z4928,Z996,Z996⟩,⟨Z1751,(R (R Z5568 u42 42) u106 106),Z1751,Z1751⟩,⟨(R u113 Z2558 113),(R Z6606 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4054,(R (R Z7611 u64 64) u104 104),(R Z297 u72 72)⟩,⟨Z1148,Z5075,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5998 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2783,Z6812,Z2783,Z2783⟩⟩,⟨⟨(R Z535 u27 27),Z4211,(R (R Z7747 u64 64) u104 104),(R Z535 u27 27)⟩,⟨Z1354,Z5225,Z1354,Z1354⟩,⟨Z2222,Z6224,Z2222,Z2222⟩,⟨(R u60 Z3055 60),(R (R Z6974 u88 88) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4443 u42 42) u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1496 93),Z5384,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,(R Z6420 u104 104),Z2382,Z2382⟩,⟨Z3456,(R Z7332 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R (R Z7475 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1015,Z4957,Z1015,Z1015⟩,⟨(R u103 Z1798 103),(R (R Z5632 u42 42) u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2605 113),Z6664,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4086,(R (R Z7661 u88 88) u104 104),(R u8 Z354 8)⟩,⟨(R Z1195 u88 88),Z5106,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1969,Z6048,Z1969,Z1969⟩,⟨(R u103 Z2829 103),Z6839,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z556,Z4258,(R Z7786 u64 64),Z556⟩,⟨(R u91 Z1407 91),Z5263,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u60 Z2248 60),(R (R Z6310 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7009 u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4536,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),Z5432,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6468 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3506,(R (R Z7406 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z29 65)⟩,⟨Z924,Z4608,Z924,Z924⟩,⟨(R Z1628 u64 64),(R (R Z5488 u42 42) u106 106),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2513 113),(R Z6532 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z191,Z3826,(R Z7505 u88 88),Z191⟩,⟨(R u93 Z1070 93),(R (R Z5005 u42 42) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,Z5756,Z1833,Z1833⟩,⟨(R Z2678 u124 124),(R Z6756 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4136,(R Z7705 u104 104),(R u65 Z446 65)⟩,⟨(R u8 Z1220 8),Z5152,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2042,Z6118,Z2042,Z2042⟩,⟨Z2871,(R Z6868 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z593,Z4334,Z7830,Z593⟩,⟨(R u91 Z1444 91),Z5318,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u45 Z2299 45),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3325,(R Z7145 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z62 65)⟩,⟨(R u91 Z970 91),Z4910,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5538,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),Z6574,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3877,(R Z7565 u64 64),(R u8 Z263 8)⟩,⟨Z1127,Z5042,Z1127,Z1127⟩,⟨Z1864,(R (R Z5970 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u62 Z2752 62),Z6793,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z499,Z4166,(R Z7732 u64 64),Z499⟩,⟨Z1323,(R (R Z5201 u42 42) u106 106),Z1323,Z1323⟩,⟨Z2198,(R Z6168 u64 64),Z2198,Z2198⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z6939 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4380,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z5345 u42 42) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6392,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3413,(R (R Z7271 u64 64) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z100 1)⟩,⟨Z1000,Z4933,Z1000,Z1000⟩,⟨(R Z1760 u106 106),Z5599,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2577 49),(R Z6616 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z302 8),Z4060,(R (R Z7635 u88 88) u104 104),(R u8 Z302 8)⟩,⟨Z1155,Z5082,Z1155,Z1155⟩,⟨Z1940,Z6008,Z1940,Z1940⟩,⟨Z2787,(R Z6819 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u91 Z541 91),Z4219,Z7751,(R u91 Z541 91)⟩,⟨Z1358,Z5230,Z1358,Z1358⟩,⟨Z2229,(R Z6262 u104 104),Z2229,Z2229⟩,⟨(R u60 Z3062 60),(R (R Z6981 u64 64) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z724,Z4454,Z724,Z724⟩,⟨Z1500,(R (R Z5399 u42 42) u106 106),Z1500,Z1500⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6432,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3463,(R Z7370 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3769,(R (R Z7480 u16 16) u80 80),(R u8 Z148 8)⟩,⟨Z1023,Z4962,Z1023,Z1023⟩,⟨Z1815,Z5708,Z1815,Z1815⟩,⟨(R u113 Z2615 113),Z6676,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4095 u42 42) u106 106),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u8 Z360 8)⟩,⟨(R Z1199 u88 88),Z5111,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1973 u104 104),Z6060,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2841,Z6845,Z2841,Z2841⟩⟩,⟨⟨Z565,Z4276,(R Z7799 u104 104),Z565⟩,⟨(R u91 Z1411 91),Z5271,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u60 Z2252 60),(R (R Z6316 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7017,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4554,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),Z5437,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2473,(R Z6478 u88 88),Z2473,Z2473⟩,⟨Z3527,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3540,(R (R Z7416 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z895,Z4573,Z895,Z895⟩,⟨(R u29 Z1567 29),Z5458,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6492 u64 64) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z165,Z3799,(R (R Z7486 u16 16) u80 80),Z165⟩,⟨Z1031,(R (R Z4972 u42 42) u106 106),Z1031,Z1031⟩,⟨Z1822,Z5719,Z1822,Z1822⟩,⟨(R u60 Z2645 60),(R Z6708 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u8 Z372 8),Z4105,(R Z7674 u88 88),(R u8 Z372 8)⟩,⟨Z1205,Z5122,Z1205,Z1205⟩,⟨(R u103 Z2019 103),Z6076,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2850,Z6850,Z2850,Z2850⟩⟩,⟨⟨Z574,Z4296,(R Z7804 u104 104),Z574⟩,⟨(R u60 Z1426 60),Z5281,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2273,(R (R Z6324 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3310,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z35,Z3619,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z35⟩,⟨Z933,(R (R Z4656 u42 42) u106 106),Z933,Z933⟩,⟨Z1639,Z5499,Z1639,Z1639⟩,⟨(R u113 Z2518 113),Z6542,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3858,Z7516,(R u65 Z221 65)⟩,⟨Z1091,(R (R Z5014 u42 42) u106 106),Z1091,Z1091⟩,⟨Z1838,(R (R Z5796 u42 42) u106 106),Z1838,Z1838⟩,⟨(R u49 Z2693 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z460,Z4147,(R Z7710 u104 104),Z460⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z5172 u42 42) u106 106),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u8 Z2048 8),Z6130,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6901,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z605,(R (R Z4344 u42 42) u106 106),(R Z7852 u64 64),Z605⟩,⟨Z1453,Z5327,Z1453,Z1453⟩,⟨(R u109 Z2315 109),(R Z6354 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3337,(R Z7180 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,(R (R Z7450 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z989,Z4917,Z989,Z989⟩,⟨Z1725,Z5547,Z1725,Z1725⟩,⟨(R u113 Z2551 113),Z6588,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z290,Z3882,(R (R Z7577 u64 64) u88 88),Z290⟩,⟨Z1140,Z5062,Z1140,Z1140⟩,⟨(R Z1870 u104 104),Z5980,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2770,Z6801,Z2770,Z2770⟩⟩,⟨⟨(R Z509 u106 106),Z4190,(R Z7740 u64 64),(R Z509 u106 106)⟩,⟨Z1336,Z5211,Z1336,Z1336⟩,⟨Z2211,Z6192,Z2211,Z2211⟩,⟨Z2999,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z671,Z4404,Z671,Z671⟩,⟨(R u93 Z1489 93),Z5368,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),(R Z6404 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3432,(R (R Z7296 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z115 65)⟩,⟨Z1005,(R (R Z4945 u42 42) u106 106),Z1005,Z1005⟩,⟨(R Z1786 u39 39),Z5608,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2588 49),Z6630,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4070,(R Z7640 u88 88),(R u103 Z341 103)⟩,⟨Z1172,Z5093,Z1172,Z1172⟩,⟨Z1948,(R Z6026 u64 64),Z1948,Z1948⟩,⟨(R u63 Z2805 63),(R Z6826 u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4228 u42 42) u106 106),(R Z7770 u104 104),(R u91 Z546 91)⟩,⟨(R u91 Z1394 91),Z5241,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2237,(R (R Z6300 u16 16) u80 80),Z2237,Z2237⟩,⟨(R (R u60 Z3073 60) u64 64),Z6987,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z750,Z4518,Z750,Z750⟩,⟨(R u29 Z1505 29),Z5420,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),(R Z6452 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3489,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R (R Z7421 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z906,(R (R Z4594 u42 42) u106 106),Z906,Z906⟩,⟨(R u93 Z1581 93),(R (R Z5466 u42 42) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),(R Z6504 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z181,Z3817,Z7490,Z181⟩,⟨(R Z1038 u88 88),Z4980,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1826,(R (R Z5733 u42 42) u106 106),Z1826,Z1826⟩,⟨Z2660,Z6720,Z2660,Z2660⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4123,Z7688,(R (R u8 Z378 8) u16 16)⟩,⟨(R u8 Z1211 8),(R (R Z5141 u42 42) u106 106),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6090,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2859,(R Z6858 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z581,Z4318,(R Z7808 u104 104),Z581⟩,⟨Z1430,Z5298,Z1430,Z1430⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6332 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7078 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R (R Z7437 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z957 u27 27),Z4677,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R Z1655 u80 80),Z5516,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2523 49),Z6552,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z244,Z3864,Z7524,Z244⟩,⟨Z1111,(R (R Z5022 u42 42) u106 106),Z1111,Z1111⟩,⟨Z1848,Z5803,Z1848,Z1848⟩,⟨(R u62 Z2742 62),(R (R Z6784 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z483 u42 42),Z4153,Z7718,(R Z483 u42 42)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5179,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R Z2107 u42 42),(R Z6140 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2927 113),Z6925,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4350,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5333 u42 42) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),Z6364,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3357,(R (R Z7199 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R (R Z7454 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z993,Z4924,Z993,Z993⟩,⟨(R Z1736 u42 42),Z5555,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2555 113),(R Z6600 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3886,(R Z7604 u64 64),(R Z294 u72 72)⟩,⟨(R Z1145 u88 88),Z5068,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),Z5990,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,Z6807,Z2779,Z2779⟩⟩,⟨⟨Z513,Z4200,(R Z7744 u104 104),Z513⟩,⟨Z1348,Z5216,Z1348,Z1348⟩,⟨Z2217,(R Z6204 u104 104),Z2217,Z2217⟩,⟨(R u91 Z3041 91),Z6956,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z714,Z4430,Z714,Z714⟩,⟨(R u93 Z1493 93),Z5377,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z6414,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3451,(R (R Z7304 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R (R Z7472 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1009,Z4952,Z1009,Z1009⟩,⟨(R Z1791 u39 39),(R (R Z5618 u42 42) u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2602 113),Z6648,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4083,(R (R Z7652 u88 88) u104 104),(R u103 Z345 103)⟩,⟨Z1192,Z5098,Z1192,Z1192⟩,⟨Z1960,(R (R Z6042 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u103 Z2819 103),Z6832,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z551,Z4240,Z7776,Z551⟩,⟨(R u91 Z1403 91),Z5259,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2241,(R (R Z6306 u16 16) u80 80),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6995,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4528 u42 42) u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5425,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2435,(R Z6460 u88 88),Z2435,Z2435⟩,⟨Z3498,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z26 65)⟩,⟨Z921,Z4598,Z921,Z921⟩,⟨(R u93 Z1593 93),Z5475,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),Z6520,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3823,Z7498,(R Z188 u72 72)⟩,⟨Z1042,Z4987,Z1042,Z1042⟩,⟨Z1830,Z5743,Z1830,Z1830⟩,⟨Z2673,Z6737,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z434 65),Z4132,Z7692,(R u65 Z434 65)⟩,⟨Z1216,Z5148,Z1216,Z1216⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6112 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2866 u64 64),(R (R Z6862 u64 64) u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4329,Z7820,(R Z588 u16 16)⟩,⟨(R u91 Z1440 91),Z5314,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6340 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3319,(R Z7120 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R (R Z7442 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z962 u27 27),Z4906,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5535 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6568 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3874,Z7547,(R u8 Z258 8)⟩,⟨Z1118,(R (R Z5036 u42 42) u106 106),Z1118,Z1118⟩,⟨Z1858,Z5853,Z1858,Z1858⟩,⟨(R u62 Z2749 62),(R (R Z6790 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z491,(R (R Z4163 u42 42) u106 106),Z7724,Z491⟩,⟨Z1315,Z5195,Z1315,Z1315⟩,⟨(R Z2133 u106 106),Z6152,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2946,(R (R Z6935 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z616 u80 80),Z4370,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1475 29),Z5341,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2323 109),Z6380,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3394,(R Z7264 u64 64),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3706,(R (R Z7458 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z997,(R (R Z4930 u42 42) u106 106),Z997,Z997⟩,⟨Z1754,Z5572,Z1754,Z1754⟩,⟨Z2574,(R Z6608 u104 104),Z2574,Z2574⟩⟩,⟨⟨Z298,Z4055,Z7612,Z298⟩,⟨Z1149,Z5078,Z1149,Z1149⟩,⟨Z1924,(R Z6000 u104 104),Z1924,Z1924⟩,⟨(R Z2784 u126 126),Z6815,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z536 u27 27),Z4215,Z7748,(R Z536 u27 27)⟩,⟨Z1355,Z5226,Z1355,Z1355⟩,⟨Z2223,(R (R Z6234 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u60 Z3056 60),(R Z6975 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4444 u42 42) u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1497 93),Z5386,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),Z6424,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3458,(R (R Z7335 u88 88) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R (R Z7476 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1017,(R (R Z4959 u42 42) u106 106),Z1017,Z1017⟩,⟨(R u103 Z1808 103),(R (R Z5633 u42 42) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2612 113),Z6668,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4087,(R (R Z7662 u88 88) u104 104),(R u8 Z356 8)⟩,⟨(R Z1196 u88 88),(R (R Z5108 u42 42) u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1970,Z6052,Z1970,Z1970⟩,⟨(R u103 Z2832 103),(R Z6840 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u91 Z557 91),Z4262,(R Z7795 u64 64),(R u91 Z557 91)⟩,⟨(R u91 Z1408 91),Z5264,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2249,(R (R Z6312 u16 16) u80 80),Z2249,Z2249⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7011 u104 104),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4538,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1529 93),Z5433,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6470 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3509,(R (R Z7407 u16 16) u80 80),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3615,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z30 65)⟩,⟨Z926,(R (R Z4650 u42 42) u106 106),Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5489 u42 42) u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z6534,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3827,(R Z7506 u88 88),(R Z192 u72 72)⟩,⟨(R u93 Z1076 93),Z5006,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z5757,Z1834,Z1834⟩,⟨(R Z2679 u124 124),(R (R Z6764 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4138,(R Z7706 u104 104),(R u65 Z447 65)⟩,⟨(R u8 Z1221 8),(R (R Z5158 u42 42) u106 106),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2043 8),Z6120,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2877,Z6869,Z2877,Z2877⟩⟩,⟨⟨Z595,Z4336,Z7833,Z595⟩,⟨(R u91 Z1445 91),(R (R Z5320 u42 42) u106 106),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2303 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3328,(R (R Z7151 u64 64) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R (R Z7446 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u91 Z971 91),Z4912,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5542,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),Z6576,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z267,Z3878,(R Z7567 u88 88),Z267⟩,⟨Z1128,Z5043,Z1128,Z1128⟩,⟨(R Z1865 u104 104),(R (R Z5972 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u62 Z2754 62),(R Z6794 u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z502,Z4167,(R Z7733 u104 104),Z502⟩,⟨Z1327,Z5202,Z1327,Z1327⟩,⟨Z2199,(R (R Z6174 u16 16) u80 80),Z2199,Z2199⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z6940 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4385,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),Z5346,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z6396,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3417,(R Z7282 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z101 1)⟩,⟨Z1001,Z4938,Z1001,Z1001⟩,⟨Z1761,(R (R Z5601 u42 42) u106 106),Z1761,Z1761⟩,⟨(R u49 Z2578 49),(R Z6620 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z305 8),Z4062,(R Z7636 u88 88),(R u8 Z305 8)⟩,⟨Z1158,Z5083,Z1158,Z1158⟩,⟨Z1943,Z6012,Z1943,Z1943⟩,⟨(R u63 Z2789 63),(R (R Z6821 u88 88) u104 104),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z542,Z4220,(R Z7753 u64 64),Z542⟩,⟨Z1359,Z5236,Z1359,Z1359⟩,⟨Z2230,Z6284,Z2230,Z2230⟩,⟨(R u60 Z3066 60),Z6982,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z745 u16 16),Z4456,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),Z5403,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z6436,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3464,(R Z7374 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z150,Z3773,(R (R Z7481 u16 16) u80 80),Z150⟩,⟨Z1024,Z4966,Z1024,Z1024⟩,⟨Z1818,(R (R Z5710 u42 42) u106 106),Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6680,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4096 u42 42) u106 106),(R Z7667 u88 88),(R u8 Z363 8)⟩,⟨Z1200,Z5116,Z1200,Z1200⟩,⟨(R Z1974 u104 104),Z6062,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2843,Z6846,Z2843,Z2843⟩⟩,⟨⟨Z567,Z4278,(R Z7800 u104 104),Z567⟩,⟨(R u91 Z1412 91),Z5272,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u60 Z2259 60),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7019,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4556,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,Z5438,Z1553,Z1553⟩,⟨(R Z2482 u104 104),(R Z6480 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3528,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R (R Z7417 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z901,Z4574,Z901,Z901⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5459,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6496,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z175,Z3810,(R (R (R Z7487 u16 16) u64 64) u80 80),Z175⟩,⟨Z1035,Z4973,Z1035,Z1035⟩,⟨Z1823,Z5720,Z1823,Z1823⟩,⟨(R u60 Z2646 60),Z6714,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4106,(R (R Z7677 u64 64) u88 88),(R (R u8 Z374 8) u16 16)⟩,⟨(R u8 Z1207 8),Z5123,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u103 Z2021 103),Z6080,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2852,(R Z6855 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z575,Z4298,(R Z7805 u104 104),Z575⟩,⟨Z1427,(R (R Z5292 u42 42) u106 106),Z1427,Z1427⟩,⟨Z2275,(R (R Z6326 u16 16) u80 80),Z2275,Z2275⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7071 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R (R Z7434 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z934,(R (R Z4659 u42 42) u106 106),Z934,Z934⟩,⟨Z1645,Z5511,Z1645,Z1645⟩,⟨(R u113 Z2519 113),Z6544,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3859,Z7517,(R u65 Z227 65)⟩,⟨Z1095,Z5015,Z1095,Z1095⟩,⟨Z1840,(R (R Z5797 u42 42) u106 106),Z1840,Z1840⟩,⟨(R u113 Z2708 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z471,Z4150,Z7712,Z471⟩,⟨(R u93 Z1286 93),(R (R Z5173 u42 42) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2049 8),Z6132,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6902 u16 16) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z606,Z4345,Z606,Z606⟩,⟨Z1456,Z5329,Z1456,Z1456⟩,⟨(R u109 Z2316 109),(R Z6356 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3339,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R (R Z7451 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z990,Z4921,Z990,Z990⟩,⟨(R Z1733 u42 42),(R (R Z5552 u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2552 113),Z6592,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z291,Z3883,Z7582,Z291⟩,⟨(R Z1142 u88 88),Z5064,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1871,(R Z5982 u88 88),Z1871,Z1871⟩,⟨Z2772,Z6803,Z2772,Z2772⟩⟩,⟨⟨(R Z510 u106 106),Z4192,(R Z7741 u104 104),(R Z510 u106 106)⟩,⟨Z1344,Z5212,Z1344,Z1344⟩,⟨Z2212,Z6194,Z2212,Z2212⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6947 u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z692 u16 16),Z4406,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1490 93),Z5369,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6408,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3433,(R (R Z7298 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u65 Z116 65)⟩,⟨Z1006,Z4946,Z1006,Z1006⟩,⟨(R Z1787 u39 39),(R (R Z5610 u42 42) u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2589 49),Z6636,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4071,(R (R Z7644 u88 88) u104 104),(R u103 Z342 103)⟩,⟨Z1173,(R (R Z5095 u42 42) u106 106),Z1173,Z1173⟩,⟨Z1950,(R Z6028 u64 64),Z1950,Z1950⟩,⟨(R Z2810 u39 39),(R (R Z6828 u64 64) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z547,Z4231,(R Z7771 u104 104),Z547⟩,⟨(R u91 Z1395 91),Z5242,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2238,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2238,Z2238⟩,⟨(R (R u60 Z3075 60) u64 64),Z6989,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4520,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1506 29),Z5421,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6454 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3491,(R (R Z7400 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z23 65)⟩,⟨Z907,(R (R Z4595 u42 42) u106 106),Z907,Z907⟩,⟨(R u93 Z1582 93),Z5468,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),Z6508,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,Z3818,Z7494,Z182⟩,⟨Z1039,Z4981,Z1039,Z1039⟩,⟨Z1827,(R (R Z5734 u42 42) u106 106),Z1827,Z1827⟩,⟨Z2661,(R Z6723 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4124,(R Z7689 u104 104),(R (R u8 Z379 8) u16 16)⟩,⟨(R u8 Z1213 8),Z5142,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6092,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2861 u64 64),(R Z6859 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z585,Z4320,(R (R Z7811 u64 64) u104 104),Z585⟩,⟨(R u60 Z1431 60),Z5299,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6334 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7079 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R (R Z7438 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z958 u27 27),Z4680,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5517,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z6556,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3866,Z7532,Z247⟩,⟨Z1114,Z5023,Z1114,Z1114⟩,⟨Z1852,(R (R Z5838 u42 42) u106 106),Z1852,Z1852⟩,⟨(R u62 Z2743 62),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z484 u42 42),Z4155,Z7720,(R Z484 u42 42)⟩,⟨Z1307,Z5183,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6144,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4352,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1471 29),Z5334,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2320 109),Z6366,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3359,(R (R Z7200 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3677,(R (R Z7455 u16 16) u80 80),Z88⟩,⟨Z994,Z4926,Z994,Z994⟩,⟨(R Z1737 u42 42),(R (R Z5566 u42 42) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2556 113),(R Z6602 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4051,(R Z7605 u104 104),(R Z295 u72 72)⟩,⟨Z1146,Z5073,Z1146,Z1146⟩,⟨(R u109 Z1906 109),Z5992,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2781 u126 126),(R Z6810 u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z519,Z4202,(R Z7745 u104 104),Z519⟩,⟨Z1349,Z5217,Z1349,Z1349⟩,⟨Z2219,Z6212,Z2219,Z2219⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6959 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z715,Z4436,Z715,Z715⟩,⟨(R u93 Z1494 93),Z5378,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z6416,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3452,(R (R Z7305 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨Z1010,Z4953,Z1010,Z1010⟩,⟨(R u103 Z1796 103),Z5619,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2603 113),Z6656,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4084,(R (R Z7659 u64 64) u88 88),(R u103 Z346 103)⟩,⟨Z1193,Z5102,Z1193,Z1193⟩,⟨Z1967,(R (R Z6044 u16 16) u80 80),Z1967,Z1967⟩,⟨Z2820,Z6833,Z2820,Z2820⟩⟩,⟨⟨(R u91 Z554 91),Z4254,Z7779,(R u91 Z554 91)⟩,⟨(R u91 Z1404 91),(R (R Z5261 u42 42) u106 106),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2242,(R (R Z6308 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7002,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z776,Z4529,Z776,Z776⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5426,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2456 u64 64),(R (R Z6462 u88 88) u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3500,(R (R Z7404 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u65 Z27 65)⟩,⟨Z922,Z4600,Z922,Z922⟩,⟨Z1606,Z5476,Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z6524,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3824,(R Z7500 u64 64),(R Z189 u72 72)⟩,⟨(R u29 Z1044 29),Z5002,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,(R (R Z5754 u42 42) u106 106),Z1831,Z1831⟩,⟨(R Z2675 u124 124),(R (R Z6749 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4134,(R Z7697 u104 104),(R u65 Z440 65)⟩,⟨(R u8 Z1217 8),(R (R Z5150 u42 42) u106 106),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u103 Z2029 103),Z6114,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2867,Z6863,Z2867,Z2867⟩⟩,⟨⟨(R Z590 u16 16),Z4330,Z7821,(R Z590 u16 16)⟩,⟨(R u91 Z1441 91),Z5316,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u45 Z2297 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3320,(R Z7129 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨(R u91 Z967 91),Z4907,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5536,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6570 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3875,Z7552,(R u8 Z261 8)⟩,⟨Z1119,(R (R Z5037 u42 42) u106 106),Z1119,Z1119⟩,⟨Z1859,Z5956,Z1859,Z1859⟩,⟨Z2750,(R (R Z6791 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z496,(R (R Z4164 u42 42) u106 106),Z7730,Z496⟩,⟨Z1321,Z5197,Z1321,Z1321⟩,⟨Z2189,Z6160,Z2189,Z2189⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z6936 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R Z617 u80 80),Z4372,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1477 29),Z5342,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6384,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,(R Z7265 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R (R Z7459 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z998,Z4931,Z998,Z998⟩,⟨Z1757,Z5573,Z1757,Z1757⟩,⟨Z2575,(R Z6612 u104 104),Z2575,Z2575⟩⟩,⟨⟨(R Z299 u72 72),Z4056,(R Z7622 u64 64),(R Z299 u72 72)⟩,⟨Z1152,Z5079,Z1152,Z1152⟩,⟨Z1936,Z6004,Z1936,Z1936⟩,⟨(R Z2785 u126 126),(R Z6817 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z537 u27 27),Z4216,Z7749,(R Z537 u27 27)⟩,⟨Z1356,(R (R Z5228 u42 42) u106 106),Z1356,Z1356⟩,⟨Z2224,(R Z6248 u88 88),Z2224,Z2224⟩,⟨(R u60 Z3060 60),(R Z6976 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4446,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5397 u42 42) u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6426,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3460,(R Z7336 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R (R Z7477 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1018,Z4960,Z1018,Z1018⟩,⟨(R u103 Z1809 103),(R (R Z5634 u42 42) u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2613 113),(R Z6670 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4088,(R (R Z7663 u88 88) u104 104),(R u8 Z357 8)⟩,⟨(R Z1197 u88 88),Z5109,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1971 u104 104),(R Z6056 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2835 u127 127),Z6841,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u91 Z558 91),Z4264,(R Z7797 u104 104),(R u91 Z558 91)⟩,⟨(R u91 Z1409 91),Z5268,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u60 Z2250 60),(R (R Z6313 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7013 u104 104),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4539,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),Z5434,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6472 u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3512,(R (R Z7408 u16 16) u80 80),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z31 65)⟩,⟨Z927,(R (R Z4651 u42 42) u106 106),Z927,Z927⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5490 u42 42) u106 106),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z6536,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3829,(R Z7507 u88 88),(R Z193 u72 72)⟩,⟨(R u93 Z1077 93),Z5007,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,(R (R Z5768 u42 42) u106 106),Z1835,Z1835⟩,⟨(R Z2680 u124 124),(R Z6767 u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4139,(R Z7707 u104 104),(R u65 Z452 65)⟩,⟨Z1254,Z5159,Z1254,Z1254⟩,⟨Z2044,(R Z6122 u88 88),Z2044,Z2044⟩,⟨(R Z2888 u88 88),Z6872,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z599,(R (R Z4341 u42 42) u106 106),Z7840,Z599⟩,⟨(R u91 Z1447 91),Z5321,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3331,(R Z7162 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,(R (R Z7447 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u91 Z979 91),(R (R Z4914 u42 42) u106 106),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5544 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z6578,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z281,Z3879,(R (R Z7570 u88 88) u104 104),Z281⟩,⟨Z1131,Z5047,Z1131,Z1131⟩,⟨(R Z1866 u104 104),Z5974,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2757,Z6795,Z2757,Z2757⟩⟩,⟨⟨Z506,Z4174,Z7734,Z506⟩,⟨Z1329,Z5203,Z1329,Z1329⟩,⟨Z2205,(R (R Z6176 u16 16) u80 80),Z2205,Z2205⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z6941 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4386,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),Z5347,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R Z6398 u64 64),Z2329,Z2329⟩,⟨Z3422,(R Z7291 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z102 1)⟩,⟨Z1002,Z4939,Z1002,Z1002⟩,⟨(R Z1762 u106 106),Z5602,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2579 49),(R Z6624 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z308 8),Z4065,(R Z7637 u88 88),(R u8 Z308 8)⟩,⟨Z1167,Z5084,Z1167,Z1167⟩,⟨Z1945,Z6016,Z1945,Z1945⟩,⟨(R u63 Z2792 63),(R Z6822 u88 88),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z543,(R (R Z4225 u42 42) u106 106),Z7757,Z543⟩,⟨(R u91 Z1388 91),Z5237,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2234,(R (R Z6294 u16 16) u80 80),Z2234,Z2234⟩,⟨(R u60 Z3067 60),(R Z6984 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4514,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),Z5404,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6440,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3465,(R (R Z7376 u64 64) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3774,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u8 Z158 8)⟩,⟨Z1025,Z4968,Z1025,Z1025⟩,⟨Z1819,Z5711,Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z6692,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z365 8),Z4097,(R Z7668 u88 88),(R u8 Z365 8)⟩,⟨Z1202,Z5118,Z1202,Z1202⟩,⟨Z1975,Z6064,Z1975,Z1975⟩,⟨Z2844,(R Z6847 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z568,Z4280,(R Z7801 u104 104),Z568⟩,⟨Z1413,Z5273,Z1413,Z1413⟩,⟨Z2260,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2260,Z2260⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7024,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4563 u42 42) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),Z5439,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6484 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3531,(R (R Z7412 u16 16) u80 80),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38741 ok38741)
