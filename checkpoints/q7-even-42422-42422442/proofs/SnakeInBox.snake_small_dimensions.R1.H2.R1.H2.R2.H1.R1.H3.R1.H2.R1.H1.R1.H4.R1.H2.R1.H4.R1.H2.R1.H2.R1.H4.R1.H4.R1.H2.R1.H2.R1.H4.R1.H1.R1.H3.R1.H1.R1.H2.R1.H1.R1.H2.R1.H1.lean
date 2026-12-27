import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s16295 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1130533263338471512) (lf 57349) (lf 57349)) (lf 136902151184565) (lf 1990887) (lf 3178821)) (node (node (lf 11745222795) (lf 936857583271673926) (lf 11745222795) (lf 11745222795)) (lf 1459221259681832964) (lf 68727060930605) (lf 1425454)) (node (node (lf 126455515504774) (lf 1062946280223637542) (lf 126455515504774) (lf 126455515504774)) (lf 59928551661581) (lf 16577896691) (lf 8855355985369596788782)) (node (lf 16308936883) (lf 135804116164807) (lf 136905641238745) (lf 137998239858702))) (node (node (node (lf 10000343173) (lf 738668413341433870) (lf 10000343173) (lf 10000343173)) (lf 2056383) (lf 15906676901) (lf 3318163)) (node (node (lf 945853788350218387) (lf 90169349013516) (lf 945853788350218387) (lf 945853788350218387)) (lf 13490512007) (lf 139104127590605) (lf 139650191573046)) (node (node (lf 11068532865973856059428) (lf 13154779204) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 16040730823) (lf 139104664576181) (lf 105565330604086)) (node (lf 103916265447589) (lf 8120967257) (lf 14020088513050138345532) (lf 138000521592844))) (node (node (node (lf 10134560903) (lf 972859992011636758) (lf 10134560903) (lf 10134560903)) (lf 16980091053) (lf 16577847527) (lf 3408241)) (node (node (lf 14429905047) (lf 107761669537806) (lf 14429905047) (lf 14429905047)) (lf 114912455614661) (lf 132507192058031) (lf 2064508)) (node (node (lf 8707709976289488486540) (lf 127555697705016) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6510223437) (lf 140204444672231) (lf 9371864829330008408128)) (node (lf 101717107957911) (lf 1728715) (lf 3187075) (lf 1130504671606538262))) (node (node (node (lf 9597722763) (lf 118759068074072) (lf 9597722763) (lf 9597722763)) (lf 17114325167) (lf 136905372803273) (lf 3359103)) (node (node (lf 10773348927599370608644) (lf 127553416003606) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 128107668906121) (lf 1657386792527921232) (lf 9297969755648862617644)) (node (node (lf 8781442908838841073806) (lf 118761215164496) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1080987069898653896) (lf 9150697582724241866934) (lf 117661435084876)) (node (lf 35737953558581) (lf 12986944728738600517712) (lf 3309861) (lf 138004682637422)))) (node (node (node (node (lf 1204357) (lf 1130533264412213352) (lf 1204357) (lf 1204357)) (lf 136352328261814) (lf 7315726437) (lf 3293509)) (node (node (lf 5435940877) (lf 972891877848842320) (lf 5435940877) (lf 5435940877)) (lf 125358017413317) (lf 139104396091627) (lf 100067638165556)) (node (node (lf 7046750245) (lf 108862791794726) (lf 7046750245) (lf 7046750245)) (lf 130306155323589) (lf 16577880243) (lf 9372080992216517935150)) (node (lf 1089971177462849682) (lf 1108004270019068102) (lf 1121531563521933496) (lf 138001863737412))) (node (node (node (lf 11074117765) (lf 1044913188003184654) (lf 11074117765) (lf 11074117765)) (lf 1126004373065187498) (lf 9003074085041038983332) (lf 3473761)) (node (node (lf 12080816274) (lf 1098975075497836556) (lf 12080816274) (lf 12080816274)) (lf 1035945575462789254) (lf 9298240007368016167116) (lf 112163608428616)) (node (node (lf 130304007577771) (lf 13960085584) (lf 130304007577771) (lf 130304007577771)) (lf 13624729743) (lf 139104664461493) (lf 7896107283534492270646)) (node (lf 103915996881045) (lf 136903762043081) (lf 1139548161054572732) (lf 16845488142))) (node (node (node (lf 13355835527) (lf 96768030212132) (lf 13355835527) (lf 13355835527)) (lf 8523358271) (lf 16577781927) (lf 3309941)) (node (node (lf 5973155863) (lf 11812372500) (lf 5973155863) (lf 5973155863)) (lf 128107132035271) (lf 16040943791) (lf 139652339056726)) (node (node (lf 11142328850567594852366) (lf 108864805060676) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 7584096337) (lf 136905775440055) (lf 112163608428616)) (node (lf 101717107859607) (lf 1810525) (lf 3449251) (lf 1130538756467507222))) (node (node (node (lf 5167489035) (lf 1441928) (lf 5167489035) (lf 5167489035)) (lf 1441187619047702584) (lf 1117024664621465800) (lf 95669054717996)) (node (node (lf 125906229436549) (lf 91270471270436) (lf 125906229436549) (lf 125906229436549)) (lf 8560262138234951729288) (lf 132507192074449) (lf 9150485875051465343020)) (node (node (lf 106114751783085) (lf 134154378182736) (lf 106114751783085) (lf 106114751783085)) (lf 133055269986450) (lf 66528440393833) (lf 139651667968076)) (node (lf 4362543159) (lf 1585320401457315920) (lf 3359023) (lf 1130531062167699512)))) (node (node (node (node (lf 80273610948740) (lf 1130538762775740532) (lf 80273610948740) (lf 80273610948740)) (lf 516139) (lf 7852564549) (lf 3293511)) (node (node (lf 18254266380) (lf 14496628824) (lf 18254266380) (lf 18254266380)) (lf 125358017388676) (lf 139104127639725) (lf 136351522422836)) (node (node (lf 11745468587) (lf 129753513033766) (lf 11745468587) (lf 11745468587)) (lf 8707854109071898132676) (lf 68727597867123) (lf 9150449850652492824628)) (node (lf 64325255864341) (lf 1108003719927611542) (lf 1024123) (lf 138004279656552))) (node (node (node (lf 13221798021) (lf 936830095480979476) (lf 13221798021) (lf 13221798021)) (lf 4094074925) (lf 7047274535) (lf 3162467)) (node (node (lf 5838659591) (lf 114358605185036) (lf 5838659591) (lf 5838659591)) (lf 57729259987013) (lf 9298226494919463764140) (lf 1671244)) (node (node (lf 103915728511117) (lf 15570698344) (lf 103915728511117) (lf 103915728511117)) (lf 114362766901390) (lf 2023543) (lf 8855355989767643299894)) (node (lf 9002857885867424759956) (lf 136354006221000) (lf 14093884496544902398014) (lf 138000521658388))) (node (node (node (lf 7305658333200028598407) (lf 828753600028540966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12953575607) (lf 8121098345) (lf 3187075)) (node (node (lf 1237135) (lf 90170020102166) (lf 1237135) (lf 1237135)) (lf 128106595147913) (lf 9372026984762366017710) (lf 138555109113976)) (node (node (lf 105015240155303) (lf 129755526299716) (lf 105015240155303) (lf 105015240155303)) (lf 16174948557) (lf 135805995245751) (lf 131954818023496)) (node (lf 135801968320663) (lf 15101305037) (lf 3408145) (lf 1130511269750145062))) (node (node (node (lf 94567463469188) (lf 1044936277747367992) (lf 94567463469188) (lf 94567463469188)) (lf 175926223011896) (lf 15906726091) (lf 1409068)) (node (node (lf 125356406513796) (lf 107763145932836) (lf 125356406513796) (lf 125356406513796)) (lf 1679563) (lf 132507057660081) (lf 131952938975276)) (node (lf 105564995961004) (lf 65426780905495) (lf 66527500640313) (lf 123159664394326)) (node (lf 466997) (lf 15101272273) (lf 3350935) (lf 16845832248)))) (node (node (node (node (lf 4630618117) (lf 96766419599372) (lf 4630618117) (lf 4630618117)) (lf 1548459) (lf 15638241477) (lf 3178833)) (node (node (lf 12013707411) (lf 16375677044) (lf 12013707411) (lf 12013707411)) (lf 12027736550504451858438) (lf 132507057823917) (lf 1490998)) (node (node (lf 15772016811) (lf 1062950678941237304) (lf 15772016811) (lf 15772016811)) (lf 8707854107422429315212) (lf 13724918087124272316468) (lf 9371846808334429126708)) (node (lf 101716973740181) (lf 5973401673) (lf 2056435) (lf 138005219180662))) (node (node (node (lf 2617434119) (lf 828744803935518742) (lf 2617434119) (lf 2617434119)) (lf 12953559213) (lf 16040927463) (lf 3309929)) (node (node (lf 14429642899) (lf 82472901722126) (lf 14429642899) (lf 14429642899)) (lf 48933703852101) (lf 69826572574767) (lf 1753174)) (node (node (lf 130303739076749) (lf 108863999754296) (lf 130303739076749) (lf 130303739076749)) (lf 1712209) (lf 69826975031351) (lf 9372062982216054931510)) (node (lf 1499191) (lf 778315) (lf 140204511772862) (lf 1130534358286712852))) (node (node (node (lf 109960357789828) (lf 101166882029624) (lf 109960357789828) (lf 109960357789828)) (lf 12819292335) (lf 132506789404873) (lf 3441021)) (node (node (lf 1843393) (lf 107762206408726) (lf 1843393) (lf 1843393)) (lf 128106595131529) (lf 62129856913489) (lf 8855220876281263800364)) (node (node (lf 131403384971407) (lf 118760544075846) (lf 131403384971407) (lf 131403384971407)) (lf 123709085556937) (lf 135805189939383) (lf 9298122893429356281928)) (node (lf 9076626847213796245654) (lf 6510338135) (lf 3277079) (lf 138001058758712))) (node (node (node (lf 112161729912964) (lf 936856483760046148) (lf 112161729912964) (lf 112161729912964)) (lf 869299194305118384) (lf 9224444023324234301610) (lf 138550008840236)) (node (node (lf 100617059360903) (lf 127554355527716) (lf 100617059360903) (lf 100617059360903)) (lf 1679437) (lf 1085498367919390896) (lf 9150404811357684154414)) (node (lf 131954281685164) (lf 119311441748119) (lf 136905775554745) (lf 139654620758136)) (node (lf 991289) (lf 1892581) (lf 3473729) (lf 1130538759554515012))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1130537661385048152) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 105565532897460) (lf 1990891) (lf 3195205)) (node (node (lf 11745222791) (lf 972886380290703430) (lf 11745222791) (lf 11745222791)) (lf 1459221259950268420) (lf 62129722466349) (lf 131953073193006)) (node (node (lf 126456052375686) (lf 11812519974) (lf 126456052375686) (lf 126456052375686)) (lf 100344827939109294114947084) (lf 16443662547) (lf 9298239972726016966702)) (node (lf 12282388627) (lf 118211661586583) (lf 136905641107641) (lf 137999850471462))) (node (node (node (lf 11074084997) (lf 747675612596191246) (lf 11074084997) (lf 11074084997)) (lf 1466539) (lf 16443547845) (lf 3375457)) (node (node (lf 1220629) (lf 8707610877302113878028) (lf 1220629) (lf 1220629)) (lf 127008023060679) (lf 139104127590573) (lf 1572928)) (node (node (lf 11068532865973856059404) (lf 1062958375522631750) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 14027382927) (lf 139104933028069) (lf 9150449851752004452406)) (node (lf 103916265447573) (lf 8120901705) (lf 139104664527037) (lf 1130531059214909452))) (node (node (node (lf 11208302727) (lf 1044917586049695766) (lf 11208302727) (lf 11208302727)) (lf 1135012671898681516) (lf 16040911047) (lf 3457393)) (node (node (lf 963870385950048390) (lf 118756785979406) (lf 963870385950048390) (lf 963870385950048390)) (lf 119310502125765) (lf 17114734831) (lf 2080894)) (node (node (lf 8707709974640019669132) (lf 129754720993336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 7583965261) (lf 140204444672215) (lf 136352327729216)) (node (lf 135802102669491) (lf 2056403) (lf 3318163) (lf 1130511268676403222))) (node (node (node (lf 11476787339) (lf 127555161096296) (lf 11476787339) (lf 11476787339)) (lf 2089151) (lf 1117024664621465828) (lf 3383707)) (node (node (lf 99517413499013) (lf 129752439291926) (lf 99517413499013) (lf 99517413499013)) (lf 8560262142083443769540) (lf 132507192107241) (lf 7379562415175108132908)) (node (node (lf 8781505959783715651726) (lf 127557308317776) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 16309215443) (lf 9372063017957162926262) (lf 131955086458956)) (node (lf 3825655861) (lf 12986944728738600517712) (lf 3162407) (lf 138005085290612)))) (node (node (node (node (lf 1138823) (lf 1130534364192292972) (lf 1138823) (lf 1138823)) (lf 136352328261812) (lf 7852597349) (lf 3162439)) (node (node (lf 149538950201356) (lf 1044949471886901328) (lf 149538950201356) (lf 149538950201356)) (lf 112163609419908) (lf 132507057873101) (lf 105565196386356)) (node (node (lf 7046897703) (lf 114360350015526) (lf 7046897703) (lf 7046897703)) (lf 130306960662733) (lf 16309182643) (lf 7084369478396991160372)) (node (lf 1482805) (lf 972895731106496662) (lf 1121531563521802424) (lf 138001997955142))) (node (node (node (lf 13221601413) (lf 9530572814) (lf 13221601413) (lf 13221601413)) (lf 4362575925) (lf 7449944167) (lf 3490145)) (node (node (lf 98966046916740) (lf 11812306956) (lf 98966046916740) (lf 98966046916740)) (lf 1646665) (lf 9298240007368016167084) (lf 1638472)) (node (node (lf 130303739125925) (lf 1062968271127281752) (lf 130303739125925) (lf 130303739125925)) (lf 16040681615) (lf 1135043461982863588) (lf 8855337975369133785142)) (node (lf 134702322458773) (lf 136904298930377) (lf 1139548160517701820) (lf 1130485979774369812))) (node (node (node (lf 11208417415) (lf 828752500516913188) (lf 11208417415) (lf 11208417415)) (lf 4228309039) (lf 15503777959) (lf 3252619)) (node (node (lf 5973155861) (lf 101165002326036) (lf 5973155861) (lf 5973155861)) (lf 114912455614601) (lf 17114718439) (lf 136355548954736)) (node (node (lf 97318524510375) (lf 114362363281476) (lf 97318524510375) (lf 97318524510375)) (lf 12396716473473078755400) (lf 136905775308983) (lf 8855355999663247949896)) (node (lf 135802102669479) (lf 6510321741) (lf 3482023) (lf 1130504672546062372))) (node (node (node (lf 5167751181) (lf 882806691161735224) (lf 5167751181) (lf 5167751181)) (lf 1441187619047702584) (lf 1117024664621449416) (lf 98967589650476)) (node (node (lf 98967590576260) (lf 828759099465728036) (lf 98967590576260) (lf 98967590576260)) (lf 8560262142083443769480) (lf 132507192074417) (lf 9298059827641410191404)) (node (node (lf 132503030849709) (lf 127557845188696) (lf 132503030849709) (lf 132503030849709)) (lf 1761367) (lf 66528440295513) (lf 9150666036628746534988)) (node (lf 466999) (lf 1585320401323098192) (lf 3391797) (lf 1130533261190987832)))) (node (node (node (node (lf 1089541) (lf 16846323828) (lf 1089541) (lf 1089541)) (lf 417835) (lf 6778560549) (lf 3342663)) (node (node (lf 1204243) (lf 15570370664) (lf 1204243) (lf 1204243)) (lf 1630279) (lf 130307900154029) (lf 138550545711156)) (node (node (lf 11611234443) (lf 130853024677926) (lf 11611234443) (lf 11611234443)) (lf 8117504253868195217548) (lf 68727329415221) (lf 109963242962996)) (node (lf 64324987297813) (lf 1777753) (lf 1040507) (lf 138004548092012))) (node (node (node (lf 7231862348606289805445) (lf 1044916486538067988) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8389107765) (lf 7449927751) (lf 3260771)) (node (node (lf 5838921751) (lf 118756651761676) (lf 5838921751) (lf 5838921751)) (lf 48933703852103) (lf 9298240007367613317292) (lf 117661435084876)) (node (node (lf 130304812916909) (lf 15839133804) (lf 130304812916909) (lf 130304812916909)) (lf 130855844003982) (lf 69827109511255) (lf 9371864823832450269238)) (node (lf 9002839869819446395028) (lf 136354476007624) (lf 14093884496544365527102) (lf 1130504671472320532))) (node (node (node (lf 9195012228) (lf 936839991085629478) (lf 9195012228) (lf 9195012228)) (lf 12953575599) (lf 8121032777) (lf 3219847)) (node (node (lf 1564823) (lf 91269531746326) (lf 1564823) (lf 1564823)) (lf 119311039013061) (lf 1974385) (lf 139654620758136)) (node (node (lf 97318524477583) (lf 130855037943876) (lf 97318524477583) (lf 97318524477583)) (lf 15101206729) (lf 140204310323415) (lf 136352864600136)) (node (lf 7010591510958326464662) (lf 16980386013) (lf 3457297) (lf 1130531060959739942))) (node (node (node (lf 112159649513604) (lf 1107986672530669624) (lf 112159649513604) (lf 112159649513604)) (lf 12953575601) (lf 15906726059) (lf 117659287601196)) (node (node (lf 3691372583) (lf 108862657576996) (lf 3691372583) (lf 3691372583)) (lf 15772262603) (lf 132506789224625) (lf 9372026947921477763116)) (node (lf 131953275027628) (lf 103367511432038939215151126) (lf 13872496543863466033208) (lf 136353804124246)) (node (lf 8120639541) (lf 123709823844560) (lf 3375425) (lf 1130533261996294212)))) (node (node (node (node (lf 4630683653) (lf 828739306377379852) (lf 4630683653) (lf 4630683653)) (lf 2056381) (lf 15638241445) (lf 3211601)) (node (node (lf 14161191059) (lf 16509894774) (lf 14161191059) (lf 14161191059)) (lf 1468229559387742214) (lf 139104396091597) (lf 117659958689846)) (node (node (lf 1053937981860438154) (lf 12349472824) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 8707854109071898083468) (lf 13724936103172250566708) (lf 112162266251316)) (node (lf 99517816152213) (lf 8120901719) (lf 2056427) (lf 2056328))) (node (node (node (lf 4764917767) (lf 882787999464062998) (lf 4764917767) (lf 4764917767)) (lf 16980123837) (lf 16577798375) (lf 3244397)) (node (node (lf 118209782145171) (lf 90169483231246) (lf 118209782145171) (lf 118209782145171)) (lf 57729796874309) (lf 16175194347) (lf 1835104)) (node (node (lf 6936768500368374268044) (lf 114361557975096) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 62127843418185) (lf 140204444672243) (lf 109964048269376)) (node (lf 31339772698647) (lf 1810643) (lf 140204511707326) (lf 1130537656821645332))) (node (node (node (lf 13422895238) (lf 107763951796292) (lf 13422895238) (lf 13422895238)) (lf 1564855) (lf 136904835915977) (lf 3473789)) (node (node (lf 1835200) (lf 108861718052886) (lf 1835200) (lf 1835200)) (lf 128107668971721) (lf 62129722695761) (lf 9150368781461153497132)) (node (node (lf 131403384938639) (lf 127556637229126) (lf 131403384938639) (lf 131403384938639)) (lf 132505178579145) (lf 9372063017957968363734) (lf 9371909869724328706120)) (node (lf 9076653869361651826838) (lf 8523620447) (lf 3424537) (lf 138001864065092))) (node (node (node (lf 1171471) (lf 972885280779075652) (lf 1171471) (lf 1171471)) (lf 1613893) (lf 1941613) (lf 139649520484396)) (node (node (lf 127005875364007) (lf 129753378816036) (lf 127005875364007) (lf 127005875364007)) (lf 59928820162629) (lf 1085498367650955440) (lf 109962840309806)) (node (lf 3691421747) (lf 135804250415303) (lf 136905775456473) (lf 139654889193596)) (node (lf 106115288719541) (lf 1925349) (lf 3506497) (lf 16845930564))))) (node (node (node (node (node (lf 1106053) (lf 1130538760896692312) (lf 1106053) (lf 1106053)) (lf 1116998273120780468) (lf 133056612319460) (lf 3227973)) (node (node (lf 1171591) (lf 1044943974328762438) (lf 1171591) (lf 1171591)) (lf 125907840344261) (lf 68726792233005) (lf 138550143057966)) (node (node (lf 1035927981531652230) (lf 101166210285606) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 130306155323595) (lf 16443662515) (lf 9298276001523035996206)) (node (lf 16308953267) (lf 135804116164759) (lf 136904835801273) (lf 16845766792))) (node (node (node (lf 13221568645) (lf 96766553817102) (lf 13221568645) (lf 13221568645)) (lf 2056371) (lf 16443547813) (lf 3408225)) (node (node (lf 98966046916740) (lf 91268860657676) (lf 98966046916740) (lf 98966046916740)) (lf 15503909063) (lf 130307497500845) (lf 131954281152576)) (node (node (lf 97318390292645) (lf 1098987172541661254) (lf 97318390292645) (lf 97318390292645)) (lf 16040730767) (lf 139104933028021) (lf 9298023804341949300790)) (node (lf 101716973625493) (lf 123709622509769) (lf 1139548161054703836) (lf 1130533258238197772))) (node (node (node (lf 13355786375) (lf 10067443734) (lf 13355786375) (lf 13355786375)) (lf 4362592311) (lf 16040911015) (lf 3482023)) (node (node (lf 3825393685) (lf 82473304375316) (lf 3825393685) (lf 3825393685)) (lf 128106595147973) (lf 16175194287) (lf 131955757547606)) (node (node (lf 8707709976289488437388) (lf 130854232637496) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6510223433) (lf 140204444672183) (lf 139650862661696)) (node (lf 105015777091751) (lf 2056395) (lf 3326211) (lf 1130531059885998102))) (node (node (node (lf 909820592747806859) (lf 129754184351852) (lf 909820592747806859) (lf 909820592747806859)) (lf 1581121) (lf 1080992019110461640) (lf 3506559)) (node (node (lf 125906229502117) (lf 130851950936086) (lf 125906229502117) (lf 125906229502117)) (lf 7969930299079227113608) (lf 132507192107217) (lf 7527136367765052981292)) (node (node (lf 8781505959783715618958) (lf 129756331606096) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14430134419) (lf 9372058511608756486326) (lf 136353133035596)) (node (lf 3825655861) (lf 1585320401457348696) (lf 3391789) (lf 2056368)))) (node (node (node (node (lf 1204359) (lf 1130537662727225452) (lf 1204359) (lf 1204359)) (lf 516157) (lf 7047258181) (lf 3211591)) (node (node (lf 149538950201356) (lf 13959757904) (lf 149538950201356) (lf 149538950201356)) (lf 1026932878649892996) (lf 132507057873069) (lf 1474612)) (node (node (lf 7046897701) (lf 118758396592166) (lf 7046897701) (lf 7046897701)) (lf 121510062301325) (lf 9224480056519836713138) (lf 7379517383576880857140)) (node (lf 31339638464533) (lf 1108004270019068054) (lf 1121531562716496056) (lf 138002669043792))) (node (node (node (lf 11074183301) (lf 96766956470292) (lf 11074183301) (lf 11074183301)) (lf 4362575917) (lf 7986815079) (lf 3514795)) (node (node (lf 12080816260) (lf 101164465455116) (lf 12080816260) (lf 12080816260)) (lf 44535120453701) (lf 8855504637150434525356) (lf 136352864600136)) (node (node (lf 97318390243469) (lf 1098997068146311256) (lf 97318390243469) (lf 97318390243469)) (lf 16040648847) (lf 1117027414004498612) (lf 9298059833138968330294)) (node (lf 6936804533563976614036) (lf 123159866687688) (lf 9335178535360133824700) (lf 1130493676355878932))) (node (node (node (lf 13355901063) (lf 11006967844) (lf 13355901063) (lf 13355901063)) (lf 8523341879) (lf 9076870068535266164902) (lf 3424633)) (node (node (lf 153937533927446) (lf 114359142055956) (lf 153937533927446) (lf 153937533927446)) (lf 128107668906183) (lf 16040911023) (lf 138554572243056)) (node (node (lf 97318524510351) (lf 118760409858116) (lf 97318524510351) (lf 97318524510351)) (lf 14027432137) (lf 140204310421719) (lf 9150503904843137646664)) (node (lf 135802102669463) (lf 8389402717) (lf 3514795) (lf 1130537657895387172))) (node (node (node (lf 112711552835723) (lf 891813890416492600) (lf 112711552835723) (lf 112711552835723)) (lf 175926223028284) (lf 7449976939) (lf 100067101294636)) (node (node (lf 125356406571173) (lf 11812503588) (lf 125356406571173) (lf 125356406571173)) (lf 8560262142083443753096) (lf 132507057856721) (lf 9371846803936382615596)) (node (node (lf 132504104607919) (lf 129756868477016) (lf 132504104607919) (lf 132504104607919)) (lf 65426915254343) (lf 66528306077785) (lf 9372026965513663807564)) (node (lf 4362543157) (lf 15101305049) (lf 3359031) (lf 1130534360702631992)))) (node (node (node (node (lf 1409392645) (lf 738667313829806092) (lf 1409392645) (lf 1409392645)) (lf 1564861) (lf 15906709733) (lf 3391821)) (node (node (lf 1543675923) (lf 15838806124) (lf 1543675923) (lf 1543675923)) (lf 1468229559387750471) (lf 139104396091621) (lf 139650057355316)) (node (node (lf 15772000427) (lf 134151559610406) (lf 15772000427) (lf 15772000427)) (lf 8707800064226900869260) (lf 68727597867061) (lf 7896107282434980642868)) (node (lf 93091568025198314593337380) (lf 66526963769431) (lf 2072827) (lf 138004682309742))) (node (node (node (lf 1543626759) (lf 9933226004) (lf 1543626759) (lf 1543626759)) (lf 8389107757) (lf 7449927719) (lf 3178857)) (node (node (lf 10256777044238822162438) (lf 127552744914956) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 57729796874311) (lf 1957999) (lf 136353133035596)) (node (node (lf 130304007577741) (lf 16510222454) (lf 130304007577741) (lf 130304007577741)) (lf 130855843971214) (lf 69827109511223) (lf 131953610063926)) (node (lf 9002857884217955877012) (lf 778333) (lf 140204511772910) (lf 1130531059751780372))) (node (node (node (lf 109960357789828) (lf 1044926382142717990) (lf 109960357789828) (lf 109960357789828)) (lf 1581247) (lf 108807751488355205487820872) (lf 3391869)) (node (node (lf 1564815) (lf 11812388886) (lf 1564815) (lf 1564815)) (lf 128107668906181) (lf 62129856946281) (lf 139654889193596)) (node (node (lf 131403519221927) (lf 134153572876356) (lf 131403519221927) (lf 131403519221927)) (lf 16174948553) (lf 140204310323383) (lf 138551887888456)) (node (lf 9076653869361651925158) (lf 16980353229) (lf 3490065) (lf 1130533259983028262))) (node (node (node (lf 918828891447050372) (lf 12349145144) (lf 918828891447050372) (lf 918828891447050372)) (lf 12953559217) (lf 16040943819) (lf 131952938975276)) (node (node (lf 6912663591) (lf 114360215797796) (lf 6912663591) (lf 6912663591)) (lf 1925323) (lf 1085498367919587536) (lf 9372080991117006307372)) (node (lf 1080969475564880044) (lf 119311441748167) (lf 13872496543862660726840) (lf 136355548954736)) (node (lf 532537) (lf 942181) (lf 3408193) (lf 1130534361507938372)))) (node (node (node (node (lf 4630814725) (lf 1044912088491556876) (lf 4630814725) (lf 4630814725)) (lf 1564851) (lf 16443613413) (lf 3244369)) (node (node (lf 12013723795) (lf 78074720927756) (lf 12013723795) (lf 12013723795)) (lf 14430052551) (lf 139104396091565) (lf 136351656640566)) (node (node (lf 1417261) (lf 936856486444400708) (lf 1417261) (lf 1417261)) (lf 14027415751) (lf 139104933028083) (lf 7379562420672666271798)) (node (lf 134702322573477) (lf 66526963769417) (lf 14020088513050675347548) (lf 1130481581190922252))) (node (node (node (lf 4765048839) (lf 891795198718820374) (lf 4765048839) (lf 4765048839)) (lf 12685058221) (lf 15638257863) (lf 3285391)) (node (node (lf 12282159239) (lf 11812323342) (lf 12282159239) (lf 12282159239)) (lf 57730333745221) (lf 132507192090799) (lf 1966192)) (node (node (lf 8707709976289488486564) (lf 9076770962947600744504) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436448841) (lf 136905775538391) (lf 7896107289032050409536)) (node (lf 93696104730989123407855638) (lf 1810635) (lf 1148555360443678910) (lf 16845537300))) (node (node (node (lf 13422895236) (lf 108863463424070) (lf 13422895236) (lf 13422895236)) (lf 17114325175) (lf 136905372803301) (lf 3506557)) (node (node (lf 3557138469) (lf 114359276273686) (lf 3557138469) (lf 3557138469)) (lf 119311039013001) (lf 1657386792662171728) (lf 9371729710346070769708)) (node (node (lf 7010555477762724118670) (lf 129755660517446) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 132506252353741) (lf 9372063017957968363702) (lf 9372062992111659581512)) (node (lf 9076653868811560468630) (lf 8523604055) (lf 3178789) (lf 138002669371472))) (node (node (node (lf 11745222795) (lf 1044942874817134660) (lf 11745222795) (lf 11745222795)) (lf 1459221259950293061) (lf 68727060930667) (lf 100067235512366)) (node (node (lf 100067236438150) (lf 130852890460196) (lf 100067236438150) (lf 100067236438150)) (lf 44535388872717) (lf 1085497268139327664) (lf 8855337970971087274030)) (node (lf 12282405043) (lf 119311441649815) (lf 136905775456441) (lf 9372081028500401651824)) (node (lf 136901614297269) (lf 1990885) (lf 3522881) (lf 16845946950))))) (node (node (node (node (node (lf 1138821) (lf 16846094424) (lf 1138821) (lf 1138821)) (lf 136351858475188) (lf 1876069) (lf 3260741)) (node (node (lf 1433743) (lf 13288669254) (lf 1433743) (lf 1433743)) (lf 112713432342661) (lf 110016824881924623630630988) (lf 139649654702126)) (node (node (lf 3825524773) (lf 107763280150566) (lf 3825524773) (lf 3825524773)) (lf 130305886871749) (lf 16577880275) (lf 9372062977818008420398)) (node (lf 16308920467) (lf 135804116066455) (lf 1121531563521933528) (lf 138001058431032))) (node (node (node (lf 10000375941) (lf 828740405889007630) (lf 10000375941) (lf 10000375941)) (lf 2056363) (lf 15369543845) (lf 3440993)) (node (node (lf 10000416900) (lf 882802293383659532) (lf 10000416900) (lf 10000416900)) (lf 14430036103) (lf 139104127393965) (lf 139650862661696)) (node (node (lf 97318390292621) (lf 1098992670099800144) (lf 97318390292621) (lf 97318390292621)) (lf 16040681671) (lf 136905641205941) (lf 7527172402059630149686)) (node (lf 134702591025317) (lf 136904298930391) (lf 1139548161054703804) (lf 1130533258372415502))) (node (node (node (lf 11208351879) (lf 747687707224096804) (lf 11208351879) (lf 11208351879)) (lf 4362592303) (lf 16577781959) (lf 3277173)) (node (node (lf 5972877333) (lf 1098975076034707476) (lf 5972877333) (lf 5972877333)) (lf 110514274869385) (lf 17114718443) (lf 136353804124246)) (node (node (lf 61026049777679) (lf 134152767569976) (lf 61026049777679) (lf 61026049777679)) (lf 7583965257) (lf 136905775440087) (lf 9298122889031309770816)) (node (lf 135802505339063) (lf 137453719142602) (lf 3416479) (lf 1130537656955863062))) (node (node (node (lf 1155085) (lf 134152230862964) (lf 1155085) (lf 1155085)) (lf 1441187619047702584) (lf 1117020816129425608) (lf 3539327)) (node (node (lf 125905692565637) (lf 135249997512726) (lf 125905692565637) (lf 125905692565637)) (lf 8560226109437932765320) (lf 132507192107185) (lf 9298023798844391161900)) (node (node (lf 8781505959233624260750) (lf 130855843250256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16309182611) (lf 2039929) (lf 138552156323916)) (node (lf 4362543159) (lf 1585320401457348688) (lf 3457325) (lf 1130511270958104632)))) (node (node (node (node (lf 1204363) (lf 1130537662861443182) (lf 1204363) (lf 1204363)) (lf 499755) (lf 7315693637) (lf 3260743)) (node (node (lf 18254266382) (lf 1044953869933412440) (lf 18254266382) (lf 18254266382)) (lf 125357748953220) (lf 139104127639757) (lf 131953475846196)) (node (node (lf 3154485291) (lf 127554489745446) (lf 3154485291) (lf 3154485291)) (lf 130305886822541) (lf 2007157) (lf 105565196386356)) (node (lf 64325255864357) (lf 1108004270018969750) (lf 1121530463204868280) (lf 138003205914712))) (node (node (node (lf 13221666949) (lf 882786899952435220) (lf 13221666949) (lf 13221666949)) (lf 8389140541) (lf 7047274567) (lf 3539297)) (node (node (lf 1237015) (lf 107761535320076) (lf 1237015) (lf 1237015)) (lf 48933166964805) (lf 9298240007368015970476) (lf 138551887888456)) (node (node (lf 130304007577765) (lf 14496956504) (lf 130304007577765) (lf 130304007577765)) (lf 130855844004038) (lf 1135041812513980596) (lf 9371846809433940754486)) (node (lf 9002857885867424759972) (lf 136354476007638) (lf 14093884496544902529086) (lf 1130494775867523092))) (node (node (node (lf 13356032135) (lf 96768164429862) (lf 13356032135) (lf 13356032135)) (lf 8523341871) (lf 1908841) (lf 3449251)) (node (node (lf 153937533927444) (lf 118757188632596) (lf 153937533927444) (lf 153937533927444)) (lf 119310502125705) (lf 17114718383) (lf 139654083887216)) (node (node (lf 131403519221931) (lf 127556503011396) (lf 131403519221931) (lf 131403519221931)) (lf 15101206733) (lf 140204310421687) (lf 9371864833728054919240)) (node (lf 135801968418967) (lf 8389369933) (lf 3547567) (lf 1130504672680280102))) (node (node (node (lf 112711552835717) (lf 936849886690279480) (lf 112711552835717) (lf 112711552835717)) (lf 175926223028280) (lf 16040960235) (lf 109962706092076)) (node (node (lf 125355869642884) (lf 101166076067876) (lf 125355869642884) (lf 125355869642884)) (lf 1663051) (lf 132507057856689) (lf 9371864818334892130348)) (node (node (lf 132504104607917) (lf 134154915053656) (lf 132504104607917) (lf 132504104607917)) (lf 48934106488855) (lf 66528306077753) (lf 9372081008709192351820)) (node (lf 4362543157) (lf 15101305041) (lf 3424567) (lf 1130537659237564472)))) (node (node (node (node (lf 2483134469) (lf 747674513084563468) (lf 2483134469) (lf 2483134469)) (lf 1548467) (lf 16443580645) (lf 3457357)) (node (node (lf 10134659219) (lf 15973023854) (lf 10134659219) (lf 10134659219)) (lf 1468229558448218118) (lf 132507057823949) (lf 109963377180726)) (node (node (lf 11745452171) (lf 882806693846089784) (lf 11745452171) (lf 11745452171)) (lf 8707854109071898132620) (lf 13724936103172250681396) (lf 9298059832039456702516)) (node (lf 101716973740197) (lf 6510288983) (lf 2089211) (lf 138005084962932))) (node (node (node (lf 4764852231) (lf 96767090688022) (lf 4764852231) (lf 4764852231)) (lf 12953559221) (lf 6912794663) (lf 3211625)) (node (node (lf 12282159251) (lf 129751768203276) (lf 12282159251) (lf 12282159251)) (lf 57730333745223) (lf 69826572574823) (lf 139651667968076)) (node (node (lf 130304812884133) (lf 107764488110136) (lf 130304812884133) (lf 130304812884133)) (lf 130855441318030) (lf 66528440148023) (lf 136351656640566)) (node (lf 9002857885867424645268) (lf 761939) (lf 1148555360443678910) (lf 1130533258775068692))) (node (node (node (lf 109960357789828) (lf 11141185574) (lf 109960357789828) (lf 109960357789828)) (lf 17114341567) (lf 136905372803303) (lf 3416479)) (node (node (lf 12751913102) (lf 101165136543766) (lf 12751913102) (lf 12751913102)) (lf 119310502109321) (lf 62129856946257) (lf 95669054717996)) (node (node (lf 131403519221903) (lf 114362497499206) (lf 131403519221903) (lf 131403519221903)) (lf 16175079633) (lf 140204310192311) (lf 139651399532616)) (node (lf 9076653869361651925142) (lf 138553499295948) (lf 3522833) (lf 1130537658029604902))) (node (node (node (lf 112161729912970) (lf 891820487486259268) (lf 112161729912970) (lf 112161729912970)) (lf 12953526449) (lf 16040943787) (lf 136350985551916)) (node (node (lf 10847144912193109417990) (lf 118758262374436) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1663115) (lf 1085498367919587504) (lf 7379517380278345973806)) (node (lf 131954281685166) (lf 135804250415315) (lf 136905775554793) (lf 138555109113976)) (node (lf 8120705081) (lf 1594336947366314084) (lf 3440961) (lf 1130537660042870852)))) (node (node (node (node (lf 9463472261) (lf 9396355084) (lf 9463472261) (lf 9463472261)) (lf 1564843) (lf 15906676933) (lf 3490135)) (node (node (lf 14161207443) (lf 82472767504396) (lf 14161207443) (lf 14161207443)) (lf 15503794375) (lf 132507057627309) (lf 138550679928886)) (node (node (lf 59926403915789) (lf 1062957276011003972) (lf 59926403915789) (lf 59926403915789)) (lf 14027415695) (lf 136905641320629) (lf 7527136373262611120182)) (node (lf 134702322573461) (lf 6510288969) (lf 14020088513050675216444) (lf 1130484879725854732))) (node (node (node (lf 9597689991) (lf 936831194992607254) (lf 9597689991) (lf 9597689991)) (lf 16980091061) (lf 15638257831) (lf 3375473)) (node (node (lf 14429642887) (lf 101164599672846) (lf 14429642887) (lf 14429642887)) (lf 57730333810761) (lf 16175194343) (lf 2031736)) (node (node (lf 8707655931444491223180) (lf 118759604551736) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 62128917192781) (lf 136905775538359) (lf 112163071557696)) (node (lf 101717107957927) (lf 2056413) (lf 3162371) (lf 1130494776001740822))) (node (node (node (lf 1006739467) (lf 114361021562960) (lf 1006739467) (lf 1006739467)) (lf 1564847) (lf 136904835899593) (lf 3539325)) (node (node (lf 3020201989) (lf 118757322850326) (lf 3020201989) (lf 3020201989)) (lf 128107132035209) (lf 1657386792662138960) (lf 98967589650476)) (node (node (lf 8781505959783715651750) (lf 134153707094086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 132506252353737) (lf 9372063017957968232630) (lf 9372081006510169096264)) (node (lf 1515577) (lf 1843297) (lf 3260709) (lf 138004279984232))) (node (node (node (lf 1171595) (lf 13154451524) (lf 1171595) (lf 1171595)) (lf 11953940561512800755716) (lf 68727060930637) (lf 112161863598126)) (node (node (lf 126456052433063) (lf 882802295128490022) (lf 126456052433063) (lf 126456052433063)) (lf 59928820162573) (lf 7986913395) (lf 9298059828740921819182)) (node (lf 12148170899) (lf 135804250415255) (lf 136905775325369) (lf 137998105640972)) (node (lf 136902151184567) (lf 1925351) (lf 3547567) (lf 16846028880))))))
set_option maxRecDepth 524288 in
private def p16295 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3aa18dc02300a50c5618a83bd0635192e0ad864a853300ec14c4a4f8a3a1012526c25104f1292e0be81ac823304642024a4987820cca523c2f105ee01ca522c439082a138c2314a138412284c1054a43808a014a520c4eb0ca928fe1788310947b09741144a3b8082014a51cc5f704dd28de1e985a4946b18cc1f94a338812136c22a41c18382030a518c50706d1140e00c8502945f08540ee4a2d804a10641464a2b82fa06ba4edc02513b5104600d841080af010c02b4a2985e20c4a2b1c42f0ac5289e02186508b7f16fc3024a25883e284250fc0450c81274e12d80d692ef09644bb49b588860aa2281c2fd0a05198e2c785010b1919861e083308caf1064147465182aa192e22281008c8b112c1544641887a0aa2319c3bd066118b60258a1e8b2316443204123846a048a315c03113a5188601f80528c3b16444da45d583c217522d7c5930b5d16c62c985b08bff1644330459f8b22167a2d0c5910b4116ce2c985b288e70af423945d78bfe175a2f8c62d0c5517162f885c48c23188430846178c8a185a2e9c6450ba5185632b86148bdb198c2f645bf8c961872001c65100050fde31983f6800716fc00145c58b8a000a4f7c03713dd288e02089f8939700f44e545ab8b2a16aa286c5990a1916d62cb85b48b73165c2dc45bb8b2e16ea23cc59b08f116a62ca85a88b4f16542d345a58b2a16922d6c5950b59074602581d09407111c50149f1808e27c22abc25d0aad01de2cb80769313013c4c44a218446087c0ea4a1f818203f20a2c04302a6040209fc13f0432051250ec3bd0665286e167805a9433135422a4a17804a0b1c02c4473803611ca50ac46f0951284e0bb817912e709644b941cb8086072a0dfc1bf045128461788316941f00fc02a49b7804a0b5c4db49918186002402941d183a22642506c3c10721282e22480fe94130bc41974473881a0a020d1c1a301510536239814c940f012c0e88104852f10bc14b40818102004214cc36f053128160e4897e839711240e549d9809a2762501c04d070e0aa24d2c3db13492806275846493ff0bc41e349fd84ee05e24fdc02100a927a62a581d88ca7008402946038c06194c01e89e893f3007c02949f7803e01524fac3c1071106660d18199045127ce178833293b310f416689d893e3054c21f438187020f1a4f7c433052d05360a6812900c7018c08d49ed8a761012162c2c508c9182613b81768b87170c30449eb887a0b1420c846693d318344e54131883204c20e5c1cb0205279e08c8228826300bc16a828e824f04c4093822893cb00144f1c00d014d158e2b186008807100c268441188220a024ddc2c71375278628084230809277e1d9829d075d076e2238045055107660ec821d03b5277620b858108cd276e022805893b30df4154463d8a0215e42b045d98c7a17620dbc2e100b506ce0db82170365275e14e838892ff013c4bf498b84c2262a388c01f00a6002c03a45e7805203aa259c1f903ea1c42257c2f106610fee25983fb095d048e2c883cf00d626d424281230cb619142f341c7838e070c11449d587f2182e1fd84d08ac71944305829680c3018403a455f8abe10042b1410588920412327c3d1052117be32785ee93a7109c14849d1827a05140898072939f018403949cd822600424e5c437052d272601e82988bbf177c323c63d0c8d271e0be8228938b00bc0534379888a101204fc09f06f20da24e1c4450086040230cc9b90c312706088815c937f1fbc0c687ba937b0b5c4ddc025051d196620285990a0e0f1a32ac43908c519362f080e08b8f19542e3862507c915ce32c85730b93172432649b98ca2182a4dbc04100a916762c8859c812f166404b4503881a0aec13f40978a060f1a03cc097014d01de13185ba800f01dc00380788aaf165c2ab85b886b711841ad84fc934f095c4d349b5846a12142d049b38c5618b42fd4641879e11fc32049b18b2e095c2dd45ab87aa16aa4d7c2f50b36131c2dd821f08f102b62ca85a90b56140420e8404815302a400480ac80bb008c21281a701e1016e02e800500b526b6020805a935700bc14549a986ca0c8c1c549a78b2e14ec2dc49a587ce16cc4d1c3e90c45176e32785da93431064144499f88de050a21fc43f020126760c28228933705f40ea46b58d6a01ac33b4999812e030a324c291069a0a3a2e1c5c30c91265e18e8383078d05460a8814b04512656035867493270f44178834f062516f62cb8105088a11242de49918892040a4c7c08702c526364bd83e69317165c26785ba9313112c082497d893e25f231dc64b0c75261e1e98985847e260e2ca85aa9303194c301497f8896040a4bec35b0629179632b85e492f70fac312461f8c5a187a2f0c6090c421782318c2390c6116de2cb85b692f3180c32986368cc31454119859e8c8711bc255463f8c7e1372235c3f90ab911a623483f908d518fe33086630c7d172e2e5864292ef077411181668c6304440a045e38bc6194430044df88a2137a2eac2450c6117362e685d492eb08bc11686ea8bd7195c2f5497382fa044411e82288ccf0fac2fa463182f606f22fec423051d17a633382690b9f173c2fe45c18b8218c41fb4149829218fc33185e88c8313742d0864107d7195c32a43e98cc61982138c6610cc617ca137c271041a09ba1dac3eb076a0fa24b8c2f5065d) (q (ReplayFast.packedGroup 6 0x2144423810d10a925e61808978811b18542e98303011a0bbc55c4abf898e2afa5c6c03f008605725c5caf100ee11040564b8984a609e2547ca8f04f12e1e4fc88689093218c4248109109d2d7e11e80e316bd278e329802113c52e161b0832e970711142684b818b7616e4263854e957f132c55f4b7f801603f2164c2c9066d29f62308a7c96fb0d8c29e851f164d2dee55285fb08092de6158888096ef031c46a4b7581e6213a5b9c0c710692dc604180d690bf0ef419b4825904a2064044885e96df0bc419b4b6d878a0cda5b5c29d065d2d1e5a3885688931124023810096d3118c32a843b0b6d2ce625a8b3896cf2bac57185ba96cb25045b1c8570216224a0cdc19b04512d8622084030ab92d7e00f813a96ab01045aa4991808226425aec04302052d6e12a827896b328ec31080d6931f016c434416b82d6044412f898e96af152c06081d696ab00fc06b4b5384ba130a5a4c0ff16912ade0258ab696a3001407e4b4f88c20ea41aa829d05d60b8c0128053008202145a6c66107152d2e505898901fa012c1c74b4993122abc19a4b47909a04244494b4182fa2cbc4b98599168107a612281e8968b088c0da498f898a263a5a1c49d15dd2d060be897304b2166c5834b3f88821592582c23d160a06b259ec46105d52cee590838a967314c42db42e5853a0b9223bc47700c52cde13185bd81fe16f42da44c3898616ea59ac49b0b552cce14e8334899f1314267431987760f0418c44cf810e2a42130c4cf04c12cc62cd811504512cbe11e80e50a4e06ba2e6c5cd011d2ca607285270365020e0428b288103020c0404b2d80960402595c46f02792ca603f80108b7b281c2de804715bd12f61d484bc964f06042864b25835e06c401680ee84c309842da8b238222021c57f81d102cd17ee17a84788aab05fc008454f8aaa153a2e6c5cd0bf52c861e0832e963f011c0814b1d88c213ea58dc18104512c661fe83f90ac12c5e0c081b4962b08a408a84049627012c2de4b11801e030a587c0891155153e2a784048cbf1514578421180d60232091c22f1552048c32f82110b9e09b2586c25b0451294e0148a52955711fc5554b0b850a10a2584c1f504dd2c1e202854901f60752582c22302852c0e09f8143022205da2a4c53f0a92101225dc4bb097e101253ec35509f513060358090897b0a741c74267897a130420241e983d2099a31fc24f0c7d26961a38a7c8b27164c4d24aa1849e2a82512c2f1144928662158a1885ab106416a4a47804e291a00dc01b0501070604e81c0951709345454aef847e2bba574c3d115d12b760228adc8827007420942c5887a0b1204cc19f013129560188a54945b0b645164645809e1912545c3dd15152bf61ee82490a6609c457e4b0185e20d3c199435d87a20d741f94aff84be021c06b4a25944a0c4a57ec1f704dd2bee06089d295f30f441a783f295ef0d5c19983bd07e52bd61f28af3934616c2578c2630b712bbe29285a695db130c03b4aeb899615042da4ae985e20d3c18b4ae786ae0fca572c0470209129e25385aa95c7131c2024ae186a228424f6c54113d92b7e13180d6955b008c5564099813229ea56ec2cb13ed28662048a18937710644dd4adb887615ec23342c193020b0256cc34d095d2b5e01f833095ab12a403784aa8583103413f428d85820a324c6c98d0b4104e6014813885930b241994ad380622ab209cc421027203ba568c4ef082a12b2536c4ef082a29b2556c12f15592b3e03d8330959b111c1544a61809e2982565c51d0a190c2620f830886f311bc1bc428d883e0a32184c30905110a36184828c87ff0ffc25842d585aa16142334ac98c9a09fa52cc44b009e2962245c48b092e1012563c54b01820e322f7c26b0bde17da23ac59b08ea0f1a562c0b9017e0042561c3b3071d2b0624a848908092afe290852908092af61ed866513460f92296c40107f214b2332c24d0cc92aee1da808d0baf175c3174ab980f60cda55bca0d066d2a461a889f282cb150c2dc416182ca087c0b0461d87962a4430e426984d209c613885b0956b0f342ff410f821e048a559c36501412ac611d8982955f011c07e4aad884203ba201c40108052aae1e785a084271084076419586060ee41f0412181ba048410981948ccb0f6c3324aa9879e1872553c5250b512a9624c848d08092a5e1ee8a968c3f0d0c26e43738c3e0dca551c1ed04d12a8625c85b2953f107c1474a9d8cce168254dc3c1062d03fe22280fe95330fa42d94a978a6616c254ac2a5080918fe25c863e952712744c14a918cba17c41f0463f8c7e16ca547c21f02792a3624286cc951714e42d84a89849a199629a85b08c3f187c3324a87884a03b2542c65b0c2e0c0a541c41b01d92a0620d802301dd287e1688a1e858b10641624a7d868629f253fc4e908c9192e023864a94fb180c13f4a71805a29c253dc50503112966213803114b106ae0168425035603c253cc423052129de2138031051d25e64bc827e94eb0dd41e345fd805e17f2539c329078d29c620d81a501e1104e209827e94df0bcc23c4a6d887a1192535c17d03ad29a6015865694cf13cc0bc4a65887a1614531c2cd08cd2986225810094bf10940784a5d804628ea52dc023027d2966081810101e225cc0774a5785ba016a52ac42701dd294e09680ee94a309dc0b840eb8046) (ReplayFast.packedGroup 6 0x287c49c427188be15143ab85310aee15f4203845f0836105420c8c3d0af6029c0c6873b0a961514138822f049207b45518937128e250c47785f30a2611fc23e83e9082616bc30084b70b8109c638c82710e29063620386eb031a1c740c581eb0dc106362a5817d0e7a2cbc0d786e3031a12044b6895d11f60dbc0e888e28dd7062c20381f50dc324dc4a188ef08fe120400e8ac88a87150c2a585450eb5150e39485430e5d09c612483dd04e23052326c937031e23c213ac419083623dc4798a1f1099063610a8217140619140e940a78af6117c61d845f0afa106c02d884d10ea1bac2bd8af908be10ec2bb857d0836105420c864d00b609d461b8107107a152c42b81d1163e2d2c4bf81030716002c0068005162201cc053815510322e9c5478865031a047c370483d820e215c0e88645107a032441d483d855e032441e471790b60abc42e46eb8d7615ec2bb857d08be106c20a864d04ea016c1cf889084eb30dc13a8a8f122a1bac5ff871684eb09d461b805b10ea07c40f5871714561cb2475c0dd03e223aa326c64d187b106422e845f0afa15ec6108c3c98833104426810710e9310642b887f0c8a0abc4434c3d8ea230f44484c3f868a0d043a54c2188be016a48ac237184209e22f0c01d0bc20384083818f122924264798909020e24e2579c3db15e5244600e818f1889193662084190836117c203857d1222016c61f848108fe21fc4268875003a09f40f8864c987323d44a58c39003a31163268282987323d44b4818f1275244620a845f187123ee4a188fb020e2442621c54b12fd310622f857b18752a3e11c8a8e987f016c61ec87f10ea0abc06488871406211261dc05b112117862f082829873016c44a48f391e60abc4784c378476169a61ac3a1076930ce26e85cb0c512c8e11d8b34887f0f641ca83e4808f011c21f49d38892274a463c24f15e90d9e12f8b22846309044634187830e0d9a090c231024126361e6898c95330f6c54c83e498630df4616487b90f60aec4474c2f878a0cca616c04d055130ae22584048ddb0e7c3764c2983a20e22613c86b056221b2214c52701ca10a25bdc405022a2dea60bc87b182e223a612c86310b60ac442e4c2387f20aa20b0c16102352bce57983e695332a6431149d383a2274c5054c21843a08540d740bd81fe040412d80bd01ad307e4c48afb0c8930764fa833698370f141974c1994ee04b418a4c178562220a60ac22f1725304e21084b096432c841c84c1186820d141d0874c981f0f2c358469b8a6a1a6a57ac3db15e93036503838887ff0fe41ff4b15847a2c52605c3cd0d81302620f828896cb087410a81b4947b008c507484b8b2e05f451e484796ca2d8c4258109108d2d164278863021621624e8c2a908020da209ec41b082e274409f813d004e2d123a9c3a1073e1d4a603c3df01b530162aa82289807199c1374c01877a0cba3b3c3cd07961d9a588c3c1066d2bae2f883b4949f0e5c1d0877293db0e842ba45cd8b9a09ba4d7c00b1621123e57589ed091e26ba4f6ca4f13da08542dc4bf797ee035a5ffc0dd11d9182e32a84390c15190e20a864297fb095c2dc4bfb85e20d341884bf9884a14ba5fbc09d04512fd61d7892e839f098c32f8165018502760e7809c83c309140f04bf3803e273a5b4c41b16d12fc6196832505c52fbe19089b0918f128c29185a6831b063c0c688c6813b02745f6c50903110576129815c97d7042444540a5814a194a543ca870426169a5f4c23b178709445e14be781822bfa028c0bf054e01425f2c22b04d92f8e1b183c697c314f45efc36307112f764308863056e2172050c365014208941e34659888e19625edc33d01212ed65da833297b30ea41b04bd78a6624d25eac02105cd129e12084a697a7090428e85a88bab090411441e183c217525e8c42109512e2e24884a30a9d07965c58982837b07940de4b8b89222e2a285c50b06ca062228bc49d0a2e169a0aecbc302b92f3e0c281d48bd309242f44bcd859601521b3c3670a192f2e007800900e52f261198aaa978f0c9406b4bc584aa081c13c4bc383fe09e25e0c01f00e52efe1fc84d0977b126c2d249ed93da12861ea84a0977714042ae44a18942148c2d24a4f87aa16ac2d4848f0942293a5dcc43d080914b6280852d0ab911de0ab817482b3056423b4a21883603c20a5c14b144117be20d813e8bab17bc2ea4bb78222097c0ae40a5801a029252fc0dd11dd146e004800d00a5145e0a0813d0052297a1fac51b07ea145a5dac337053a0d825d9c17912352ec62388336973b01e45ce402d836200b40d74baf803e015a5d6c16712fe2dba0e4c1c902a6035a5d5c34d053a021c2574ba986662dbc1a68a02974f106c20b81b2974b0a745a645e98bd216ca5cec1ad173a03ba255c42109552e2611b8b88960f05f4293851f160d279e2cd89e6899313242668404816f02f405b801082bb021c57f8ba50096057258dc59916352e960b1815d088a040a5d1c23f154d2e861b283c6973f08b41364a9586660cd417a8a9496af096c5ab4b9d835a10940d84b9b85ea12c2586c17d16192c960d7842116492e6604d80a6972f095c5cac17304f12e4e124826c819f07e40674b9188c2163a5c7c2fb08252cf6152832e957f2afc4d84ab984ae09e2261c257098521561aa8b3c90a3107420b84f4908f))) (q (q (ReplayFast.packedGroup 6 0x11b426b81ab0f221e24204842b05f61e14014877f0a06180430289810c7618dc2438a3301121e040d3878302a629820d3c10b0b821e1c28881a70f2d00a601b84b506720c440148c2e8357008c52140378ffe1e6c00c87fd004601145e6401b8b36165460940198376006c149859b078a165c14c8019087200dc2688087066100de27587e480330dbc14c87fb00320bec17e801b06220a4c01c83c504d207b440487a50faa04b452980290216179c21287a70fd60694255803680330a643fd801b062206ac11287df067e20242078039086e1f4c140802900321e8a112c1ab00360c441498039044a1d2c17380230c420a52112c1ab00360c4419f8293078a136c3c9822506610dbe00d842e8357006c18883f5035604e4134841306de1e72217c293078a0dbc19841ab87ea006c18884fd082606ac01482250efd06ae3ce81ab0f01104e14983c5159d0066301801887eb02243d482250f350dbe1128784867f166c2ca8bd085330a4c00d8c1a852b006c140c293078a0cc2134c59b0b2a108409784b0844b008c3104037806e0a5a0f6c64b066106ee00d87fe835704b43884019803209a2052c9f90f49010e21283f480371e6c21a833f0072008c00d842503560fd402e80ef0ace010c0dd840d014a1ecc08587af0f6207b4513812d0f6e1ee43cf8a19003225e20ddc039067e10d4011801b084a0fd402e8043085e159c3f3829502161f443ed8a270fea286431a89b905321f0c0e882810ff1029600d805d0fe2032c21a40438fd228ec06487c4803710d419f801b0086029452e87c4814b03243f44043814a1ed452e80c70f89006e21a8023007210bc0dd80430fee006c14c8a3b0f8d006e01c860d0c22260431c801b0f7602943f7810b0ae21f5c3f181ed144e203450c880e8087010c1b78473044a00e42178435053218344c080a50825089621a8039085e0a64308863907860a4c1c980af071615b42cc82210b2e08940e98565088212dc08587ed0fb228640f687ea896f03243e744738086008c2398a3b0f7e042c3e04473804610d401c851314ba1efc01e80a50f56158c239436f86de10d419f84b68a2728ec3e144b78ada0c6c149839307860e2402087c906da12da1b7c293086a0e4c1e183890ada0cfc1b784b78b0e1dca021c043063512ae30689810825029601181a5014910de2cd859702aa2e0a21ac80714ae1e6a209c8130ff609fc3de44078b36166420243f58b321654295433f8f360b7c51e829308362db419dc43914fd00e601c879a86230f141df831302720c42180c4ed08c900d61e283bf15a600d418b42958fe607b43ed4271883609c2141c59b0b3230aa140c36d052909d62cc85970afe09d213fc2b1082109d6223837b0ab5069e2cc8595034e2fe2138c59b0b322ee2014c029025a01820f6c4f103d909a6180827e83db166c2ca812f0955079e22187e08377103420587f6831b08ec2d4411f867e11fc4c640f78972164a07ac23509022632070c23f07a62a9a06fc891019620d2053c857020e213202bc0c9108900e6155805a806b04b452a401d886e272200bc0f50832106c22f857d087615ec0f3801710fe22441578c41109a152c0838857110e013c08140178af615dc20a841900ae005c4a681e7187a106c20388f712de25b400e818f08fe1204622401783ce015c61e84190836117c203857d0aee10ec053848100722554478864d020e248448389f1175e289c0e88b5d118222bc4a988d90a9600d400b8a1f01c225242ee836f086626e414d403980ae30f4053848108fe079c07a84190836117c203857d0aee10ec2bd82b9055e30e406f854b16ba24242f088e914062b741918321114222ec468803911fa00640dd8147086a0a0c2f180f681bf0abc2038a1f04ea24444af40a781ea106420a841b0afa10ec4a888fb055e010c081895d0a96287a02bc57d184221d46108057031a03d4053857b112207ac1cc87470a961c9202bc0570832106c203857d0aee159c610887f109a21d444c801d03da0fd42ef80e080af029c22e841b023a09a40bc80f5187a106420a845f080e15f42bb857b0ace015c495891f12320abc0838865124624046218a1e80af037c06e8483023e0a0402b827112420ae44974271924e09c448e428190b6219c138c2830b860fd202bc057050609c4303892d0c8e0fd202bc917114e041c00f805711fd09c615782830c0e191c1fa892515ba22a2134c17911d9063607a8c3d014e105422e841b0afa2bbc11884a10d460634134871b0676120c4b28a67126509a60f68a5e831b1b7c0f68bb281eb029c22f873b0aee15f422f841b082a106407a818d03da079e22f857d00b621d20c6c4070ace1c4c13881e704d20632138c947126e23bc00e83f50b860a02134caef0a62152c2a2817d0eb21d7c59783dd03ea09244ba8268831b1cb4577870c81eb30f40538419082a106c22f84070afa15dc2bd818d0e7609c407a86e103ce1c3207ac5770afa117c20d84150832029c61e873b045e101c29881ed01ea24dc4a3894311de0924289847f08fa2a8c20985f30c020fa42e084b70b5d03d61388c3d087615dc2be845f0836105420c80a70e76101c0f6891b126e251c4a188ef0a2611fc23e84130c0226e42e086eb120a03d4371836b0a851bae58f897f141622fc49c815513de2512371c43710ea) (ReplayFast.packedGroup 6 0x1ea60a989e88f4f062459847a589a210145f08bd906691e8e08a81428f432c441c5477987421de23cfc3a90d8d104e07f8a0b08251cbe4e682288d8f0d54397465d87be1b1a0afc4310692268c61a404380861974133815e8f3b003400280aa8f37031446f4771949e1dc23c9ca370a4614742c084bb09e91e3e1a386aa8d93174c26044a38f2e13d2248c4a309211b1e5278bf48d6714ec2dc8017094a149c3c7469b879a0f9c4bd8aa88ce71b1c34d86c88c8f1acc03586728a33016c42343f78a32191c1fb465d8b3226722ffc5ff051d196e5748a9f132516461d58b90897308e43c9420f82de2ae2106c4ab14e5052625c847f0686164426e820f041a052230bc51f0a4e12ea2f8c3ab0add092e0c18080814b1214035865b0cba185c2f880a5060505ee125817a8dd725ec61a4515874207cc28a45139636144a08fc233023d16ce311862507d20fac2d985a1096a1baa2e3c3a1079a171a0f1c0dd03c51e66118853a8bff00241b4453b8b7214ec5b345c78b8e17fa3cbc4610c811e56154800d06d11e4e0b78bc28f1f03945854619898e1862286c58908ba14342024787830a2b2a3c1c5470a7a10123c0c29d05e20d34197477f81a20cd22f4c3dd0bd11dce56280d68e5f0a742d985b1096a14c4397476b853e122a3adcbe105c60a1425d475994e60e4221fc3cd087e17fa3a5c5830b51133617883d115fe021c5808725099a30b41c1874789560f1a145c28b05120014611473d82fa2d5a397c9f516d50d661e883588e5b08dc4e347298092190216cc02505b2195a112c3cb044902b612b823b07aa02b2392c34f095d1c76065882c84db11fc136471b869e282238cc10711ed1c562378bb088e3107423884048e23031c41b40a7814e21d2386c107121d0f3e4a08905021223ba136c3cf04d91bae23d84f481eb0d2407a46e38bb628e2370c97f18511b7e0b48bb68aab038c2aa466583062aca078c0f11502106c50f843d05a211942338b7d0c6d196629f818503ad15ce068838a8a2b0f3428a85730bfd193620b84150b49030e00480050185192621c841b140118e60fe863882570064095464385762de205ec64b017918fe27186428c77008451d443584a210d2078c41b01e118e612c8b06817b111405e463789762dea31ac12f1831078611581e0848307f45a04051810a01420f2c24103c918c612e8b808c3315342dc46118476095c056450d830a1432056c0ad1361059612b816484d709ac1f245d58b2a1752303c3db0c7d158e14e85628c0b06d42c181ac887f25ec21f460387aa2ef22f3c3db0b65178e1e98ae683c7078c47745e1932e30721afc35f16390d661ac83f28bbf01ac33d45dd879a1b322ebc83f1062031443745c3811e175c1f34163835621da039c08102c5002e005800500e5170614e8ad88aa70e5c1f240ad815a16e22a6c5530a9a1012136c22f153a09b22ddc29d071516de1248be48ae30bc45d4456f86a60fca2b6c23f0b5115ae14e833089970f4c2dc80ad0b7504de2658ae2825704ac09b82288ad310ec28484048ac719844eb4297856a0d2c30c82968ab709045e98231130612462488404815b11044c1846f0159151623784430809150e1d584610b0d07a633381e88603105418045138ac2212c2ad4061826a0182288c1fd133503c601180f088130f341ed8408896f03441c84193804a0a2a0c8c02f0cad063e00c818f0f961f340c887ac831f26fc0c781930f6504061fc810089630fe42ad44ab80b61e6a254c223043206b2243c469087611ce00b846488db13b42d344558a022f3a21bc249173d10ae128842a886b07ec4cd443187b62a82217c34901ef093c07b422587b608920f6c1ed0cc910ae0fd8a6a8827095c2db440d80f62aea204c5c70b410fd615a887684a708dc129436f98660ed219fc47f09b906fe0b481be862318a42e9808e853308bc5554295869230fa140c57b15e109ae4d9826a84cb0994603427d848212742d3427584822a4a138c49d156109a62c0858310e1094e0fd8a4c83d308bc0f441d382fa07ec12881d2844b0d041f341ed93460f820f3c1690c610716297858e837f094c4e041bd87a60fca0ddcaeb0cb906ae15782b710f9069e15e8884831b0ab4443417b82f606f2052c3b907cd016616f84f308d1010e0e281be80730ab43018b8e806b11bc5df84a880630f4c0c6401b94b2006600d8031003218ac01a87dc806f151c1c44031803200c4213864880370ce400c801b0fc900a61a0876a803700d431540198032006c13880288037006400d80298f16008c029803706720f1456b401b806e0ce41888029034e006c3c982690f09006e022801b0072029400d8039101600dc19680890f4d00e601b83390622166c2cc842104d2079c202401b806e0ce4188801b0fe609a43ed401b807210ac01b84d9081a016400d84550c6e2604281804506720c44052813904d21e8200dc03706720c442cc8567008606ac2b6856b101a204419f801b088e2a920d5c59b078a0efc4008803084215a432c880480b301140118058834f00a401b83390622202413487de805306ac0144059859e0162014c029006e00e42cd85990f221e543c4840908860bec20284250f2e069c0dd8a330c6e260413e41bb8f2210c43c1804f0ca21e120d3c5690ada15bc3cc878f04ea1e1a014c0370072)) (q (ReplayFast.packedGroup 6 0xe161b08207070a0b7c04e4385840e029a1c1c557040e06fe47a890b020e24ea07cc0f9037d0c7e0e187dc86330e4c188406581ae02e43b982f700c90c3620a85ee85470a8c21d838e85d3194c18d81b285cb288c52d8a3a84eb0d141a086a8846329842248ac282bb0ff4235412b95f62d443b9402986920d040148731157a1db2085c3b507ce0e841cf83db0eb904061b1852a81ff17041d940bd853a18ca05dc0bb0cc902861a0834518221d3c3938abd0e9900d66038239006a04440b4815c806b00d41d480bd094e301c1ef823901422d6c0b7829506c21eaa05ecc07006a08e405e858516b603fc4f88afb01f903fe6038035017a0f7c11c858516b60ea402d80ff02de0d84080857b014e0bc4097812d14ee192418c84b7066d04061be832304e6035a07fc0350752301c11c80bd0b0a2d6c02d816f014e223431a8294817b03fc39e80bc81ff028405e854b0b122bec0608b570a0a02144f481010a5d02f601a83a90142016c07e805081431f8401a83a9131d00d6603803504722d6c0508275180e08e405e803517862d2c10084a702ca0f7c12a80ff06c2275c08583bb0a162ac409582c881ff03fc2ad823101a21f2205ec53d017908c606b8a1d01721e9a07fc7af054a034433080368143028401a80ff00b600d443440a1980e08e401a80a116b5039e06f858e814308c401a8c0704722f0c5a5898f069a095410083df01520f5c172831f01a2021403f84bd014200442be80e70fb50b966038201006a08e45e18b4b0462263c14e8be1069a09540b283df01ae02e405f818916621ec431b84d10f4a2ed41e2872f01cf039c164c903126204244764231980e00d4164829d040208e45e1825504610b266038239006a2f0c5a5805b12520d241a286fd16ea1caa118c2310afa042a118c2e305d600945ac40bd8a8e15e405e40df85c6037c17541c58a8e11ca085c45f08b61f7c4eb40df804a29e204ec3cf061a042c08688e880a32d8c43a4035980e05bc11c82550fc2014404e8034817b12442d3409d853a2f8404e845b0ab612441dd85a70aee1f9204ec2310b1a163c2a585470f06149459887df013a16ea01ac051180e095411c829d17c200d43d880bd05ea04545ac82df003e008c4cf8b6a817b014414e8be1006a1ec42cd80bd069a170417280d1050e16ec1dd87b4817b014401a829d17c21ec417a80df017a27c416440df980e08e4028803508be0a745f087b105ea166c1ef83d7078e2e8412a80df0a961f6c1c28b7101c61f0a06fcc07047205bc028803508be0a745f082550fc20f7c2c5852f0fce037c43a403580a20a7460387e1038a09545ac802505c60d3419c858f0a1e302c0b78165006a01ec04785d107d6170c1ed86b6806b301c0b787e100a2071412a823916b2008c00f858d0a8e059414e802505c60d3401a858f13a62f8419b847111f60ba435e433b921a1c6449f42e985d20c3408584d512250c3638688f885d3251426a8940838b16344e9829d05d20bac1a6819f8c56211a028cc0704aa08e43f0816f07be014425383610462067c24384650fd203443d7419f846216542c6858f0cc6152c2a387830a4a124408a8b310fbe2fdc2fd809d065a0e2a028c7e1180e0954028873d08a90146603805b04aa1f840b783df169601440cf80d100fe1ebc0e2848708ca105c2c541c58cc6163c02d84ab038a149c58a8555014d07162c781c5084a029a0cfc05b04aa05bc06b819f090e162c3f487e5082e0d8419d838316dd067e12a80d7169601440b781650b1a151c1c38385033e0efc1e28475066d067e12a80d70b1a0e141c385470cc6163c11c87eb0a4e2c540cf8783033a0bd438a83c706622c1418683d68fd7198c2c7858d04aa035c05c80a9038a2fb439780e70846049c01946df97ce1b7a3bdc31b02751ade3bd859d0d6e11fc367471d90c21c7442c472f8472095406b80b903121cba082c989020a0e3a07fc3a908c20d5414e84fb09fa2f8425f8aa481fb262455780ff01fa282c55b41c58cc6071223ac47509a11f962c5858d082e1f923f4c58b0b1a158c20b84650872100454a419f8a4e067c59887828fcf2df42c5858d0a4e067c3f28b31078210143d882a508722e123f2c58d0712275c152846488ab152c22a47e3971a27e222ac58b0b1a105c297840108aa2cb432c47e184ee301a0a0c40309a21f140a047df86c6142c3eecb3108091c061a483410e011f6e3c18bed16611f6615e88788faf0b8c01282ea8fab2c6c20247d3853a2cea3e8cac51565181e1a486068eb71af45508680873b1b441ce86ae8c6f10041fc85470a5e161a316c2f106a20cba226c3a90eb509d60b58275046209f41dd851d0c6e12ec2a38457054a113431683908eb70d4414e84610eb61e023e7c32714e904de178832f144a04da0a0c11502811f361a483410ec500a61a480288f97192c3e3473d83fa1cf23e4c3bb07191f1e0be81dc8f8b129424984048f872d1c05385850afa0e3a3e0cb0f12511efe4978b7711911ef60da857903590c4618883b48f77233446e80c512751ee602d8032833700640cd47b79116190c43c47a38ea624ba01ac4d1006a1e8a032c0bf158a273403247b581060d94539838a8f67080c2c7474f868a0d043a747a788061e9c26847b188b6117c20247af854a151c1c747ad873e1d5a3d5c05b1119) (ReplayFast.packedGroup 6 0x16e44d8801d178e0dfc034c8b3007b01ac338401d853a050c155861104ae16e42ab89b1047616541b5890b017a22c44ab803d003a021403f81590c1a184c1148981028202a45f688cd0126005403485c48283095c11d8595157e05046028415083e2f540cf40f1880603c20d4c1c508d1050e0a189b0833706a40cd423184a21cb210fc00b0d71081e29f878683db0b1c4ed41cb807e27e20dfc169171101ce12f807281bf0ea414e846105c61f5c148841f01be21542d286210179008e59980230882158a0d2cb7d15de2e8c24a8ac1077a12ec59e419788da16220cac69b155212141dc8a84830b0e8435f4141847e14a42d3412b8906137208ac3db03d9042e1cf8bdb079617442e986150c520652046c625011a18a2080c6f308fe1bd2078c9d50a8901064c480410715022e045833481432abc02c409796aa0ba201ac3df0069022e5b580d11419019e012829080cb2dac19a8c01078203443ac405995f62dfc09540419312303201ac29506c20ecc4b04023853a2ccc05e866108e9002e60386df001500860888b8d02221f8c3bd400b8042002c01a8c07004608e402d8041007e188406882f10f020d3414e89f906360a1c189813f077612941c88143088225f40a04041847209542538afb01ae2f1405f8a3b144618ec1728b5f063604b425283050616088c11383c7020206d2011c8690043008400587810b820a741a68c0702de008c310806f050e28a418a83bb092612940a184d1088212da011c02100161e042e08c0702de00d413b864b04aa01440538b690c150086603805b02de00d423483df00421f84068823100a100860b7846915f603f4032400b801603440118c070472010401089b1006a019c045825300b200fc4fc831b0ca604fc1aa809709f5022e11c825504f22f141aa84fb09f2011c20a845901e206145524067801603440118c070082008401a83df00ce09c424e83bb09f20c8c1d9838a80cf0104603805b07be00d400580d1046208e412a827903be00844d8876700ce094c08a80a11252042c191862715861724298808b15e6093412786f70df2114c4f6408b968e113c4f6819680cf301c3b3804107be00d400580d100f6008c11c825504f200844d88bc504ea24a41918ac3037e15640788aa5021613dc314830d0ba6019c045409788b20b841688aa5012e2f7a0cbc70716ea1ce2005c0230082002c1aa803502770f7c1d987a281e315442ac831e8047301c11c804104aa09e41ef80f101a2016409d832306c20b7c16e85bb071e0eec1e181cb0f6a008c164413b8082301c01089b100b60a745b587d30782303c1c983910a6224a41a483410e02231c3b6411581c6065c0d28ab3010503c66038255008200841ef8bb515f60bdc3b9800b06c2016401182df05ba2d2c1644059808221a2005c00b10d10106603804101e2016c01f8021006a0c6c02c40978aba2eec58b4059853a09dc0688097013a0b8402c8b3a812f0a744e9809705ba0e3a078cc07006a03c4020802100fe021412a816f13e208e413b80d1014e11a414e8019025e049420d85fb0452118c2b4855505460e441bb81d90a1503c602080d1180e09dc03d802101e20ce4191805113a60c641c740f180a2025e4e98a61164101066038021136205bc01a83df176a0f040208469053a0cd416d83890876118c1fe8afb0ab9010604b8c0702de00841ef8bb50782016c14e833505ba0e2c1c48041140e0c6c1e74097980e05bc01083df176a095417b812b00cb09dc028402988de10e427184d0804303c4032832b065a0c9401a8c070472192c103805b007e27e4029831b0042009408a813f02760954522822301a20b8c1c9821f005207742a88559154a1342014c239043e303c1ef8bc5036a00a425f849d154a0f5c04b421f8aae050c5e2841d036906160c281dc805300a4494420781e221a20dfc5510279067e466894b12c625a413f895681e30194603864b02de0c9401a87e101e2290420d87cd037d03c63f080650c960cb419280f100b600fc029831b004a0efc17140f18fc20194325832d064a03c40cf82e681e3019419280f0827b034456140f1980e05bc14a888c80cb019401a8c0704722d6c57d8207043e10e4522813d0caa13a4078421f843e0de402d835505ba0c840328c0704722d6c01a82070826008c0728a3b02862d841c7441380ca087c4e182c8870703f45a3437980ca087c005c00b0259087e0328868822b0454595414384ae1862005c00b1782007c17b856b00a903c6078886900b627e41708041174903c61868825027e119c17280f105c22d32096c7c111790196603816f006a0e0c032812d001627e432889d5148209dc4234065980e09cc603816f0706100c10f82390286006457d80d700ca08a405c80e30311050e01a8c0702de0e0c4ea8a410806087c11c814306f2301c1e7c27701390e0e10f8c070472165c12b85570b72104c263854d17ee03941c18c07001627e41c2c277014d0e0e2638c0704ae16e42a68239043e165c2ab8bf701ca104c0a1841d180e09dc0d989e3014d087e08a8c0702de0e141c1821f024a088c603823901ae09dc0d6863b014d0e1607e855717050e0e08a8c0702de0e0c26882a508820494603816f006a2bec13b83bf07be0e241c28660877f029c0db809c8707301c01a812502de155c1ef87cd0706)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac45a88a1116615fc08688ac813b0d041b786f08117008413180690a76007401a80650a4630dc2108bfd002e197c4c58b37000e191c45288b502122282032c077096a001c1a083cb0d720f641cb83e30c4a18a41f585cb15da262c1fd808b00c901a601a809d072e00741ef8007075e01a2045c33f0115019603280fc8147144c0ac811b135e2b7a04ec01d07be191c0038a4f00bb0ebc4594035806a301a020c0b302f500d60108263068201043cc89b115e2110411c821f072e098c00e83df075e258402e8035178e2fbc1558959013a0984503409d921a272c3068981013a158458c80c30a020a4403c896f129a1044467409d8c622e2c0e685a7084a0cea02ec239041e09f402e863c8083008413080210986087c13180a30cbe2ff429d85bd002e010410080e5013901061e5839706820f641f186270bb6037c34f80410d11028e01084c30796087c1cb834107b20f8c31385db0226028c06783cb043e0e5c1a083d907c6189c2ed82630216037c34e40cf81be1cd2051c4c30796087c1cb834107b20f8c31385db0c4a0fac08a80e30a1e028c360859d08fe033c365411389860f2c10f839706820f641f1862502260f2c10f839706820f641f186290b9618941f582630256042c368412b88fe2f2427084510d21038e11c80e303f6292a08ac23901c607ec515411387d61b343478ab50d95038e2cb823d161a044c12e817d16620394071854f016e16d43e58ade821707e431385c90c52172c22884df167227b2010cc0700421b0a06fc0b301bd024e29c837280430d04085802107960f6c1cb83e50c52174c26086708117024c33c402186820954045816904720084434408b821604541e583db072e022c1f041158682045208fc5330e6d01760b7823916b609f424e84b904a60ebc28b811311222f0402e813e822b042c1cb816f021f24bc4948a5710d1042e00e8341044a087c31486470ba6024207ec6d915521c0a07bc58d03ae075422b8b2c81bf07ac06640dd81ba213200ec01d0d6102ee57d80c117d207fc3d440b9870e0df42c3401d803a262c1a080b90d8602ec112409380d6024c45b40bd810e0a9419b40bb8d9218a2052c21716ad02660f884b28127120c546408d890a1df2031c15912e2018a00ec01d0d610166060842a803b0d0400e83cb180e0164049809900d6029438184830176042c38286ff02ca1c2411286290b960a7404684dc81771c0c1e583df074230d455d862506de01ec30a84b506060bbc5da40a58796065204cc093001619a2049c059003a301c04980a502ca02640b2800b0cf50296603801d00b202e4087809300160fec00380a507421b42052c06b021e0ed455d862900f6172c36a86cd04ae2b7c57d812b09062c4c0a388a28127002c1e580f700cb19d408786cc80b3002c00e83cb180e024c02c816501761c2403280a50db902ee00e800b0126089431283eb0cd22aa434240598126002c00e8c070176130c02c81bb00c902ee049800b003a0f2c1ed83e70c4a0fac05d83a1003a002c04983db0cd2187434240bb8e0a2aa436d409380160074603809302ca02f405d8b4f0dda043c1cf875e8177007404980bd00160f6c12782250c4618a41f485d30f3e02ec1cf866e817b301c0498165001600741da86290ba602f400385df0cf622cc1d480ba817b0ed431485d30c460fa41ed824f0f3e02e405dc10f00d62f6c35740b9801619c2049c00b003a301c26180b901261de41ed824f044a188c1f486c70176043c1ce40bb873e0e843744093980e130c00e80928173301c261801d0726024e00580930cf6026608786d481270ed431485d30c4a0f2c46385310132024c087869f157a1b4204cc0c115f610ac03d82110cf20fac33b8ab50cd5024e1e58677022a19b2032c70915521b7202cc3a10e0d010608f8734803b0d04603804101260e4c00e80650f5a02e412783cb15e614c404c800b00b6016204cc5250402162a02cc25504762a1c4348277070a1634023805881270d040498c07003a019404c8041001608ec00380bd0bbe22c406f84f115de02ea06fc00b0bbe2f0c35080fd01e6229205ec065180e026402080930796016c4638531001621a405e80bb8476095454380a900b6001c44684f109e630dc291828900660e0c06080bb16e102f611d8525034a08040cb409380160ed431485d309821b5a020c0650ea60d0403283df0766301c00e80650126002c003859507960f7c4b088b30bbe0954463824f153214c425a80bd15f6035c46185e1028e0eec020890c817b0c8c09e409380ca0f7c0058093000e0ecc45940b9873e1bea032c06501320d5406f4099803a1b0c1a083db07960f9c045c62307d21d6a032c34100ca0d5414e801d0796002c00388b10bbe024c1278af30b2614c425a808a80cb0d040c283cb02820f6c1f3800b053a019434180930dae120c05e40658016301c0038255079605041ed83e70c4a185414e823b0b2a0f7c12780f7118e164c29884b500ca26540a182dd05a610342ca8afb01ae2ed442f80b9017e0bbc17a82f700220c0c08d847b045216b404c8a7b033a00ca0a1c29d13ae0e3c0688b1080cb0a740324141803a002c2ef8007001605cc45540bd86de023625a808c812701ac334401d980e059400e84c30ea600d200ecc070aae059459b800b000e06141a0800b04ae) (ReplayFast.packedGroup 6 0x1eb202cc00b180e08ec0208011072e008425085ab00d2087c076847b017619c402c869880d30e5c35c4041830a00460358c0b00820f6c1f2862307d20044010800b0d3209345458abd1532087c25a80ad0d8219c435f82330812025c23d816d06b60504034401180820f6c0358c0b0016037c008821f0d721a8c36086710b8e025c35f816d014900460358c0b0082037c05483db07ca18941f5802100160f7c1b586a30d8208cc08f84090b3e1afc23d850f03fe063c0088671012e05b41ad83ad01d623aa008c259022208e40f3822900de01b40c1808101f2004206fc22b020101ae01083d5180e2c8c11d84a70ce201ac31285e50bd62ac42d4847b0a1e07c409040dd84be02dc07d897704960772034c05b01b901660f182770239002e340806900160e5c35c839f0042037c0c2400b980e01a4085802118160d44020824f07b6002c1f28a990c4a12d41f58a910c5a01ec04280590d721e0407986aa80b3042c605836b00b21b0411985a10d7e11ec2514069980e010403486bd0c0e11ec1e48ab11815037e22686aa815b18bc2e785b70d4501063618035980e262c01a80ad004100d6261800b0d8200d435c81650d7a0d240a586be806b002c36083cd072e10fc01a86230c4e17b42ed86bf0cbe010406f867c8083197c5fe853100821a620a5c6eb156902960ff80a5178503be33980ef0da614dc350410183de040208fc5330a2904661f58bc88087096402140eb81d62182080c3db0201040e240876e8203092413540f1949203c433040ff8dca11fc37340f5848e092434340ef8a72047a05ec1010ddd025e35e80f50d8101ae1da83490d79017660b806b0356069a00cc0190041012e31580fe803b0eec54d40198316002c4c5818b00160074025825f07be07f40be824101b608dc13c89e70c72052c0d7801900b901e62c081b2809700740258201180d012e0c5800b07be012c0df80da8097062c00580870316002c57f83df01b608dc0c5800b04be01e4025814b04462eb2025c18b0016097c04b804b07be036c11b8279029e055458d84c908360e1203cc04b0316002c00e807904be2eb428f8527023210f45b74079803a147c293818b0992002a025c18b0016021c0c5800b15fe0f7c06d8237003a062c005825f0096163c2c4837f03a2030c5ce822303022cfc0b3404b80f2012c4bf8103088a2dba03cc01d0a3e149c0c5800b04be02f403c80ef095213240b340bd8a3e149c12f80c305e213245d680bd0231052e0168b9c81ff00bc0da401d804200740c584cf001500760c5800b010e00840c5800b003a2bfa02ec17d046e05440e9401d80ba00741b5818b00160f7c1d78a4f01fe201c4b983df01b627f4118814f0ae2052a07fc01d06d6293c1ef83af1322224202ec01d06d6197200ec6b90316002c02e84cf003901761ef821f01fe007400386470ee2017207fc6b90316002c0438c070316002c12f80d7017e03fc0b1815f04ee24ba0b1c5c10ea5057e49f815f12d61704234415f821a224418d88f681ff0f7c07f415987fa0fe42b241478b2e27fa0a1ca6f080904ee27c84fb08ae122a089c351147d042e591802080171a04005868c81e70d1418840a3908a21d406288348017301c00580a3004202b436040a38146087c1ec83cd072e0f940058c0715da008407982630d7a1afc1a4810a81e7098c10089a717fa1acc2a0853b090e1f145978b29085205fc4e240a38016301c5768143046e01dc57884c7028e07ec4fe80a3003a2bc429880f3069224a41a6813a81e71cd40798112828f002c6038aed046e2e5a0a1c23704c608045ca40a38882098c0514059872a0562005c2650d86002c02c802116460f545d186bf02be1af202cc6a70042002c0a181470d49002e603800b0d86016439e802102c611341a881690d31058e6058069885e1af202cc6b9072e1b0c1278021040201641ef8c0b15322bd425a8531152218b404287970b1a16240b983ac80b31ae41cb824f07b6008412a817b0c460fa42d885e702c614c425a851108560344178833316de0d3460f400b832a1b0c02c800b02de1ae412980690abe2f5c34e40598042065c35c8185049e00840ce8339049e0f6c1a282f118162a641f288c7096a188c2988b6b07d2016434b8a890d59067601083df076a188c1f485e7096a0d4431689df12c1065e1278069032e302c01a419787b6188c1f48a970b62179c33b86d10d3a14c425a8351079a08d42d98253086a27c454841958d860f6c0ca818502f705ec1da41958c460fa421886bc82f70d242ee83e482e711841a8851f0c2e28243b584f482d31cf402d8b4901e6215a0b1c4310e6a2a2c36241598a662bd20a3c23f1669050e2178607079211ec4c2411d823a24cc1098bfe8283084c54184f6827b21bc43882bb10d5046e09e811a827f085c517413d827a1f64445413d85720afc43e412b9116222415b8880823721ec444411590c21c4441641139206282c49a40fd85ee1dca072c23f0995038e22e8266819f1ca4199409d8a422b02049c17d0369022e18e838080d7058c60b4069872e0f6c126853900d20edc57a4069951602cc049406596860192010c0210d61019611f852515de07f40be8b24806b0f642a94021980e01a401a802104c600745fe800700ee12d40328aed0a76148c00b8c3708f610840458397013a)) (q (ReplayFast.packedGroup 6 0x152424e849b00ca02fc12d80a9000e00cc23084ed08ae2b444d083f3158203ec2c08585030e2f3c32c85a9165a086403940338192004403280d9093a02fc109803302e213ec1af830900b61aac6128a61109100ce02880110192126c24e800700ca02a424a84890a9202fc01984fb06be0c2407d804107e2161a020c033019212542448549017e165428e85a31582010c08b80dc80670324032849d0426004424d80070152096c1e984950912152405f84f107e60eac3a5805b181200cc0e4821904b604fc020816680a30044064849b093a019406c8495091215242c683ab074e30242c4858d0426016c07480070a3209a440d8645184e0142074c1f503e21c3a064c0c91306036e1e98010819302fc06484f504760d5c06d40c9819213cc07480db07a628dc2c083f281d3117422b80e9080a032405f8ab1186e05b413981ff077a16042bb80f7044611e2074c51d040e0eec2d240c997d2032406d40d388ae117405f8603166a147410c8142819302fc1ab84f8817f00441e98ae7017e138c2c08a36817f0eac1e980c90b52085406980bf0d55034e19684431862035a05fc3ab0192180c51b8c09017e0402065c357002102fe05f80c98a3a148c25d40bf89ca02d661b8a3701b50216003882480a7014c02d804505c502061cd893c80ab04ac07580f3110500ee1fe84b0806f0f444ff40178022005c01b833501a60fc43d0403781aa005e008871b002e085c01b808100fe0214041803b158a0d941c580d9074e0e941f889ab0346015405a81410d5a07dc43a40b58e760fc40a04081806e03f419b403b80fe1f440414037802e086c01b80b501020d9c0088017010208f4054803b043600dc05a853107e20d5c06480bf0f7d032603b801101b21c6c05780c1024102fe008803706ae03640bb40b580220fc41f78103071d020601d8011006e0fc41ab835301b2005c10c871b000e090c05a80d11622020408e8175017e016c38e40bf8342016c01989a117ba1aaa040c017002200dc1f880b501a22c44060821906ae03641a9800513f600bc085817501021aaa05ac0110e3600dc1ab80d900ee0fc41a9800515fe035c0ba807b0f7e27ec0178081022900ee008803707e20d5c06c80170432085c11f85d5015200ec00b821b006e08fc10b82190baa02d400883f107de036406080d1066e178417a87830a4619343d940b580221c6c054807707e20fbc1ab80d90076030406883370bc20bd40ae852d095a169201dcaff02ea1efa01bc01101b2005c38d836b066a01ec0688b3b074e00dc35188dd12ce255c01d84330536183c2ec80b5047a001c45886b503ee173205ac8dd015223343dd8095040a06e405a40a1807a1cfa028c03d0e9100de19a80d100221c6c59d83a5006d00e606586aa806f03243554017814201441138011074e00e4088885f020a17845f08b11006e0cdc17a840505ee1dcc06c8353017e088c08f80e9002d048635886bd02421a8c0f0869882431a2c34486950d260934136405d912a135444b401780220e9c5f08405002e0d4c060805b0406163c4f0805c81d303a43de411f802e27ec017805d80ba1aaa088c0d10071028600880390182028406c82088143041401c8051014200441ab80c101b203441f88179066e2c4437082f705ea0582050c011020a0d4c1ab846900b600e406080510222028406c8177168904163bf803880c71afc34c85350d8500e6028822700221c6c57f80d7020a30041978b3b00c60f041d28759023e06a41d289a1024213e409289f100b6225443f888d109a221c01c8856828322340c6887e82430e9420a8ada823f047c27a814d09f5047e0088b3b074a2bfc00880d9023d041600880d915fe035c042835306ae0fc40bb8104822b1d5c3aa86fb0e9205243a841058f7e27ec4344051802201441e183c518360cdc1f8857280a308a400880d900a20e9c1f883ed066a0cbc06883c10eb204140e18208820b08a4008805107e20cd406883ed065e0f043ac8509010e01dc1d283a701b204145868ae50aba10ec02d80a303361462052c0a50d550416008871b020a1c4c05480c90f75041608286ab0192016c43740c9867a1ac2028c2290242034459d838f1352142402881890152071c064410583e607bc3a14051824203440088b3b06ae0d4c043808501b22c3408281150282016c028414183520e3a08ac19900b605dc08a41218022036419a8b1106a60d5c08e811f80b605dc434411d81ae2bec085c6e102cd032e19e83470ec50326085811d0192032c462411d8f36233a085c93f1196031c46b410381a2178205cc289084602e2080c05b014903ee10987b881f320a44118109104103ce07582b5111d03b647a8beb10a503ae09582bf05662212049c23d0125029605287b70c860fd206fc2a705420ec205ec37b05862b3205dc1f503f207ac39140b794ea2742056c1f503d61c7a055c1ad0c0a0822052c7b710fa0ab4442409786ca02aa046c3d30ad9020638b886080fb29d41b4406f87a228fa036c0bd00da120c081406d811a1db2035c419083e13f2034c44b0289002e005829680b3002c1a5404180fa02da01ac4151429008622f82630a7500661948a7480231aec005c0190d1a008400583db008201640088397043e1ae401a844d073e1aaa01ac0970ce1002e0088021072e1ae400580351756) (ReplayFast.packedGroup 6 0x16144a7800d0b0a062402d802d001a16140af896280bb057c00681890b0a016c0b081c880831e44085878a805302dc01b401d822e21fa006c15f001a00740c4818f0082071c02e8079091e06b401440798082003400e81c7082a063c0c4805d0872101c237814302ca15ec2c0863f15aa1f140c3803701060a040d680f080bb0bc406781aa8083003400e8189031e010403980a9009a03740628079025e00dc4f2809b13a1011e02289b502e60672020c00d0082011401f81a8808306244fb801d001a05e4514400d82f6057c006805d0312063c0238645014e076402d805d008201440c786b9016600740c480a903ea1c82053c05d0082011c00e8189031e076c223812b01522794062812e805b045c449400d80ba06240c780470c8a16042bd8a1f0e5210f4320800d019e292417a802d080a2c9c3ce80a2805b106c053400d808e06240c78641001a01740b78327015a0f1c1b4802d05022bfc201402d842a08740238189031e190400286450af6287c2c084eb005a288408340ad8312063c023805d0e52035a03cc1cd0f1901760c4804702be2764026404180ba057c0c4818f008e19142bd81d9143e01441c980790bae01040704079831e01740c4804713ca190202ec15f00ba0624035c8dd022e238202ec01d11b1011e0c4805b02be00740904041823a02b200ec18900ba057c0b08189003a07240128148803b062432b802b050200740d681750052065a00ec457031e062432b802b05b215ec2c0817b02be010406180d1003a13bc412401d862e0074179850c808301440c786b90262062453b807905b215ec0af816101b2010412d81d901ae196402389f100d5036643980d910d905860c78189051605840028a9f038312ac0e14161831e06241458179055226d420083f9033a17fc106412f8bae20bc08b883281fb03f446d41258f1e1af2090c18902c100b60168124815706340c1404d809a26dc0e4837d024202ac145404d935a01cc1be8121009a02ae068819c809b01cc1be81210c8a013461687ab039a00e41d8803109f613d402883ff025204bc0998847038208a412d89990156080a0e6c791022e1e220e4c88d1126042c44341c782f2061451f41c586ea00da0e1c197006e00ac14783fd07f21e520bfcb0313f9054621e817f02a106fe10587c7041106f60b18010829b053444840fd91b203f446e40dd907e20ec08b88428093012406e41bb9802069a0a4ca0f0351022e0bf808a8207047c4ad4101820604044b541118222253a07cc149172501be07680f90112207440a8109102d004603780108373261c008414f829e004209ec13d002106d651a801080ff01fc0084019803200420d9c359002103a60748010806700cc0084037806e00420d8c591002106be32d8010835b133400841ab8e3600420d4c7250021069e5738010834b150c00841a18ade00420cfc1bd00210676580801083372bdc008419995f200420cbcae9002106563278010831f0e9c008418d874a00420c4c3ab002106161a7801083070fcc008417f87de00420bdc3ed002105e61e8801082eb004438d8b010e520e9c23441738022283c00f81ed1325050e008814307a2138c0898a6915d1055e008834f095e055c38d413b827600420b7c011075612aa0b6c3530021015e448805710e905a64488b73108904ae00883f10af60eac09541678be200420b2c9930021041e4768859020e213a0b1c2f1017d02463c78090827f04fc4484161829622320afc3f10021039613180e482bb027444889a10299055617f87628097012c148404183ea01020a8c9971859053e1f8893e829b221c080887e80f3161403c414b910e03f443f4149845a19c202ec05d03261ac408e888c80bb064c4d0889300220fc40c98c09134200441f78ae70d7a0174190809c828b0eec5634137912221fc075888c81ef046c07b407f8b2e0f4417883c700ee2bc41bb832d0882141c2b083d1069e18c403f813707620a145188bfb00121f14038414387560d720a0c2cf059a211a09dc3a515f1038e20f806681c320e42c2884080d704ec07180e109f601ac133413f9126047c43f409d9122224c0888886811b0274046413d80660e2a02cc5bf00b1014e02980d2824b04940d8412b855201ca092cb99164d03de07b85748243110c61640598556016208fc2bd0d55047619e86aa82370e8c355411785761aaa08ac3990d55044615b86aa82170ad4355410585661aaa081c2b10d55040615786aa81fb0ab435540fb857e1aaa07bc4530d55000615a8000806b138c01a408d811a0042072c0e5002103ce2038b1481d70ae435540e986a618cc2b7401987da0062070c073065a13ea06ec0190551029643780a5104d03661b8883881a7046c17686aa81930e6c3b0400b883e26f2000c0590016186c00082c0817f125c245840717c50296044881a80ab0bac02a86aa80e70b9c052406583d20a62028c0d90021005e25a80168087120c30f403387760fca018c01107a6010c0198051006100ce019801101c2080c02140518b062b9a021c0cb00ca004407080430756016c06c805100e603a4054c13d0d5501ce00880430756038403980d900b613bc074885880e71e4c0084065817e126c06984f480a300441d580bf051230244288a368087178c008404183e207ac385403380220f4c06484950912))) (q (q (ReplayFast.packedGroup 6 0x464468893002210f400580268023005400788930022223400a8029110e12ac046801511260044017888d001a00a44438051005600641998a470146082c4ee82090126001a00cc4ab003100be4468029110e12ac40f8089003220aa015c41b08cd00a614980279342052a008c893002a22342558011029610640144011802a00344498469095600440bc843d004e01244f94011887a05e400882f109c6058c0674029801a06ac01b8469014212ea013c00d08d205e42718a691421007e00683b1039212ac0e24015802a006e09b801b1122224c07d888c8037060c0bc89a0802b005409f80cb095605a42fe802f1122045408d86b91126027444c808b051a102c44d8587071a225405a842d09fe1dd43bb809708fa062c1fb4015802a0a4c00d814c802b221c00a80cb087a05a402b8a71004e068c4348051060205fa00ac891019611a400a816900ae15f45cc838c802b045435c4001800223740c2800111ba05b400088dd00560054470811f11b2064c42240158002237442282df0051000600088d9002a018401480350062000446c8041067200cc00f838b00aa236c46f801500ce1ae401d836d11cd00d600088d90052010419c801f0fae01544708015036a038c4e7889f11c6136c0aa401f8052000446c82c71089005600088d9002a007c20c803511b6041446f89bd108900d600f800111b226ec422401f802a000446c88e1021621144ed88da802b000446c80410331000600f801502f2000413d833901d603f446f8845087a003402381bd08d1007e422801500020b840cc401580020ce4422802905c20b4400f801503421d8c06d8c0105f600d4471401f908a000401480b3007e0b8419c803305a20e2c46f803113f2227c17e80c90ec90006470801f11aa013c45c8089113e000426d88e3026a001a027c01f108a0ce4035804f059e238413d8bf111ca13645f9889f05fa0164281404f803e0ce4035827b009e0b8a00fc27b02ca0ce403588e10002134c26d84d911c6235447281350332007c257805108ed007e16788448003211400f8199003e0be4470833900d60b3c00088da803f013c422801f067201ac13d8a4305c501860278339030628b420c80710329013e422805b0672010446c884505c20b3c47088db009e000417d82fd11c6227c00f88d5026a018403a82f70661013e26d84d911c623544728aad144e234408488d2802b134c01c804f002a23645168419052201c60178168802b134c46a803900e2238c26b88e5081e21141688a2711b603a44f188d317e623144d28015113d01c601c833900e2060c1de80db006a0cbc168884480e300e4027c2e11089010616b88448057057c46f402980b6211200dc19102d1003e00683b080170664006800f030a006c0d5802900562914027800b083e29dc42380ed008200dc05084bb0992182404d402b8332003401483b1003606a4007818505e205e450881c70056072c5348a7701da01045d080828053006c0d4818502f200a40388a11039621a2038c199003600a40d5800d148a013c16b8868809f06a40c281791452072c0394029803606ac0c2817902ae00a402780ad084e2b4c5298a10809f055c027805102ed013e0d581a9001e05e427384eb15c2072c4234029833200340bc82770412082c0b8817702fa127c25f8ae10226096c09382850b3203ca00dc199001a003c0c282f102f2037c00d8029038e28a40568135009e05044fe84cf14a1013e0bc82f1030a003c0cc800d01be006c01481c7145204d405683b114da146415280bf13f900a600689eb058602f41d8804d14ee29d428c822104ee06fa00dc199001a037c17881790036013c50b82c30f0a00a2027c199001a037c0c28179170e28a200dc51b10d1003e0c2817903060314027800f142e033453082f102f20b0c3c28a750151003e0628179030a013c00d844b01aa28a403882f1001e0a0c53a8645059e0334434407193f2034a007c1c7094a0ff40c28179145201f4007800900e101f60c2817914520314066804f05e227e43c2807d006d03560cc8a6505aa10540e3401b818a112c0bc801b01ae106416280d5034d035e00d80c50896071c20a819901ab0034531401b80360334062804f030a05e406a8a1713f228a200dc0c5003602b206ac85911da043443140cd818a298402781850ca2054c4f940c58352192c0d540c38236033205bc00d030502ce17082d101d102b60e3813902c902a632281a902b606aa053c6b106861afc01886bc804b07b40128a0f0352064a050c00d06c60ec204dca77109102360bd87ce80f31ad40fb80a080972234044881e80632bb402886a30096003401881670792051435c86c10d8630543338078810b00340cc404b88c200341aa816703320214025858d0cc6039c223829d0ac9021626280871439012e0288355169e00340cc84610406023425f8617034a15940ac8181013603a4150804b01a6278c4c8831b16ca035a025c067009608f4042409b801a06642308bf1065a019c42a408d86aa059c230800d14fa13d450e81bb02e204a4099849901aa0a7c24687d4810b05c4042407988c208bc1aa859f0b42143c23d81b109ea077c25a85e880bb01744ac8103129101760808111129900ee01d8b53163100b604681b8803b067c006c15f0312017402d800d003a2232006c05d001a) (ReplayFast.packedGroup 5 0xc401a8029116d00260b6801d00360024017401b8492048c136801a802300f401a8007006e22da006c16d003a262c028800d0daa262c00882410d2a1ac43a281ef04de00b408c85f48023262c008802b0e8200ec39940118d4e00b403286a0801b05b400e86c10d620034124826d0065003602886a280031afc00186bf001a01440b6801f00ee021401080b700020cb41508adf039e2f2c008812c800318cc0688000803f05b435f800d007e0a7400f80d1027900fe02886a30d8603d435f80330d720f7458485f307d205b400e8aa10d0a09b4005867e80130d0c003803d01f217e42e98009012100ee122826d0ed100160028a12807300140924037800a01b200fc005003d00d600283fa8067001435e4031800a1a92017c0050d9900b600286ce805700143b14029890603fa013c0af0029009609d80148047003403f401f82da008a00dc0050de1005e0bc81468027036c0f24011800a05da000c00100a900260b688b0800b0024267800902d600240438009000a00440658013009a2bfa009c0cb0012131400883351436001427a833300a20a7c57f8013005a2e6c2108017140a001c065806e802f002426280cb00220cd450d8051001a001c052807900962272009c007001a032c1058099014900160088009098a032c0db8013066a0b340024013810e0022008c009098a021c0cd400980a20044018800880231afc009825b0d4607dc13785f70b9217cc1f48aed01ea159c00886c315fa1ae406080170a620e3c00d8a61037d005e0fb801680370764530838e80271a8c0fb826f0bee17242f983e915da03d42b380110412004c00cc6c300c6005e07b85af053a005a009c5670d72157c077808080231a8c00886b9031a0022008c00d0d7e2bb4007cafd0d85002602d80cb00360054006800f0182082405d8874800b27640084003801a000c0028009004a0172004c00d00060274002c00500b60022002c013000a061414540098006003409f4005801a00640bc800300b6034c009801f061e0c1c3a381af001200144e8401f8026006402d8003001a07040694019801a000c02d80d30516004e001800d0332016c09f80b90029000e001805b001a0664255801502a20572001c05b001a006a000c01500021f5c310800101d20052000c019002a0b2c02280010006031c32988cd0d720e6c0d980a680070054168896b058e2534165896100320114000865300a60c6c4fc88cf002623dc45980950a0618043df86b90162000c02f88c300d204244864019853a005602d801502be004600a84ab0022113c0e4888d022e21fc00c817b001a0ec460487cf09ea00e200cc44f003d)) (q (ReplayFast.packedGroup 3 0x7dc00486b10d8600cc1a1824904de2bf42f985f90bee1ae41f485d30b92001c57d807b011d001e003801900010016004800500261a8c01980010ce207dc03b84b504de17e435885cb0085001600080db000a0e4c0d0811a800b1a8c002800d0d710016000800703ee0014102893f029e063401c893a800b000400381f70b2a036c060801501560ce40a78005021d0036007800080131a8c00081f7094e000c361867115fa10dc35c85f70bb60022005c02701850026000813b004a02bc06140078ace0002001caf10332008c00b8adf0a0e027a000c6bf0002002c001898b00a20034358816d003a001c01e80110012) (ReplayFast.packedGroup 1 0x14400086a303ee000c371800a800700043518005000604ec00786b88007000c002c001000a1a8c0fb86c10d6200cc6018298800b1a8c000800501ca)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16295 : (runProg 6 (evenMask 217) (s16295,get4 s16295 0) p16295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h24 h42 h64 h72 h76 h78 h79 h80 h84 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4161 u14 14) u42 42) u78 78) u106 106)
  have u81 := (R (R (R (R Z4162 u14 14) u42 42) u78 78) u106 106)
  have u33 := (R (R (R (R Z4163 u14 14) u42 42) u78 78) u106 106)
  have u97 := (R (R (R (R Z4164 u14 14) u42 42) u78 78) u106 106)
  have u20 := (R (R (R (R (R Z5081 u14 14) u42 42) u78 78) u84 84) u106 106)
  have u4 := (R u20 (R u12 (R u8 Z158 8) 12) 20)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s16295 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6636,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1452,(R u113 Z2512 113),Z3632⟩,⟨⟨(R u103 Z342 103),(R Z6848 u4 4),(R u103 Z342 103),(R u103 Z342 103)⟩,(R (R Z1736 u33 33) u42 42),Z2749,(R (R (R (R Z5108 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R Z7573 u24 24),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,Z1943,(R u113 Z2921 113),Z5555⟩,⟨(R u93 Z1287 93),Z2229,Z3092,(R Z5960 u4 4)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6734 u4 4),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u93 Z1492 93),(R u113 Z2555 113),Z3756⟩,⟨⟨(R Z455 u77 77),(R (R Z6958 u64 64) u128 128),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u103 Z1798 103),Z2777,(R (R Z5137 u14 14) u78 78)⟩,⟨⟨(R Z1117 u24 24),(R (R (R Z7651 u24 24) u64 64) u128 128),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u103 Z2009 103),Z2979,(R (R Z5656 u42 42) u106 106)⟩,⟨Z1344,(R u12 Z2261 12),(R Z3182 u64 64),(R Z6056 u24 24)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6772 u4 4),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u93 Z1535 93),(R u113 Z2612 113),Z3827⟩,⟨⟨(R u79 Z557 79),(R (R Z7136 u64 64) u128 128),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1845,Z2820,(R (R (R (R Z5176 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨Z1145,(R (R Z7722 u64 64) u128 128),Z1145,Z1145⟩,(R u8 Z2045 8),Z3030,Z5724⟩,⟨Z1389,(R u109 Z2322 109),Z3318,Z6252⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6822 u4 4) u24 24),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1594 93),Z2671,Z3880⟩,⟨⟨(R Z908 u17 17),(R (R Z7387 u64 64) u128 128),(R Z908 u17 17),(R Z908 u17 17)⟩,Z1864,(R (R Z2866 u24 24) u64 64),Z5441⟩,⟨⟨Z1197,(R (R Z7802 u64 64) u128 128),Z1197,Z1197⟩,(R Z2082 u72 72),Z3049,(R (R Z5796 u42 42) u106 106)⟩,⟨Z1414,(R Z2456 u64 64),Z3495,(R Z6480 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6656,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1464 u76 76) u84 84),(R u49 Z2523 49),Z3639⟩,⟨⟨(R u8 Z357 8),(R Z6856 u4 4),(R u8 Z357 8),(R u8 Z357 8)⟩,(R (R Z1759 u97 97) u106 106),Z2762,(R (R Z5115 u14 14) u78 78)⟩,⟨⟨(R u20 Z993 20),(R (R Z7604 u64 64) u128 128),(R u20 Z993 20),(R u20 Z993 20)⟩,Z1962,(R u113 Z2934 113),Z5586⟩,⟨(R Z1304 u81 81),(R Z2236 u111 111),(R Z3100 u128 128),(R Z5992 u4 4)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6742 u4 4),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u93 (R Z1499 u77 77) 93),Z2574,Z3761⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z6979 u24 24),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,(R Z1815 u97 97),Z2781,(R (R Z5148 u14 14) u78 78)⟩,⟨⟨Z1125,(R (R (R Z7666 u24 24) u64 64) u128 128),Z1125,Z1125⟩,(R u103 Z2016 103),Z2990,Z5666⟩,⟨Z1350,Z2276,(R Z3207 u128 128),(R (R Z6168 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6794 u4 4) u24 24),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u29 Z1557 29),(R u113 Z2616 113),Z3848⟩,⟨⟨(R u12 Z575 12),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u12 Z575 12),(R u12 Z575 12)⟩,Z1850,(R u103 Z2829 103),(R (R Z5182 u14 14) u78 78)⟩,⟨⟨(R Z1172 u24 24),(R (R Z7740 u64 64) u128 128),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u8 Z2050 8),Z3034,(R (R Z5754 u42 42) u106 106)⟩,⟨Z1394,Z2329,Z3333,Z6288⟩⟩,⟨⟨⟨(R u8 Z251 8),(R (R (R (R Z6828 u4 4) u24 24) u64 64) u128 128),(R u8 Z251 8),(R u8 Z251 8)⟩,(R (R Z1628 u24 24) u64 64),(R Z2679 u84 84),(R (R Z5088 u14 14) u78 78)⟩,⟨⟨Z929,(R (R Z7500 u64 64) u128 128),Z929,Z929⟩,Z1868,Z2872,Z5470⟩,⟨⟨Z1229,(R (R Z7816 u64 64) u128 128),Z1229,Z1229⟩,(R (R Z2133 u97 97) u106 106),Z3054,(R (R Z5801 u42 42) u106 106)⟩,⟨(R u12 Z1419 12),(R (R Z2460 u16 16) u64 64),Z3536,Z6512⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6704,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u29 Z1474 29),(R u49 Z2530 49),Z3649⟩,⟨⟨(R (R (R u8 (R Z379 u4 4) 8) u16 16) u24 24),(R (R (R Z6868 u4 4) u64 64) u128 128),(R (R (R u8 (R Z379 u4 4) 8) u16 16) u24 24),(R (R (R u8 (R Z379 u4 4) 8) u16 16) u24 24)⟩,(R (R Z1763 u97 97) u106 106),Z2769,(R (R Z5124 u14 14) u78 78)⟩,⟨⟨(R u93 Z1070 93),(R (R Z7626 u64 64) u128 128),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1971,Z2947,Z5605⟩,⟨Z1323,(R Z2241 u111 111),(R u45 (R u29 Z3115 29) 45),(R Z6008 u4 4)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6756 u4 4),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u29 Z1505 29),(R u49 Z2579 49),Z3765⟩,⟨⟨(R u12 Z521 12),(R (R Z7015 u64 64) u128 128),(R u12 Z521 12),(R u12 Z521 12)⟩,Z1821,Z2785,(R (R (R (R Z5158 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨Z1135,(R (R (R Z7677 u24 24) u64 64) u128 128),Z1135,Z1135⟩,(R (R u103 Z2025 103) u111 111),Z2999,Z5676⟩,⟨Z1356,(R (R Z2292 u76 76) u106 106),(R Z3234 u64 64),(R Z6188 u24 24)⟩⟩,⟨⟨⟨Z139,(R Z6807 u4 4),Z139,Z139⟩,(R u93 Z1580 93),(R u20 Z2646 20),Z3866⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z7319 u64 64) u128 128),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,Z1854,Z2835,(R (R Z5190 u14 14) u78 78)⟩,⟨⟨Z1179,(R (R Z7762 u64 64) u128 128),Z1179,Z1179⟩,(R u103 Z2059 103),Z3041,(R (R Z5770 u42 42) u106 106)⟩,⟨Z1406,(R u109 Z2357 109),Z3393,Z6412⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R Z6833 u4 4),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u113 Z2713 113),(R (R (R (R Z5095 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z7530 u64 64) u128 128),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,(R u109 (R u103 Z1899 103) 109),Z2882,(R (R Z5490 u42 42) u106 106)⟩,⟨(R (R Z1248 u72 72) u84 84),Z2209,Z3072,(R (R Z5838 u42 42) u106 106)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R u80 Z2479 80),Z3613,(R (R Z6532 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6719 u4 4) u24 24),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u93 Z1486 93),(R u113 Z2551 113),Z3689⟩,⟨⟨(R u65 Z440 65),(R (R (R Z6882 u4 4) u64 64) u128 128),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1789 u33 33),Z2773,(R (R (R (R Z5131 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨(R u93 Z1083 93),(R Z7638 u24 24),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1975,(R Z2970 u42 42),Z5616⟩,⟨Z1336,(R u12 Z2251 12),(R u109 (R u93 Z3150 93) 109),(R Z6024 u4 4)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6768 u4 4),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u93 Z1528 93),(R u113 Z2602 113),Z3799⟩,⟨⟨(R u79 Z551 79),(R (R Z7067 u64 64) u128 128),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1829,Z2796,(R (R (R (R Z5172 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨Z1140,(R (R Z7704 u64 64) u128 128),Z1140,Z1140⟩,Z2030,Z3018,Z5706⟩,⟨Z1360,(R u45 Z2303 45),(R (R Z3260 u111 111) u128 128),Z6220⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z6818 u4 4) u24 24),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u93 Z1590 93),Z2660,Z3876⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R (R Z7361 u64 64) u128 128),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,Z1860,Z2846,Z5427⟩,⟨⟨Z1190,(R (R Z7781 u64 64) u128 128),Z1190,Z1190⟩,Z2067,Z3045,Z5777⟩,⟨Z1410,(R u45 Z2383 45),Z3427,(R Z6452 u24 24)⟩⟩,⟨⟨⟨(R (R Z299 u72 72) u78 78),(R Z6840 u4 4),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,(R Z1654 u128 128),Z2731,(R (R Z5100 u14 14) u78 78)⟩,⟨⟨Z979,(R (R Z7556 u64 64) u128 128),Z979,Z979⟩,Z1924,(R Z2890 u128 128),Z5529⟩,⟨(R (R Z1253 u72 72) u84 84),Z2219,Z3082,(R (R Z5851 u42 42) u106 106)⟩,⟨(R u20 (R u12 Z1433 12) 20),(R u113 Z2506 113),Z3617,Z6564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6644,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R (R Z1460 u76 76) u84 84),(R u113 Z2515 113),Z3633⟩,⟨⟨(R u79 Z343 79),(R Z6849 u4 4),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1737 u33 33) u42 42),Z2750,(R (R Z5111 u14 14) u78 78)⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R (R Z7577 u24 24) u64 64) u128 128),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1948,(R u113 Z2927 113),Z5582⟩,⟨(R u93 Z1292 93),Z2230,Z3094,(R Z5980 u4 4)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6735 u4 4),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1493 93),(R u113 Z2556 113),Z3758⟩,⟨⟨Z459,Z6966,Z459,Z459⟩,Z1799,Z2778,(R (R (R (R Z5141 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨(R Z1119 u24 24),(R Z7655 u24 24),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u103 Z2010 103),Z2983,Z5660⟩,⟨Z1345,(R u12 Z2262 12),Z3202,Z6080⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6773 u4 4),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1552 u78 78),(R u113 Z2613 113),Z3829⟩,⟨⟨(R Z562 u76 76),(R (R Z7157 u64 64) u128 128),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1846,(R u103 Z2821 103),(R (R (R (R Z5177 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨Z1146,(R (R Z7726 u64 64) u128 128),Z1146,Z1146⟩,(R u8 Z2046 8),Z3031,(R (R Z5735 u42 42) u106 106)⟩,⟨Z1390,(R u109 Z2323 109),Z3326,Z6256⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6823 u4 4) u24 24),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 (R u79 Z1595 79) 93),(R Z2676 u84 84),Z3881⟩,⟨⟨Z926,(R (R Z7391 u64 64) u128 128),Z926,Z926⟩,Z1865,Z2867,Z5454⟩,⟨⟨Z1198,(R (R Z7807 u64 64) u128 128),Z1198,Z1198⟩,(R u109 Z2121 109),Z3050,(R (R Z5798 u42 42) u106 106)⟩,⟨(R u20 Z1415 20),(R Z2457 u16 16),Z3498,(R Z6484 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6676,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1465 u76 76) u84 84),(R u49 Z2524 49),Z3642⟩,⟨⟨(R (R u8 (R Z375 u4 4) 8) u16 16),(R Z6857 u4 4),(R (R u8 (R Z375 u4 4) 8) u16 16),(R (R u8 (R Z375 u4 4) 8) u16 16)⟩,(R (R Z1760 u97 97) u106 106),Z2763,(R (R Z5116 u14 14) u78 78)⟩,⟨⟨(R u20 Z998 20),(R (R Z7611 u64 64) u128 128),(R u20 Z998 20),(R u20 Z998 20)⟩,Z1964,(R u113 Z2939 113),Z5587⟩,⟨Z1307,(R Z2237 u111 111),(R Z3101 u128 128),(R Z5996 u4 4)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z6747 u4 4) u64 64) u128 128),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u29 Z1501 29),(R u49 Z2576 49),Z3762⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z6981 u24 24) u64 64) u128 128),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,Z1818,Z2782,(R (R (R (R Z5150 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨Z1128,(R Z7668 u24 24),Z1128,Z1128⟩,(R u103 Z2019 103),(R Z2993 u106 106),Z5668⟩,⟨Z1353,Z2285,(R Z3208 u128 128),Z6172⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6795 u4 4),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1564 29),(R u113 Z2617 113),Z3854⟩,⟨⟨(R u12 Z581 12),(R (R Z7247 u64 64) u128 128),(R u12 Z581 12),(R u12 Z581 12)⟩,Z1851,(R u103 Z2830 103),(R (R Z5187 u14 14) u78 78)⟩,⟨⟨Z1175,(R (R Z7747 u64 64) u128 128),Z1175,Z1175⟩,(R Z2051 u39 39),Z3035,Z5757⟩,⟨Z1395,(R u45 Z2331 45),Z3335,Z6360⟩⟩,⟨⟨⟨(R u8 Z263 8),(R Z6829 u4 4),(R u8 Z263 8),(R u8 Z263 8)⟩,(R (R Z1629 u16 16) u64 64),(R Z2680 u84 84),(R (R Z5089 u14 14) u78 78)⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R Z7501 u24 24),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,Z1869,Z2873,Z5471⟩,⟨⟨Z1231,(R (R Z7822 u64 64) u128 128),Z1231,Z1231⟩,Z2189,Z3060,Z5811⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R Z2461 u16 16) u64 64),Z3564,Z6516⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6708 u64 64) u128 128),Z35,Z35⟩,(R u29 Z1477 29),(R u49 Z2532 49),Z3651⟩,⟨⟨Z406,(R (R (R Z6873 u4 4) u64 64) u128 128),Z406,Z406⟩,Z1765,Z2770,(R (R Z5125 u14 14) u78 78)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7629 u64 64) u128 128),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1972,Z2953,(R (R Z5610 u42 42) u106 106)⟩,⟨Z1327,Z2242,(R u45 (R u29 Z3121 29) 45),(R Z6012 u4 4)⟩⟩,⟨⟨⟨Z87,(R Z6758 u4 4),Z87,Z87⟩,(R u29 Z1507 29),(R u49 Z2587 49),Z3771⟩,⟨⟨(R u12 Z522 12),(R (R Z7021 u64 64) u128 128),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1823,Z2786,(R (R Z5159 u14 14) u78 78)⟩,⟨⟨Z1136,(R (R (R Z7681 u24 24) u64 64) u128 128),Z1136,Z1136⟩,(R (R u103 Z2027 103) u111 111),Z3005,Z5679⟩,⟨Z1357,(R (R Z2294 u76 76) u106 106),(R Z3235 u64 64),Z6192⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z6810 u4 4),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,(R u93 Z1581 93),(R u20 Z2648 20),Z3868⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z7331 u64 64) u128 128),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,Z1855,Z2840,(R (R Z5191 u14 14) u78 78)⟩,⟨⟨Z1180,(R (R Z7765 u64 64) u128 128),Z1180,Z1180⟩,(R u103 Z2061 103),Z3042,(R (R Z5771 u42 42) u106 106)⟩,⟨Z1407,(R u109 Z2358 109),Z3395,Z6428⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R Z6837 u4 4),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,(R u80 Z1640 80),(R u113 Z2714 113),(R (R Z5096 u14 14) u78 78)⟩,⟨⟨(R u20 Z941 20),(R (R Z7538 u64 64) u128 128),(R u20 Z941 20),(R u20 Z941 20)⟩,(R u109 Z1905 109),Z2885,Z5505⟩,⟨(R (R Z1250 u72 72) u84 84),Z2212,(R Z3075 u64 64),(R (R Z5840 u42 42) u106 106)⟩,⟨(R u12 Z1429 12),(R (R Z2482 u111 111) u128 128),Z3614,Z6552⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z6720 u4 4),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1488 93),(R u113 Z2552 113),Z3690⟩,⟨⟨(R u65 Z441 65),(R (R (R Z6883 u4 4) u64 64) u128 128),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1791 u33 33) u39 39),Z2774,(R (R Z5132 u14 14) u78 78)⟩,⟨⟨(R Z1091 u81 81),(R (R (R Z7642 u24 24) u64 64) u128 128),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1976,(R Z2972 u42 42),(R (R Z5618 u42 42) u106 106)⟩,⟨Z1341,(R u12 Z2252 12),(R u109 (R u93 Z3151 93) 109),(R (R (R Z6028 u4 4) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6769 u4 4),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u93 Z1530 93),(R u113 Z2603 113),Z3813⟩,⟨⟨Z554,(R (R Z7094 u64 64) u128 128),Z554,Z554⟩,Z1830,(R u103 Z2816 103),(R (R (R (R Z5173 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨Z1142,(R (R Z7711 u64 64) u128 128),Z1142,Z1142⟩,Z2042,Z3026,(R (R Z5710 u42 42) u106 106)⟩,⟨Z1368,(R u109 Z2314 109),(R (R Z3261 u111 111) u128 128),Z6224⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z6819 u4 4) u24 24),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,(R u93 (R u79 Z1591 79) 93),Z2662,Z3877⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R (R Z7369 u64 64) u128 128),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,Z1861,Z2852,Z5428⟩,⟨⟨Z1193,(R (R Z7786 u64 64) u128 128),Z1193,Z1193⟩,Z2068,Z3046,Z5778⟩,⟨Z1411,(R u45 Z2385 45),Z3434,(R Z6456 u24 24)⟩⟩,⟨⟨⟨Z300,(R Z6841 u4 4),Z300,Z300⟩,Z1712,Z2734,(R (R Z5101 u14 14) u78 78)⟩,⟨⟨Z980,(R (R Z7560 u64 64) u128 128),Z980,Z980⟩,Z1936,(R Z2891 u128 128),(R (R Z5544 u42 42) u106 106)⟩,⟨(R u29 Z1255 29),Z2223,Z3086,(R (R Z5852 u42 42) u106 106)⟩,⟨Z1440,(R u113 Z2507 113),Z3618,(R (R Z6568 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6648,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1462 u76 76),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3635⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z6850 u4 4),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,Z1750,Z2754,(R (R Z5113 u14 14) u78 78)⟩,⟨⟨(R Z988 u81 81),(R (R Z7587 u64 64) u128 128),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1953,(R u113 Z2928 113),Z5584⟩,⟨(R u93 Z1293 93),Z2231,Z3098,(R (R Z5984 u4 4) u24 24)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6736 u4 4) u24 24),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u93 Z1495 93),(R u113 Z2557 113),Z3759⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z6970 u64 64) u128 128),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R u103 Z1808 103),Z2779,(R (R Z5144 u14 14) u78 78)⟩,⟨⟨Z1122,(R Z7657 u24 24),Z1122,Z1122⟩,(R u103 Z2013 103),Z2985,Z5661⟩,⟨Z1347,Z2273,(R Z3205 u128 128),Z6084⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z6778 u4 4) u64 64) u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u29 Z1554 29),(R u113 Z2614 113),Z3830⟩,⟨⟨(R u12 Z568 12),(R (R Z7187 u64 64) u128 128),(R u12 Z568 12),(R u12 Z568 12)⟩,Z1847,(R u103 Z2823 103),(R (R Z5179 u14 14) u78 78)⟩,⟨⟨Z1147,(R (R Z7729 u64 64) u128 128),Z1147,Z1147⟩,(R u8 Z2048 8),Z3032,(R (R Z5737 u42 42) u106 106)⟩,⟨Z1391,(R u109 Z2325 109),Z3327,Z6272⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z6824 u4 4) u24 24),(R Z244 u77 77),(R Z244 u77 77)⟩,Z1606,(R Z2677 u84 84),Z3885⟩,⟨⟨Z927,(R (R Z7394 u64 64) u128 128),Z927,Z927⟩,Z1866,Z2869,Z5455⟩,⟨⟨Z1199,(R (R Z7811 u64 64) u128 128),Z1199,Z1199⟩,(R u109 Z2122 109),Z3051,(R (R Z5799 u42 42) u106 106)⟩,⟨(R u12 Z1416 12),(R (R Z2458 u16 16) u64 64),Z3528,(R (R (R Z6492 u24 24) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6680,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u29 Z1468 29),(R u49 Z2525 49),Z3644⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R Z6862 u4 4) u64 64) u128 128),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,(R Z1761 u97 97),Z2764,(R (R (R (R Z5120 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨(R u20 Z1004 20),(R (R Z7617 u64 64) u128 128),(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1965,Z2942,Z5588⟩,⟨Z1321,(R Z2238 u111 111),(R Z3103 u128 128),(R Z6000 u4 4)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6752 u4 4) u24 24),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u29 Z1502 29),(R u49 Z2577 49),Z3763⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z6991 u64 64) u128 128),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,Z1819,Z2783,(R (R Z5154 u14 14) u78 78)⟩,⟨⟨Z1133,(R Z7670 u24 24),Z1133,Z1133⟩,(R u103 Z2022 103),(R Z2996 u106 106),Z5670⟩,⟨Z1354,(R (R Z2290 u76 76) u106 106),Z3209,Z6180⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z6805 u4 4) u64 64) u128 128),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u29 Z1566 29),Z2626,Z3860⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R Z7271 u64 64) u128 128),(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,Z1852,(R u103 Z2832 103),(R (R Z5188 u14 14) u78 78)⟩,⟨⟨Z1177,(R (R Z7753 u64 64) u128 128),Z1177,Z1177⟩,(R u103 Z2057 103),Z3037,Z5758⟩,⟨Z1396,(R u45 Z2332 45),Z3337,Z6392⟩⟩,⟨⟨⟨Z283,(R Z6830 u4 4),Z283,Z283⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u49 Z2682 49),(R (R Z5090 u14 14) u78 78)⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R (R Z7511 u24 24) u64 64) u128 128),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,Z1870,Z2878,Z5472⟩,⟨⟨Z1236,(R (R Z7826 u64 64) u128 128),Z1236,Z1236⟩,Z2197,Z3066,Z5813⟩,⟨(R u20 Z1424 20),(R u80 Z2474 80),Z3572,Z6520⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6717 u4 4),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u93 Z1484 93),(R u113 Z2549 113),Z3672⟩,⟨⟨(R u1 Z408 1),(R (R (R Z6877 u4 4) u64 64) u128 128),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1786 u33 33) u39 39),Z2771,(R (R Z5126 u14 14) u78 78)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7631 u64 64) u128 128),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1973,Z2959,Z5611⟩,⟨Z1329,Z2248,(R u109 (R u93 Z3141 93) 109),(R Z6016 u4 4)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z6763 u4 4) u64 64) u128 128),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u29 Z1509 29),(R u49 Z2588 49),Z3793⟩,⟨⟨(R Z538 u15 15),(R (R Z7026 u64 64) u128 128),(R Z538 u15 15),(R Z538 u15 15)⟩,Z1824,Z2787,(R (R Z5162 u14 14) u78 78)⟩,⟨⟨Z1137,(R (R (R Z7687 u24 24) u64 64) u128 128),Z1137,Z1137⟩,(R (R u103 Z2028 103) u111 111),Z3006,(R (R Z5689 u42 42) u106 106)⟩,⟨Z1358,(R u45 Z2297 45),(R (R Z3258 u111 111) u128 128),Z6212⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z6812 u4 4),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R u93 (R u79 Z1582 79) 93),Z2649,Z3874⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R (R Z7342 u24 24) u64 64) u128 128),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,Z1858,Z2841,(R (R Z5192 u14 14) u78 78)⟩,⟨⟨Z1181,(R (R Z7767 u64 64) u128 128),Z1181,Z1181⟩,(R u103 Z2062 103),Z3043,(R (R Z5772 u42 42) u106 106)⟩,⟨Z1408,(R u109 Z2363 109),Z3397,Z6432⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R (R Z6838 u4 4) u64 64) u128 128),(R Z296 u72 72),(R Z296 u72 72)⟩,(R u80 Z1646 80),(R u113 Z2719 113),(R (R Z5098 u14 14) u78 78)⟩,⟨⟨(R u20 Z945 20),(R (R Z7545 u64 64) u128 128),(R u20 Z945 20),(R u20 Z945 20)⟩,(R u109 (R u103 Z1911 103) 109),(R Z2887 u128 128),Z5508⟩,⟨(R Z1251 u72 72),Z2217,(R Z3077 u64 64),(R (R Z5847 u42 42) u106 106)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R u49 Z2492 49),Z3615,Z6556⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6725 u4 4),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1489 93),(R u113 Z2553 113),Z3691⟩,⟨⟨(R u65 Z446 65),(R (R Z6900 u64 64) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u103 Z1796 103),Z2775,(R (R Z5135 u14 14) u78 78)⟩,⟨⟨Z1095,(R Z7644 u24 24),Z1095,Z1095⟩,(R u103 Z2004 103),Z2973,Z5653⟩,⟨Z1342,Z2259,(R Z3179 u64 64),Z6032⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6770 u4 4),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u93 Z1531 93),(R u113 Z2604 113),Z3823⟩,⟨⟨(R u79 Z555 79),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1832,Z2817,(R (R (R (R Z5174 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨Z1143,Z7716,Z1143,Z1143⟩,(R u8 Z2043 8),Z3028,Z5711⟩,⟨Z1383,(R u109 Z2315 109),(R Z3263 u111 111),(R (R Z6232 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z6820 u4 4) u24 24),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,(R u93 Z1592 93),Z2665,Z3878⟩,⟨⟨(R u20 Z894 20),(R (R Z7376 u64 64) u128 128),(R u20 Z894 20),(R u20 Z894 20)⟩,Z1862,(R (R Z2864 u24 24) u64 64),Z5430⟩,⟨⟨Z1195,(R (R Z7790 u64 64) u128 128),Z1195,Z1195⟩,Z2070,Z3047,Z5787⟩,⟨Z1412,(R u45 Z2394 45),Z3488,(R Z6464 u24 24)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z6842 u4 4),(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1733 u33 33) u42 42),Z2736,(R (R Z5103 u14 14) u78 78)⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z7563 u64 64) u128 128),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,Z1937,(R Z2892 u128 128),Z5547⟩,⟨(R u93 Z1281 93),Z2224,Z3087,Z5871⟩,⟨Z1443,(R u113 Z2508 113),Z3619,(R (R Z6600 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6652 u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1463 u76 76) u84 84),Z2522,Z3637⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R (R Z6855 u4 4) u64 64) u128 128),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,Z1751,Z2755,(R (R Z5114 u14 14) u78 78)⟩,⟨⟨(R u20 Z991 20),(R (R Z7596 u64 64) u128 128),(R u20 Z991 20),(R u20 Z991 20)⟩,Z1956,(R u113 Z2933 113),Z5585⟩,⟨(R u93 Z1299 93),Z2235,(R Z3099 u128 128),(R Z5988 u4 4)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6737 u4 4),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u93 Z1497 93),(R u113 Z2558 113),Z3760⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z6972 u24 24),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,(R u103 Z1809 103),Z2780,(R (R Z5147 u14 14) u78 78)⟩,⟨⟨Z1124,(R Z7664 u24 24),Z1124,Z1124⟩,(R u103 Z2015 103),Z2987,Z5663⟩,⟨Z1348,Z2274,(R Z3206 u128 128),Z6152⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6793 u4 4),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u29 Z1555 29),(R u113 Z2615 113),Z3847⟩,⟨⟨(R u12 Z569 12),(R Z7235 u24 24),(R u12 Z569 12),(R u12 Z569 12)⟩,Z1848,(R u103 Z2827 103),(R (R Z5180 u14 14) u78 78)⟩,⟨⟨Z1167,(R (R Z7731 u64 64) u128 128),Z1167,Z1167⟩,(R u8 Z2049 8),Z3033,Z5741⟩,⟨Z1393,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3331,Z6284⟩⟩,⟨⟨⟨Z247,(R (R Z6826 u4 4) u24 24),Z247,Z247⟩,(R (R Z1627 u16 16) u24 24),(R Z2678 u84 84),Z3886⟩,⟨⟨Z928,(R (R Z7397 u64 64) u128 128),Z928,Z928⟩,Z1867,Z2870,Z5462⟩,⟨⟨Z1200,(R (R Z7814 u64 64) u128 128),Z1200,Z1200⟩,(R u109 Z2128 109),Z3052,(R (R Z5800 u42 42) u106 106)⟩,⟨(R u20 Z1418 20),(R (R Z2459 u16 16) u64 64),Z3531,Z6496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6692,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u29 Z1470 29),(R u49 Z2528 49),Z3647⟩,⟨⟨(R (R (R u8 (R Z378 u4 4) 8) u16 16) u24 24),(R Z6863 u4 4),(R (R (R u8 (R Z378 u4 4) 8) u16 16) u24 24),(R (R (R u8 (R Z378 u4 4) 8) u16 16) u24 24)⟩,(R (R Z1762 u97 97) u106 106),Z2768,(R (R Z5123 u14 14) u78 78)⟩,⟨⟨(R u29 Z1044 29),(R (R Z7622 u64 64) u128 128),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1969,Z2946,(R (R Z5601 u42 42) u106 106)⟩,⟨Z1322,(R Z2240 u111 111),(R Z3104 u128 128),(R Z6004 u4 4)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6754 u4 4),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u29 Z1504 29),(R u49 Z2578 49),Z3764⟩,⟨⟨Z512,(R (R Z7000 u64 64) u128 128),Z512,Z512⟩,Z1820,Z2784,(R (R Z5155 u14 14) u78 78)⟩,⟨⟨Z1134,(R (R (R Z7672 u24 24) u64 64) u128 128),Z1134,Z1134⟩,(R (R u103 Z2024 103) u111 111),(R Z2997 u106 106),Z5671⟩,⟨Z1355,(R (R Z2291 u76 76) u106 106),(R Z3233 u64 64),Z6184⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6806 u4 4) u24 24),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1568 29),Z2628,Z3861⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R Z7277 u64 64) u128 128),(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,Z1853,(R u103 Z2833 103),(R (R Z5189 u14 14) u78 78)⟩,⟨⟨Z1178,(R (R Z7758 u64 64) u128 128),Z1178,Z1178⟩,(R u103 Z2058 103),Z3038,Z5760⟩,⟨Z1402,(R u45 Z2337 45),Z3339,Z6408⟩⟩,⟨⟨⟨Z292,(R Z6831 u4 4),Z292,Z292⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u113 Z2708 113),(R (R Z5092 u14 14) u78 78)⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z7521 u64 64) u128 128),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1871,Z2879,Z5480⟩,⟨⟨Z1242,(R (R Z7831 u64 64) u128 128),Z1242,Z1242⟩,Z2198,Z3067,Z5816⟩,⟨(R u12 Z1425 12),(R u80 Z2476 80),Z3575,Z6524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6718 u4 4),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u93 Z1485 93),(R u113 Z2550 113),Z3675⟩,⟨⟨(R u65 Z434 65),(R (R (R Z6880 u4 4) u64 64) u128 128),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1788 u33 33) u39 39),Z2772,(R (R Z5128 u14 14) u78 78)⟩,⟨⟨(R u93 Z1082 93),(R Z7633 u24 24),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1974,(R Z2969 u42 42),Z5615⟩,⟨Z1335,(R u12 Z2249 12),(R u109 (R u93 Z3147 93) 109),(R Z6020 u4 4)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6767 u4 4) u24 24),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u93 Z1527 93),(R u49 Z2591 49),Z3794⟩,⟨⟨(R u79 Z550 79),(R (R Z7030 u64 64) u128 128),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1826,Z2792,(R (R Z5164 u14 14) u78 78)⟩,⟨⟨Z1139,(R (R Z7696 u64 64) u128 128),Z1139,Z1139⟩,(R (R u103 Z2029 103) u111 111),Z3009,(R (R Z5690 u42 42) u106 106)⟩,⟨Z1359,(R u45 Z2298 45),(R Z3259 u128 128),Z6216⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z6817 u4 4) u64 64) u128 128),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,(R u93 Z1583 93),Z2659,Z3875⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R Z7352 u64 64) u128 128),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,Z1859,Z2843,(R (R Z5424 u42 42) u106 106)⟩,⟨⟨Z1184,(R (R Z7775 u64 64) u128 128),Z1184,Z1184⟩,(R u103 Z2064 103),Z3044,(R (R Z5773 u42 42) u106 106)⟩,⟨Z1409,(R (R Z2381 u78 78) u106 106),Z3399,Z6440⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),(R Z6839 u4 4),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,(R u80 Z1649 80),(R u113 Z2720 113),(R (R Z5099 u14 14) u78 78)⟩,⟨⟨(R Z962 u17 17),(R (R Z7551 u64 64) u128 128),(R Z962 u17 17),(R Z962 u17 17)⟩,(R u109 (R u103 Z1912 103) 109),(R Z2888 u128 128),Z5522⟩,⟨(R (R Z1252 u72 72) u84 84),Z2218,Z3080,(R (R Z5850 u42 42) u106 106)⟩,⟨(R u12 Z1432 12),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3616,Z6560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R (R Z6730 u4 4) u64 64) u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u93 Z1490 93),(R u113 Z2554 113),Z3722⟩,⟨⟨(R u65 Z447 65),(R (R Z6931 u64 64) u128 128),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u103 Z1797 103),Z2776,(R (R Z5136 u14 14) u78 78)⟩,⟨⟨Z1114,(R Z7647 u24 24),Z1114,Z1114⟩,(R u103 Z2007 103),Z2976,Z5654⟩,⟨Z1343,(R u12 Z2260 12),(R Z3181 u64 64),Z6036⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6771 u4 4),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u93 Z1533 93),(R u113 Z2605 113),Z3826⟩,⟨⟨(R u79 Z556 79),(R (R Z7127 u64 64) u128 128),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1835,(R u103 Z2819 103),(R (R (R (R Z5175 u14 14) u42 42) u78 78) u106 106)⟩,⟨⟨Z1144,(R (R Z7717 u64 64) u128 128),Z1144,Z1144⟩,Z2044,Z3029,(R (R Z5718 u42 42) u106 106)⟩,⟨Z1388,(R u109 Z2316 109),Z3317,Z6244⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6821 u4 4) u24 24),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 (R u79 Z1593 79) 93),Z2668,Z3879⟩,⟨⟨(R u20 Z895 20),(R (R Z7382 u64 64) u128 128),(R u20 Z895 20),(R u20 Z895 20)⟩,Z1863,(R (R Z2865 u24 24) u64 64),(R (R Z5436 u42 42) u106 106)⟩,⟨⟨Z1196,(R (R Z7795 u64 64) u128 128),Z1196,Z1196⟩,Z2073,Z3048,Z5788⟩,⟨Z1413,Z2435,Z3493,(R Z6472 u24 24)⟩⟩,⟨⟨⟨(R u103 (R u79 Z341 79) 103),(R (R (R Z6847 u4 4) u64 64) u128 128),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,(R Z1735 u33 33),Z2748,(R (R Z5106 u14 14) u78 78)⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R Z7568 u24 24),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,Z1940,(R u49 Z2895 49),Z5549⟩,⟨(R u93 Z1286 93),Z2225,Z3088,(R Z5956 u4 4)⟩,⟨Z1446,(R u113 Z2511 113),Z3620,(R (R Z6628 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16295 ok16295)
