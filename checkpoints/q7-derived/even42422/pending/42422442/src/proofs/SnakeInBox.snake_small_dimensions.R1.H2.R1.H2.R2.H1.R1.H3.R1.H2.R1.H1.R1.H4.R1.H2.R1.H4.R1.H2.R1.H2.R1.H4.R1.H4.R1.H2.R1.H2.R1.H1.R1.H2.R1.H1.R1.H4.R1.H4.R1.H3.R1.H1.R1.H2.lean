import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s33509 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 1071971067906097184) (lf 57349)) (node (lf 33537050976269) (lf 864791188510081078) (lf 33537050976269) (lf 33537050976269)) (node (lf 35737953558569) (lf 117659019165736) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108003719927611542) (lf 1098969578946330662) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 1122313) (lf 3506491) (lf 1153052357631524902) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 7084261376612771282968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559213) (lf 7896026217641687826484) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 1130538762775740532) (lf 1892581) (lf 1892581))) (node (node (lf 11745222795) (lf 3187075) (lf 11745222795) (lf 11745222795)) (node (lf 11611234469) (lf 7084261378811794538524) (lf 11611234469) (lf 11611234469)) (node (lf 1035937878814244998) (lf 123159664394326) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1049465172316979368) (lf 8781713103371979554824) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 84023517438318590189256710) (lf 13087506460) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93089501971846011145191444) (lf 6715389548831227346974) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130306960629957) (lf 738675561106538518) (lf 130306960629957) (lf 130306960629957)) (node (lf 974963) (lf 828743699054985236) (lf 974963) (lf 974963)))) (node (node (node (lf 1597579) (lf 3211543) (lf 7305658340891777351716) (lf 1597579)) (node (lf 105014031999119) (lf 1135012667535679552) (lf 105014031999119) (lf 105014031999119)) (node (lf 94298575369917379513745432) (lf 7896071249239915102252) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1810635) (lf 1071957876786708536) (lf 1810635) (lf 1810635))) (node (node (lf 11342651529) (lf 3162439) (lf 8781541999571487998020) (lf 11342651529)) (node (lf 57728185999399) (lf 6641602569237720039448) (lf 57728185999399) (lf 57728185999399)) (node (lf 516151) (lf 117659824472116) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 7305586267904576503816) (lf 7315726437) (lf 7315726437))) (node (node (lf 1543675923) (lf 1335363) (lf 1543675923) (lf 1543675923)) (node (lf 34637770711055) (lf 8264916049926136627228) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535120437257) (lf 828747552714588168) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639757) (lf 1107962482066194444) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118208171532423) (lf 963857187447791646) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702322458773) (lf 7527091324072197799966) (lf 134702322458773) (lf 134702322458773)) (node (lf 1504262754050588686) (lf 138001057775648) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7986913337) (lf 1107967979624333334) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 8707755005684329529380) (lf 10000343173)) (node (lf 10625756950164884652056) (lf 13691543628) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 516147) (lf 138550008840236) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 1130531063107223622) (lf 6510321693) (lf 6510321693))) (node (node (lf 42333143932939) (lf 3424599) (lf 9076870049835984470086) (lf 42333143932939)) (node (lf 128105521160359) (lf 7896017195049270280216) (lf 128105521160359) (lf 128105521160359)) (node (lf 1441187619047669792) (lf 123157516910646) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15906676901) (lf 7674584199774221926408) (lf 15906676901) (lf 15906676901))) (node (node (lf 29139004465157) (lf 963859940656201752) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015105872015) (lf 7084369465202851627036) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595131529) (lf 1107970729612066824) (lf 128106595131529) (lf 128106595131529)) (node (lf 909359) (lf 738668406630514702) (lf 909359) (lf 909359))) (node (node (lf 31337759301641) (lf 13087604776) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638307581975) (lf 8265105202209998159902) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761491) (lf 17181925408) (lf 1761491) (lf 1761491)) (node (lf 141304224719085) (lf 936838887815544864) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617368583) (lf 3408175) (lf 1153051257985663012) (lf 2617368583)) (node (lf 88253503491431971867082756) (lf 6198808653873847435288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1400987) (lf 8265042160611307880494) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 1130534363923857512) (lf 14967038111) (lf 14967038111))) (node (node (lf 13758603405) (lf 3195235) (lf 1153056760509939822) (lf 13758603405)) (node (lf 11745468587) (lf 7896107267041817853976) (lf 11745468587) (lf 11745468587)) (node (lf 1613893) (lf 7896125307828606435400) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 8560172030501967134728) (lf 15638257863) (lf 15638257863))) (node (node (lf 12147957909) (lf 819744752848519196) (lf 12147957909) (lf 12147957909)) (node (lf 3691405331) (lf 7896125283639350624284) (lf 3691405331) (lf 3691405331)) (node (lf 51132727140365) (lf 747682759824424974) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389566579) (lf 9002749776382260445198) (lf 8389566579) (lf 8389566579))) (node (node (lf 101165338640532) (lf 864786790463569966) (lf 101165338640532) (lf 101165338640532)) (node (lf 100617327796375) (lf 8264952085320225423400) (lf 100617327796375) (lf 100617327796375)) (node (lf 134155184144532) (lf 1130534359360454692) (lf 134155184144532) (lf 134155184144532)) (node (lf 17249042624) (lf 1098979471933243424) (lf 17249042624) (lf 17249042624))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 1108013059601661984) (lf 77978150488493595035746308)) (node (lf 85837127663781805736280076) (lf 1008913531129298998) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 3825655849) (lf 7895990184446622285868) (lf 3825655849) (lf 3825655849)) (node (lf 6510272537) (lf 140748629696550) (lf 6510272537) (lf 6510272537))) (node (node (lf 9740205152082650513412) (lf 3408193) (lf 1153035866164822072) (lf 9740205152082650513412)) (node (lf 100617059360903) (lf 8264852997332330070040) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685058205) (lf 7379562419573154644020) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 630578716770140168) (lf 1876131) (lf 1876131))) (node (node (lf 783713206178758790) (lf 3416479) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11611185293) (lf 8264852999531353325596) (lf 11611185293) (lf 11611185293)) (node (lf 44535120453701) (lf 698134917183275016) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 9076870015751124008968) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834835) (lf 774706001822973982) (lf 100615582834835) (lf 100615582834835)) (node (lf 93091568025198314593222676) (lf 7895981169550786134046) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707800064226900869260) (lf 882790749182656534) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986667575) (lf 140747420729364) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1089541) (lf 3473693) (lf 1153012775078117412) (lf 1089541)) (node (lf 999903581552459918) (lf 963880284506996808) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115288719513) (lf 7896107278036934131756) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 140749837656120) (lf 1827019) (lf 1827019))) (node (node (lf 7379454317793297612932) (lf 3293511) (lf 8781587035567761784900) (lf 7379454317793297612932)) (node (lf 57727112224777) (lf 94568200896536) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575607) (lf 7379562420672666271798) (lf 12953575607) (lf 12953575607)) (node (lf 7852630117) (lf 828737101985218568) (lf 7852630117) (lf 7852630117))) (node (node (lf 82814444134824463330082835) (lf 711652308504789016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11142328850567594852390) (lf 6715398554930970476572) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7047094345) (lf 891797947497889800) (lf 7047094345) (lf 7047094345)) (node (lf 139104127590573) (lf 8560172032700990390284) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7896026205551489900690) (lf 10940039198) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002839869819446395028) (lf 7379562407478526738462) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436448841) (lf 114359611818016) (lf 5436448841) (lf 5436448841)) (node (lf 958569) (lf 7674584207470803320854) (lf 958569) (lf 958569)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 8560226089090658467876) (lf 11074117765)) (node (lf 303139) (lf 14362001475) (lf 303139) (lf 303139)) (node (lf 1564861) (lf 7084369475098456277038) (lf 1564861) (lf 1564861)) (node (lf 1843421) (lf 1130538759688732742) (lf 1843421) (lf 1843421))) (node (node (lf 9887652997285959254020) (lf 3391835) (lf 9076861048134287851600) (lf 9887652997285959254020)) (node (lf 101716168319113) (lf 7084369463003828371480) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953559225) (lf 8265042170506912530496) (lf 12953559225) (lf 12953559225)) (node (lf 1892455) (lf 1153011673687425032) (lf 1892455) (lf 1892455))) (node (node (lf 10182836931263069331460) (lf 10939990040) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1433773) (lf 9297978754052024352796) (lf 1433773) (lf 1433773)) (node (lf 1044945627757707400) (lf 698136016963354636) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040935598) (lf 936826793187606542) (lf 16040935598) (lf 16040935598))) (node (node (lf 31337759285257) (lf 900814488306475052) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 138549069316126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 1130504672546062372) (lf 14430134419) (lf 14430134419)) (node (lf 9445872513900345131228) (lf 140748494503968) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4765048839) (lf 3391797) (lf 8560118003799113007142) (lf 4765048839)) (node (lf 99517413531813) (lf 6715317487938654404632) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548349) (lf 8265060175009817395246) (lf 1548349) (lf 1548349)) (node (lf 141302345490641) (lf 140753058881640) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112711552966797) (lf 3178857) (lf 112711552966797) (lf 112711552966797)) (node (lf 15772016811) (lf 8265060162915189489688) (lf 15772016811) (lf 15772016811)) (node (lf 13758963909) (lf 8265105225299742343240) (lf 13758963909) (lf 13758963909)) (node (lf 16040911015) (lf 1153029265873731592) (lf 16040911015) (lf 16040911015))) (node (node (lf 12147925125) (lf 900805692213452828) (lf 12147925125) (lf 12147925125)) (node (lf 16308936883) (lf 8265105201110486532124) (lf 16308936883) (lf 16308936883)) (node (lf 100344237589254090412032012) (lf 1044920335231418382) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852564533) (lf 1153022669206519822) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 11677319203) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 100066832859176) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839052823) (lf 140754334023716) (lf 5839052823) (lf 5839052823)) (node (lf 141304157438144) (lf 936856480001851424) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 140753326932000) (lf 1335429)) (node (lf 990895282651873428) (lf 918841539252813888) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362543157) (lf 7896017206044386557996) (lf 4362543157) (lf 4362543157)) (node (lf 794649) (lf 891813891691561016) (lf 794649) (lf 794649))) (node (node (lf 10268778631) (lf 3522881) (lf 1153051259327840312) (lf 10268778631)) (node (lf 8486285992611741450374) (lf 6641584554839210524696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16980091037) (lf 9298023803242437673012) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 1152999579059339272) (lf 1892515) (lf 1892515))) (node (node (lf 14026924169) (lf 3539325) (lf 14026924169) (lf 14026924169)) (node (lf 15906218125) (lf 7379454319987958022172) (lf 15906218125) (lf 15906218125)) (node (lf 5436416071) (lf 1130484879457419272) (lf 5436416071) (lf 5436416071)) (node (lf 15772246187) (lf 8559928838321111941132) (lf 15772246187) (lf 15772246187))) (node (node (lf 118208171548823) (lf 819741998096760862) (lf 118208171548823) (lf 118208171548823)) (node (lf 99517816152213) (lf 7084333437505344225310) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436432399) (lf 1062934734277804054) (lf 5436432399) (lf 5436432399)) (node (lf 135805928259798) (lf 8781532965983954173972) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 8781478931584518651940) (lf 4630585349)) (node (lf 53328528793629) (lf 13422362691) (lf 53328528793629) (lf 53328528793629)) (node (lf 7084382990303170461848) (lf 7896125292435443646508) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 2056403) (lf 1130517868833275972) (lf 2056403) (lf 2056403))) (node (node (lf 2885804043) (lf 3457357) (lf 9076861041537218084932) (lf 2885804043)) (node (lf 89464347826474012186542088) (lf 7379481339386699038744) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12819292319) (lf 7896107283534492270646) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 1062924286098145288) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013723795) (lf 783709901133471768) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 7895990175650529263644) (lf 11745452199) (lf 11745452199)) (node (lf 114912455614661) (lf 1044920334828765192) (lf 114912455614661) (lf 114912455614661)) (node (lf 1067481769849749676) (lf 8707908114877520871436) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1253401) (lf 1134993975838007326) (lf 1253401) (lf 1253401)) (node (lf 31339772796967) (lf 105563719991326) (lf 31339772796967) (lf 31339772796967)) (node (lf 1513262256791060552) (lf 130849265942555) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2072827) (lf 8560181045397803286550) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 9076734923155465437220) (lf 13221798021)) (node (lf 1351843) (lf 15033172003) (lf 1351843) (lf 1351843)) (node (lf 2056381) (lf 9297978763947629002798) (lf 2056381) (lf 2056381)) (node (lf 1810637) (lf 1062963871671484496) (lf 1810637) (lf 1810637))) (node (node (lf 10537246859) (lf 3539291) (lf 1153051262549065832) (lf 10537246859)) (node (lf 15637881001) (lf 8264961083723387158552) (lf 15637881001) (lf 15637881001)) (node (lf 565315) (lf 8265060184905422045248) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 8560036922513145774088) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516339626131) (lf 1134990677303123992) (lf 99516339626131) (lf 99516339626131)) (node (lf 1417385) (lf 8265006121918684200988) (lf 1417385) (lf 1417385)) (node (lf 15772262603) (lf 1044920335097200652) (lf 15772262603) (lf 15772262603)) (node (lf 7986913395) (lf 140747018076174) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825475609) (lf 1008900885470511148) (lf 3825475609) (lf 3825475609)) (node (lf 101717107957911) (lf 94569274638376) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832672917) (lf 1130512369127571492) (lf 14832672917) (lf 14832672917)) (node (lf 9335178535360133824700) (lf 1044926379994693664) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355786375) (lf 3408183) (lf 8560181054193896308774) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 7895909108658213191704) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8389140541) (lf 117659421818926) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564942032) (lf 1099008061853302892) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 2080497675) (lf 3342697) (lf 2080497675) (lf 2080497675)) (node (lf 59926403964965) (lf 117657945423896) (lf 59926403964965) (lf 59926403964965)) (node (lf 15369543813) (lf 9298167929425630068808) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266164902) (lf 9076689871766028861448) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 17044108140551) (lf 918841536836894748) (lf 17044108140551) (lf 17044108140551)) (node (lf 1482805) (lf 138548935098396) (lf 1482805) (lf 1482805)) (node (lf 100344827939109294114897932) (lf 85222083526676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104664576181) (lf 8707908115977032499214) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1286299) (lf 963869287243235380) (lf 1286299) (lf 1286299)) (node (lf 9076626847213796245654) (lf 105564391079976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1130511269750145062) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 140750642249760) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 1108019656671526944) (lf 1335431)) (node (lf 18144022421519) (lf 1008913531800387648) (lf 18144022421519) (lf 18144022421519)) (node (lf 35737953443865) (lf 7896026213243641315372) (lf 35737953443865) (lf 35737953443865)) (node (lf 761883) (lf 1044936279022436408) (lf 761883) (lf 761883))) (node (node (lf 110512261111943) (lf 3227973) (lf 1153055657374416952) (lf 110512261111943)) (node (lf 31338833174565) (lf 7895963151853741735960) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592287) (lf 9298059832039456702516) (lf 4362592287) (lf 4362592287)) (node (lf 1990851) (lf 8559955857719852957704) (lf 1990851) (lf 1990851))) (node (node (lf 1712269) (lf 3441023) (lf 1712269) (lf 1712269)) (node (lf 1433647) (lf 92369446043676) (lf 1433647) (lf 1433647)) (node (lf 4899528713) (lf 738675560167014408) (lf 4899528713) (lf 4899528713)) (node (lf 68726792429645) (lf 1152999579327774732) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 100615985488019) (lf 900806791725080606) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973625493) (lf 95668115193886) (lf 101716973625493) (lf 101716973625493)) (node (lf 7449698319) (lf 140754333909014) (lf 7449698319) (lf 7449698319)) (node (lf 135805122822326) (lf 1153051256911921172) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2483200005) (lf 3211553) (lf 8560172045895129923620) (lf 2483200005)) (node (lf 35736342732825) (lf 963882481382768716) (lf 35736342732825) (lf 35736342732825)) (node (lf 864792845495894168) (lf 117659287601196) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9224371956932425629850) (lf 1130538759554515012) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13624270987) (lf 3260753) (lf 8781695123058330501190) (lf 13624270987)) (node (lf 12416524455) (lf 9297942723055982067736) (lf 12416524455) (lf 12416524455)) (node (lf 11806208975238779568160) (lf 112162400469046) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241477) (lf 6125057697579801018376) (lf 15638241477) (lf 15638241477))) (node (node (lf 29139004465171) (lf 864774695835664408) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226767) (lf 7527082315773431414812) (lf 12819226767) (lf 12819226767)) (node (lf 114912455614601) (lf 1071941932593037320) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 9076870017950147264524) (lf 1957999) (lf 1957999))) (node (node (lf 1677910037) (lf 918841537642201128) (lf 1677910037) (lf 1677910037)) (node (lf 65424767508503) (lf 9298059819944828796958) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101206729) (lf 135247849324571) (lf 15101206729) (lf 15101206729)) (node (lf 1711436585663037500) (lf 1153052356557783062) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1543577607) (lf 3375405) (lf 9003056033251550101540) (lf 1543577607)) (node (lf 1351717) (lf 16912769148) (lf 1351717) (lf 1351717)) (node (lf 2056383) (lf 105564793733166) (lf 2056383) (lf 2056383)) (node (lf 14832738461) (lf 140754334384208) (lf 14832738461) (lf 14832738461))) (node (node (lf 10537246853) (lf 3490145) (lf 1153052362329145452) (lf 10537246853)) (node (lf 1400875) (lf 7896071238244798824472) (lf 1400875) (lf 1400875)) (node (lf 1614019) (lf 9298122889031309770816) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 8560117987306438590472) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516339658901) (lf 756694358065217564) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 7896107269240841109532) (lf 1466419) (lf 1466419)) (node (lf 1679437) (lf 1130534357749841932) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 7305649321597894688782) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094462601) (lf 11543273516) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505339063) (lf 9297942731852075089960) (lf 135802505339063) (lf 135802505339063)) (node (lf 120960373522580) (lf 1044925283906158628) (lf 120960373522580) (lf 120960373522580)) (node (lf 25636487230) (lf 891813885987192864) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 8781713119864653971494) (lf 11208417415)) (node (lf 30239724216359) (lf 6198817661073102192664) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094009373) (lf 138550143057966) (lf 4094009373) (lf 4094009373)) (node (lf 827459) (lf 140753326931995) (lf 827459) (lf 827459))) (node (node (lf 3154239495) (lf 3482023) (lf 3154239495) (lf 3154239495)) (node (lf 11068316684945203691532) (lf 6346391615862070296604) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 98531217821732469624815622) (lf 9298122895628379537484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 8707908112678497615880) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 30238650327059) (lf 1008895937198424092) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339638464533) (lf 8264898036627138740254) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886871693) (lf 1044920335634071572) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980549813) (lf 9076861011850404134926) (lf 16980549813) (lf 16980549813))) (node (node (lf 1286173) (lf 12080930868) (lf 1286173) (lf 1286173)) (node (lf 35737953558581) (lf 9298059825442386935848) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 1044926383417786406) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 1071965570347876384) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 1107999865461932064) (lf 155653)) (node (lf 51129237020685) (lf 900819985864613942) (lf 51129237020685) (lf 51129237020685)) (node (lf 35737953558553) (lf 123156577386536) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553853078) (lf 1130537658029604902) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 40134926082057) (lf 3522875) (lf 7674737348549831868472) (lf 40134926082057)) (node (lf 88859811120682653817520134) (lf 7379409281792660979736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559197) (lf 8264961099116549947444) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 140754334679156) (lf 1925349) (lf 1925349))) (node (node (lf 10671480967) (lf 3219847) (lf 10671480967) (lf 10671480967)) (node (lf 11611234445) (lf 7379409283991684235292) (lf 11611234445) (lf 11611234445)) (node (lf 8486466154191170060422) (lf 9298167937122211463254) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541313192) (lf 9076861008551869251592) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 84023517546404981246148614) (lf 1134996726765027356) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 7084324430306089467934) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130305886822541) (lf 747682760361295894) (lf 130305886822541) (lf 130305886822541)) (node (lf 974951) (lf 891794094777696276) (lf 974951) (lf 974951)))) (node (node (node (lf 1335443) (lf 3277079) (lf 7674593222366639472676) (lf 1335443)) (node (lf 855771350710796430) (lf 918844280247222339) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288719541) (lf 8265006130714777223212) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 1130534360702631992) (lf 2056413) (lf 2056413))) (node (node (lf 13490135177) (lf 3211591) (lf 9076689904751377694788) (lf 13490135177)) (node (lf 57727112241161) (lf 6715389545532692463640) (lf 57727112241161) (lf 57727112241161)) (node (lf 4228243487) (lf 123157382692916) (lf 4228243487) (lf 4228243487)) (node (lf 7852597349) (lf 8781325793804024987656) (lf 7852597349) (lf 7852597349))) (node (node (lf 3422724115) (lf 734172511369134104) (lf 3422724115) (lf 3422724115)) (node (lf 61027123585063) (lf 94568469331996) (lf 61027123585063) (lf 61027123585063)) (node (lf 7047028805) (lf 1130504670667014152) (lf 7047028805) (lf 7047028805)) (node (lf 139104127639725) (lf 7305649320498383061004) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782210711) (lf 963877533244899358) (lf 118209782210711) (lf 118209782210711)) (node (lf 6936804533563976614036) (lf 7896026205547059920926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1504262754050555918) (lf 107762541953056) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 974953) (lf 140747554947094) (lf 974953) (lf 974953)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 8781541981979301953572) (lf 11074084997)) (node (lf 10625756967207516225560) (lf 13690830915) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 516139) (lf 7379508373079091216430) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 1062958374113345606) (lf 8389369933) (lf 8389369933))) (node (node (lf 24740957888517) (lf 3211609) (lf 1153052359779008582) (lf 24740957888517)) (node (lf 12416524453) (lf 8264952076524132401176) (lf 12416524453) (lf 12416524453)) (node (lf 1441187618913452064) (lf 138550679928886) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 16443547845) (lf 8560027915313891016712) (lf 16443547845) (lf 16443547845))) (node (node (lf 10182728842672787832836) (lf 963853888912908312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8781505959233624260750) (lf 7379517370382741323804) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035209) (lf 1130538755527983112) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040935654) (lf 747675606019473422) (lf 16040935654) (lf 16040935654))) (node (node (lf 1677910025) (lf 783720904101576748) (lf 1677910025) (lf 1677910025)) (node (lf 65424633159703) (lf 117658348077086) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990867) (lf 747687708499165220) (lf 1990867) (lf 1990867)) (node (lf 141304224719037) (lf 1044925280483049504) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4764852231) (lf 3457327) (lf 9076870031144286797860) (lf 4764852231)) (node (lf 88255274378863047984037892) (lf 6346382606463792283672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2056363) (lf 109962840309806) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 1130537662458789992) (lf 1843297) (lf 1843297))) (node (node (lf 13758734477) (lf 3228003) (lf 13758734477) (lf 13758734477)) (node (lf 11611234443) (lf 8265042148516679974936) (lf 11611234443) (lf 11611234443)) (node (lf 11953832472922519257092) (lf 8265060189303468556360) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257831) (lf 8707745983091911983112) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516339626117) (lf 864780749122306076) (lf 99516339626117) (lf 99516339626117)) (node (lf 7717937171) (lf 8265060165114212745244) (lf 7717937171) (lf 7717937171)) (node (lf 59928820162573) (lf 828747553117241358) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679221) (lf 9076536752677232869390) (lf 7852679221) (lf 7852679221))) (node (node (lf 828746454143238280) (lf 963865983540813870) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135801968418983) (lf 98967321215016) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 1098968479434702884) (lf 1761367) (lf 1761367)) (node (lf 141304157438144) (lf 1107986671322202144) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 140753058463776) (lf 1106053)) (node (lf 85837127663780156267462668) (lf 12215148598) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3825655833) (lf 95669054717996) (lf 3825655833) (lf 3825655833)) (node (lf 712777) (lf 140754334040102) (lf 712777) (lf 712777))) (node (node (lf 79791760605869319544422404) (lf 3440961) (lf 9003056044246666379320) (lf 79791760605869319544422404)) (node (lf 127005875364007) (lf 86871619387416) (lf 127005875364007) (lf 127005875364007)) (node (lf 16980091061) (lf 7896071253637961613364) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 8559919828922833928200) (lf 1925351) (lf 1925351))) (node (node (lf 1171597) (lf 3441021) (lf 1171597) (lf 1171597)) (node (lf 15906218149) (lf 86871887822876) (lf 15906218149) (lf 15906218149)) (node (lf 4899528773) (lf 1130480481410842632) (lf 4899528773) (lf 4899528773)) (node (lf 15906726091) (lf 1153052355618258952) (lf 15906726091) (lf 15906726091))) (node (node (lf 118207768879251) (lf 783715955963707422) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740197) (lf 8264916051025648255006) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898132620) (lf 891797948437413910) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986667575) (lf 7305649324896429572116) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 872488965) (lf 3490077) (lf 7305739405685070168100) (lf 872488965)) (node (lf 8191210140077751713934) (lf 1008916274136809507) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 101717107875993) (lf 8265042159511796252716) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056415) (lf 140754334187576) (lf 2056415) (lf 2056415))) (node (node (lf 1138699) (lf 3342663) (lf 8707908145663846449220) (lf 1138699)) (node (lf 57728185999369) (lf 9297933715856727310360) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953575599) (lf 7896071254737473241142) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 882780298318970888) (lf 7315693637) (lf 7315693637))) (node (node (lf 10134659219) (lf 878288798956634136) (lf 10134659219) (lf 10134659219)) (node (lf 11142328842320922066958) (lf 7084333436405832597532) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5436416009) (lf 1130512367248523272) (lf 5436416009) (lf 5436416009)) (node (lf 139104127393965) (lf 8560181039900245147660) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7896026202252887867526) (lf 10603749406) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857884217955877012) (lf 7527136360068471586846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223437) (lf 127553751547936) (lf 6510223437) (lf 6510223437)) (node (lf 7852597305) (lf 7305658333195195957270) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 8707800041680603316260) (lf 13221601413)) (node (lf 319523) (lf 1135024764781297750) (lf 319523) (lf 319523)) (node (lf 1548467) (lf 7527091332868290822190) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 140754334302278) (lf 15101305037) (lf 15101305037))) (node (node (lf 9887797112474035109892) (lf 3440987) (lf 1153052360450097232) (lf 9887797112474035109892)) (node (lf 128105521160357) (lf 7379517368183718068248) (lf 128105521160357) (lf 128105521160357)) (node (lf 17248559293) (lf 109964048269376) (lf 17248559293) (lf 17248559293)) (node (lf 7449944167) (lf 6789149491433807593480) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321931657363) (lf 10201096216) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433769) (lf 7379562406379015110684) (lf 1433769) (lf 1433769)) (node (lf 1044949476249747592) (lf 1130481581190922252) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040902830) (lf 1044913185855111182) (lf 16040902830) (lf 16040902830))) (node (node (lf 1677893641) (lf 918828892922937388) (lf 1677893641) (lf 1677893641)) (node (lf 93696104703966975552176150) (lf 6641602578033813061672) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443400389) (lf 882795697320525860) (lf 16443400389) (lf 16443400389)) (node (lf 9445872513900345131196) (lf 828753594659684384) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9597689991) (lf 3424565) (lf 8781478932684030279718) (lf 9597689991)) (node (lf 99517413499013) (lf 7084252369413516525592) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575925) (lf 112161863598126) (lf 4362575925) (lf 4362575925)) (node (lf 141302345474257) (lf 140754334580840) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7527046286980775231620) (lf 3211625) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 112160387203096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15369576645) (lf 117661166649416) (lf 15369576645) (lf 15369576645)) (node (lf 16577781959) (lf 7674737322161552801800) (lf 16577781959) (lf 16577781959))) (node (node (lf 6641530511650192507012) (lf 900827138327379996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 117658213859356) (lf 12282388627) (lf 12282388627)) (node (lf 100344827885064449117683724) (lf 1130531059349127182) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727329300533) (lf 8560172033800502018062) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 237595) (lf 11678277678) (lf 237595) (lf 237595)) (node (lf 7010591510958326464662) (lf 7379562412976084877352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986667543) (lf 828753601303609382) (lf 7986667543) (lf 7986667543)) (node (lf 3162371) (lf 1044942872669356064) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1099009158747635744) (lf 1597573)) (node (lf 990895282651873420) (lf 963875879145439267) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 31339638497305) (lf 8264952087519248678956) (lf 31339638497305) (lf 31339638497305)) (node (lf 598041) (lf 1130512370469748792) (lf 598041) (lf 598041))) (node (node (lf 11342520455) (lf 3547567) (lf 9076870042139403075640) (lf 11342520455)) (node (lf 8486322021408760414342) (lf 7084306412609045069848) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564735) (lf 7896107282434980642868) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 5534689829625983565832) (lf 1990891) (lf 1990891))) (node (node (lf 1712271) (lf 3359103) (lf 1712271) (lf 1712271)) (node (lf 103915460010125) (lf 7527028272577902870556) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874311) (lf 698140414741495816) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234301610) (lf 8707502790911056789516) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615582834823) (lf 864780749256523806) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702322573477) (lf 7379481342685233922078) (lf 134702322573477) (lf 134702322573477)) (node (lf 7449747527) (lf 1071941933532561430) (lf 7449747527) (lf 7449747527)) (node (lf 135805928259766) (lf 8560181044298291658772) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 9076626836764408348708) (lf 1409392645)) (node (lf 35736342749209) (lf 13423370312) (lf 35736342749209) (lf 35736342749209)) (node (lf 864792845495992488) (lf 8265060173910305767468) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728667) (lf 1044942876092203076) (lf 1728667) (lf 1728667))) (node (node (lf 9597722763) (lf 3490125) (lf 9076870048736472842308) (lf 9597722763)) (node (lf 11342766245) (lf 7527055291976643887128) (lf 11342766245) (lf 11342766245)) (node (lf 12819226783) (lf 8265042165009354391606) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 1071931485487104008) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161207443) (lf 783709902542848024) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 95667980976156) (lf 12819226791) (lf 12819226791)) (node (lf 128106595147973) (lf 1130531058946473992) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135037413930401964) (lf 8781695091172493295628) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 18143619768341) (lf 774711505823563816) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772796951) (lf 7896107270340352737310) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709085556937) (lf 130852286480416) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056435) (lf 9076843001849941131286) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7231862348606289805445) (lf 3326247) (lf 1153035864822644772) (lf 7231862348606289805445)) (node (lf 1368227) (lf 15033720928) (lf 1368227) (lf 1368227)) (node (lf 1564851) (lf 7379562416274619760686) (lf 1564851) (lf 1564851)) (node (lf 2072797) (lf 1130533262801600592) (lf 2072797) (lf 2072797))) (node (node (lf 11610988683) (lf 3318163) (lf 9076870068527682142312) (lf 11610988683)) (node (lf 15637749897) (lf 100065759117336) (lf 15637749897) (lf 15637749897)) (node (lf 581699) (lf 112163071557696) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 8707610875103090622472) (lf 7449927751) (lf 7449927751))) (node (node (lf 10537312403) (lf 1135014318682636312) (lf 10537312403) (lf 10537312403)) (node (lf 1581229) (lf 105563585773596) (lf 1581229) (lf 1581229)) (node (lf 13758980235) (lf 1130531059214909452) (lf 13758980235) (lf 13758980235)) (node (lf 7852679219) (lf 6125057700878335901710) (lf 7852679219) (lf 7852679219))) (node (node (lf 3825410057) (lf 1008913530458210348) (lf 3825410057) (lf 3825410057)) (node (lf 135802102669491) (lf 7379481348182792060968) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443482261) (lf 936838887815544859) (lf 16443482261) (lf 16443482261)) (node (lf 25636552814) (lf 1071947978161569824) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 8707800042780114944038) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 8264843990133075312664) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094074925) (lf 9298122879135705120814) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668560) (lf 1108015258624950299) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 3154239499) (lf 3178861) (lf 3154239499) (lf 3154239499)) (node (lf 33538124849165) (lf 123155503644696) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412634141899923931268) (lf 138551887888456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 1153030365385375752) (lf 1908841) (lf 1908841))) (node (node (lf 30238650343447) (lf 963859940924637212) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638579237) (lf 7084306415907579953182) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724082885) (lf 738675560972320788) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443662517) (lf 8781695092272004923406) (lf 16443662517) (lf 16443662517))) (node (node (lf 1302683) (lf 963869282075697204) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651826838) (lf 7896107275837910876200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419007622332438) (lf 891803996086911014) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260675) (lf 936857579513495584) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597575) (lf 3195157) (lf 140753863868448) (lf 1597575)) (node (lf 10551816850933027127318) (lf 12886237248) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4362543145) (lf 100067101294636) (lf 4362543145) (lf 4362543145)) (node (lf 1558296054108602394) (lf 1130531062167699512) (lf 1558296054108602394) (lf 1558296054108602394))) (node (node (lf 10268778629) (lf 3260741) (lf 1153056756886061112) (lf 10268778629)) (node (lf 22542605918217) (lf 8264898033328603856920) (lf 22542605918217) (lf 22542605918217)) (node (lf 532543) (lf 8265060178308352278580) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 8781316786604770230280) (lf 1990819) (lf 1990819))) (node (node (lf 1712265) (lf 3473791) (lf 1712265) (lf 1712265)) (node (lf 25841409253391) (lf 7084324429206577840156) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259986953) (lf 1130493675550572552) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429613) (lf 828739301008474124) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 118208171532435) (lf 900827138461597726) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025317) (lf 9297942726354516951070) (lf 134702591025317) (lf 134702591025317)) (node (lf 7449665551) (lf 90170355646496) (lf 7449665551) (lf 7449665551)) (node (lf 1112522164304265398) (lf 828744798566613014) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630683653) (lf 3244321) (lf 9076680879959936892964) (lf 4630683653)) (node (lf 53328528777241) (lf 963882476215304259) (lf 53328528777241) (lf 53328528777241)) (node (lf 864792845361676440) (lf 9298122878036193493036) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810525) (lf 140754334285892) (lf 1810525) (lf 1810525))) (node (node (lf 7453250302387237781643) (lf 3293523) (lf 9076843028238220197958) (lf 7453250302387237781643)) (node (lf 11342766217) (lf 6715425574329711493144) (lf 11342766217) (lf 11342766217)) (node (lf 1441187619047702584) (lf 8265105215404137693238) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 6789140484234552836104) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944596496389) (lf 900803493190197272) (lf 15944596496389) (lf 15944596496389)) (node (lf 16040583343) (lf 7896017197248293535772) (lf 16040583343) (lf 16040583343)) (node (lf 128106595147913) (lf 1130534357481406472) (lf 128106595147913) (lf 128106595147913)) (node (lf 909419) (lf 1153052355886694412) (lf 909419) (lf 909419))) (node (node (lf 18143619768329) (lf 963862690173468712) (lf 18143619768329) (lf 18143619768329)) (node (lf 30239992635415) (lf 7896125284738862252062) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159329734856) (lf 135250333057056) (lf 123159329734856) (lf 123159329734856)) (node (lf 1711436585662906428) (lf 747687700647411744) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 2617319431) (lf 3391789) (lf 9076843009546522525732) (lf 2617319431)) (node (lf 29140078370853) (lf 16912449603) (lf 29140078370853) (lf 29140078370853)) (node (lf 1466539) (lf 9298023799943902789678) (lf 1466539) (lf 1466539)) (node (lf 16980353181) (lf 1062977065811017832) (lf 16980353181) (lf 16980353181))) (node (node (lf 11610988677) (lf 3514795) (lf 9076897092324469669996) (lf 11610988677)) (node (lf 3154485291) (lf 8265006119719660945432) (lf 3154485291) (lf 3154485291)) (node (lf 1630403) (lf 123158187999296) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 8781478916191355863048) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537345173) (lf 774708756574732316) (lf 10537345173) (lf 10537345173)) (node (lf 3691421747) (lf 8265042150715703230492) (lf 3691421747) (lf 3691421747)) (node (lf 44535388921869) (lf 140754333827084) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577880275) (lf 7674584203072756809742) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094446217) (lf 13087637548) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107859607) (lf 6715425583125804515368) (lf 101717107859607) (lf 101717107859607)) (node (lf 134155184259220) (lf 1130531060825522212) (lf 134155184259220) (lf 134155184259220)) (node (lf 210014640652350) (lf 936849882931986464) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 9076861025044543668262) (lf 13355901063)) (node (lf 56628003282983) (lf 6346391613663047041048) (lf 56628003282983) (lf 56628003282983)) (node (lf 8389107757) (lf 7084369478396991160372) (lf 8389107757) (lf 8389107757)) (node (lf 827427) (lf 140754334613612) (lf 827427) (lf 827427))) (node (node (lf 3154370575) (lf 3277173) (lf 3154370575) (lf 3154370575)) (node (lf 11068532865973856059428) (lf 6420178592157042720796) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 118210990497927) (lf 123158993305676) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108541542600) (lf 8781695088973470040072) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 47832446984211) (lf 1008913529384468508) (lf 47832446984211) (lf 47832446984211)) (node (lf 64325255864357) (lf 92369580261406) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306155323589) (lf 1130531059751780372) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443547829) (lf 1153051256509267982) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888187405) (lf 12080144436) (lf 18143888187405) (lf 18143888187405)) (node (lf 31339772813353) (lf 8265060171711282511912) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553951430) (lf 1130531060959739942) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3482023) (lf 1107994367903711264) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548871) (lf 3211529) (lf 1071984262045827104) (lf 548871)) (node (lf 85835946946058649289785356) (lf 963870386754863158) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362543159) (lf 9298167911833444024360) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 1107976778201088038) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 9740061028098481635332) (lf 3350935) (lf 9002902921859335503928) (lf 9740061028098481635332)) (node (lf 88859811120685952352403462) (lf 7526983234382605828120) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16980123837) (lf 100067638165556) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 140754334695542) (lf 1990885) (lf 1990885))) (node (node (lf 11745222791) (lf 3375485) (lf 11745222791) (lf 11745222791)) (node (lf 15906218155) (lf 7526983236581629083676) (lf 15906218155) (lf 15906218155)) (node (lf 1035945575395639430) (lf 138552827412566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108407095464) (lf 1153051256106614792) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 84023517546408279848181766) (lf 756694358199435294) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93091568025198314593337364) (lf 7379472335485979164702) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898132676) (lf 1130494776001740822) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974935) (lf 1071938082556870676) (lf 974935) (lf 974935)))) (node (node (node (lf 1597587) (lf 3375389) (lf 8560036937906308562980) (lf 1597587)) (node (lf 999886538786652302) (lf 963880277192015907) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 101717107974313) (lf 105564659515436) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810587) (lf 1130537659237564472) (lf 1810587) (lf 1810587))) (node (node (lf 13490266249) (lf 3227975) (lf 1153030369411907652) (lf 13490266249)) (node (lf 31338833158153) (lf 7084324427007554584600) (lf 31338833158153) (lf 31338833158153)) (node (lf 516143) (lf 9298167918430513791028) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 738665108095631368) (lf 7047258181) (lf 7047258181))) (node (node (lf 5570207763) (lf 702645109250031640) (lf 5570207763) (lf 5570207763)) (node (lf 61026049777679) (lf 9297933718055750565916) (lf 61026049777679) (lf 61026049777679)) (node (lf 4899512329) (lf 882790748243132424) (lf 4899512329) (lf 4899512329)) (node (lf 130307900154029) (lf 7674584201973245181964) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6715326495144419672198) (lf 1008895937332641822) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424759972) (lf 100066161770526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1504262753647902734) (lf 138001863180320) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7986815033) (lf 6789140491931134230550) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 9002902910864219226148) (lf 13221568645)) (node (lf 10625756967207516209176) (lf 13691805772) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 417835) (lf 7527082325669036064814) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 1130533262130511942) (lf 6241755165) (lf 6241755165))) (node (node (lf 42333143932933) (lf 3277145) (lf 9076843033735778336848) (lf 42333143932933)) (node (lf 11342749833) (lf 98966247473176) (lf 11342749833) (lf 11342749833)) (node (lf 12953575609) (lf 7527172407557188288576) (lf 12953575609) (lf 12953575609)) (node (lf 16443547813) (lf 8707601867903835865096) (lf 16443547813) (lf 16443547813))) (node (node (lf 10182836931263069331474) (lf 1008895936929988632) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11745468585) (lf 7896026204447548293148) (lf 11745468585) (lf 11745468585)) (node (lf 1044949476249747652) (lf 140747891343368) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407344877742) (lf 828740400520101902) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 18143619751945) (lf 810742501865848876) (lf 18143619751945) (lf 18143619751945)) (node (lf 93694038668630720082395158) (lf 9298122870339612098590) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728659) (lf 1130494776941264932) (lf 1728659) (lf 1728659)) (node (lf 141304224653533) (lf 1071946878649925664) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2617434119) (lf 3506479) (lf 1153052357497307172) (lf 2617434119)) (node (lf 88255274414891845003001860) (lf 6420169582758764707864) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2056347) (lf 9298059828740921819182) (lf 2056347) (lf 2056347)) (node (lf 6510223393) (lf 1108013062084804712) (lf 6510223393) (lf 6510223393))) (node (node (lf 95118293049477) (lf 3309923) (lf 95118293049477) (lf 95118293049477)) (node (lf 15772000427) (lf 109961363914776) (lf 15772000427) (lf 15772000427)) (node (lf 97926681079912863791333380) (lf 112163608428616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 8781532959386884407304) (lf 16577847527) (lf 16577847527))) (node (node (lf 10537312389) (lf 878307490923020316) (lf 10537312389) (lf 10537312389)) (node (lf 12282405043) (lf 112160655638556) (lf 12282405043) (lf 12282405043)) (node (lf 59928551661581) (lf 1130504671069667342) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329415221) (lf 1153011674090078222) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 101165338640520) (lf 1008901984982138926) (lf 101165338640520) (lf 101165338640520)) (node (lf 105015642742935) (lf 7379517376979811090472) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839151175) (lf 1107975678689460260) (lf 5839151175) (lf 5839151175)) (node (lf 141304157438144) (lf 140749836845088) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 1071986461069115424) (lf 1138821)) (node (lf 846763051944411276) (lf 12214362166) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35737953542185) (lf 7084360466799689891884) (lf 35737953542185) (lf 35737953542185)) (node (lf 712729) (lf 882806692436803640) (lf 712729) (lf 712729))) (node (node (lf 9740205152083657170950) (lf 3473729) (lf 9076843020541638803512) (lf 9740205152083657170950)) (node (lf 6715398561535624495238) (lf 9297870665461944008728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12684992669) (lf 8265006135112823734324) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 8781280757807751200776) (lf 1990887) (lf 1990887))) (node (node (lf 14026924173) (lf 3473789) (lf 14026924173) (lf 14026924173)) (node (lf 12684992653) (lf 9297870667660967264284) (lf 12684992653) (lf 12684992653)) (node (lf 57729259987013) (lf 698136016694919176) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 6051171644292049518604) (lf 15906726059) (lf 15906726059))) (node (node (lf 87421443301511) (lf 810737553727979550) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973740181) (lf 94568603549726) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854107422429315212) (lf 1044920335768289302) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 135805995245751) (lf 7674584206371291693076) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 7674674287159932289060) (lf 1409359877)) (node (lf 18144022470681) (lf 13422362659) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115288703129) (lf 109962706092076) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 891820488761327684) (lf 1826971) (lf 1826971))) (node (node (lf 1006739467) (lf 3375437) (lf 8781695121958818873412) (lf 1006739467)) (node (lf 10920724715757726105608) (lf 6641611576436974796824) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12953575583) (lf 8265006136212335362102) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 891787497707929608) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 756694357796782104) (lf 12013707411) (lf 12013707411)) (node (lf 11142328850567594852366) (lf 7379481341585722294300) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729796874249) (lf 936833943771676680) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598604) (lf 9076689873965052117004) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7896026205551489900678) (lf 13087522846) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424645268) (lf 7896071241543333707806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223433) (lf 138004279394336) (lf 6510223433) (lf 6510223433)) (node (lf 958521) (lf 8781478923887937257494) (lf 958521) (lf 958521)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 8781587017975575740452) (lf 11074183301)) (node (lf 352291) (lf 1135024762163740739) (lf 352291) (lf 352291)) (node (lf 1548459) (lf 7896026214343152943150) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 1044949473161969744) (lf 16980386013) (lf 16980386013))) (node (node (lf 9887797121270128132100) (lf 3473755) (lf 8781713156148537688168) (lf 9887797121270128132100)) (node (lf 128104447385737) (lf 7527091320773662916632) (lf 128104447385737) (lf 128104447385737)) (node (lf 17248559289) (lf 9298059838636526469184) (lf 17248559289) (lf 17248559289)) (node (lf 7047274567) (lf 7305658325498614562824) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516071190675) (lf 13087473688) (lf 99516071190675) (lf 99516071190675)) (node (lf 1581231) (lf 7527136358968959959068) (lf 1581231) (lf 1581231)) (node (lf 1044949476249731208) (lf 85221546655756) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407344877742) (lf 1071934784021987342) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3825410069) (lf 963864889196724268) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407757334) (lf 7895981175048344272936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14161584277) (lf 891802890870751259) (lf 14161584277) (lf 14161584277)) (node (lf 9445872513900345000124) (lf 891803990382395424) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10134560903) (lf 3473717) (lf 9076626837863919976486) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 7379400274593406222360) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575917) (lf 9298077843139431333934) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095056) (lf 1071986464089030764) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1171471) (lf 3228009) (lf 1171471) (lf 1171471)) (node (lf 1417261) (lf 9298077831044803428376) (lf 1417261) (lf 1417261)) (node (lf 13490495621) (lf 9298122893429356281928) (lf 13490495621) (lf 13490495621)) (node (lf 16577781927) (lf 8560181037701221892104) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 918823944650850332) (lf 1237015) (lf 1237015)) (node (lf 16308953267) (lf 9298122869240100470812) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939109294114947084) (lf 1062934733740933134) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13724936101522781798452) (lf 8781532962685419290638) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 253979) (lf 11677491246) (lf 253979) (lf 253979)) (node (lf 9076653869361651925158) (lf 7527136365566029725736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 1130504672680280102) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 1071964470836232224) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 1108016358136594464) (lf 1138823)) (node (lf 8117414155484147122316) (lf 963875879145463872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 3825639465) (lf 98967589650476) (lf 3825639465) (lf 3825639465)) (node (lf 1549291054145536024) (lf 936849887965347896) (lf 1549291054145536024) (lf 1549291054145536024))) (node (node (lf 13490004103) (lf 3178821) (lf 1153052358839484472) (lf 13490004103)) (node (lf 8486322024707295297670) (lf 7379454317788934766616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362592311) (lf 8265042163909842763828) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 666607513789169672) (lf 1925315) (lf 1925315))) (node (node (lf 1155209) (lf 3383707) (lf 1155209) (lf 1155209)) (node (lf 130303739076749) (lf 7895963154052764991516) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453641) (lf 1130485978969063432) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 8781289767206029213708) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879239) (lf 864777994370547742) (lf 118207768879239) (lf 118207768879239)) (node (lf 103916265447589) (lf 7895990176750040891422) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436399631) (lf 1130538756467507222) (lf 5436399631) (lf 5436399631)) (node (lf 135805928128694) (lf 1153049057888632852) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 7305793448880598712356) (lf 2483134469)) (node (lf 53328528793625) (lf 1135017065582231619) (lf 53328528793625) (lf 53328528793625)) (node (lf 864792845495992472) (lf 112161729380396) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056395) (lf 1130531062973005892) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 3457359) (lf 8560226107782356140102) (lf 11476770955)) (node (lf 101716168335525) (lf 7895990173451506008088) (lf 101716168335525) (lf 101716168335525)) (node (lf 864796144030826654) (lf 109963377180726) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906709733) (lf 1107960283042938888) (lf 15906709733) (lf 15906709733))) (node (node (lf 7748434236364146507923) (lf 819738699561877528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745419407) (lf 9297942725255005323292) (lf 11745419407) (lf 11745419407)) (node (lf 110514274869385) (lf 1062934733338279944) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298226494919463764140) (lf 1153049057351761932) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13745439023113) (lf 864783498371137576) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772698647) (lf 8265042151815214858270) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432137) (lf 138004682096672) (lf 14027432137) (lf 14027432137)) (node (lf 2056427) (lf 9076861016248450646038) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1105927) (lf 3424553) (lf 8707908128071660404772) (lf 1105927)) (node (lf 1400995) (lf 15033172035) (lf 1400995) (lf 1400995)) (node (lf 1564843) (lf 7896071250339426730030) (lf 1564843) (lf 1564843)) (node (lf 1810589) (lf 1130537660848177232) (lf 1810589) (lf 1810589))) (node (node (lf 13758472331) (lf 3375457) (lf 9076897090125446414440) (lf 13758472331)) (node (lf 128105521160329) (lf 7379562404179991855128) (lf 128105521160329) (lf 128105521160329)) (node (lf 614467) (lf 9298077853035035983936) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 1153012773199069192) (lf 7449927719) (lf 7449927719))) (node (node (lf 12147925139) (lf 734173611149213724) (lf 12147925139) (lf 12147925139)) (node (lf 1581225) (lf 9298023790048298139676) (lf 1581225) (lf 1581225)) (node (lf 15772246155) (lf 1062934733606715404) (lf 15772246155) (lf 15772246155)) (node (lf 7986896979) (lf 6789140487533087719438) (lf 7986896979) (lf 7986896979))) (node (node (lf 84122774184073) (lf 11543085091) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091751) (lf 7895990182247599030312) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443285653) (lf 936838892849070116) (lf 16443285653) (lf 16443285653)) (node (lf 210014640652350) (lf 1107976775717404704) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11208351879) (lf 3473719) (lf 8707908129171172032550) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 85772107743256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094074909) (lf 123156980039726) (lf 4094074909) (lf 4094074909)) (node (lf 140752589652176) (lf 1108015261108060268) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 25840603750407) (lf 3244397) (lf 25840603750407) (lf 25840603750407)) (node (lf 59927477723173) (lf 138548666662936) (lf 59927477723173) (lf 59927477723173)) (node (lf 1630279) (lf 8265105227498765598796) (lf 1630279) (lf 1630279)) (node (lf 7047258185) (lf 8560226073697495678984) (lf 7047258185) (lf 7047258185))) (node (node (lf 47830836387863) (lf 963856087936163868) (lf 47830836387863) (lf 47830836387863)) (node (lf 29140480991253) (lf 7379454321087469649950) (lf 29140480991253) (lf 29140480991253)) (node (lf 130305886871749) (lf 828747553519894548) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980549861) (lf 1153049057485979662) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269907) (lf 963877534721294388) (lf 1269907) (lf 1269907)) (node (lf 9076653868811560468630) (lf 8265042157312772997160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 1130512369261789222) (lf 135804116164759) (lf 135804116164759)) (node (lf 3293443) (lf 1044943972181000224) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 140753998102560) (lf 1204363)) (node (lf 10551816850933027127310) (lf 12885450816) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4362543129) (lf 9297978762848117375020) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 1062950677531951160) (lf 1827037) (lf 1827037))) (node (node (lf 13490004101) (lf 3293509) (lf 7674737355146901635140) (lf 13490004101)) (node (lf 57727112241189) (lf 92369177608216) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228309039) (lf 112162266251316) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 675614713043927048) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114358739894408) (lf 3506559) (lf 114358739894408) (lf 114358739894408)) (node (lf 61026049810471) (lf 7379472334386467536924) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436416069) (lf 747682759421771784) (lf 5436416069) (lf 5436416069)) (node (lf 68726792233005) (lf 1044912086343483404) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782145171) (lf 918821190502998046) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025301) (lf 8264952079822667284510) (lf 134702591025301) (lf 134702591025301)) (node (lf 1504262754050588742) (lf 91269867290656) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 7986913385) (lf 891795194289324054) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4630814725) (lf 3277089) (lf 7674737337554715590692) (lf 4630814725)) (node (lf 53330676293661) (lf 1008918477656555596) (lf 53330676293661) (lf 53330676293661)) (node (lf 516157) (lf 123156845821996) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 1130517868967493702) (lf 6510321741) (lf 6510321741))) (node (node (lf 1155085) (lf 3342675) (lf 8781713137456840015942) (lf 1155085)) (node (lf 15637749927) (lf 7084360455804573614104) (lf 15637749927) (lf 15637749927)) (node (lf 11806208975238779568160) (lf 117659958689846) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443613413) (lf 7231862342004387381256) (lf 16443613413) (lf 16443613413))) (node (node (lf 29139004497941) (lf 918823944382414872) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452239) (lf 8264952078723155656732) (lf 16040452239) (lf 16040452239)) (node (lf 128107132035269) (lf 1098963530357309448) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960495) (lf 6051198666989325418510) (lf 7449960495) (lf 7449960495))) (node (node (lf 31338296188951) (lf 1008898686447255592) (lf 31338296188951) (lf 31338296188951)) (node (lf 65424633258023) (lf 8265060166213724373022) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728595) (lf 138005219033120) (lf 1728595) (lf 1728595)) (node (lf 1711436585126035516) (lf 828752495148040224) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 4764803079) (lf 3457325) (lf 1153049058962374692) (lf 4764803079)) (node (lf 29140078338053) (lf 16913031292) (lf 29140078338053) (lf 29140078338053)) (node (lf 1466523) (lf 7527172397661583638574) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 1130533264412213352) (lf 15101321431) (lf 15101321431))) (node (node (lf 13758472325) (lf 3539297) (lf 1153056760375722092) (lf 13758472325)) (node (lf 3020251147) (lf 105563317338136) (lf 3020251147) (lf 3020251147)) (node (lf 1663171) (lf 9298167925027583557696) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 7305793433487435923464) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516071190661) (lf 783715955829489692) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187603) (lf 109961632350236) (lf 3557187603) (lf 3557187603)) (node (lf 59928820162629) (lf 698140415144149006) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224480056519836713138) (lf 8560027918612425900046) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 828746454143238280) (lf 864786790262095907) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802102669479) (lf 7084360464600666636328) (lf 135802102669479) (lf 135802102669479)) (node (lf 134154513055892) (lf 1062939682415673380) (lf 134154513055892) (lf 134154513055892)) (node (lf 141304224555201) (lf 1044936275599491104) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13356032135) (lf 3440955) (lf 1153051258119880742) (lf 13356032135)) (node (lf 56628540153895) (lf 6420178589958019465240) (lf 56628540153895) (lf 56628540153895)) (node (lf 8389107741) (lf 7379517383576880857140) (lf 8389107741) (lf 8389107741)) (node (lf 843843) (lf 1108016358136594459) (lf 843843) (lf 843843))) (node (node (lf 9961448981879698046982) (lf 3252619) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11068532865973856059404) (lf 6641539521041959993372) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1035945575462789314) (lf 9298167931624653324364) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108541542568) (lf 9076842994153359736840) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 47832447049751) (lf 10940022812) (lf 47832447049751) (lf 47832447049751)) (node (lf 64325255864341) (lf 9297915704756752678942) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724033677) (lf 1062934734143586324) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135041812513980596) (lf 9076870019049658892302) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 33537319477261) (lf 1135006070465912884) (lf 33537319477261) (lf 33537319477261)) (node (lf 31339772813337) (lf 112161460944936) (lf 31339772813337) (lf 31339772813337)) (node (lf 999917328870719638) (lf 1062940781927301158) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3514795) (lf 140750776483872) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155659) (lf 3260681) (lf 1099005860212703264) (lf 155659)) (node (lf 85837127663781805736280084) (lf 963870381587324982) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339772715033) (lf 138549740404776) (lf 31339772715033) (lf 31339772715033)) (node (lf 794711) (lf 1130538757541249062) (lf 794711) (lf 794711))) (node (node (lf 9740205143286557491204) (lf 3375425) (lf 1153030368606601272) (lf 9740205143286557491204)) (node (lf 100617059377319) (lf 7895918115857467949080) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685058221) (lf 9297978767246163886132) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 5239505895649074839560) (lf 1876163) (lf 1876163))) (node (node (lf 11745353871) (lf 3391869) (lf 11745353871) (lf 11745353871)) (node (lf 12684992677) (lf 7895918118056491204636) (lf 12684992677) (lf 12684992677)) (node (lf 1646665) (lf 138553498501216) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 9003083039456151584776) (lf 7449976939) (lf 7449976939))) (node (node (lf 87421443301523) (lf 756691603313459230) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568007182266614972436) (lf 7527046288075924013086) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8117504253868195217548) (lf 1130504671606538262) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974903) (lf 1107966880112705556) (lf 974903) (lf 974903)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 8707610890496253411364) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 963880277192015939) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 101717107974297) (lf 7527172396562072010796) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 1130538758749208632) (lf 1827027) (lf 1827027))) (node (node (lf 110512261243017) (lf 3260743) (lf 8560226106682844512324) (lf 110512261243017)) (node (lf 57728185999397) (lf 7895981166252251250712) (lf 57728185999397) (lf 57728185999397)) (node (lf 516127) (lf 138550545711156) (lf 516127) (lf 516127)) (node (lf 7047258149) (lf 747672307484590088) (lf 7047258149) (lf 7047258149))) (node (node (lf 3422740499) (lf 734173610880778264) (lf 3422740499) (lf 3422740499)) (node (lf 11142112669538808283150) (lf 6641611578635998052380) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729259970569) (lf 1130511267736879112) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590605) (lf 7674593209172499939340) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7895918115861830975622) (lf 1008913529518686238) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 9297978755151535980574) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712209) (lf 108862053597216) (lf 1712209) (lf 1712209)) (node (lf 974905) (lf 7305649325995941199894) (lf 974905) (lf 974905)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 9076689887159191650340) (lf 10000375941)) (node (lf 1335331) (lf 1135019264605519939) (lf 1335331) (lf 1335331)) (node (lf 11584834534455200006170) (lf 98967723868206) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8389369885) (lf 1071965573368102982) (lf 8389369885) (lf 8389369885))) (node (node (lf 42334217805837) (lf 3359067) (lf 8781713142954398154832) (lf 42334217805837)) (node (lf 15637749925) (lf 9297969744653746339864) (lf 15637749925) (lf 15637749925)) (node (lf 17248559295) (lf 7896107289032050409536) (lf 17248559295) (lf 17248559295)) (node (lf 15369543845) (lf 8781388844198808289288) (lf 15369543845) (lf 15369543845))) (node (node (lf 10182836929063844724740) (lf 1008913529116033048) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953444525) (lf 100066027552796) (lf 12953444525) (lf 12953444525)) (node (lf 936859236700815496) (lf 140754333794312) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407344877742) (lf 891790796242812942) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 2214797333) (lf 864785697394393132) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730989123407855654) (lf 123155906297886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 828752501791981604) (lf 16309215443) (lf 16309215443)) (node (lf 139104664527037) (lf 1107975676205760544) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764917767) (lf 3375413) (lf 7674674288259443916838) (lf 4764917767)) (node (lf 88255274414894044026257412) (lf 6641530511643681980440) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9224227824150015983770) (lf 7896125293534955274286) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401323032608) (lf 1130538761970434152) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 112710479093893) (lf 3342691) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452171) (lf 9298059816646293913624) (lf 11745452171) (lf 11745452171)) (node (lf 11953940559313576148996) (lf 9298077857433082495048) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 9076680864566774104072) (lf 16040911047) (lf 16040911047))) (node (node (lf 12147990677) (lf 900809546141335580) (lf 12147990677) (lf 12147990677)) (node (lf 12148170899) (lf 9298077833243826683932) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947140) (lf 891797947900542990) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389566517) (lf 8560117990604973473806) (lf 8389566517) (lf 8389566517))) (node (node (lf 101165338624136) (lf 1008913530592428078) (lf 101165338624136) (lf 101165338624136)) (node (lf 135802505322663) (lf 8264961092519480180776) (lf 135802505322663) (lf 135802505322663)) (node (lf 7986667591) (lf 140748495478820) (lf 7986667591) (lf 7986667591)) (node (lf 17248813248) (lf 891820483057057824) (lf 17248813248) (lf 17248813248))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1108015258624950304) (lf 1204357)) (node (lf 990878240020267148) (lf 918839888039215168) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953542169) (lf 7527082324569524437036) (lf 35737953542169) (lf 35737953542169)) (node (lf 794697) (lf 1130511270958104632) (lf 794697) (lf 794697))) (node (node (lf 9740205152083657170948) (lf 3506497) (lf 9076861034940148318264) (lf 9740205152083657170948)) (node (lf 8486322024707362447522) (lf 6346436649659320827928) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16980091053) (lf 105565196386356) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 8559928836122088685576) (lf 1892547) (lf 1892547))) (node (node (lf 1171593) (lf 3506557) (lf 1171593) (lf 1171593)) (node (lf 15906349229) (lf 7084306414808068325404) (lf 15906349229) (lf 15906349229)) (node (lf 40136939708425) (lf 698139315229851656) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 7674485122781442850828) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615985504407) (lf 810734798842003486) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702591025331) (lf 9297933719155262193694) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854109071898083468) (lf 1130531059885998102) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 135805189939383) (lf 9076626827968315326484) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 8560118002699601379364) (lf 2483101701)) (node (lf 35736342749213) (lf 13423108168) (lf 35736342749213) (lf 35736342749213)) (node (lf 101716973658265) (lf 9298059827641410191404) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728715) (lf 1130512371275055172) (lf 1728715) (lf 1728715))) (node (node (lf 2885787659) (lf 3391821) (lf 9076843027138708570180) (lf 2885787659)) (node (lf 10920940896786378440740) (lf 7084333434206809341976) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12819292335) (lf 105565330604086) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 1044909887320227848) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161191059) (lf 774702703288090648) (lf 14161191059) (lf 14161191059)) (node (lf 11142328850567594819598) (lf 7527055294175667142684) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7047028745) (lf 1130517864806744072) (lf 7047028745) (lf 7047028745)) (node (lf 1135037413930598572) (lf 8781587004781436207116) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7896026205551422750854) (lf 1134996726899245086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 8265006123018195828766) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 129752774836256) (lf 53331750395977) (lf 53331750395977)) (node (lf 860217) (lf 8781532967083465801750) (lf 860217) (lf 860217)))) (node (node (node (lf 13221666949) (lf 3260711) (lf 9002947946860493013028) (lf 13221666949)) (node (lf 417827) (lf 1135024766928781398) (lf 417827) (lf 417827)) (node (lf 1548443) (lf 100067235512366) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 1130531063778312272) (lf 15101304989) (lf 15101304989))) (node (node (lf 9887797121271134789636) (lf 3490139) (lf 9076861061328427384936) (lf 9887797121271134789636)) (node (lf 12416524425) (lf 7896026202248525037592) (lf 12416524425) (lf 12416524425)) (node (lf 1153027620231151800) (lf 7896125303430559924288) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 7674593206973476683784) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268876947) (lf 1134996726496591896) (lf 10268876947) (lf 10268876947)) (node (lf 12953428137) (lf 7896071240443822080028) (lf 12953428137) (lf 12953428137)) (node (lf 630859) (lf 1130504670935449612) (lf 630859) (lf 630859)) (node (lf 1990771) (lf 1107963581577822222) (lf 1990771) (lf 1990771))) (node (node (lf 2214797321) (lf 963864884029186092) (lf 2214797321) (lf 2214797321)) (node (lf 101717107957927) (lf 8264916056523206393896) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443482309) (lf 891802896575283236) (lf 16443482309) (lf 16443482309)) (node (lf 9445872513899808129212) (lf 936839987327189024) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 8560172046994641551398) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 7526974227183351070744) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362575901) (lf 8265105211006091182126) (lf 4362575901) (lf 4362575901)) (node (lf 140752589668572) (lf 1130534364192292972) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 25840603750411) (lf 3309929) (lf 25840603750411) (lf 25840603750411)) (node (lf 24741897609229) (lf 8265105198911463276568) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758931077) (lf 123158724870216) (lf 13758931077) (lf 13758931077)) (node (lf 15503777959) (lf 8707754990291166740488) (lf 15503777959) (lf 15503777959))) (node (node (lf 17044108140563) (lf 918820090991370268) (lf 17044108140563) (lf 17044108140563)) (node (lf 8929043885775664726162) (lf 123155772080156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939107644646129676) (lf 140754333843470) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980549875) (lf 8707800029585975410702) (lf 16980549875) (lf 16980549875))) (node (node (lf 221203) (lf 900818886352986164) (lf 221203) (lf 221203)) (node (lf 9076653869361651925142) (lf 8265006128515753967656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003799) (lf 882796796832153638) (lf 65426781003799) (lf 65426781003799)) (node (lf 3195139) (lf 1107993268392067104) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3424531) (lf 140753461166112) (lf 1204359)) (node (lf 1302559) (lf 1008911880586788928) (lf 1302559) (lf 1302559)) (node (lf 3825639449) (lf 9297969755648862617644) (lf 3825639449) (lf 3825639449)) (node (lf 761931) (lf 1130517868027969592) (lf 761931) (lf 761931))) (node (node (lf 92919001325703) (lf 3195205) (lf 9076897063737167347768) (lf 92919001325703)) (node (lf 1384489) (lf 7527028270378879615000) (lf 1384489) (lf 1384489)) (node (lf 4362592303) (lf 109963242962996) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 6789068426640514777096) (lf 1925283) (lf 1925283))) (node (node (lf 14026907785) (lf 3408255) (lf 14026907785) (lf 14026907785)) (node (lf 8707709974640019669132) (lf 8264898035527627112476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028807) (lf 85221278220296) (lf 7047028807) (lf 7047028807)) (node (lf 68726792478765) (lf 9076437672385918910476) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118209782161559) (lf 878307491057238046) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702859493557) (lf 8264925058224903012382) (lf 134702859493557) (lf 134702859493557)) (node (lf 7449747471) (lf 140747891458070) (lf 7449747471) (lf 7449747471)) (node (lf 1112522164304265398) (lf 9076861015148939018260) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 7674728330355460833316) (lf 4630618117)) (node (lf 53330676293663) (lf 1135017070347386952) (lf 53330676293663) (lf 53330676293663)) (node (lf 833265998702641304) (lf 9298077842039919706156) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1663131) (lf 1062957274601717828) (lf 1663131) (lf 1663131))) (node (node (lf 13624254603) (lf 3244369) (lf 8707908146763358076998) (lf 13624254603)) (node (lf 128104447402149) (lf 95667712540696) (lf 128104447402149) (lf 128104447402149)) (node (lf 1581121) (lf 7896125297933001785398) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 140746615422984) (lf 16443580645) (lf 16443580645))) (node (node (lf 1220629) (lf 864780748853870616) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 7379508363183486566428) (lf 16040452263) (lf 16040452263)) (node (lf 128107132035271) (lf 1130533257969762312) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413527748780) (lf 9076861010750892507148) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 31337759301653) (lf 900812295390167080) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424767508519) (lf 109961766567966) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101206733) (lf 134150821412896) (lf 15101206733) (lf 15101206733)) (node (lf 2072701) (lf 1153051257046138902) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006706695) (lf 3457321) (lf 8781695104366632828964) (lf 1006706695)) (node (lf 1466531) (lf 15033983072) (lf 1466531) (lf 1466531)) (node (lf 1564827) (lf 8265006131814288850990) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 1130538760359821392) (lf 16980353229) (lf 16980353229))) (node (node (lf 95118293049483) (lf 3408225) (lf 9076870070726705397868) (lf 95118293049483)) (node (lf 8560118005452542083208) (lf 7527136356769936703512) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 680003) (lf 117660629778496) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 7674674271766769500168) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321931657349) (lf 878288799225069596) (lf 86321931657349) (lf 86321931657349)) (node (lf 105564794618024) (lf 7527172387765978988572) (lf 105564794618024) (lf 105564794618024)) (node (lf 1053954476615417994) (lf 1071941932861472780) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577896691) (lf 7231862345302922264590) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462613) (lf 11544059948) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091735) (lf 95668786282536) (lf 105015777091735) (lf 105015777091735)) (node (lf 134155184259268) (lf 1130517866685792292) (lf 134155184259268) (lf 134155184259268)) (node (lf 25636552766) (lf 140748628738080) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 13355835527) (lf 3277113) (lf 1153049059096592422) (lf 13355835527)) (node (lf 1368103) (lf 9297861658262689251352) (lf 1368103) (lf 1368103)) (node (lf 8389107765) (lf 9298167915131978907694) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 1130538762238869612) (lf 843877) (lf 843877))) (node (node (lf 2080497671) (lf 3285391) (lf 2080497671) (lf 2080497671)) (node (lf 59926403915789) (lf 6198817663272125448220) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839069255) (lf 117661435084876) (lf 5839069255) (lf 5839069255)) (node (lf 7047028777) (lf 8781587002582412951560) (lf 7047028777) (lf 7047028777))) (node (node (lf 47832447000599) (lf 963877533110681628) (lf 47832447000599) (lf 47832447000599)) (node (lf 64324987412517) (lf 7527028273677414498334) (lf 64324987412517) (lf 64324987412517)) (node (lf 112713566560397) (lf 1130504671472320532) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104664461493) (lf 8781713106670514438158) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269899) (lf 1008913530995081268) (lf 1269899) (lf 1269899)) (node (lf 1515577) (lf 109962437656616) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 936839992360697894) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326211) (lf 1062958370958917664) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335435) (lf 3162391) (lf 6789149506826970382372) (lf 1335435)) (node (lf 10551816850382935736334) (lf 13087801408) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 3825541145) (lf 7379562415175108132908) (lf 3825541145) (lf 3825541145)) (node (lf 1810643) (lf 1130533261190987832) (lf 1810643) (lf 1810643))) (node (node (lf 110511187370117) (lf 3342661) (lf 8560181070686570725444) (lf 110511187370117)) (node (lf 31338833174537) (lf 6420241640352802766872) (lf 31338833174537) (lf 31338833174537)) (node (lf 4228309023) (lf 8265105214304626065460) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 6124994647185017716744) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 61026049810447) (lf 7895981168451274506268) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729796874309) (lf 1130494775062216712) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429720636300764741676) (lf 1071933684510359564) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 100615985488007) (lf 963859941058854942) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702859460773) (lf 98966650126366) (lf 134702859460773) (lf 134702859460773)) (node (lf 1504246260973486094) (lf 101165472088096) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 974965) (lf 1071939182068498454) (lf 974965) (lf 974965)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 8560181053094384680996) (lf 9463472261)) (node (lf 53330676293657) (lf 1008918479804039244) (lf 53330676293657) (lf 53330676293657)) (node (lf 499763) (lf 9298167914032467279916) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 1044943975603830854) (lf 8389402717) (lf 8389402717))) (node (node (lf 24740957888523) (lf 3408215) (lf 9076861042636729712710) (lf 24740957888523)) (node (lf 101716168335497) (lf 7379508360984463310872) (lf 101716168335497) (lf 101716168335497)) (node (lf 1441187619047702560) (lf 9298122883533751631926) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15906676933) (lf 7305649318299359805448) (lf 15906676933) (lf 15906676933))) (node (node (lf 29138736029701) (lf 918817891968114712) (lf 29138736029701) (lf 29138736029701)) (node (lf 96218744414351) (lf 98966515908636) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455598217) (lf 1130537656016338952) (lf 114912455598217) (lf 114912455598217)) (node (lf 909415) (lf 6051207674188580175886) (lf 909415) (lf 909415))) (node (node (lf 2214797335) (lf 11275624488) (lf 2214797335) (lf 2214797335)) (node (lf 65424633258007) (lf 112160789856286) (lf 65424633258007) (lf 65424633258007)) (node (lf 12470512451469747699730) (lf 17181138976) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 14020088509751603462204) (lf 891802890870751264) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1543626759) (lf 3359023) (lf 9076861023945032040484) (lf 1543626759)) (node (lf 55528894341157) (lf 5829873772398985314328) (lf 55528894341157) (lf 55528894341157)) (node (lf 2056371) (lf 7896107279136445759534) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 1071984265065775208) (lf 15101321375) (lf 15101321375))) (node (node (lf 11611119757) (lf 3162467) (lf 1153055660998295662) (lf 11611119757)) (node (lf 7181017131) (lf 9298023787849274884120) (lf 7181017131) (lf 7181017131)) (node (lf 1728707) (lf 138551351017536) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 7674728314962298044424) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268876933) (lf 810737553593761820) (lf 10268876933) (lf 10268876933)) (node (lf 7717953587) (lf 9298059818845317169180) (lf 7717953587) (lf 7717953587)) (node (lf 44535388872717) (lf 738675560569667598) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 8781388847497343172622) (lf 2007157) (lf 2007157))) (node (node (lf 84122707067016) (lf 864786796906020910) (lf 84122707067016) (lf 84122707067016)) (node (lf 135802102669463) (lf 7379508369780556333096) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269451923604) (lf 1071946881670430756) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17249042656) (lf 1071957873766367264) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 7305658333200028598407) (lf 3473723) (lf 9076870032243798425638) (lf 7305658333200028598407)) (node (lf 88858040197222780681601030) (lf 6641539518842936737816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559221) (lf 7527091336166825705524) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 140754334629998) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10671480971) (lf 3449251) (lf 10671480971) (lf 10671480971)) (node (lf 90673421238057828838834188) (lf 6715326497336932417564) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 963880284776317062) (lf 138552156323916) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1049465172316979368) (lf 1153049057083326472) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 84022336846697872777953286) (lf 10469531676) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 64324987297813) (lf 6641602572536254922782) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306155323533) (lf 85222217744406) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 675621310113693716) (lf 2023543) (lf 2023543))) (node (node (lf 51129505521677) (lf 864791188308672547) (lf 51129505521677) (lf 51129505521677)) (node (lf 3825655861) (lf 8265105207707556298792) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553951382) (lf 1130534359494672422) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3547567) (lf 1044949469739221024) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p33509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180630086270c0549ae03e918ca4d317042ff526780b2060c001808aa4cb06ec7e0526387864942930c7af0f5240b41ce904ea4bf00bc0158f248303134c27c818124bb493c453525b8dae17c427c52598116495e469880887e71bac038850287e30fc422983f2a4ab1adc38051d184924742928c24b24a1494e00581a6a4a31b3c032828289fb136c27e524f91ee208a1d6c0770a010ea61d6844b07514936324924b8cba19b28b0c07d22c149260c886610bfd491e0ad86550bb549162d98736992314f435c86fa981b06b4648847b181906b6238846b08da305a0d4c1d303963e0200bc1ad002e06a2921d243248a3f0c1528fdca48b0aa41558fbca4873abc75482a71d494906128804904d948fe20f841b157948f6095816a8e6f192433647338e6e1a0c399523b8c96163a91cc90d10bb23e442e52378fc219ca91ac2db065948ce3638274a4631c243a2522f8eae48b6361877c8453113c224865f045148ae32687e0a45312bc1f552278256069a912c6810d061d1290dc6bf0b061cda3ccc88511e1098e124803505ee098a3cac7950d1a1e6288fc1f3223e18e233ac15324350a5637682948ce719d430e8672a447247c441c4471126220a910c3c9243f2464439c8ff10e5487632a85d50985486e32a84c2a4331e4c3c883e90bf9084e0f88212a42f197c33652158b861d721c6c38d02d5484e12a82e3004d48468f9808ca41f1e7c69e520d876e0a0a905c3190e8d482600c869ca40f0cec3a252058f521ebc84b52038dce1d0a900c4d300d213e247dc8f711f547fe1b28466a3fb0eac21d51fb850647e63a58802a3ef0224420c84123eb240c40251f391422404401475b8d3a1ecc3ad8638a3e31b7437e51ef892e12ea8f6c6f717e147ae54e86f715c947a623784bca3cf11c43dc44e589a213928f2c9011141478e31286370b0d47861db8be4a3bf332c5db823315c947761248262a3b72d2c581823314d9476636e86fa868f1af43e083470e5d475e6dd87a31b55475626886a50a3e13928e9c80f10850c161828466868f1f841a38748a3a30de4353803904c9473e3bc87cca20712c488151cd8ca213a42c351cb83da127c0b9821aa39307b425180fb043946b624b91aca38f1dd43b7869c8fa71e143e951c588f61c743de46178cce12fc2b8c8d911b6223a113c1f3044d15ae2b586170ae1470e312861d04511f3e32b87cea3831ec43e687cf0eae1af434e47f1800e000c2af80ca8593094402186c507360b2413947ef80121fc43f7450580f614128dfc6670fb246f687588d48a0b136c2fc86eb0a0946ee12983db05820a4a8dcc6a704c546de2e585cf0c7146d612986e3057a0a428d9c6b70df946c6375875707be1e5a8d7c6510b1546b623884bea35704ac0d5487791ee21da8d4c5312321469e26c825100a2009a8d2c5c10c71468e2999194a343240c40d519f8d8e0144279519d91a622728cdc903108146663ab8796a32f14dc8cac6e12321212609684668ff31fe442440bb83ee02ea8c9c3330662119a462c8f7118913fe26d84fea323136c280518d89b646328c1c01d035d20be8c1882ea1ff235433348b5a1fe22d28c7c7090e8546363778500a3171bb41495189826206928c3c12b034946162468210a307245446a416582ca054c0135181829e057c013517f8d261df2108c655042145f632885d8a2f71bac8bcc4db0a0945de8ae8666a2eb136c3778504a2b707c48ad517384a61bbc14a51718c9616cc2c3516f9132203e47e880ea2db07c48ac516b913645a647b881c91eb23f447a51678c96161a8b2c7b10f9d458e4818896a2c31bbc149515f904e235a3fdc7fb1169216e484885aa2bb241c46b515383e2454a8adc65922b3120c1095157913a234c42340e98cb203a28a9c65b22a5455644b890311d5454e248821298a7126c2528c52a2a31d9c23b87baa29f43ac3eb514d8dbe1bea8a5c6b70efa1a3437d51498d021e4a382c7a90f5a3f72381c7030d021c127f0cfe10f5e401a8a3c25b1f79451634686930e85450e34086830e8545063fe890e92271b943c948019002244c3ec513f82d213bc2f0513d8fae44ee8758904a273245c89bc907225311d4894443f897610fc1e45135882212ea899c3f508b60d0a898c25504ae119a896d12d097944be0cb81dea25b20ac3ec512b8f62123c39587d0a253191c3b387baa21712548855127a22212f2892c889104f24244135123a22212ea890c47108da30ba88fc133044d44764448869921221a288dc4dd09be18e288cc7bb026e1d7c2ed511786ca0b86170848708cd44560f58647040d444e208876709761ee4888c9071111443e20e8411157d443624481590985442e1ad83c8a21310ac0f251078c8e1eea882c16103cd440e0f9818f044d440635b86fa8e97240442547498e921a2c3a548df923e224625d87ff8ffe22423f6c7ed11be19fa87fc8f91235025e21580970326079287ec7d921f70cb487cc91b10c723e443144ab89561f8242fc91510bd43de0958026a1eb07cc11450f38b82176a483c909120d43c644390ef922a20ba876c91d106b236c41a50eb922a244a415c913122a221a074c1f101d2123410947fd8ffa20aa874c4910cb608460f8815b0421130e0f882108983130c21e84c0a1cf07ac320846f047a081a872c1ed0932086a871c0a703cd) (ReplayFast.packedGroup 6 0xe1c7c6839d1581205636d824b1eb6018c269889d112a234c480885111420a1427c92892509001e03184d30bd2086427c8181114a001c47e881501f94aa616a8702a54b19e427c5295821e4a52946d02d25170b4c93652778caa083a936c7a70f5a4144827925f8dbe46ca906c901103d46ee1da82828be3136402585f09153092c90647c78e0e1c7a3cbc6fd0e061ae42a3470d85a21c0a369c335236919ee3478691004d19e693b88a88be3160c27943e38d724b12047d049011e0f8c14b869f24f219e482883e30be2408c14f902d00b60a5c33b903d24be414402d869f0cf619dc82586a9209e1bf436e904d251222a445088d31202214440186d320a2016c1d783c3259a3ea4043802d1f1a0e740eb84368da71d04142467987c617c4811829f205a0a5c34f86770dbe4b54380904b0d521aac82790370eae14cc81e92cb0f2517c61f182970d3e174637186fc87cf017494443e38cf619dc2f886d307c641441f3902300b6174440488d310a20a0c1db92c687cf0f8c82885f10da61b8495987a720590f8e33b85f10da619ec1f1902300b6174440288091206234c44b885105060ebc95a92a9205a17e48fd8fa887c71b4c37082532586074c00088051206225c129869f0be21b4c37084db1bae375437d8533206e00c4357904f0eae1a7438686790f260f8c1f384668cf31a7c33c87c70efa121c399855909c51b4e3cb903d0d3e1b4c95c902c8be3412c355903709b217c437092a48be340f42f887978dbe4a2a2f8c05d20961aa4827879710162214455928920a21d5c2f84797a4da00022f8c6790cee202c404888511a622ac42884f9251a178c2f487972045023e82485f1011d1b5e0e18059237517c62f886b5052e1b5c93cc6e10df91b5e2f892d520a20a5c81e805d0dae4b643719023053e40b492fd28911522284469890110a2200c92f9279086610e40d88087005a05847c6525f84960ebc142831924f20d5c188925f25a10c16187830491c3240c470867ea5b31ad496bc2970df94b5635a829725a71b7c37e52c984a60a4a2f8c5f10dc20a5c96490510dfa1adc3cf904ea5930a5c967903700624b24811805b0bee225c481880525a349b404352c98dc20a5c12992c905254b3e37085330d721c02964c3dd07d240b47d481d300b24a4c35c86b7206e413c8ddc0310c061d3e8fa80868be340f482582970e9e40b42f8902323761b7436f904d0e0e49b496452cd83624af2964d0510db6092c02e84d32512228c450890312022384401867f010e1d44018802d209e40dc2ea8f8ca37749b414b805d259217c481186db259646ec3c952cba4da0ebc02e92991f520f7c964d051251222844808803010e00c481b86b90df94a6602e84d30bd213e445088a7120223dc401882325314af693c8438a3771a1437e45f180ba134c12986e323760a4c7d483af07ba414492d85f11142229c48088f71006208c0e19299810e000c0c1474fa07a0a5c14f902304a61b8c94c408fa0921d3c95e808f258f40b495ac6e10d6a4ae2959c6b525694a9e125805b241b1b64906408fa54e1e9c828408d8e121cc2000c08d0002023a953c6e109b64acc811805b0ba2201448188970bee4a9a962c5330df54ace370825325664b0e81682c125830f7414952b383a64acc0008059011e3ea440285f907d2240c44b92a8a56717444028903112e1b8435a92b30df546ae0eb91aaa57f1b743a352bda0921d3c81e86b50da640b494592bb8dbe4ae616886fca56f1b8c95ac2c10df94a7e35a92928f2f1e5c1f48fa88e9f41243a7929f2046016c2e888051206225c8ca92b38a6640dc2fbc4d12561174637084db1bae375404680890386072c014803124be3ea47c690370a661ae427985030b8217442bb85f70c714ac601884e6a55f092c141827f0daa0c643a4904ca53f1b8412992a1205a0b0414983dd20a21e7c94f52ad904e20c2955c2e908cd4aa637084db0a061e5c2998757206e4a8c82752a7a06e4a962998500a3eb47d444b52a38062180a950c7ad253f413c35b9292a53b08647e0474f8e9e412294dd1430df94a661489287252f0cd482692958b363d6a949c6e325230af437e528f84961b6c141526f8dc646ea908c4d3250613e28fdc24b03820ed48fd808c8e9f40f402e904b0da640b43a7902304a61b8c16091bb05263ea41ee81c320a202348f992888e9f40f402e84d30db64a2c90886d3205a01741ef926f0dbe1d3a369c05d09a6074c3d387ad011a4144827880b10121b7c35b8757110a234c4558851251a408c94783e91f5217a427c86d3209a1bf41438748a51f134c3cb89130bc6413436984f8a51b134c12586db050613e41d785e30f2d48467d485e90386484427c474f8db6092c269880510162024481888511a62384455885109f20a042f183190e9d4a2e81e805d20a24a244508901100649ba3a7c7970d261d3c3a3867f0e0e4132944c4d30dae179c27c5287866e46d2942c3af20a24a0e2f18794a5030a8c36781c3011649fe405888511e21be293ec30d0606119a93dd163114549e62669052a4ef234c42852758362076c7c685e902420602939c24b0db614642698f5b1f82073c046880b1012221446988ab10a213e4140859b0bce0c6482690510dca1e6c3a6c6930e9949c61ef9050a4df0234936c1cf1f81180e26886af09cd)) (q (ReplayFast.packedGroup 6 0x3d6c05883c1050a03bc0bf43c188ea0eec1e0844710f2245443387a9070549760878180a4b7060405190529103186c2238881119d46ee29184e6a3171bac8c8505380ca06cc0c080712322023c37592a49d8300ec27349138dce46420d9c1b31d8206c40479117205a1e8c828905307be244a88bc7af011d06ce7608fa903663b040d8904d8302023c3d79261205a413482945f18d7e17c27e0c4af222d220646d88809d8306040478ec10f5e1e8c816905120a6076c48983df1f81458603782bf10113f061ec8fa9030237540878f5b1f82088c10c8a8a90a72214429504d859e133421d504b854246ea1e7c3cf08cd3b06047903d0d9a06047c6929b0a2e1e8c82890531d82244c0ec8fa924b649b2760c08f0a2e1b3426983af07be3ea42f4927524ba13e2489c181059e23c62668438919707ec06548a18dca1e4244bc25307d2462a160c2bb0303023c76082c1052e0aac816818100ba232c81e418185820a5c760808f055640b4151902322c2060240dc8a11202200c0434181811e3b0481e82c10546408c12982ab205a0a5c0c083db00f2206a0c0c08f1d8240f428d86cd09a60b0415190231f52225c03a8f5b038617a427c88a11f82240410c88030302000c0434897811e3b0416082a320460aac816829710124a92149c25305260a441e7919290370a4c14686e9252d2026129928a85833b04047852f1d82206c811805b1036408c95888091d82178c04787a30f52414482790530bf23ea41608f8d0baa40dc35280312501206e958929b05724aba160c1c30eae023c01692a105820484402880b075e240c4428913112e206c478904d0d96139c81b92c720961a8437c52c78f8248bc1b8814689cf134435284e6a56320242f18ec1011e40f426986cd00ba13e445188a11206240444b88030f52413c9508f8d011e17549589036a4a30ae494c5199a24a12e2404d29b1d82023c37987a30f52414482790530eae4b1481186cf00b620247d483df2332244c375904d207a152c2cd8f5b00e646ac7c681cb2542202c44288f10df21a84352904b206e1f045fb8ae5085e48ba404c08f0f4641443d4904f258a408c02d81c310124a840458f8d0062175481b4809811e4b1481186cf1016202444288d31156214492883af23321bac81e929d89a64a72962c6ed07ba466290dc31124354b0e03e91748e9b1d343c852c184960c9414052bd8d4a1be295cc4d109cd4ac635292b08507092c14151bb84961b3c8dd52b585720f6c21c429580f2094c1f48294a5674a94047529ba536023a160c05925420b0493a529984a64a62957c08f22c3094c8b083dd254b1e8c82852a1805a072c045529d8bd213e294dc7af2059232e02d929b04a6408a460c61b118223fc465529b80b601648118fa925330f6c8b05295816e18e2946c07722f14a2e37692c0a5131c2c31c47998f32202a942d1f5011549d609081b90305212e0ed884aa4e7141c8c8527189b601ec2fc8502a41719442ed504985a61bfa560c6e10a03136c280408f95824124370808f0a0e136c905850180e21402905cec12416023c82486b90a4a40da905cac120921b84411808e9583482c560526d821e3d6a409c9011025482e824808f0e1b141c38651fb803a0422560d03d011e4124816851925163b02425c0410151208e28386fa900f212c480880301091b5e48a8879088d0b0641188f7100d023e824808f05822b040388ec100f63ea437082d10dae1bf2560c07b00e201f47608055204640b414f8fa903820ed41f190370062022c40488d310a24aba1f1c6e107c50b5614f91fa8583023c02a9049207a134c56082c100da01bc03582d51f52408c7ad86db24b617a427c88a711ee208c7e08219037e06141d792bc800f06fc0034ab19506482c5585265824206e401d8146a4b74a7493a42c1a0920b040474797a4fa0472160c2c100e63d6c560903d0b36413436e82d125350b067608fa924ca0b047d4902315820b4481e86db1d824a641e190510dbe1e5a160cac105821b8c3cb520b8966088a560cac1205a456404c926ca2b30b4c3814ac1a05a40f402a8ec103a64564811829f15823ea4039903d0db63b0426980550002202c404888511a622ac42884f9251e178c1d79272958317a45605159a54240b2792c6b501192b06269829f15811b5e35c86b7206e1b5c8274ac18db64a9454cc3b5251d0ac63ab8792811f023c76090490562229626d86e10a76140240ac25322c117860ea80a88bbb177430f85e0856340f40478ec120924a3416a82b110da3ea493790232552150481b86db00d206c42698dd5013a3f040e38f8d0256205427c88a31206225c08a8f25006e180c827839d247a10ec32a915890db06fc7e041b39f1a06cc7e048158bc6179c93881aa856341240478ec1207a4a349548541206e0b5408a8f25006e0ac49379023021e4a5482686dd0dfa1a0c35b904f0c06482c40a42b1a092023c760903d251a4aa42a09037022a3c9401b809d01460b542698dd51f52019c2f482b10db613e445188a7120623dc44b881b1046180c8278fc1070e3e341ce843708760ebc0c1811f02d6174c8ac4387806e04840fd8142856340f47d485e900ce41240478ec105aa0fdc269902304a61b8c14983af07ba4144300925b1532229c158879f11ee215c827882311f2060c43681270242) (ReplayFast.packedGroup 6 0xbb425b82bb06ad0e1e0478123122a43948b98595206a40fc7918fbf1f1600dc8a2916b070d45ce2ca8fa696070ed415080a117c92406480807111ee45ca48ac1231606245404791891eba1ae48eacec11eb2023c4718a72a3133cfc0d883f31eb2019c2f486cd09f2229c46286150cca3d0241bc8370c350fce1f987a31ec52c0e58192a91606023c760812303c217542ca902b0f5a4112899c4f30d86176a581d0e5122a048c047913303b6462454c91d10b2a3e9c7df91cf04322c0a8e8c65f0449473e7918fbf03f63e2a8c4c08f122a01142ca8f2322564624820820f0cb2338a8d8c0ad0fdd46267918fbf22563e2c0fd8b5aa267023c8728595207e1ebc815512b8cca3efa872c07109fd3f8687290330f4640ba79ec0a10e053b0603888f6921316544844915a2b2023c48a807111f137462a980ba9b9b373c6e8863896af12bc8994915811e13fc47c42038abe1392091c915236201b4760800f0356069c2588203024623dc020803f011e43d432f8fe10b2a3d0248ad1b11d82003c1018123008200fc047806d0356069c25888f721ea3efc32f8fe0840701b409188f71d820114480808e82473b04022800f00da023c48a912b231246c40d381ab0962048c44b83db04063d642c8c90314e5080e2ca903f208e1e948154123842e010401f80450052023c0918f0d1eae3cf42af90f51e82187431481fb041e161c5ab41238b2a164481f8dcd1e4640d47c59021015a13448a2824b00c2225444c87eb1026203c09281230fe203f4101820106360c8444051b98fd622528d8c09b1d8144ae036912aa31301b427f5155a2aa4af2895c4ff225640fc28f9034a2e714a428e90389d8301b427f8ec1011e462405481d922e546260478ec12311467e8b192b8a31301b427f82cf22e73d548b0c595205544fe303861115c119e633c8fa89d83023c760806d09fe44fa8a2c55f23a944fe7a085951f7d44ae2898509207141062ac855f0ac640d4820910b8d7e13ca872c7a722153b0603684ff122a02a40ea90e5022a1c0c7605117a286238a7f0cfe114e6238c35c86b70bb93f867c58f230cca07ec81b8b5a9d8313fc0478fe112063b02885c7af20b53b065398ec09fc3023c7f09021207e3e2c79182a10cca07ec883cbf515322c42872c08f11f22404544c6b911c62a22829c0d1004d41468a288a0a09f04ac91381ab096240f632f90f4922b01b4047834b207a2452826cae5047e332a821c64f0912084a81ec74914e5245627f808f0e9224527f0c5950f5e3d72760c7af207d2a66327820e95132454539c5950b263d7a48acf591213165c8214903866e1ba414849018a3a144481a48ffa2d2002247ecadb151208bc53948f98a52144481f45038dde140a47bc6e10a05239e07787ee91cb1bb490c429385720a4a3a6c6e50e990e1e0e38386868f1c241a347058e0a3f82058c4d90161238e36e904891b71ad494848d980d22a621c6c12d0719234e12491b891a31ec48e748cf8ca244fa103c1eb040d08760f6821c84cf0924133426184920982132c24904c908260f58208841707ac105420583d60812271c4d109c523361fc910a843f07b410f421b83da086a13fc24b04fd13e626984f88503092c14048938a463b0241bc893106d20b6449882c90ff236c43f48b391b62362442c8db11651fde44287f690172214405487b91a621ea3fac8d30fe922c647c88b090af23e442b412991fe04a2435c8ff10d5215647f885490fb242443e47f392121fca457c909115d22ee48a88ba90df2454437483d91ee20f245bc8fd116d20ee47e883a901b240c40647eb92021faa33fc8e70cfd2326472867e918f238c33f461b91a2186a45ec8cd0c3522ee463861a90ff233c30d487d9192186a2dfc8bd0b7d21ee45d85be888f21f4223481790fe111a3f9c87b088d04a640b812880131fcc00447eb8fd600223fac7f500111fde3fb8008a06f07c493b502d8dce13f2811c64f242d3ea6034928e87e7136c1f943e78a320f9a1d6c4db07593e3612892329eb71ecc90a42638d5a098a3e7c7b10f9d375e15391d0826b07d409a475d8f661d72175c25505d50a461298290851f094c147455789ba155a6eac23721c908360f8820c841f07c4107421583e2085213ac25104e909ce128827284df0944137427184a209c2146c25305191c4e3da87128f9b1ec43e647cb8f621f2a3e4c7b10f91140e26d850286df095c1b7426d84a209b2112c1f3044908ae0f9822a844707cc11147d18f621f426e9c47d220d13ce26c84f2912f01e444b486d8dd649c2369c07924dd0d0603a86d2867f01f48b942c189b2467a0d9c6572255060603180691ea502c62be84f2811f21b4047903d036601a4811825300c63d6c0c080b100da37546eb82c1222e40b41ed828d020e0d0419f918908ce10dc23f8438913b009c34782908583023c81e81b300d20b0481148798b8217ea436c0b10302076494d4867830e009a40fc0ff004d023e058808f0f5e1e8c3d4902d20a2413c2fc91b0903b01bc12982bb066a0a42058c0b125350f0609b81e081630604058916125650a1629a919081633ea44368fa920464a6c0588f8d24b64132058c065036606048298535206e134428383f7011e1b3c1258dd302423b0401d889d112a226c469890111ee21443f5881f103a0024932814324ba))) (q (q (ReplayFast.packedGroup 6 0x48662cd81131ef10c4e1808466848b0904781831320be0a6c83d82a9219e0d047bc90d70232091290ad0bf0b363de28f5c2411e0647560dd900e86270a5c1208f0323d6423c189907b054647528f5c29704823c0c15591d5a19e0c248214313852e39dc73a8313061209c492086810d060e2c1499193002a0a3c17583d508cd0c4e1ca8312a39f01bc05451ab80760de4132518980ca0ed4141517b8d8a09ca8b7c365095e0fba8aac61d0bfd44ae3409190a20f0584879504f831604d2823c06d03b202a2822c2cd008601bc79150438d7609c281dd19b206b23ac37c502b8bb23efe313866c9f4f00f435992b906f2227c3fc82649ec7465c8644313862609b27aac5e90a2213e27a9c6b323ba455c95c4f238dc61aec565d2c9052209cc7e0827094db1b1c13947d5a4461f52465c5971ef10e1e3638270848b165c86442418236043c7bc90c91e462b2c7cb810f1ef2046c08a90c9201e3cdc0e381fb0cca165485f8245070e3ed44658219102220f41204245821e3de47aa8f530236432480781151e6e2b2c7cb81c703f619942ca90bf070e232c408883d048a441c53681d90836423a536ca6d15322b8a465cacb1f2e045479b8033021e3de4056900f03f6046c8648f531eaa232c06590b10ab20b048dc905f219e40dc14e8b109ec3133486e4f5d85da0c2482f829d11a53d66021826c9eab3d5428385290a22433c56090be9597043c7bc804115963ed40ea8f59217e046c2ca90c89eb301b408d83871ea602a21c3d0c9021e3de429a853b219e0e1c7914acba01e2b2c7aac11b21913d4e16982cf152e433a565cacb219e043c7bc8595217e3cfe03888a49597043c7bc81bf0a522b2c581c595217d2b2e56585a7021e3de45818f23a0f620ec2cb90d6960701c45818535070d2c0e13b816d0082212c0548b03211d2b2e0b682bb059e0284052907b07e2423c1da8aca99eb0fdc0f04b0387e22c0a5f6c15909121964261438799ea0e1c54bc7af211d1fc601e92b8870f3de405190b121920b3c08a900f1e6e162433283870abe2ac454b8bfb113219cc40784cd0fe208e45f64cf5853a0a8482f908f05921ea486d4aef8d9e0a8c1404a73900a200c8cd874b04ca4774140828308e60dd416d849d0fe621c41e4458f80b60a8c95045898b1218842c749098076138a40fc12b103e489a2c8d155156105fe09081b702fd0fce033929c813316441f98f590132023c41d8a7291f30d941d148f18dda0a42462c36d1eb52286345872c8b230264037808f0576240c48483f3813201bc8ba41818c22181c57841238dba45ca04cc3f31e823d4c04c8123011e19942c88f59030223e47aa88c511423cfc2f481bf15de19cc8e884cd150e2b6421d822f14e2045482148a191e23d7453991f10d0a1adc7b0879f11423d8a478c8f91eaa1e8c7b188f11ec9231636d85070362076479f85e909f2229c462861491f31ebc3d687a71eba3d8492f8f628b23048c29d80711eba1e8c8bd8f6287e7023c09183f30a761644047859500c2048c1f985410a760264283808f1f7e40d489588f9205640ec04a81151e4602b401b855f22de33d47d3821912121b748f8869f0d0613943a388950632204c07e4cf5811e40d4791855f244e413c8d583d707be43d4823861d0c52161c3c28cf4a077028c09148f98f5a1e9c822925f208d0fce091808f231223e4270854500e2165c1f991790f461bac373906291f3048c47c8545207201c43d1917b207523e6091808f0a6a40fc3d187a9208e411447c890891e30f7c47848cb807602b42af88caa2e71ad437e516f9e4600dc8e780cb22de138a1c3c4d100c2092c1c3516183f629828acc44d0425412e032904aa28b0e742eb504d917620927f0c6e722f1026616981230132023c167904d1eba16547f0903ea09b0b3c8268123011e0b3c3d7916101323f868bd8fe0a09b1ebc7aa502180764ae27abc64b0b0916462ca902087e7165c8bc86e720ad0e1e056803707e5048e1c3808f024601bc2818f59057616421c3c12300de0e1c281808f250e24221c3c12300de140c1c3808f1eae02a40148045007e01042ca903f206a3c8c558855f015a226440791cf01953d5e15d81229e1b055409a4ab1806e451247cc7571141048e8ac8ab11eba048c79f88f9070e3c347a081bf23d53c3679f82cf1eaa2b940de8f4095630e1c78690e511f2048c04785951f4e373c8108fbf04323d5c0df8a831562088c13c84b115953d5e8ea8f5724293c3687288f9070e048c04782cf22e63c341aa859520563efc82681bd15c647445415215952a2fcc0ba8b74a3ab2a545f9817717c946e602286b909e52a26314867092031b7c38048f9811e2404872808f151223e21c3c115070d46262ca808ea2d7120c2615117895a088a7abc4b104453c362ca8fa704323efa670c367026924561b5813487e746e48a24387922a048c0478901070e3c347ab8f3f07e63d6403385e9222e3d7404789011eae3c342af8ce11e82475433286b5247633a288bc0370d9a451493d84f887e701c447b83f31eb941062ec862f0b0d0e1e04783871d82445c4844f8b8c5219b241dc2bb00de240a1c3d0e5011e24540d8812322e60e1c02081db0b2a017c81a903f1e463efc8959041205600dc8a280ad0432225444c88130e96203c41d80fd2096033412183192042) (ReplayFast.packedGroup 6 0x3de402b8f97005a1c34847829f03920214402817f22c63ed406486770db61b3c85f90cf00f63c8c100c02d25c903267bc82411e06015c465907b1f2e00b4386908f053e072404288030e9620148d0916305020a0c18d83210762158486780c9216213442ad90c90a423e9c95c890920be1a7c2af82c704023cdc473c04904e1156e12286dd04823c0c0e4802d0232403c79b81fb0ab6436c35b92e923e20b1c7d3905e8ab70df40a440c99f2e232c83d82411e0600b47bc870d211e0a7c02b81c9010a158486780c920be1ae412286dd0ab64b8a064c6b9048a1b7416380c90dfe220658190c88ac31c3454b40c984823c0c016805703920214402880d0232403c79b81fb015a0324176856082ff200c906874b100a092c8c483b5024219f413f88e702fd1586363805104e20b1c3d790ce8ab720148cd82411e0600b412283791bae099486786b30dba4852100c2411e063e5c01688cb20f61c34847829f1ef2015c0e48085100a20341258e7305da0c2479b80ad019a03243f7855b0ac2080409288809ebb0de4130470da1ba13347b088cb20f609047818f7900ae3e5c38690cf0d9e0a8c297858f10061d2c14183af15de0c64402919b07ee00b4739811d1eba48627b0c2411e063e5c016870d219e232c83d852f0b1e20148cd8f7900ae200c3a58aef06321b3c1518283075e20341fb8e73201e3d8408c8f37015a07ec06482ed24330d5c161905f0d4e0994539837102da077c21a470da4b6232c83d82411e064bc482f829b005a3de402b92190e1a022a90cc2d124314b8629991d8a43349bc402916304823c0c01692190d3e1ae497052f1848a4bbe35d82cb23e14bb6026929a8fe31acc3f852eb8cc243d2974c6b710454b9e1208f0300624b9629292b8a5c7432437d8b038a662c0a565c6c700a22b2a970d2b921614b7e02686c5074209ca965c5ab15e51c3e180870f05d548668f88244a1af00c404548cb848a0cdc273c749048b486486790d7048a4b2c273905f0d4e1b2c37c92cb048a090478188ef24ae232a96ec02b01114b6e01591eb80ae0222273c4e7259609141208f03119747ac00044e789ce4b6c85844e7900a458c96582411e06232c79b802b2432139c86752dba432433c36380510f5e1ea484790db25b30b0c1cd8272a5a323bc92b8088a59b00ac365927fa4fe0222965c2411e06486429790cea58f15cc31c52b3836a022a958c6b90a7a4aa2957c051056d4aa602580b09e47468c85842b7856e3c8a92fc6b924bd4a6e16586bb25230e64139528b80fa468a92ac37b2521486612290d704823c0c92a88cb1e6e00ac90c82d1057a423c83d86d52536141c9458f79064a0a044289257010a166c0e090bf1f6a4a9603d9194a5170904781928b217e497429590c8a5170904781851525154a6e90c82bd20f6090478188cb1e6e00ac92a929aa53b1acc272529ba1ae1b5412282411e060224401874b0e820a0292ec6e124b93d8e36a802b1ec54a463588264a4331c0c90c905f2536141c1208f0311963cdc0159255048a435c044880522c6080c94890b084071acc1015219a1ae4a5c37090bf0b264864864529ba19214dc85f9219a432435a94bc6bb0df94a462998593217d4a3e29e86fea517044c86452878aa21c4a940c6e10dfd49ee1b283eea4ef4ae4938c89f10160222936c02b010949561208f0300b6015c83d83411ef1232e08c88caa4671b5414051eb839e403a465d0c921ae042c46551d58dc214cc92a519f8daa016c7b1c325011247e41404245a1ae090478182450052475486792711ec63cdc02580492162417c14d82a50d6641ec84783410da63de47da805723d6467a7b1d1d5219e00a400582411e063d8c83d829b20be014402690b11f2e48cc85f926d0b264322936cf6320f648cc90c90bea4bb14dc1d65233a4b60904781805b2466021a92dc24103963c0a919c80522c6465c864855f12113d8e1a08f790b363d8c85f51d58052090478182a920be014402690b11f2e475491990bea3ab1a941208f030a4e0aac84782a320f60a5c92d92991ef23ed402b81b5233f021c73bd19f1009091614b90d704823c0c73b8e75048a3cdc8ea925d20be49c486782a30556146c83d908f24da42fa938c29724df141c381525d84823c0c28382a90536433c83d86e324ba42fc03e9194a4bb090478185150a1e432490acc91216147561208f0324ba4854867926f20be0a6c152907b211e1b4c8ea8fb4a4df0a5c1208f031cee39d435d827304e2121c9378fb524ee41ec14f908f060249c293bc0791e4549c69378fb5036239dc73a838b08ce13141eb8438a4df090478181c1036a423c1cc8f96a42b090478182971cee39d415182ab055241ec847905f24c201f403a9214a4c34994149868104e609c41c583012326119c1ea828ca4bb0904781802b052e39dc73a9233217e49747bc8057010e20144069261219e0a8c15582a920f6423c82f926d80fa1bbc1499265860e0e54136526184823c0c056926120be0a6c83d807d1ec7165c7b152618dc20904781802b052e1aec13882ed019a156492f90b10abe432429b86fea4bf14cc279525d84823c0c015829724b6433c1a0907b0536016c14f905f010e423c35d880504e6458c1cd90db259e180c858525b80ee0a5c1208f03054641ec19a923b8dde0a42919c5932192)) (q (ReplayFast.packedGroup 6 0x48e691c82faa5e30d6c13c881710c60ca25c9c4a5094e2e4a86ec4b321b94ba625387d721da0872973c6eb09f94a161a98172916b22d42ce52198a9e1682743c7410fb139f63c2913c97af04f410348af8e822f5a2d0c7d9116a16822d1c0bd041505ce74385b70b72169c0b9847f0b461f7433588af1cfa32e425087870fae245c4838ce525ca2d946e9875f2432176c0b0861315d548662e0900f8c1633da73ec47f0c864b9473e91c5120a243487588b10e3a190c2a792189cfb190c6168b230a9e07ac23e8e7d122e241c43e87bb0b7a1d7c2ed81610c262aa27b8c54f0ad939f690a8c1a915f11fc67f8cc31882153c25087870fae245c457882725ca2dc40f5864508f2031c43e8569041616f427081370bb1168e0b9847f1d0e16dc2dc85a7069a192446890f7250a1d242d18f7119862f2473e8d050a9e127c807878b0b4222d43ed45a3997233946358cf7177e127c3a084f70f1603ec3ed88b50b454b960b384c2a50b12b4089903c9ee316dc324817308fe234487b834d1d0e1ccc3ca8f710e3a4a1486c4f7198363dc43c390e0a5c71d0459952e18e3a2dc294dd13b0f754a1632187411ee2313c8e291bba276485273ec74118f11f5643f891c82e73a1c2dc81730fba1f5465a864d21ee182c65e47d582e61f7432690f71d0e05cc24287dd0c9a1f348b286bd0b6e1cc434586930f2612841a687091cfa31c461c8ca10e820b6c239835b0f0e1f5273ece8702e612143ee864d0f9a459435e85b70e621a2c349879309420d3438485b90f16182c64b8c2d18c622b4239835b05b61f5673e87d4a19f1d043ed48ad8e82318a0b9ce870b6e433c0b98cb9193a22b467f508f8c9e45aa456c4a108e60d6c1ff8767242a245c434890707061eec3dc861905e21fca0b9d0cf1d0e153c8478cc3194e0d6c25088ad16e2193c2418213021a485448c83ff0f0e21cc1e4816d23a208445e4817315e922b67438cc3094211cc2d381eb0c8a031c32488ad0ad213848dd8825041604dc2ec85bd0b8221f4682891724b71e2c3eb51bb83d63a1c66184a108e60d6c8dd48ad83d611cc7438cc306b622b48ddc6d705b60d3463c508f8a9e433c74385a70c861c748dd8c85211e2cfc063856d115a489e8759214a11f433c38e86430a9e169c3278483211e084a8ddc47b0e3a190c2a78e870b4e46ec3b387bf120a243487588b1243315b40638b47242b12848fdc7870fad476631385d6a37711ec38e86430b4e193c2418213017a15b4458890d0ece1efa87bc65d0cdd4376083903ca1b7192433750cf9d0e16dc61a8c1b1882305432190c989421e1c89e9150a17f1b8c14750b18dd61402847c0bd1f2e4712442c885121d417e362826e9f4f155c31c4f97921a22c42b64f6981be084a7b0c5db0bae3cc6027910a9e471af43be86930e593c4e026826c9e2305b43bf83ee9d0f12a42db85b90226046c1a9811906aa40f47438bb716f61c0c5c68fab16162efc0638f110dee2efc5c68e8b01062a2c74f84850e663cc45e44f11977e2e343ee873317921bdc7984e8782323eac1a6835506a6046c08985b70b723c8c3ee87030e663c447b08f131ed23a1c8584f6999ca1bdc5fe4f1397a21bdc6164e87818e3a1c789871d0a5e33ca788c7330e923da4788905f201e03ec7cb8c6a9e233c447b98f71018e1d046354f718e82302a7b4c73316462ccc5b28b7101f63dc2791c119069a0d541a9811b022616dc2dc908f1f563da479b8f231f4d3da67a88f751d223c647b490b196ba1bdc58c4f69845a42c40638bd11ed22aa2858cbfd15d63da615584291ed1423e1aa907b8b721c0a82fc0fb1815403e07d8c789f6b1aec1374fab8c9e45b27b8c71d1ee13e9e7d38e9f1d8203ec6358c0b16662adc063822d1e393e9e24184850e6603ec6358c0b166631e47cbc0c71e631c747984f7984de09b4340800b05213d867918f3781f62f5a791c0fb0dee318a781c22d16b93b0632782129d4301ec27f4e9f895210a42674e739ce63a8403480671d3d3a867398ecd00ca3a82739c05900b601747d54dd780b6146436d808b23e613e2581c1d5244d2a5e29d8ec091972104000488180e643da430c6db050104b6096836e90b301cc8fd81ae89cf1a9c01788051006466c3a588d304ca2bbc23982db10b10916330822681930324122833d09cd2166367805b15de0a0c1ad849d0fe62184196470d80ee244a34fc03103a617969428602848300b495091f5237504a601880cb9cee022a064c2411e06232c83d80c901960a6c094804d20bd156e35b91f08197156c1208f031ef2015c06590b10062022440291630c06436c97380cb2162032435986a520be433c2b0c2c725bd156e1208f030196149485843618d4e00bc3678057100a200c8cd874b11a60994577828306b611cc18d83210dae216417e41298192232c83d82411e060a6c14f82a320be423c94d90ce81970d840658f371ef2091435c92b12192165497090be819703240658129219d0d8686780c902531ea42ea90da81973de4065853d1101032e06482411e06156c85f8519119641ec36d84d30d72091436e8f79015a00ac02781370496015c73984f30ab21bfc14b92db100a200c40687ef0e96479406680cb05023ea41f984f908f20c6c19083610bca04a4223455b8d7214cc8ec82448193232c83d82411e06) (q (ReplayFast.packedGroup 6 0x4f1635a86fea787070c2f48dd69c5b38b429193c29c5b38b428b8e32a787142c71f53c18d0e1a2401353a78d7e011429f93a6a77b1a9c81d4a11a77e07cc5088997143208c49de53bf83e207cc4b8895712f6259411b93bd8b5636a2496c1f103e62614496822d12b14afe38492bea77707d40fb84d9008a009a9dcc2510086009a271d1f509c54ede0e48379157d240648085fea76b308c58d823117054ece37086faa2ff45fc3974c918d6a15ec398868b1921474e8e980cca6ef01349bb408d8d7e02329d8c1731b354ebe0b98d16a75b013c91e408d8af60232911c6250c66348469e8d451a821af43ab87c1244617629d5c05d09f145160fa81f10c4a18cc8a2816aa7531afc9d343dd87ba1e4a9d3c57b09e54e8e02e82a527454e9614f93a383a6022a50bc9a5045e285a33dc1f503ee19ea9d0c3b717b54e7e3c382829083210404248cb9196098a9cec1f3273705cc6d75399a4ae00029cbd27109c94e563cf8de2a7274e4c02880451a314e4e69280431b954e463718290a71f126425e48d18ca6122c4684acb8dde01f4565538d873609ba9c5c0c704114e2635f86bd0bad222e439888a8173195405c80b30c72114410953878c822f5a9c2d153008e409a0d0c19b0342009a9c1c1eb0c8221f29bfc5c10bb14dde1d0937ea6af136426e85849ee318f47b847778ee21ddc34e5343896219840d18226a62715342a386e122f1477e258818f0445476e33081910449443e3308191044d3e5e252874121f9251e258819f0445251625687e69257251c11b892a924f249c11b894496b711b424c910f09752c7624887cc8f7f190c7cb87be82e705cc8ef8173176e476c58e8b5aa0ab196c9a150278cb64dda5add31316b53b162369344983f3b1482a82a3204d2d6e5ad8c1f198a4716070931e983f2d6c60f91c50e3a4d5a9bfc6c504e94dce32d9372a38b2d6c8e29357a1d233328e2ccc9183e2d6c2a785ab238a18f448688b10ada02f498fc15b206d471631e91c4a24312249ab4b1d82e62edc9bf8b1d16b931f6208840518f92d2e0ad85d8963b05cc58e864f0422056c24881e7041e4d6401f80e10c4e491c98b85d896871ffc30d4b1d976e05cc98f9381163a0dc49bf8bb7094e0fdc0b991db16962d0c90a912111bd4e06327910c963b4c7c1b883f702e62edc8ed864d26e6129c9bf8b4b163a2d0c236931aa6ff08bc665537382b24dda98fc173176e4c7c9b9537d81c2454a98fcccb21d24c7a9bbc49109854dce0b98ccb07ee476c0d6937726e633ca9bdc4bb26f320ac3eb5373a3b630b45db84990976325c44489070c9e1d9c3df937319c94dde98f8bb6a6eb16dc91b537382b64db6070820ea6b31f8433752218c8e4322193d2150f0e48820b9cbb702e60c9c9b69285099619ca193c35517ee4dc418c8173176e4db49ac9373085a0c9c65a936706ca33cc9ba890521d622b49ae53759ba61d7c97b4327a3b60c9c16d8c2c864f09e419380fb176d0c9e5db84a3064e218c48d91faa6e74dcc5ae5359a6e6476c5db817326da0d546168bf716ba325c23c825b25fa1f7467987672252242c486886b10ba4dc49ac82db03f60be29a9c64d26a543ee3a090fb0fb54dce1088172a6e30d34631536da6da4dbe2418210a6db33bc1188b5ca6d718fc8a853698b9204d29b3c4850fba3a7a9b2c48522c94d3e253878b269d4d8e23f842d099d4d8603a828ca6bf0b6c13c8328a6bb129c3ec535b86e61b5a9acc47304b610541c4535782b208329aac6c104e14c1e09b9306a6a71f748b25223873a1df2781c78706b6488c3eb4173976e05cc7818ae4a69f05f43ed90ed043d05ce8ed8bb7269e4d4c3ee81730ce54d4e8ad8c2d250a3394679871d0c8633cc23d84a70f7a241487587d70f0a4d469268ceaa63303ec98c534f99de08d4572534d90ca0cb240bc0790519111e360826e878b127c0f68447102e21cc43183c490cb20d4432534b8c9243da9a4c26f268f1b1436087d0a2b703848ad534585b60bf23dfc71d0c861efa9a1c49122c94d0632191c4a67f028421781e6a27b1e1489e87baa67b11b438e9112a677197433853398976221c875930ea3b7476c5db5337851248a299ac49b09754cce3af8dd2a6631e14997c49b0fad476e1a991db19954cb624680df041a052c0ab8f690c4202440139213021e02ea995c4a7261d0f060b683c0a65316dc325866ca64f036c0698026a3b708bc8ed8b5ca64b0d941d353218b6e038c39592f8a3b7476c5d49320a647222425d5321846e4c82891c47122461eea990d18515c54c7e1178b5ca63b44443de531b91be48522b3c8850acd487e3c583c9243e1f5a981c48d26050e1623b8384a633127c0be8789043e0f24419c87310654c5e36184f2a62b1ba414752f3a1d647ea5d4c48d25e52d0e5d48b43084e2cda989c23719dd4c462e28134a61f1e143eb52f38c9e3da25add2f3169608dc5ad43c5878a0864193530d81f6087a1c2c38510d6242c3dd530b8b8217f2984c0df22a54c1e3af83a6a60b09e41e3530381be0832980c35b0f0e4bfe13c83c710e6246490a52fda50a19ca97dc7850f0e32c297ccf8b0b154bde0b083a6a3b706c4119823506a62ea48ed864f1991476e8ed8f691751476e240848d1753476c5d48239045e2a0a5d4cad5045a2ea297ac65f22054bce118822f1991) (ReplayFast.packedGroup 6 0x32c0218d3500ba01346be80290126141c0e580870196024c02184f50162152416386bb1a6a200c8f283e725a639d2065c0cb1cb603f42b080b1024f18cc31285d881fb05e472880930196396c2a18d350a6e390c02e80b11c6e1aec2838e712546225444f91e510160f9c73a86df01fa35f496b92a081fb39c497687ad1c39032e09380cb1a6a0b2407e40cb816238dc35286f304a2024c28381f503ee00c40dd8e4309b62c4c01393df00aa01ec6c881c3019506ee05880810de6024c27a8548830b1b1496c417b822635b2058c1791ca202c408c8d54816305e472880930a7e34d429e8e5b0c4a18cc0588ddd00a21b1c0bd81850556387496c85da830b05e472880930a7e34d40bd8d7d039602c46ee86c700a207dc0fa91a7005614c4721805d0a7a396c366850703e6022c401874b23ca4eac1f987a90bc6364473880791bfa3ea41d792d903ce005a0bdc1791ca2024c29e8e5b0f52175473840b182f23944049853f1a6a00ac29e8e5b0162049e3d48e70816302c42ea8d7c81fb1ebc70e40b182f23944049853f1a6a14f472d82a90d4e14c4721805d0d9a141c0f492a110061ea43d787a323ca39c470e8e7527560fcc2f18a73258a37f2049c17b273a024c6b6807700d619f2049d39d02f6024c6c8806d00f619f2049c4e71c6e05ec00581791ca2024c16a8d35005e00ac6ee8d550d8e02c2049c1791ca204640bd8055024e0a5c0498d351b5e06ec0428803241a08644dc816d01da01fc6fe939d1aaa02b407e83251cda1b9c27e85e3030a0ed470e82d10a5e396a093c1791ca2049c08d8d34824f26e40b6817b01da020403f84e71c6e049c96793de824f26e46fe824b09ce38dc0bd805502f239440f4844f03e218940f981191b5e35540dd8219015a02144c38af7100a200c0fe81fb03fe1fbc07e8d7d024e0c8418d85d50dae1f4448287bd16f926e69ce817b00fa01bc33ece430a3234d2273c1f327360b542928d3486c31aec16386fe85ab05e408d8e5082f705ec72d81791ca207cc08d8d351b5e14bc0b9417b82f2394408d8d35232e390c0f98daf0a3205ca0bcc2d51ada4f9c4dc81791aaa012c0bd853500e24f820bdc1791aaa26e402584d905aa35b40bd8ddd03d234d401780570cfa139c5898dfd27d602241b083e31cb505fe0bf80848cfb0b5433e4b1383ea07dc129807d004d26e616a8d6d27ce05ec6ee8e370d6600f416a8d6d02f2355408a8d350a42015c93b84e7852e05ec6ee829b05520a946fe8e5b279e3872166c6b3007a0b2e8fb91dc82f705e46aa85a70c6e07d40f8862503ee01240bd82cd1c860b2c6c880730b2a35b2165c2cd059605e46aa816d05aa045403f42d582f2042c6aa42cd80f601c469a805502f235542d384e71b220b341658dfd058e396c36782d505863872166d3eb1372141c0bc8d55009201c472185130a12396c71b82cd2086038c8dc49b982f23554024825103ea07dc8d3802709b638dc2848e4285970b2c03a807d0cfb4f9c6b644e78612012431b81f10c4a07dc07583870b090b2e0bc8d5503ee01240f885a70c4a18dc0fa817ba34e161418480ea82f319f46b693ed02f24f6c6fe4179a77234d402d827709ce19f46b6817b052e0a7c9ef8e1d0d760b2c03b8e430b2605e2165c4e725da35f435d93b91a6a00ac0fa81f7234e38dc2af8daf03f60714043880522c6203430180cf1ce20bb49c6417b89ce09449dc8d350cfa35b42d386370c4a02f42c581f503e207dc7aa8e5b02f6469c1638e370abe26e45898027009a4fa46d7417b8056016c044880323ca1d2c4028277049618dc31280bd0b1607c40f9807700e6390c6c893c909a61b6c7d484f9059605f40bd8b7715ee03043f74f55a77234d4015805b011220148b184e70cfa35b42d386370c4a02f42c581f503ee1bcc5588e37234e0b0403b854a89cf4ee469a802b0cfa07a46ee8f551cb614b415486a727ca37f402d92cd09ce02229f2c67d1ada4f6e19a93da9eab19f46b68f55068237f27aacddd27ca38dc9f693b91a6a0a6c7aa53eda7724fae2958d349eab4ee469a805b005619f46b681f30112200c3a591e5273607cc2998e430db63ea47aa84f905020ebc6c885e3063221629f2d3b91a6a00ac33e8d6d0a42080c44f8341101637f402d93e3853602229dcc67d021e35b2496c1f503ee4ee233ec1f503ee19f469a93e51bfa165c2ca8e6d1c86136c3738071232214ec72d809d004e09446ee93e3014a0a744968daea7cb19f469a883b27c94fa60fd8d7ca79f1b4c371862d0c6601f49e753e78b2a390a9f2c5971cd9204e96c82730732176a33ec08101da02f42d3811c82f347c473640fd8496204c3a5828104fe03f433e81790fd54f8e04d80a327c319ec8c853df9bfa0a8c72d4bab84622eaa9eec6a105461be29edc1f703e601d408453d983e207cc9ebcbef162e08bc5bc53bf8c8e11f43de4d67a1e212f2508cd690a26359a49bc1f503ee07cc0b9809d0146009c493c1f103e6249c4b18923047e25e2493c927126e08b44c949278472249a495c1f3277e284411c892a9b4f369c2c98db2a7ab01f491d488d90ba2232723c5970b2a391a9e9c62d0c664f4603e86ef24a24f3e8bc93cd901217fa6efcddf0552397a9e5d21521da472a9e4cdfd1b22390c70e8e510db6145416a53c78a2e34a247fc8ff028d))))) (q (q (q (ReplayFast.packedGroup 6 0x35a41548d5e8e4b1ba419b92308cfb36341548d808cf700fc694859b1a721ba491842678dee05ca0f4c1e904cd181630282a5053e370a302cdeb0536371a2b0ce190552371a04fc2ab013d139e2738df905363762273c2a30552370a133ce19054637aa0ffcd0d0b3634e20fecd1d053a34620f4c2ab053e37e20bcc2a70556346204fcd31054a376201fc297007e05e404f81f302e603f4129806f2776463471641bb832e078207ec6e3278900fe0bc81bb052e07f401f80cb0e0603f20bcc1bb052e07f404f803f0c5a18940bc80cb01fa150c2a0866d0c6e189408a80a3012a19f20bcc06f0a0e027c0f4862d0c4a046c0bc41e9852e07fa0ddc09f007e0a5c0f981bb107638840f4826702e6139c708811b0b263852273c4db013a2c4a133ce1900de094c9dd85231c1907fe037834d013a19ec14841e990761ad437183410dfe358c2a1853b1c8e38520ddc03f0376043c6b141bb807e0a5c0fe80cb1c321ad404f862d0c4a046c0f488e30376141c04a835302f319b40bc41e99c2a165c71041bb822a046c35a88e31e4a15048f141a58d820c54138417983e224dc0bc81a5045e08dc4bd41a592ca08c450c417983e207cc4cb8957047a269a04fc09f02f24a7c6ce4179807e367c14b829904cd03f66ec82991bf1032e06582a70542370a065cdc7053a37aa04fc03f052e367c6d582a704cd00fe14b862d0c6607cc01f81d9034a027c1298809277617fc94f80a30a0638b40b991d6813f00fc0ec82970c5a18cc04f80cb0d6a14ec4808a968197069404f84db125a00fc0f480fd019607cc051811b02e614742918e4c81fb069401f81d90c5a18940f993a7277614d43368173021e07cc37b860f1b1a35a410c89a48197032c6f7409f821e069401f829701fa1ad4381809f0cf61bf207ec1a5007e076c07e8179274e049a0bcc1f503ee15148d381fe81fb00fc0f481d90c5a18cc2fe81a503ea07dc0f9817902e638b49d391a7013203f428881ba83d30a5c0f4826783fa366a0d2c091007d05e60f98d9d1bf237cc28b8172807f00fc14b81f503e607f41338d8100da06941ef8de502f21e8c6ec426784ce00fc14b806b00de01c40368d5d1b06362c14e8d8d0246166c6c9426784ce0a5c01f862d0c6605e427385610c0a0f7c39285fa8cfb161c283809d066a19f43988353125624da392c03f052e099c0bc84e70ac218141ed83df022a07f40f987250fde02a40b9811b008a06ec28e80ca8fdf0a746a8863703e218b431281f30a7214d42c3866d0376032c2af866516c62ef41168ae88e4b37e43d18e048c0b0a5c31686331b1a0a749e68d828ac30a5c0fa862d0c6607cc0d28d8d053a360c40488150c09139e0fa81f3034e363414e8d8322ea094c9dd8d891076364c0f98d8b0a1a05cc2b0881d09cd158604e867a89cf166c6ae417983ea115c22e81f30d6a4b4c0bc81a70dfa139c37183f489cf10e42668d9684cf0a5c0fe803f03ea07cc6bf806d034e06941ef83db1b3605e40f441fd808602c20bcc7030c5a18cc29d85fa807f0a5c0bc8029008a010c01f804103fa1a0c34584e705da1c9439185611a9a366c6d186b3023636a42af87ef04ce211c8ce929d1562141c37f8daa8fdf35c41b8837f1e4636da273c17903fa1a2c341829709ce1586005804503e602740b986ff232238b2273c179007e0104022811b0c6e18942c387330c6636fc3e085de83fb05e414b81fd0c6e0114312803f0082046c2c38043089e117427384cd0e6610ec3e083aa86431ad439842d58d6a4a020fec179007e01040218045052e18dc312811b06a6161c0fe86810e5a0b543e088d108750b56227845d23f907f60bc804100860a5c227845d03fa1af48fe41fd889e117439691fd0022004c3bb843a82f305b414b86370c4a046c0bc810f03fa02a408a867b066a0b542b085870cfa1cc41a486fd03ee07d414b80a90cf618dc31285610b0e0a4419080270c5a19b449381e91b350c86316862509b648c4190866d125519f60fa81f72781158631686250c6615049dd85350bfa19b41298099124e07a216ac16d052e18b4319834d06a61334148917309ce478c29a85fd013248c40dd8e4705a9139e22786250e661cc435e87cc866b07d40fb86950d2e009a190cda71b5107fe0ff81bb05aa165407e8df285ab35a414e8d6083ff18b431b86250c66023c6e685951abd07f6038806f021e05e408d82970c6e18b4312863303e6025438181fd011e37346cd8dd90a2605ca0fec1f3037607a40b98a1103fa165471f41fd853a144c6f941e99b3a0a746d541bb9bee0a747264179852e02c207ece3f053a373a065cdcb053a38ca058c30b26a9024e04981791ca203f469a85391c86150c72d86cd0a0e07d40f980b1112a47941f987a31b2239d43d7806d1c3a0f7c0ec81a48163024c0588e3701963774359803d0a0e4ae207ec0b11c6e032c6ee86b3007a024c2838e7701fa390c02e80b11c6e032c6ee803d0126141c0dd808682f747d495040fd816238dc0658ddd007a024c28381791ca214dc72d82a901fa05ec04581bb839e36ba0bdc0cb1bba024c0588e370d6600f42838e7681fb05e4728805702f5032e0588e370126141c0bc8e510196002c0148043009a34d46be80fd1c8614dc72d81cb1126227c405858f010e00046fe8057052e48ec19a8d6c81fb) (ReplayFast.packedGroup 6 0x139e056803311fd11760ba821a879b46f43eb43cb831e12c41f5437fa1ea05ca1a3c64704110d1632c8212866b1cac3e743218e82317a18ac043058a02c20ffc049062a09d2091c5750b0218e204fc3cd08820f2a049c05b15dd018e2a08ac080530cd40918d3101264f1c014868b0d021b2403186a31a7a15fc04f4063866a048c698809300c64f1c014868f000e07fc1908d2d104634e43728d41068e35120ffc6c92069018e19a8d29024634c428b802906fe0cd469480630d92001c190884d114613e41a2811303fd0d1637486e51a3a35043c48fa8864300a43458681024634c4049916323360d14190873086ff34b419a837f1a51018e03480631a3a4f6c686437f83ee07cc2c985951a72343419e8108866b00a43758d4102461e8c6984029824634c401483350a46349219ac029024634c419a80290a0e024c35f81231a6215ec279800b0a2e464469443358a5234b2014c1231a62226c69c86cb000e024c0fa81f103ee07cc1bf8d2d0afe117469e86a30df223ac476919b116e1c2469284d90d7e206c68c88230052009c19a89a912fa1cc427382311a2d208e36586f911d21d2c00580550b2634a458980771a3a4b04686481b824634c400386cb0df223a43a5809303ea07dc0f491a705860acc6908d1d0b264624694807b1a251c260918d31000e1b2c2c88d090216249a2bfc1231a62001c049830b06424ef468c445d88ba3512273c5590b61117669c81231a621b2c04987c10ebe048c69880070f5e1e8c6908d41244648bc90d83710736342468c80350d4e40ec132437f824634c444d8d390d96024c0f9857f06160c8468c883f108e47948ce8d4506fe34f427387f11a4a117427693ae86ff048c3d48d30805300a4027826506fe343a22ec33508ba34a41f9859b1a2601cc68643458af60d122bfc1231a621ebc0918d31012635143d487a31a7a488c3e0857b0e65139e00380930d7a1f04397872d05da0c2c2ac857b1a32206c69243478f3a0d1c69e43459a4a15642bf84e7006e3422190c1231a62001c04982ed06220c2c6848d19006a234a091c093126e048c68c86dd11b634a44968d1d00d21ad4003923106320cf44308d0d109a16548cd8d2d06420bb41a28901251e3492190c8db1a5224dc04986dd24620cf468685951a5a001c4968d1d00d20c64430884d0246346438486b519223494411832092af01cc0844937926e34e446d8d290b26044c69649379a72236c694859b1a1924b694f809291b7024c37088db012624b429b86b5276524b668e86e101261ad40038d2d12ae34340308597125a34e418c870902464ecc68c895d0a66213449b8d2492bb024c35a8007050209fc36c8d410a0a344c1da92bb1a41255e69680070c5a18940fb81f300ee04241a6834b1a2e19b433293d8926f14741904123858e048a190c03d22c6466c94e89010ab20bb4190492d8b2e48c469c492b93ca262c118895c90371acc01e881a813f027c3974901807a1acc8ee489ba31e024a449c01b2411206e272915723b9202629e93a88e4b18140e49259108d19f611e823714bd19ee1188a6a8c0b1acc8d544e78d4a139222ec5312751115e2988126834b45dc3de41278af60b0201fc0490349001e049803f000e049c22b845d0c0a139c48085618f82152626687e089cf4b54093845708ba139c14d8e010f3e3812273d3951bc9117614b86b5061602c40f4804922e61a2c39891e30b6a1c0a22bc6b50dc64b5a093c6b5052e174401f81271a26347435a82970c5a115c22e863325a617fc1fa8d41078617ac65e4127807e0a5c09384e70c0a013405844e78d6a0a5c0fa862d0c6607cc96981d709ce451400581a724f217ea273c03f052e1ad42734127807e1ad414b812709cf4b4c6a0920f007e0a5c8ea8703024634a429e8d390b2634b20f4c0510161027e3e08d44800f024c00386c1052e0c2c04f938d016201440bcc04d0bb9001e04f803f052e07f40bc8d3109ce027c01f81fd02f234c414b93db1a1a07a4689807d1a524f1c3668d17000e0c6433d44e790121e8c6a04179852e027c01f81fd03d219f40bc84e700fa38fc03a872489cf0a5c04f803f03fa07a433e81791bb200bc0e180590c5a18cc4048e650bfe139c40180870a0e14642818e3e89cf47941f391751c7d07a60fa862d0c6607cc03c889707b64a642fd81ae82f30aa401f81fd013e0a5c0bc800b1206377c0f493d31b9d07a62c9859b011e044c6af417980b20aa401f81fd013e05e40f48d73039600b426c852f0c6e18b4312863316263734366881b07e507a62ea87a91bc505e6154852f03fa0a5c316863327a207cc2a493b0813f00fc0f48179013e15820bccd2102f234c20f4c03f052e096436080b106160134024802900a209bc1b881e90226139c9c98d211a1e342469881cd1126226c8b4814903f6345a273c92b00ae24b470c8e331af214940e980871016227c484855909ce1cca496c0570a5e0aac6ba8e0d03961d3c44944e7889e11741d387c11cd20aac71441e983d20a5c005890327b6139a0f4c1e91a6234741508d2089cf139c49b892d1c2a0aac72649379c420aac72f492d8b2e24ae6b482ab1ac518163028d191a3a0a6469049278b2e3432480cde70536382240ec07502391fbe084811c89cf34b468685971a7107f627381fd1a611c963928ddf0b36)) (q (ReplayFast.packedGroup 6 0x1bac3ad4daf85b611cc3f94709894e3d8c9874287895e0a1c25387091b5e0fb23dcc9070f720bee42d87f306ee0bea8bacd0722ea30f219ac48f066934f62078d3d15d1222e1ad849522ae222c1e35231891e119a89bc475226d48a6277805287fb0ff41e45227a24a475a69cc4a71a710db61b683eca4470d6c1c1512d893644b290fd10f0f29486e34886970e85483e23591d6a29f453c443520d881e4664574520986fa2222902c74118e947f61d88328a3f71b3c14151158c8e4452197c32f110d475e24d91d69b9710d46e551f78e2a4d923b1c7630ed219fa8f1c6e10d393c462588f1086eb0dd417c4dd987f2376289bd1371112475e20884bc86fb11f41be51d58942487a8bfc13902821fda719c6bd22fd0f2e8ef818f1c660f2a221c6bb04e50cbe877918e86570cbc221832a9cfb39f489451b9a24e18bc8e65115a37244a21bec827120e44541be8dd2a3831dfc2ff4d09893e34228dec6810ef929b60288a6c906705f41e48833043532b635b877c990746f4641840d195946f61fd8401191946e648787fd15d139963c38e64905320a444349d38916274c3e851ab894e086a8d2c48b0ef2194c3e8518f894e08720b4c4ef02d245f28c6c6510b1a18bc2ef514f8936453a56dcadb231935fe7c6804307452b6e6bf8ada8ad715ac4429340a31b35fc65651778d1e1b946a88026a2eb1c7467d5157892a12e28a2c2f10f7144fe2e0912789d245f2889c6bd0e5d3e361d18f8d04e1433e360872ea0771ed495550358b823f3e32884e90bad067e0cf8199004d0efe250881b077e086a753c65123493a967578ea7053a3a9251fc46d097d28f651e8a3f004d239e7c688e7074536a625390ef21d636a27c6c3a30d8a0e9a7b8c4b107d93da603d81aa9a1f0d9468749d3874a1b044e94f63923a20d422e4829a1d6206a17ec82905f9200625288009ebb209c4448f55893612fa7a9d0eb1e8712947434f4185b60be2792d1111ba53c8e25690f49e2319840d1822a9dab1bac3c94ecb8ffa2472719ce3307dd3ae67658eb9054e3b42478ce5b11e20fba764c6310c46176273bce211d523f2c1518fdc9bcb1f9c4684ad19bca2b445f74e7583264cda738c68f0d2a1d0a736c4ad099d2b46204841f15a136be3bf816d1b5d39a623e91149ccb1e1465d4e5b86ca0faa6cec47d0c8e3672708c0bd1c213946113807321e93936243816301ca0832723c90521d62182721c741202937ae6f58ed49c6f38ac73582ab1a8d38ce3768075052138b636f87929c5338a4152829f1f7538a675382991d49388671082a1053e3aba710cfd105563a9a70ec4a5261d38663d590049c2b20d448e90ce9c231ff41a34e0d8f9e245a704c06d03552b6e2058ada9c0b01bc9644e01a1da4d72689cd131221349632a8d249bfb126c6fbc4bf1be7221c8758e869bdf190c2b187bc9bd73b2414e8efe9bcf125420184bc840b04dc1024de59bca10642018be69bcb2b442008a9a9bc711c43dd4ddf88de11b45904205817a08126eec4051bb3130444390eb093647ea0ddc4270375052624d84050291373e9bc84bc9b9b446c8e04dcb8fce3f926e3c7791a59370e22a83169b6f126c0a4c4bd244e221a0a2c04b0bb1000e0a48003028936be40d90ed043536a640d8f110435369e30f862f0b19367e20d84c09b3b1ef48a083469b371ed417284668d7f1afc68e4867831a219a6cbc1872621364e2e092469b23241c3de4d8b8c8e11f46c582069b1b09641d14d8ba282374a414c85d10513626274937e9b0701e41484d8182a2058c0134d7f883a10145684d7da24a12fa698c6511a6135e61d483870bb935d624b8499172d35ce0d082269ae302f47624d6da1de47226b1c14d004d1d761b4875c93a70e941d3804d04e127464e889d30d3935865298a570d39357e1b38026992319442748c910bad35768e484a3269935560b08d2c9aa30b9c1a14d4d9ffe023c14e8fce9a8b3d0c7a0829d1e95350602490429a7b4494260484391ea210a69ccd6723950c4e243838b062534d622283289a6313a42c24d2d89d21772694c38b08cd34960b382149137195444d4d21892a449a68ec7ff0979346609b875f0bb9345e24c821c9a271ffc25f4d0f8962119a686c4b30685262e244898a9a1305f410d4c918c5e16125ebc391062d0ad615a9260977b1b3c9ee40b983e202e25bec05b27492dde28c93a28483148c1204b638c9a4c822c8c51f0b212c760308f62962717045a54b038b563dc2577c23b270d2ba623a8bd68b1f14bc2c74ac180723d7250cc6b9251d080e01a8202942300f47a949e58c1e44fa43dc4d710f516fe26b85be91b711e446d48618942496a1a3c47d068d03f615e80fc80d301a443049b98d8a4e324d3c5252545180e01d8602934b01b45814997891a3da24c5c65525c9261e161926492f712b481e496588e2444a4aec7a3240907fe36081fe870f01441c34937890a4d4a496c65b1639249e2a091b88a0701f4281490180a23e32476c4a721de43ac47648ff895a443a476c81b04361dfc0b685fe91b719149c548d38cbe19ba45bc645097a44949c5489b8986084c059816490471ffc8d6481b894e1f5a3e7c47d0c8e209c4838207260e374a384c287245115fe24d878526f215fa35fd0ef21d6086c1dc87d68b03037c890457f883a13022bac4890421) (q (ReplayFast.packedGroup 6 0xb1c70d879d052e1ecc3d886a31c4a380c134929e8d471b3c35186f89c0718ac12884d90c461ed431a84650d8e1d6c70993771aee00b49e1479d8a4e146c7078e130dd64fd2350c2c50f36348c6f6805b1b0e0b1c70d829724c6214492b86a10a5e1e7471293771aee00b495946a1858e1e6c70d8297058a348c1858e1f0a5e1a846f68d8724c61d2c47486cf0df137c62b284e48f371e9c3cd4d95a54e213c43b83b70f62108425b87e11cd536163da87b1175f0c2c867479b858e117c22c83eb058a0a5c3d98baf0f363b546a1479b89b61ed431a84650c56188c128879b1bf63614703805903821bac3ad93f50d8a37c47018e7316111e6e3cd86eb1cce365482581c110a2495c29780009613149c86b479b80b6136c3da87b304a24fd434e86c51c722c243cd87b30c5618c43c985fe9c7338e46c78e351cc6070401885e49ce720148b189a69c7314bc6fac5251c692ebe163845f08b20fac16282971bea4fd45d78e389c93146c2938e2e9c7339cc3d98e390f26350a71cd2111c723922908c7b30f26365271cc3b5038238e446c904b1c8138e63d9884f10a2493c92b92670116178c018879b1c7139263d993f89beb0b1473982c708be11641f582970d9239246fd8d1f1b0a37d4703851b2732200c8f29210a733070428d80009c930b14163829728021b947338d431b2a392428d904b03824e644285401858e117c22c83eb0de218ac31885fd0f293a063c28c4c9c5b38ec2878d46975f2ebc69385191c5d2ebe28585251a552d463d98e2c96131eac74048fd8a4614a4718467b8cf623f45848233045a2d42584cbaf04722c229ffce2b0f4a3a129fed3fd0a26147c71753fd9c7a143471853fb8b6e13ca9fcc7931c0d4fde3408790a7eb1ed43d9825109b21b1c34e53f38f5e1e8c71353f19c8238d42878d32a71312149c453ef890608329f6c6bb058e0c2c137471f8e0e0bdc38f4fbb9d4a0aa41518fba9c2b129470a91c8a7d7126430b53e9844e05ca8abc40522ad4ae632f84ad044d429601886ab2571178603680410bc13ba67748ef30a4a4292774c50b0a323ba29f3c3af0e963ea26a0c2c71a814f8e01793e2a7cb0c241c34d4186123502900c6db24014f867de8fcb05363aa29efc917120e4efa9eed0e7047a35f29bcc49b26f24e52980d301265d49869308ca29d9f19242eb4ebf85323b3a75ecebd0a163afa9edc62f0c42175a9ecc65d26154f4e5758aa9018e29d26b9c4ad1ae54e263ee87cca1e719248795289a7121cb43da9288a55b39a4956821a865f0cbc26053d186ca109c97b53cf87f212ea8ebc6e109f9453e3c2846b229e475a9e6c46b08224b22943c721250d4f2639387750fa14f1e33193c18fce0cd29dec475040d4eee03a9390843f129c10f4dc782c2371a5a5c65516952dde0178b76a76308cc9d84e6d890639b26cbc14f1b2d4ee632488d2a56f1adc95b4aef88ea2bba539c03914e54bc624e92f09e071284781481f80e6207a624c4a1189146662379198a04b11ec3dd4ecb9d96439a582d3411635264e582899284d709ac8124d9188e236429d9c015001603aa44ec253113946668cc8208a09f05348275141a2824d029d8c49908b947a624c91e8a75f12d423346ef8dde1a7244bc8970bf54c8e3de890709364c8a9d4c62f0c42176a9d2c48b0fa14c06980891c879b0f3433353a38936185a692c49b237d2eae2448d2486cf17141b3436986d22eaa687c1f31a1d4e760e98a94a73711bc104539588e23d52827c5c9209d4e4e307896a965b183c596538d8d6e1aec1d2538b8f0e2d1245bc479116d4e1e24587770fa11dee2ec85db0ef613ca9a9ced9271d4d363078cc69e1b0374013436786ce3c32827c367209d4b5696a8231046e4c163038b4ea5ab4b5411e8607160d3d6e24c84be9ac70e649824b678c7e190431e8b6697571dcc7ad4b4d870e17641d085d68cfb19f411b823d15ed264e4c9823112c52c1611b823d12a919f633e8b729603011c6b14a8195022eac5a64a81846e08f4582467d84622c3a33dc67d0cf619f4540823b160119f611f867c8cf708d433d50698082358c054502582ba014a76cc46f08da11c45924d29872a34a275dc1df0732079275cced9204a3aec14e82a91d71409676c82ab05423ae275dcebb0546407a76cd0251db20a641528eb89db341a414d8ed8a04b40bc812829f1d854ce6308860f15294cde22d844d07554c861b3814d02694c1e0c885fca60b0b041cd85dc9abf44c46af8466a60322cc3334d1388e2344c6f1434581c20d12972c499105f199c417821ca5b3359c10e52d7893a4c1296ac60717591efe38e847b0f7d4b4e32a8996a59b236c8928a3ea593126c99c4d39846634e2962c2db06514aee1c38447248216228fbc62523ee001a955c5c111d94a8e1ad8daea53f1b143be4b138caa2c4a392c0310e494a7632a82129907320c5f38be107f22fba94cc0e502ae0832419c35b093e20ca69ac279081234d4982528f83d607b458452818ca6175a6f9cdf30975039e32c815701cd49e646f8860a1f344448f7432ba1f20caa93bc17d23a90fee1fd84a5260135ce3308d72a4cb198493452619806096c61e47cba0be111c3e54f1b9e3649047de525b82da233292cc887147d039e073820ea47711ac25f509988e21ef27b1d09b21320ac43ab91bc8eb7) (ReplayFast.packedGroup 6 0x1bdc67740058c9a4e22000c1e9000a1bfc9fa800114da049c70b839b1caa1ea43cf8042824f1e9c3d780439cae1b7c727400580021bfc536812707360edc00280430e060e9a002c6ff024e0004536839b25be4fd4002853f0a7a14c40bb86ff0a7a0edc0218272876f000400286ff14da049c96f839b0b6e0b04298853d0a7e4fd4228862302ee1e9c3d78e671af634cc2618dad03a6079c37693e51bf6354c14f916082ef35dc70d8d231c264fcc3768ded0b1e0a8c0bb43a79c5609ce3d78e6a824f000437f86c70c4618c409388110bb5049e37f81270a7a09cc3778e1a84e71bfc093853d0f361eb4731412780021bfc536845108be0e9c0b082c1024e09cc1db93f30002046c00283e705564e721f3c6ff27ea1bb400080051a3e0a845fb43b78f621e94715412780021bfc093811b27ea1b2400286bb0dba1b7c37183b71a46384c70f8e231c4e37b4269870707ce092c4518e250d521d4447043b788be116436f86e307da0edc29a8bf6876f18ac31885fb1a3e350c69583b70bce32c229ac6e30dbe0a7c3d38e0684e7398c3d68e1a84d314d487241e9902631f413986ff0d8e136400087b50c6a1194315862304a207a47228e1f0d761d6c1344c7d84e61bfc9fa800103d2204c63e85931cdd31f670f86dd0dca09a61348e5c975f198c3ef417790064f9c0bb427398fa169c37f93f504e62ebc2a086bb0dba34ac2c98d3a975f169c31586230cda1bfc4098ca927ea1ec43ef8baf0dca4ffc7354ca98dfe169c1398c7d0d8e13643da863508ca18ac31182510eb614d440993f31a6531f637f85a7102600041398c7d27ea1b1c26c862b0c46094465486bb0dba19b45d74ca981021ed431a84650c56188c2a586c50eb621de43b8e6698fb169c31586230cda31f2644c811241531f637f800127ca188c31a80810b4e1bcc38a80010f62162c40987df1c6e31f2409c6ff0d8e014400086230c62204a63ecbfd0ac6356a5d7c7b10fbe39fc2c98e4a91fb0dfc6d645498f621522479c78b17c923be08a8d5291d300dc6f848c7a7d237021eec7b30dda0f7243bcdfb0efe116422f8e1b07da0a7c1db8be89023013494847a58b6e1f7a37fc6230c62175c00092df1d910016002850700021c0a37ac6dd0dfd010e3d887de800b1bd40218005038b34cc28c8e40819f07ec0e280cf000645a440846f58086001429785171a55115e7248d2b0a1a349a139c2730581047e7208e350a12393a021c0050a0e18d43118315023604542c582c1008614742858e3c808738bc2888e30800b141c31a86230086047c0028457062a046c08a858b058223f222bc6bb1c6a0b0408d8273800218d431181e927ca162a08fc52f0d76010c71a862b09b6094431187b50c6a1194363875b1cce1b146fd800114da047c3cf8e62823f0dc400092df073635ec70d81cb053e3652002c6bb1a661bd435d8d33084209cc0218d2727ea18ac26d82510c461ed431a84650d8e1d6c6a186c51a3e141c36486bb1a66047c479874b0dee00149cf427384a2010c69386c70d8a347c12593f50dce34ec31584db0c461ed431a84650eb6350c364850700a21aec69985291a5e115c08f8d3711ea1c1c46387511a7e06143d28d22823f4fd43738d3b05821564000838705da115c3e38d368087148c35d85070a4a34cc038912b00021aec2928d330a0e01c402184db04a21b141398dfb023e1b6e28e8e4e823f092c1b880a90362134423186350222045c6b58d53017601840139069023e139c6bd46bb84a21aec36d484fa7d236b23cdc7af0ddf1ea471246c58f6a1ecc26d86ee80030acc00041ff874207fa000c2c3000113e63d98ed4884314a469742c58d4a149c2fb417790064794941920080030b1c27c800102ee1ed43d982510f360b1426d869d0d8a398c21085f90f2110863d08e66858b0b1c27c879b27ea37ec16282971c824fc421086798f661e443c985e3075e19e23cdc79b09f20b1c6fd805b00020a5c36484210dd61b947208e61109e1e541d7828310a2495c43b8d530056390414b8519011121de7308e410216166c6b5484f8bc6074c6eb859b005635ac0858d52884313e41638dfb0f36000414b8e67076e4a9c4278877052e1ecc3d887a11cd6398c3f0929f074212dc1b88d7b039210823cecc7d19520ffc64446798cf248023cdc4f9058a0b1c69946db8f6a1ecc26d91e28d471ec4350c3550fc113e63d7800084d31e940644001858a0a5c6918ded04d2383c27c8e1327ea1b8470d86a111de495c2978001039e3682350d3f50dc2386c29786a089f313e41638e1a89f309a470793f50d920b146918ded00b60a5c28d84f91c2e1a8447792570b2a359408592dd1a9d1a865de86a089f3146c3da87b109f22ef45d78e1e89f3016c474874b05020c643a48e230b36044c6b242699bda09a470982c71c361a941628d230a1e1b6c018805b052e49fa134c7b50f66094426d82691c361aec8f142699bda05dc1628d2304d2389c36c82970a4e13e495e46a19b0a387a27cc5270062016c96842698f6617e4375879082ef0b1414b82c70f36348c6f68e1b1b0e016c36786a11c4e1e740bb8e0f257a23bc92b81c3161105de1628d23058e386c3ce86cf00b60a5c3da863508ca18ac311825109b21b1c3ad8e1304d223a4477874b23ca495c7d484f902ee0002134c2c51a46)))) (q (q (ReplayFast.packedGroup 6 0x35f41044735881e161237fc5c10bad029605293b5164208bc5c546998026035478645df8026036482944e389c62a4c2088a9089c7105c20e8bdc89bf29e4549822f14c1136e01884e301111366007925286db1d5c1b640a783ce0f440ef40a5814a08c411b8b1a814b2be411e8b828043199c46e87ff08e62742009c0a514ae177c009873509b6136405384df13ce266c4d6882516261a649c98021026e439a34cc4df014e029452b86990e6a1364589816113ce369437f489d9e8643b48e4484b884e45ba26fc4df014a181c52b44df814a295c053860f1451029e42584df0e6a16d405344df814a295c39a84d909be2d2c4b8484b814a295c00985df0d3223a42d3866711aa43bc875889d0026029452b869911d2169c33388d521d64cbc46e87ff21de1cd426c84df109637542f58b4b12ee1e9c3a8484b8bbe1e144d1466ba1ce1d4409b8cf48bbf212c33585df0e6a136c26f86071bce25da335c1f30d32004c237866b0c0e276c3d8865318fa369488d8779026e19844fa922721cd276e39a84db09be379c527498188de455a34cc5df0026029452b823d13011a1e08391de8bbf262c39a86870d32084471385de938315c43a8495388d6254a4d6d0ef21d637546c3932e92a7103c25e494d8cc227da44ec4db265e1dfc300816d1baa26b2425c0a514ad1d462378ca88e6b02943a88a568027004c50f4695900a1a3e8b182c480270d4c00945459e9240042cd8ff289bb12a42a244c59faa40541928f4e802713144c08013014a295c26e823b129913764ed80a514ae1a3c320801309ba235c41386950c8211e410381371b49137626e85a7014a199c52b46958cd618444a9468f898a26022a2c42324f51326253845c898b137432a811922d90dbe6f5829b055241da012cd951f910086343869909b2375a00dcf1f1f8a0bdc806401386aa006c012801300420d3444e84dd02361a1c13884c90d1e1bf44e080250d323ae40fe8429085a0dbc26244dd9466136426e84db0a8913763478687148913260528a5709ba188c3d886950d0e1cbc9ab84c889bb044c3d880a50fbe39c426d8d6f1c96166c73f44c98d2a1ec434387350c4613744258e52898b1314264834d1cad3b3e2cb8ff89ce7038c2c34e6fa2764d0272ec49b083a466252ec1071e21177e26c84df02b6177a4fbc10713ed29161aa86fc946f126451f496b87ee49ea425ca4514b91bfe4b586ff146d115e22b93f0814f136c26c85470d1e1a1c26d84d9014e15122c2d3b121e24e3a26ec4dd09b2169c2c2884a9caf1a54010846706a60baa72ac64108de4faa724c63f08e24faa722c4f70b3938f62d586669c4b108c26749718c8218f44b84d1d868a4c247124441840e209c4448ca8870b10443b3847122a20e1448884411a3938e616d8d5d81f6357271bc77f24f538c60708baa9c5f3d4c4824e29a2224e3a713c4910ef9389639890549c3f124410a45df8caa177a70bc65926d9384e2878eae9c0f102413c906c9c071e1489c881a9be311fc216835526c6114c1a98f8c9bcf19849834dd78bba36943be4dc18146079a6d2c4d909be194c2ec4d9d88e2379a6caceb705363f5a6c3c16d0efe18026bbce2927c11bee20d92c8814b35dc347868709b6136405286fa91a7234c0b940a58b7202942a34d85a18e42f42ca8f76814f029c37e4d7789b6136451985b90a8928ce4f38a32948b291438e89da9acb0d6c93b4d4f8cba17f2504c4ad25d5279e5048d770a0e279c6b28d4e9aef1474291850b13ce141c26d8d65023642d26b2c68f0d0e41226a7c4db09b2353c84f85292139353e28b8511214d34ee259910e9413046c4f3c4d909b628244f38d2f8a3214bc292909e9a33142c28b8ee098fb136426f928094131a1c347850709b631f42858a0898fb1a1c347850709b2136c76e85170df63b8251ec5231dd9282629186fb1dd927de25990f48cd7282426c84db1fce19ac4fb89e71fd6146c755811b1fd1282633589f713ce2824286850f1d5e046c7ff4a098cd627dc4f384db1fe63fd4293811b1d5927de33589f709b613645048fe70a263faa504c5090a3e3fd24fbc66b13cf141c34786870df52746208938e9027450446d47a5849a093c3f9466b8f4a1bfc012801b0026008440986230c4a194451e866b18fa245c37f86470d2a1a3c3438699242a28247a189e713ee243c3fe88db069227424fbc6950d1e1a1c34c934122a227447e089f69027136426f881298fb209c48383470aca4efa3a8c61112991bfe63e86470cce136437f88d68cd731f433587b70fbe1d42335cd190ea21364334866b1b4a368c88d4d1989b23fa263ecc7d146532a624d84bc98fb169c474c4d909b615142a3868f0d0e029605286fc91c311f441389071bde0d1a425c5ab14891bfe41389070dfd204e40985d68f4b136426f86490f4a204e2ec875f026e362a3d2c4d909be3b3a3adc0bd1b391d4626c8ff08dff374c68c8e688ddf08d41188a7487ab2d945df822f19a50f3e1ea83ce8dbb1a0434587308d9301bc42546bb80ae14b404442cb80ba00bc165467d8ef24f422e7d2f5243d15ee117823914f114d635588e88a631bdc5bd43e787ce3e742f58ffa87cf17a42f38fa0876f44cc2ec41e983d23ffc28b8ff283d314a42888ff482ef19f49eb41278af6173c2e587c1251219a42dd40439806) (ReplayFast.packedGroup 6 0x7160e581d31f0620447ec40a980e20b042a985730aee18dc0288a6d0d8e02a4408816102aa469c0e28ead03d20a149ce8fd8838b0b042b9857700ee0472054c0710c520b042b987370aee18dc317805114da0004905839b220a02a45658e7726722fd43098a9a81533ab40f4828503522a52038c0130582154c3178a6d00a21b1c128870300e202a40138367209e076475082b71fb101c60e28071056f1ebc7fa428580023ab47fa82ab05463f647e6881d056908ae13b82c10aa615cc317805114da1b1c14282b704564b3c756829f1fb24bb40c2920a856f094415b807100d63fcc7fa8f4711c63b3a15bc0130152009c1b3904f1d421c0c7fa4285802609dc2a9862f04a21bcc150822b038a02a40138367209e07647508fd8845739dc0c28c88838b01c47ec82c9191105ee0388284824f013415b411f82f6080207ec0fd1d5a142c75540fd8a4a14647f3406d80da047c1d380fd0f6618ac31888e527e503f6935806d823e1bcc1d380fd0002118c232845108be08ac03682d707860f741f583ef038a14bc68d8d3f0a46349c36185d5024e4aa41d18d111a6e342c18b837905ee2f2a1f7c52f1a450fae2978d1e838b000422f84510ebe0e9437982d7045611642978d1b06f6145c0e28d2b10da0fac68a83b517b50f0e08f86f3074e000403682d717ee08ae00083c3045637221e1c001054e0a846e2437fa16217f2036c11f074e03f400084510c461ec422f863106fe0f0c03683a327e648bc2ec43c388be00043d984510f621ebc1e183a3245a3b221e1c62b08b21754707852327d23682036c04103aa01b21bfc3a70f36047a115c2a7053a37b20e2cd430002346c691845908be347c1f682992741047e08f80fd0d461c0a0dec4031a71047e00083a7023e34cc0de82d70456071443b87b308b2117c43686eb07d61e4a115c3a71c36047c0de80011bb634cc15282d717ed06f63158459037a213c69981bd038a37d412986c51c36363c0e080590002376c01782a50d86398c4209254837b386c0de886d084106f603c82530002376c699802f1c360a94720805d038a06f40d8808b100a458c8cd92551cc608ac71a86b30bed08ae00087b308a21ec422f85d50d860e8c3be41bd9c36071469981bd0002376c70d845108be08ac2ea83a51cc60dec0e98abe845700046ed8e1b08a2117c1d193b71af506f60098d331c8201740008ddb054a18ac22c8e3508ae1c946bd812b037a354c02380271b5a02cc1bf41bd8002376c15281bd0406044c7274203840647d496e41bd8c56116447e411f874e03f4315845907de06f4115810f0576046c9358045023e23f2115c0011bb6386c3d88dfb053201b40078041008a35ec71a8605107e1d2c8f2822b1c120f0c210c7a71ccd0f0e2f1886d1c82142c900422b9c3600046ed8dfb0532116422f83af07da3ea44368e4080db01b435080a8837b0fbc0008ddb074e386c228845908be363c0de8371074a0e8c2ea80411c6a0aec359803d07d637ec14c806504ca20fc3a588a911b2399c27c8e40837b363c1f780011bb60e9c70d86350c561164311845f037a0dec1bc8e631af617540208e3505760fac6fd83b50236043c08a8e4f1ad608ac6d68d530b0e08642af8ba085770aec8e741bd87de0e9c0de883b023649ac1e141bd9b1e386c22c845f07d637ec1da8abb037a36b21f7c3a70236393c0008ddb1c361144315862308be36b41f781d5074635ec261866d06f2199459e81fb11dd0fbe22c8dad0c564fa41138d8f074e046c72780011bb6386c228862308be1b6c71a866d03c219942ea83a51cc60dec5ce8219021e35aa1f4c05b27c50f7629784208787393c73085931c810e9e2a480fc823f4ff408f42738e8231c207ec2731cd61c0c1398e6b05a203f2139c2731c960e9c73f859b1ade164c0898e58874f09cc72587b30c5618c41d38e0b11ca0fa21d3c3e9000237a414e85170cf109ce1398e850c56116422f8631074e38ec1ee8d990bfe17ac2818e0b07ea0f0c65885230a4a39ac54b8d4687bb09cc74287a3254a39aa1d3c273074e1b841ee43e98f463a121eec3dd1d090e9e1398e85074e0f763d18e6a874f1ed43d986b911264642139c62b08b221b446382731cd61bac8c587b50f6601c44498d470d72149471d42738dd609cc2808d4684e721b46cc80fd000237a401782a900b2070c297808b10061d2c1ee84f91c160ebc8fd40fd81fa38ac1d38b510f4e3a1207ec3a704e6094c1f48e4b0d8a38ac0008de901fa351c152802f0d6e1ae47418e3b24aa211c8ce89a687d3004c13982530f6a1ecc1f48e6b0dc61a7415e86e487d313d413987b30c56116422f863107d223941f743e984e60fa49ff4273875e38ac0008de901fa351c152845908be382c1f683eb10da392c7d4827310a123a65e9889d16e91b9671580011bd203f46a382a508a2117c35b86b9271a3a0c716837b17bd09ce92b8b7681fb046c71580fd04e519e6372867881fb004c4b88e2b000237a43da87b30c4618c416980fd1c160a644db88e91d0a1b7c34e86b70d72175a474c45908be1dfc1f691e081fb045407e88e892e339644b8851d1c7525c672c897105a618d431189270a22392c16a81150b1525c62948e6a91d339ec72c80011bd2118c31a84510c46162c6ad83170ac60bdc613412f825e447c22484c28eaf)) (q (ReplayFast.packedGroup 6 0xc25b863a87db046c33943ab9e8627aa011c5b713b5000e001861509361a6c348879104a6095c1d583f708220fc41f6816d004611242588701131a27c4117930f21da46aa380c25704a22d421d5c49b0756292c3cd930f129e247c97a87ff135e15fe11787508757126c34d86910f2211bc25b868904a6004412b82510c8e230c4918acb088246643af8767026e02f44f883a90756109c2128449090e26ec1fa89cd116e15fc44090470e022742491c239045e250497a899e918711bc96446158c2a101450547938fc24ee230ac49b0c2a4c3c90a8a048c2b126c001846f11bd000e4c184710006248c20e8615259225ca30ac4b70c2a18ee3f0934a8c2b000c491861112f114062438316800718ec4b085010f0e000a280c63b0d221a6c3c9400392da255431d8961080a260c24a81b104a2257c1b8816107523e3c3af80032342230c280863f224514062f18691003225e430a92730a01257e344869b0efa257c514909692ab260c31d8961080a25544b3897292db18ec4b08973080a260c4b3c471259125564c184710c76258424a840512ce05b40c8895512da25e40eb8689002219242e0924d0bb216e49fd496d896e264c4494967930618ec4b689790c7e259c4b089a30ebe05843488abf0bba05ec0ef49a38c7e101424a912292db197431d86910d361e4c93449678c7625842028983092a257c51491228c77260c344869b12ce25cc0cb896d12aa12645bb877d12be10445148b4b12f2448c32e863b26161bfc4d1924a96ef094c12b8251084e396c2248b5182c20e8a5a5c63f046e11c42088e2922a125b64b3934312e5259e4b3895525ea181c4bc4967930611c4344869b09322d4421584270efa257c514860712f244f44ac85e313061a44344869b0c8625b42db8b4b09d21e4438089670f0a1bdc86a4b518bc61a4434480190d362d443be895f082228a48bc90850bce1e4484b4b518bc61a44129869b04ae09440b083a308921e441f64b4b8e6e19248ec4aef904e2bba59ec3450e612c6e31f8de296034aac4434acb9e4a12f255fc6910d361e4c3004a93920e4daa548c13721e52716235846d138929e632d8e1e94c318fc8124a578e8203ec9a74a339466275a527c5b90e6d291611889bc94731a4434486fc9467296438e8a4094531d9c4c14a1f895a12148984a179326285c4bc4a0f838e073c0e88e96834f071c0e781bf1d25008e12980190046095c0d38f71035527d612d906093cf408c4d449db8c964be24e8cfbb1d4a3f4414d8fc2936f05b48ea499b9f923f941bc899a935b11c425d8889120e25f45d491c513ae4d0452049a38d2200648d4499b86f6362a4bbc475047248324b8c5b30ce524f690d834291fb07c43d88491226123be44493948aff24f451c857f141d2396257834287fb0d6c1fe48d98ef2441a463c6e1251922a633192cb15d5226e68c8edc9127359c10d48818c9213a48b8862f0bb1207600a800b1039219e7f187a31fb91ed632f84f889c3125c96642e985d24a1a0d2c1a509c24c7c56944e189c233044338491198618fc0d28bab190a1ed4657823f206e04dc1c24867a53a06960d28ba50f6a32bc2708cc110ce034411f8ad3141603641f5810b0446112410848778966041c111486789c233043da8caf01be306c23680e1197218f42d593a2909f18f411b849910571c7439a41a589c233043da8caf046e20ac32d8659198632e406f8c1b0e3a0692415c99701c232e43da8caf183613846608237093220ac420c8dd0ffe28fa415c4e1198218f43da8caf046e38f240fc6e923dd15b687891c889c31ed4657864f09c22b4c5d48c1b0ada32f432e866d0b72184c65a456d883a11b496444e19752306c3278211263e056c8e28491017a32e4661864326821c742a7890d116215b42b785a709c240aa40ec65f07d6040c11247b5a6de2b4c3da861119811ed63da8ba5103a129c3ee8cc322b62ea49428cb918364d0448290eb261e493465e481d8f6a2e9440e936f15a608d46609285069a193c3388c4f0e92197465e80170e8205d47dc481d8f6a2e941a6889d189d20467a988d48eef120c3278ec10eee130a3daca0b090612b43d9865f19824dbc56984ad0906282c3d986610c1232f23d9d0f51ca20f723cdc49b04721074987882b0ea11dde95c867912f51cd6238931d097d069631d864f0cb619646608cc3197216ac23881a4888311bc22047258bb64eb42eb46f38e8246fa374cf53110d1b968778dd48db7126c11c846b0c8e48322c2c2330b091b1e4138907223239a2362c5b90ce51a8e29082028d3b00c4290805b272d19e60598047002518d687a86318892084a2fbc64d0cbe12442618ec1270a40f411380b3002515de03b84fe8ae7015c93644e79cd2139c1a3454984661cd2280c65d10f113e632585b70ce111960c481930d31118e3748337079e0a3a05bc70b016e155a009c0131101117e0098d7288af004c9c344518026357a210c01316010fbe0098d80833f004c0cf43eb8026219a1eec0131135068600981a08787004c8c043a780261dda0b2c01302c90ade0099326850b004c996422b8026207a0f4c0132425071600991c68153004c34e40278026009a038c62f058229b403880a9220a05841cd920a81531b1c05492cf00e23ab40e282c10aee15cc7f9852b152a08ac08e83411f99) (q (ReplayFast.packedGroup 6 0x3504038807f0dc6286408e40719a8202c427a86e10a66497c50c8071235d01ae7c380ab00e601ac03b80751f423ad47fd8fd5036a00b437685190d9247cc90040ab9b7a36ec16a8fc723463fec34e8fd500a23e1c0878eb5005a072c28c82c701623504821844301923c84176830706021b244028803101a479490083e70e56400c2c98563202a033419e80ab02120884228472b858e14f438146c980b6021a16ac2d506823f5216ac10f1d6a0a6c3d58ffb0a6623dc386925d202a400c0858f210d92032416a82d11fc614ac39547ab8a2a1e6608990028a2b043c75a829b0a2a042c1f485931e42201480a919b067a4afc13180c88edb043c75a829b005e01cc03b8fa127863fea395c10f1d6a00bc14d805b03a6022c40191e50bc648042f8d1a31ff50e7e2f880c887270a5c39587a9203226e482f839f07263f8c6bf82ab1d691cae96f8f1320320e643d58fe28a731ebc3d48fe320320b247e3829d1faa20ec80a810f1e9e1cac29c859720051cae0878f4f10761c7e80a859b1ff51bfe3d78fe28ddb01cc03b83e6840b18a431391cd040a449a2b5c71d0ad51a7e35b86b50f9118c611282230c3a18c22f2c0310a4a17921dcc5250d3d06ae007800b035506de09083b9036e060a364c5630d5a098c421871e8af704dc10544df89be1b2457b857b16e51b261168233161d0c4e23583128a9311ac2a441278002049a35dc5191a311a7600092ae8cfb123c39545f78c924cea2c1c8fd0bed15e632486fe8a5b122c33e42bf857e1b221f1c65727910eee0009044834b06945a340b78af202da1bbc0011bc10bee23982fa86c71ec46e64339893a34d218dc6ed22ed0c4e1fc888a85e708dc97242ef847234f215ac0010625095e25290fa848f000415a40fd800234a2057ce2f225100d63d8923080371d0480b4011a436405c26387e10d2e1a449038011052e28e44404011a02e03f40088eb3022a3c7c08d9001015e043c7a680ad04a23f1401a895b06c6095c6d887b709260c6c00d87c12026091c17986d713061d4c1bb884511f61db2123c03507c5006e128801b13ad02be34b86890671004680b82511f8a0d8c07e895b08921a5c3448011003e0a6c05783bb12c602f48a9895b04a23f1480b80fd015e0a6c18d82571b62124c12340af84a23f14017895b0536405c1b180fd0d2e1a247a681130216400478f82ef015e0ce62ac85630e624032177cf4d0216454c19c825710be405c07e8db10196124c19689df048f091c4ac86d6815f0bbc05783e3a3a64772123c95b202e095c42f80fd0926112422282471e9a0cb419c89ea848f09447e2829b202e0d8c34b86890022007c12383bb9e3e046480083bb0e6203ac806865b204e1f442ea8fed0aba1a721ddc119200200bc14d83630ab2160c34e900d1fda0f8c802852d0d761e645de4247a02e09447e2824706c71ab4358897920190c6e177831b13660d2c4e14247815a09447e2802f0536018480b87b70d22091c4c1883f108a211c1dd88fb24ae401496d89210a0e1fac880835d06c61db4809498384c60994806837712f31f0480943bb8d9e018441f88470e96495c14192db077a0eec283851b202a3e7c4368ff892c7032c50d45838ab204542c18eb31fda0a6c34e43e387c60bd62ca8ff884af405c07e80cb09261124443897904a23f1406586970d12095c4e3847905ea258c59e900c84af1a5c344825704a22564260846d138a454c813834507ee0e9408c85d50e62272c8008fed0aba40324bcc4bf1435256e34b869104a6481c7e9495988da11bc4ad492b8b72485a474ca53047a25f23a2c6452331032e4ac84c70d2225643448983052e1bf43ee88e9090a1ec434b825304aa095c12888fd08ce07f41a684cd021e1d140658dab1cbe35a46fc83251255256647484850f621a5c344825504ae25cc4bc84670c4a18b46df91f706a60d549b28731130a256427c8a4492f30d3434b86910e8a12a44f58a0b12f209e44c1c355137d25e61298741210125ce34b86891a3925b620292c88e570954128872a92c311bc9ee495f873a10d24aac41b116d250625783f491cb094c12a88e4924712fc44390eb075523a60f987b1143d1dae2cb87d88e571cac18b40fd8d22131c224868904a60954128835101fa0c5c06f811502321dac4a28a17137e1bf44e8476b8ed6286c001864d242d1dae348868904a6094450d80030c9a1bf44be876b13a226fa07ec94112460d241a886970d22481c2638493118603f44748a1712fa286c23784bf110e43bc4f591c9135123a64df88e90006286a474c6910d12094c12887c512fa1bf450d876b1a9a35142cb888184a609447e98fc5053a401207ec8c312820d241a884c70d221a241298011003209442d3811b12aa16dc2dc93c509e6464407e81731a5e26fc75e8d191d9a0a7477640fd8d2200648c8888101fa23a24aaca17110226d44c289591caa26f24a7c46f0c8a081a4a0c34906a2131c461897d143626fc23784b1092627ac5058f430802237a491c34906a2131c22482550032094400f810f0216044c18b8109137e286c461892300061f92491c881118625f411e87c5242e294a461c6970d124c24074872c91031a44129825122e627423b5c46f045e492c4c286fb133d1d962668fd68e031dac3b2867e8c2b11f411e840109790fc63af8a908007) (ReplayFast.packedGroup 6 0xc8c6d7887107f901de01d8fd5007a3f8c03892ed1f8e0a6c1688059019200bc7f786ab00b601dc34686fc80ef0e741688cad0ba604a40d8843b099a4d92038c02f1fde016406486ab1f0e080444f880b00763f5402d802f1fde00c40e5808680b300f47f1803b1faa016c0178fef0062016414d8fc725da4fb47c3839b039640643a7860280b300f47f1803b1faa016c0178fef00b23f1c9768f87023e1abc80c839b27d9016601d8fd5202a016480181191e422c74034c1131e9d016601d8fd500b600bc7f780310406467c790810b1e9d00f601d8fd5005e3fbc018803d00b2214492b8b7c807b00f47e3802f1fde141c2878ffb0dc20d8202cc03b1faa0a7c02d802f1fde00c4938803d1f8e00bc7f7803100b23fec0348fa100f6465c4d39003203201c435580c927da0e847c389091a82157c7904071805e3fbc27290210aba157c7c380c903fe3c82034c03d1f8e00ec7ea829f00b600bc7f783b5231209fc36a8319202a4afc06485351a823c8202cc03b1faa0a7c034831900b2032495f8e4280b300bc8528fee807b00bc7f7803d00b22014035d1630fe1018e7ea9015098a48ca02cc03b1faa016c0178fef007a0a7c0188088807b00bc2928fee80770af403180591d6a00bc7f7803d1f0e00ec37183411e9e015c035880522c6466c03b8fe300e24a5c7e34071854a1812035d26f010d018e02c8eb5007a3e1c0e481b51fc61b4c7d0405986823d3c0378059114a3fea02cc59b008320ec80a403d80d600f4371802f1fde010475a80590a6e3fec1f3805d0da6360c7f18085077246cc80c405980823ad40178fef007a178c2818ffb0a1e1b8c9e280c904a636ec1f386d300f2360c7f1812700c602140e98fc71e9e232c0384041807a178c2a18a970bc20f9a01ec04125da3f1c035803d1d6a150c15f403d805e3fbc01e86d31f42016403b889f101614940e1808680ef00bc7f792b7134e4062035d00300d64eec9ea807e80d701dc8018337058d0106020870280c7018c035404180823ad47f18dbb0a0e022c7fd807d27aa049c0428fc7068200bc7f786b31d6a074c7a780570251022e0208eb51fc61b8c27a808b27764e446c1828f1e9e3e844a381c103ca180455a80fb150d022e1a080631e9d02166dd8dbd054a3f1c026904308860ccc1c882e080c7166c19b90148083094c03780412722018c2f0812b0a8614ec0138101200601fe16a8ffa80c701bc9c886e31c0a45bc03185430a76400c0558ffa80ef0d047a7406380de4e446dd83bb1f8e00bc7f7834900d613d4285860117e6324c12d8c28805f018c804802f1d6a043c03f403985a63ad2017c03900c640240178fc725da3f8c2ea87ad203100be031900900ee3fec299928b1faa4a947d081c3005e1db48ca402f8072018c80480771ff64a2c7ea829b0baa4064370802f0116400c50c808505a20dec7f1408b8072018c80480771ff64a2c7ea805b0536175480c802f0a56022c402919b259e49541688fe280ef018c804808d052e0a6c7ea83410dc63d3c50c8076811b018c804808d1faa0d047a7859520060af40bf40ab86820b52046c03900c6402428c804f011a400c95888091e42032435682f70595023603190090b2a14547a740718cf23c82033c2971205018e01c85d500e1014623180aa8073018c804808d1fc60144031900900ce3fec0468fe302f600e475a8f87005a36e435382a904c23f5402d858f14e62014401816d23361d2c0ef826505060dc41d78435099a4072130c063201200e475a82a90d4e019c7fd808d1fc605ec7c3852f005a49447d0805924fd05ee36786cb1faa405403e82b91205023603187af2011019e03190090dfe018c8048f8700723ad403380519f8e01440c2807080cf0fdc02e86cd09ea072c297802d1b721a9c154808b100a200c80e919b23ca133413293ab07e60dc41f38a731faa0ae41ed84328073018c8048f87011a3f1c130817b1ff61ebc7f1901d059e0cf426688a71156493c429803900ce3e840ec92b508723f541d7829d1f51019e03385e924ea0ebc0518438807302347e3826102f63fec03190090f5e3f8c167833d114e493c45191a1203a13347c38039008a411c7d083e70c02048403381b924ea331c5f98147053a0c4a19ec06320121b3402283f31f42411c29f810f20060b562ca8f4e859349ac7ea417b8236400c0bd810f0dce3d3c163c5972029098603190090a52088608d9002811b018c80486ff01030b24038c7a9203101ae9358ffa80c701ac7a786b900e23ad4031854111c61c7a03fcf4f00c63fec35c854111c602aa038c06b1e9e3e1c0408057005a072c038807f052e0b4416382bd1fc63f1c1bc8085200614ac0438595100a3fec8cd853304ca1ab41cf811c810b3f547a7805725623c8404288051006466c3a5826104ca098c176867701920a0404684c480ff3d3c35c807f0a7a1bd4967871e80ff3d3c80185950be101c67c3806b1e9e002c0388fa100f63fec03f807702ff1ae429e86f50157166c80a407f8a32015c14b82d1058e4a842ca8fe31f8e2014801919b256220245608f2105ee0322038cf87039600b40358f4f00ae02040b681df00e20a5c16882bd1fc605fc7ea4071810201c47e380ab1faa01fc14d86e10a662a5450c852b200502ae7a786e300fa28647fd80778b2a400a038c00b0102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xba02ccc1f00b241d414d8ef880b30aa414e8ed28033096c1c4401181da3e5a001c00306aa26fc0088019011601a200cc01100060d5404389be8023000c1a986890d2e004439789d7069a27ac348874704a2046c08781150032016403a808d0b2e436417b906480eb045408d800306a61a2434b8355137e004439784cb098e01a403a8637000e162c519408d9ef60bdc7b2406980060d544df834d13d61a5c348874704a6133426584c722621d040344059822a043c00180591e32352c6a484cb098e44c202cc6970d22000c1a6874713d60d4c4eb868900221cbc08d810f022a006407d859713523cec6ac8d57095a132c898401984a60944047801905ee3c3c79783251e4d00668639073064a3dba008c0cb00071a5c34886890d36286c0018019002235840498ba911fa275c23680590119024e00c8a1b04a609544be846f011a0d2c4df811f00b224f2046c019143627ac24b8922802300640018a1b002225f42378641015627ac24b8617011a16ac0498a408157006450d86970d22094c12a834b137e047c02c8743068502364be864108de4f7404684bf0c2e04dc52088890b4e16b44138a2f0412021605e91b880b312bc6ee8a0a802300640018a1b03f223f400889a900b227ac1a484af13ae069423681bd21d2252202cc019000623f400889a90926196c50d91c921de221c51f899713ad004625980110e8227aa00cc0031436006452988e9046e23f405589451351006650d801912fa11bc11c822f129226a486e92f509360eac505891f080a224200cc0031436454c24881190422252411989e6800700644df8a1b00060164474808480b3000c3f28a53243600644df8a59143601641ab80b1135208dc724811f202e165c7a840039436126c90d8019137e2964238800317520d5c05889a9024e252411981bd023e239450541279436000c0fc8019137e29649c089f9081a26b200cca5914361a5c34883510696275c3a389eb05b6125c00c812714660eac3a0891b123e218c3ff832d272a03b4094800304520d12094ca1b04a223a43f280e120ca0bdc79d412786961a5c34887470d120d4439789eb0e821f8486c4019869627ac3a08018803f15b48d64019869627ac4d480fb0032007c084835113ae0b6c34b86910e8e1a243978a1b04a235747bb8f5f045e28cc17b897d01c23c5208fc25304a2043c51c89d0810b1a4434486fd0fd2021202cc8c300b103268188edb053641aa058c25304aa041c68640ab892225ca02cc25504a2037c02c409381c619f2046c97d259a275a045c29704a6094451c81fc810b094c1288084810f1a4414b868904a2094c37e8076810b3f24040d00b053a3f5a03fc47b26821c7491c407786de37ac81482a320b901d63118625226101c63c3802e80df1e14017406ba5364caa034c3771c460a646ff40678822448a02cc48d062d01462368405103d01061c38178807b0f0c8c3403b902a225a01cc3e507c2119a017c039201200bc7f7803b0a4e3ad428f8220807700e4017803d007615340178fef007a3ad4018805100823fec02e808900724024017803d1fde1a5475a404180d200e4804802f1fde00f475a82c5007a3ad40288039201200bc7f7805704823e1c3d49019113e202c96d8b091e42074c0e180471fc63e840c292511f8e0fa47ea403d80a200bc7f780392012046c80180410b2200f2020c03920121b3c36580411fa9014602880c900b201ac75a405980ce3f5414b8039201236ec6de82ab05523f8c02c8fc680d700ec01c85392011019e01c900905460a7475a83151f8d014601d8039201201447ea82a300cd014601d8039201201447e382a900cf14e475a405180ce0a5c0178fef007240243528dbb00a2240c80a824700923c8429a8565113223d43e382ed0725019e01c86ff2011014614b8039201236ec6de8015001601d4037807d1e9e3ad47fd82ab1fc6261c033830100a1019e4c3826d04e20e2c340868323260a3c17583ce80b31b0418580b104de0034005839507160a4c8c9868b05d60f3c146403b807240240178fef00763ad4347803b1d6a00e48048dbb1b7a213402c829705560a8c1548fe31faa3f1c9358ffb00e24054033806b002a002c98a89870e1e0f3a038c59b0b261e647a7406b8072402418c833701263f5202cc8eb100a00bc7f7803920121a9437c86cd0d963fec80a802f1fde00ec75a80310e1a47ac7a7403b80b200ec7fd405980b20b22031c36b26d1016601c900900b23f1c03182a101023f8a031c0591f8e018c18a80c880c700bc7f7803920121b3c35286f911d6458c29a803c80b300e480486cf005e3fbc14e805911d64af202cc02f00d63fba01ec1151e4100ee01e8220807300ec75a80390a8614ec8018ffb007b16540878f4e80731c0c01c803b805e3fbc292803d1fc600ec7ea802f1fde01640318f8700e24bbc7e3407180b61acc14d811e80c7016401e8fe300763f549768fc700c60b442ad4063805e3fbc80c89a7113e202c1f44059807a3f8c01d8fd500b600bc7f78059019201c403b92ed0d121adc7e390190536269c2f28a11112a070c17b874b1f423c8433c806280ef405402c80c90e0e00bc7f786ab00763f5436a803d1fc6016c018824b09a236e403892ed1f8e0a6c03b9019134e17945088895113e070c3a587ed0ff20a04141875304ca) (ReplayFast.packedGroup 6 0x456c2248939057a19941e189290cc239441da90f4878718fc26b84d503da0f0a15ed15b127218fc26b84d5057a24a40f68237117643fa15ed15b1272126c1a2844909aa19844a690f5126603b415e44d38cc20a6411284d30c690dee31f9185263e02f41bd89ce811b064488791db08a61124272808d0986036430f8135053113960ab814b0531092e3308a09095a454c813824b044d059e32d85c10ef2059c2ed44d381a20592268c1a3032e24a2265d0f9268108ae330822a833717240cd815119c1131e0c48193040511966cb8299037a088a231c2990c610dee26884d506f5117e26884d513120dec4ce43bb8426112414c82230c6a06341dd81bc8533040c07f80268333115c2588655044643d40cc862904060a641f944578206251a1fec3f71c6d0fce08f9036858f0b1c52a43bb8c520a62189c103076908ae24184ad0455027e13c809e859303847d542c787fa29241f982c907760b1c9b7860b02e62664384893a85930b241fe82c712d2182c4ba42c986262874163845f0592115c232846288af07ac26b84d50c8e21f4305891708ad1196164845f0f0a0ff4163846526ce1e5401784c58c1605ca232c60b0c1a24ea231c45f058e118a164c45f03d64ae40b682c90c8e197c163836f08c7182c51a445f87fa292222bd32b13310b2626b84d511820b22228c38b13c5110e9ae84218b2e463a1fec3e907e70c4c50e43f19cd2191c82643ef8efe0ee21f5c4d109aa190c2b3934087d34a14926436f8c9a1f74337431386260dbc3058a4887cf471451d436f86de49321e7c5b724990ed607f811f1c2d0c4e163831314460ed41ee8172876b0b1c1898a23079e25a499482c70cba289c306914f07690f3e163831314460f3c48b93290cbe19744cc8a2709324c3a1eec65f26510f3e0f582c70626288c26b84d526521974513860d229e01a443e893b13de280c323852d14690f0648388271cd20fc46e943b98cba49a21d3c129004e13bc2ec41b38ef206ca1bccd91122d0dbe18985b714850d8e27e84ff0d02002c279432d89e615e2189c2c7065a28c43058312865b0ee44d58363074e23444fd832d12fe43a49a5894b0a922922196c49b0c8a25dc1964363935612dc1b1897f045e0de4196c32d12950d8e33489ab09360e9c874902712960d8c119895316020dba1d3c3bb078226ac4a58233074d0f061dd83c1263e461405e8a5b058e13441e78999131216a42b543cf8c860b1c26884d709aa07b443f88bd121e22c49a085690b5227221e0c97f13560cb632284d509ae07ac30d882d10fe223c24d822f0afe0cb44a783f707810f0e43f888f27290e9e4d58a5b129610741d343bb8cbe0ee439b43ad8bfa1bac1d643b98b4e134c26a90dd13da3d0c3a088b48717135c26a838a876b24ec9c089ee87571d9c2088643224501a61d78068874f07b426b84d50c862d0c1b0439f89ae13543ea8860872b06445134393a49648ac33940698f2a01a215fc4e9057e1d7c64893db0e2a1d6c8e64391880a47ba163c315058d0e2e3ea8f4286f74d0438e890d116215ba18ac5b905a90b1e16389aa85ab197c39b42c7862a1b143ee82c714390b2626b84d30f0a17ca163c3150592290c16a85b9248a4df44bf82c7063711bc10242d5845e4df44bf42c98d8a0b2432e83150c9a0b52164c37b06360c543ee81ed143a29244a5914f265627ec48b9381059219144bf437b86360c543ee8a1d129608bc874897e86370c54326831a86f307b426b84d50c8a22ec4438a1d06ef10743a8433d89ae134c3c585f2865b07b426b84d506590c5652d8315067a193c18dc31b06df1834524433d867a25fa1b1c16713f50d86238938e867b07b426b84d5045a191c45d887d104a20c4734822d037246aa19bc64f0cd90c5652d8315066e16cc1b092450c52189c325924b03da135c26a915b067a21f448b932b14910cf62ac8647124a0cf48938d31239a05840718e3286c3296c18a83370b6648da19bca1d03da135c26a836112fe191c45d887d120a245c19b8dd286c3423c5d4836102b624fa1b0c4d709aa190c45d8905268227621a0c0a303bd0cf67e7896e866f1e7c40d432d906e086a191c5b92499078e05181e2863716e492543158b7212dc91b4313a49a2922170c4711bc61e849c742d58b7219b2169c47f23fd0b3e3af90248593135426b887c858f209c162c88908de3d5215fc6511b16374c09b890f1c22410215ec7410b410ade202840b07fe2af2150c4711a42378a14ec64d0fa10a66101915901750a4e32f819f044d0a3e31f90c8850b126c238863f097a1e9c3d6929b265d0a0e0c791df03ba03fc0818128825f07c4097863884ff3c24849829f20fd09c608a826585ce02ea130c1cf1db50956246821284a722b480b4251a6124df436e9054807b1af438580928007000c01e424b800619e2123c0031039090600184648457000c3d9422180061dda101c0030bbd080600186988027000c00941ff8006117a0e4c00308ad071600184208383000c1f7419f8006067a0dec00307d50686001831a82ff000c1b1417b80060f720b2c003034104a600183c2824f000c1d3411f80060592065c003056d02c600182848157000c11540a980060712049c0030151009e0018026811b083410784490c3a089a045c7411c71021e23593a280eb129487e40698f12)) (q (ReplayFast.packedGroup 6 0x7d4424470d8c7e18f457640d7804e035c05d47018c7e18f463646ff88ee11d45aa46f98a5e148c76f46f58ca62362376c161227d1b7e37586df0a951b9e0aa912687fb11bc3738751265e12c40d183fc8dcf455c62546578cae0722371c60f16bd167e2a785ab0b3d145609b913e82ff14540bf46d38c7e19045aa46cf8bfe17ec0ca8912875b064433083ad24911b3636686cf0a1a384a367cff50a4e3ab2366cfe71fd6146c75546c9808a013c0ef46c5893248ea15bc6c9056e1b12364c2b7083a104455d46c59592105c63d46bf8936235435f88dc8d671acc58946c18c3e4552359d3171b25116e22d8bd68d5f0d941fa46ad9b361cb2355c49b094a3122353ca6d22f6175a352c62101751a7617283168d2f065c42540e5832a1a5a06bc0d701c91a6e22a8e5103d10ce63c383388d33102496b46978316009a34ac4fb0a8d1a4625180fb0a7d0cae3a0832b1e851a3e14589408d1310ec6d4467f8966160a33ec46b1bf919e6237875686eb216c235849705b60dd46d740e581ca009a12fc46f08d62cea12ec25d04be16420c1c1830013493c004439f8b8a0e7a33bc6410c7a2d82335c7290e46024a32cc787195518c63c38cbc8c4b18f467c461b88ea082230bc4051be5181624692988b2316442cb46038c7e199c8ae93408be70a3c62645f196622d1413c8b14860f0c0418384668bcb1e1c74045e1826a009a102c2050e01139e10284e68bbf08143b145d3840a45fa004c2050011172610287f68b8f08143f54597840a23222c9c2050cfd164610287f48b1f070c7d1458b8c8e2ba217dc9072132479c30c82fa8adf15bc7e4438b871632fa2b7c4cd1f7910f6211843c8ad71e1c5d145698f0e10149bd40678ece019a2b3c3650795158e9b0828d00f2445a2adc0fb04ad152607d82938e820ed2023c64f1d82130c02384b1052602cc81e4543910a2c0a2a0c01123bd14fe3a085ab243113be32f836e89bb126c2368df689af16ac26ac7411a49117e4438905097a11463d68b1a877f129c0f690ef21d60efc36b443d88fe0d943e782c6884309b482f8040850f0d94212828687e311c40a4433da3560cf48c7439f82a6449a1cac20508ea12fc44488270c8e344c39a83471cd21c1c056917f0e010e2e3ca807086f743bc875876b231d0cf6102876700be44548948d8b121e04840a087fd03060d1c8d88820858f20c448b881b23561dfc0b684dc858b194410084ef20810af607691da840b0cf415e82c70c82135c26a9383122e20c446b866708860dec329838b058a0af4163864109ae135419e853f105a4e0c48b820511fe23644c7860f242a4ef44cc8991026e10a46e0420586f60e2c16382bd0c820cf426b84d52706235c33385a70a7e20b448b86070c1e48544d085ab1476289c5038dc7220627cc23a820486f70e2c16282c7057a190419e84d709aa4e0c46b86670b4e07ac43f890f0a7e20b41ca839f11fe0dec23e83f1068e374c3de8def026e02f43af8715275246bc3038a3a873f0b1c15e8641067a135c26a938311ae199c0f5887f121e14fc41689b10c1e11f41f883471ba637bc4cc81370ebe34b44ce4395858e0af4320833d09ae13549c188d70cce20c448b844287170e2c15e82c70c82135c26a833d0a7e20b49c188d70c0e183c4a1893b0b820e5421e8207026e449c71e893e872b0e2c15e82c70c82135c26a833d2706235c30389430cce20c448b87d90842117a1c5c611058d0b16163838b058a184449c438b87160b1416382bd0c820cf426b84d52706235c3338831122e110c4ca438b857a0b1c26b84d5067a14fc416938311120e2c0c788770cd60af4163864103d61502162c2c7057a0cf426b84d527060b121c5ca0d058e0af4320833d09ae13549c188d70cce16b40f5838b073e0e544f0894d14290e5615e82c70c8207ac1cf84a109ae135419e853f105a4e0c444846f097a439c1fb81371b820e540f0433d857a0b1c32081eb047a150c228833d0a8111462a184ad0a860af4163864103d6135c26a93830a92156c48b910f242a281c34384508ab7152416384d709aa0af49c18917242a150c11d89352686250a2a4c607058d150e15e82c7046226aa2a0c38b13c10cf626b84d5058e0af49c188bf047608f449c8877129a1a1c0b68a15067a280229fc2bd058e19040f584d709aa186a1bbc23906ed0fc615e81eb09ae13541f8453b88de08bc0be88928a73171c3ae4537845e472228ac70b22c913d6054903489cb1e7c3dd42bd857a0b1a268c48d01be0852234c5b523710af615e897e88cb11ac8ab44598406454a1f3c4e90b6a4f6c2c342bd8caa0af41f384590c1e184451a895102b63624523863d26de28846c98b130b82135c26a898b230a27f491781ad082249244d881ed046e2d0c9c74459a1d2116222fc9290fae48543bf893509a2499222cc61112950f9e1bd86110c0e43a44a1437b8c0e293215ec2bd06f50eee108931f0896112406c80d108c90dee303837a81cf385c070865901ce052c1dd437b8c22250c1bd83e6857b0af431f84d709aa08448c2931f1b26112423480bd0ebe443c3dd8905117607b4070845e85430fe415043eb8122077a15ec61105790f0e33085c10caa07c411290f50c6a059422c9294876b0b6c03a42bd857a24fc1da92d3125e1c741f543b5857a16ac49f42bd868a) (q (ReplayFast.packedGroup 6 0x60a3dfc5b907251e8e017879f0f46401a394c48f0e521adc3e84775a14e149477a475d9a5e226a370c54d0dc2151a0b3caf315d6059c1a98af515521c64409890514ea43bc8758221151646ac99583ef903605b41f78af08b432a8c13c8a8e89cf0484273416782ce2bac56e8af315ea126c3218ba910562aa20b3c75d15d62bcc56e849b14ea2bd43ba8a8b0962437481e8ab701da153c7a1874102ce16823d5c16d07711d763ae8add15ea2bcc56987ab15e21e2c9bc47ab95ea29d486e8ab71e860f0448b475d8eba2a2c3bacaf514ea204c44e8aa906922ada3aecaed15ae0fc456643f38c7e42620ccc6530ef2274a0bdc457033203fc0bd83f3023e112c06c8203033e4c423adc10b22a515c62b886748d132c145aa448d85ce1a2212ac0df091a393412a820d08ae188c0a881e91a1d16f605e934489cb018c0c04437869a2cca1e6c60919ad0cf611d8b0a80df1e5403740638c22018c575428588e2126c142845f111243ac48384e5265d0b862368db6833744a448290ef0679021e2de88ba8033105c239801880c7018c33089f7010d018e3088a8b00c608dc308843715b9018e30888a90eea18443ae88d521d6206c46e87ff11ae209c21b80870cc6066c1708063079a1d6a170caa911b629d20cdc75d11ba1ffc31e819b146e0b823aec63d1152199a1e6ca370eb90b8625380870cce0f3446b88dd120e1ffc1a4819b05c22aaa385cb8d0e3a2f22344c4af23fd08560808105004d049e32d90550dba049a031d0eb21de12443d884af03e20d248d5918f26ba206c3f3834b02da03b439c877f20aa24b45ab86bd05120cc48c9873106d61c2c10180bb023e19540318203042a2eac225868889c70d2c27147758692021a271c43b1fca12762718413247d10de1a6808684971d9c3df41b7893a4d7a043c77515d606dc11d80870f561dd421b824b16c910de0db823b0f56021c9a187750cc62d940b187df086e39b23d7c0fb00e91eae3d58aeb0eeb1dd40db87af010d1ece05e8b028f5f2adc11d8235166608ac5cc4775810e1dd43d7869115151ebe04387750f5706dc11a87628f4338bc9a0443786aa10da17ec8db018e0bf23ccc16d2559101e1c38f130bb1027e203809e8de7129495141b78de6021c63581b70c8218fc44e861115da2a141258a6e836f12943a081b7237d1dde3a085ad237d07fe07f81fe8eeb28243b6c0ed0a7d1dae8af86748ec71844545473f8c222ada38fc47d0e3d1cee307861115051c4638885568e332aa49a08af48e231c4423346f38c221bcc46a86748de743ac7a18ab68d4b11b42388c36854b013c15240d783d2035a29fc4a50a7d0c9e25083268a77127c29d43e78ca20f9a33ac63d1c7906a650781a888b7121c22d42d389520b4a034c5e300d1008611b80208c2b127497946038932224a067c02b019d165e24a861489a708e472e44cb81da01d21fec823123d0bce24b8499173106de30888a8810f021c3088aea82cf238448b41278916049c3e640878b56021a086c5ab19a5021e08683fd09a6021c380866711ba1ffc1428c78824b103c235912c810f184409284d307fa0434559863d010e059c55641258bc604341fe84d3024a184424c8ab31262299431e93010cce0bcc46a88d711ba43bc41387ff0436439c9cd857f0242017c0db803301820022092c3fd024a10fe3088a7c87fb18442658125021a227426b8a8485cb0b8c172855682f30b040bc419b95ae2b7c3018aa4824b0ff4269810d024a066c3088ab28337066c40886670c7e137461b419b8336068e9698b66824b0ff4269810d024a135c3088a9f0c062ae2092c10d09a60ff496985e309ae049431e8e3d11ba1ffc2cb8b35087e11c424d930112a612f425881a30efe25ac59345978c7a19d471e41258c7a29944988ab903d6153c69293011c7a1cec39f88d511ae22ec41389070eaa439c84c81250e32165a21fcb351b3a2ca21fec43f07f9135624b8a3e87fb134c08686a509aa2acc59786410936199c4bb88d511ba311487587ff07f913563088a6f0c821352352c4d3021a18f471e84d7156e2ccc33ac41d1381135e31e84d68b2f21ec2cb44d38c22132e5578ad7021a18f40cdc4a50de504be23691ee821b04bc11b823f033604345428a7d09962a34969898b14f629fc20883c2899729f424b930914f611b47a1891f02ce1ffc89a8a7e821b066c3319343087e058c15b84350fc6422405cc6610b82059405c8103021a0fca21fc6630cea02da0cdc12f047e08f4331867b14de29943309343033629a21e1c4710995066e20284970f0e14fc7a180ed1232247c11288730ffe05b421f41658caa19841e180d90c69058e330819b02c60364068829902ca08920b1c6610336058c231816505321a920b1c48902c60832097c61115b902de33087b120aa196c8a99385016e04bc26946758fc6196c24893850cea134a3aec78715911d6e90a8aa28d4b43d422a86a50c69012613a804d009229e237fced90dfe30323abc4a91c491d4e31984668e9f1f143918fa68e97152c2a386b923e11d1e34291488e5b1cb42ec42b18dd60ac2397c5d90bb61cb63ba84f28e570b8c05d42a5a21617543e8419d8ca619ac3e887130151018e0ce8062811f023c1528ed70536419a152c2a51d7d1c7e23b8b3e835306a474a81cd1d511c3e34088a083eb) (ReplayFast.packedGroup 6 0x121402487cb0e921d047e24049a4c2300c6518c3d099a0ba47de804916dd196e05b835519b5185e16d82fc8c0302848844283a3be10a4087828289c71e54732802e89a716d4648419986ca108c0cc42e9899a134a05bcc3d08da185c1748cc1016e2f1c4a68d010696300c170c4010f9102de1748cc1080a02dc67d8c3d05d233049be8b6f045e0b82174c617016e33ec1748687020e4df45798f1116de1e6c68042e98c2e12bc24d8c3d08da02dc67d8bc709c64df45b7822f05d20d942138da9050e221c1c88c0285d32f1c05b8cfb0c2e30f4651841126fa2dbc236822f229e483c89686031a02221c39c816d21de43ac8c7881b01da1dfc174860089c7185c25b8de5178e2bcc11984e28c2f30f463a82db08da02dc67d865b178e185c579937d16de08e426e465b987a31d424b80b719f64df45b7822f24b202dc67d937d16de08bc6b68c748caf1de481a44d3827a096c2698f8089c706c425b87e709c5163648084470b1917b605185b50239132e08391df099513d63bf869685d30ba45ab828b09ea49aa29cc7710a71177e43292348b470ba404944d39e263ef2265c41115850e8e20883a2824f1c9c32b40b7896e15640c181b1024e132c56d8c3d19822f1c3f3878709a624b405b90270f2a257c84d44cb824e12dc2ac818309962f1c0bd84d396de191406384d2899712dc3f381270ab2060c5c5849b02f62c84322897711a2304a093c4b70ab2060c119812727963302093c4cb093212dc2ac818304661f9c61e8ca3083a13742458365116e31d45b784af03e240ec09344cb899612dc2ac818306e21f9c11981b1096e138a024c4910cb64d1c02445678c8a25da265c46b096e15640c1840f046631d410b83f4875b0eb48ed43f58ada168a148c29107e90f0e07f80a1076716a40ee4183830633ea1bcc4cb23bd0dce2e985930bbe0d7c1c1418399b6060c00283730766341c5e386431a761a1c1a48d01198245d41bc886087670dcc0c187e5000a341c5e38c7508e20ecc1a88c030ace207a1d9cd070c8611c424d873322ea30f473c909907860b6c48285410dae43ac66083b310c23edc0c88d0081af037c14c8463031a035a1b9c18306e60d248ba85ed18790dce0c187e5000a31d41b992d316de08bc39a43739a0e45d41b98c3c8e63131c0ee461581a6032c072809103c9060e0c18cda84a302842158282830700143e282511806185420d81828c2b0d241284183a6122dbc2378c0318ea060c5e391ef0df6221c6808615268633020c1ca51045e060a128cc03187a0944874873116dd1f2624d92788e6311b424d895508364b241178d011a762f1a128d0e904a22dba2b3c3f7080210346608ca30962159a128cc3d18ea0b6c23682510c2e1cc23e2c0050f8a0d2c1a887c921d2377c5e38c75187a0b6c30bc49b0a82185c66047c9845e43a45b747c586961f1400246798c8a19e23e2c35104a11cd663a801b8e92006a128d0e9187a09445b74731845e2f1a2f6c4991a0e190c236909912221ffc1c8834b18050dce0f682db092e190c23683c30e6a426403f822f120a24345b786d710ba0dcc76285ed19451c6604880268bdb02f489045a9829a057401345a5880a14ea2d1d38f097a125c5cb43a388362f82127c24d049e1b5a128cc7509c2336a033c5ed0b4900160338af307d200120b3c34d156d02ce09b85a2800b019c1a9806715e6001486e84ef15d62bc45548af5156e12942c1400580ce2bcc0b38aeb04a200145788a8b0b522bd2002c34d126e001436e86bd0e621a4c3c8874915e22a2c9e98ab70f0a1d0407d8f391efa4ecc059810884a309444c58af5074624148758af126562a2a128c4831f5600143ee8251243a19cc2dc811702e613f477445a9894e2aa42c1ce6f261d0e8e321934122a22a821c8c41b09750dd6723934084b34d6c482406795d62b74579816700ce096432f90dd175229d455b846f0e823d0c48d891f0ff61ffc1ba8af126860e4456943758b52293c572425997521f14545406795e61f2412c8add21ba2adc57587b70e32125c5758aa90e3a190c486885d1d8a019c9e9425995ea43745548ab705b62b7424b846d15d6160c53a93d303d619147a18741122e247c03a882710b61fcc3ff80ed04160be41ac812f045204dc1ba825907ee0e8c5624583a1ba2aa455b8add03f2160c258805103491f36075811c8f932bac3e48af302ce1f345548a8b156e2b74238849926821f4448847cd8632190c56e8aa915161f14179871d00cf019c84c8ac5121a122442e8d711d811f2657a816715e61f2455b8a8b0f8a454c554811915ba11b424d87cd123e1f463ff84bb08360d2c54e47cd95ba126c987924d15e11f26545854915511ebe3a087ae8f8b2b741178a748ea30ce43ed45a98a9e16a472243399236218c48c887306711d1632485da8d8f11f436341838c8a126c3a280c501821d44220888721de43ac70e8182871344741c443ef8c8620aa17ec4751e05059e579816707de0d4c49b871515d62aa41a68ab705b61f1453a847905f91f1655b8aa90442022c54543ef82ce1f1456e849b15522bac1f792cd14e90fbe55483ef156e137456e43ef95ba126c33f8a8b0f9243bc87591ab261e0fba3e4c49b24b22aa23e3cac5050e2a723e2c34906a22adc56e8a9d0dd2367a0c1d1ab231e206c09080f50f0e)))) (q (q (ReplayFast.packedGroup 6 0xfcc3af871509a62cb2218c23d05f60e8c209c15d081f1e542f2802e85f70bec25b83a78cc6379217dce31074e299411f82fa87cf18443038ab4874f12dc33187e711a208f43208611050a2ae20aac36702aa04cc90541a3874e12dc33187e703460e8c0e2815d078b1e543a483c507971d243ca938b04e643821e2c78507871d0487043a7847a068c1d1815d0f2a073401743a389620d948ef8427031e0f2c22b83c2834712dc3318de5034507363c28630834707341d181a3074e18444c58a74874f08f414283a6839b0e8c07481cd0c2229d21d1c3c50c220e8a1e2ce31039a29d476c823f1bf9073611e8641050a07321d1c49700c60e8c4c58a6f14ee298c2c18a7087471c3411e828507450e9e3088af487472bb42708aaa872b16d415f438988da3d020e6c46f092e2bd43a081cc86fb1f9400d41c5a21a448406c80d10389057616f815d05be06441aec09b03bd073689687d9039a3b2a17dcb3504f718fc142425989464c32079c35b08e622240798869244506d698f815b0e61060e32883a681f309040f7820081e7221c44486d7120e451203fc09b03b61782024c049194501d6920858c809301241a6827b240a0d5403f915b06a600ac5288c3d1a0e498463a8c0316de11cc16d81eb094a3d0c9788075122e246448d818301e603e442d82591b5e215443184131e821c5c38d835f06ba06d4061859084f701241a68353187a31d42a48bc68093012466d425988ee1ee20bbc4e902ee4732024cca30056012468341778aa2162488983e6809301241a883a300920d240bb4049809209641a5827b081e132c641427b929a11ac68087c919821a1c0bd8af30db62dba12cc04902ee0fe42078183987a31d45798cc105b615020bbc46b103e31d2024c07f00920d2c12c817704f6103c8e28af282ef11ac6ba84bf111209ec1be8b6e809301fc12c849b009205dc1a4827a809301fc12c8357093611ac03f84bf110e22244348049030643ac9308bc70ece48548e28383198210ec1ac82af895e36a2024c49b08d6012403f4183893611ac25f888721d643bc444928f0f4a2f1c5b7832f2356206c9ae805f0da20e520bbc46b00fe1034074817680930124206818302ed09ee23583c484b32f1c284822f15e647145b74165862605920bbc177162e482425f41b584f60ca436582ae8307471454d407f836a01fc1aa8c0280ff328c0158183036a01fc1a4834b22ea2f3c6028bef17f60124239869880ff00ac3f28183036a300c1a8838922ea39e417d840f1846334462b8cdd00fe11cc9a082db094a096217dc02b22ea10c46198cfd19a21a94634849b266a0b6c17d8888886300ac2188cdd18ee06b440f4431805645d432d41b5836a10c41a98c3c8863328c14b8183009206d40158431069245d461f8c33184611dc34c4431852e10c41ab465b88ee190c3de89110ffe4cd466d44318306336c32d843119f5196e0158d068863190c17792d316dd06d601582ed0e6645d40da834d0862328c01582ed22ea1ccc12d87df20c110c614b826f244a481432d41b580560bb48ba8733052e060c3f281b10092424421881b520c2096c6528c9b191a303434cc643264506d614b8f131f6a3d647cc90d11e0a06d41518fb707b641f232dc2971f6a3d647bc90cd1e020a8c83c407f984601fc6684567801e002c0d7451d8a3a1be43ba451d8a3a14a42958ee08a13336c1198bc687eb3dfc0e18e9487933bd428b8eea855b013c2794049855a01245f7407f98ae337416d807e812b027404a8026878b31d41fa8bc687130d4439942ad88261064646402b80560d4c01593c100560d4c15641ff83fe2822156cde5055a0d4c01542e585ca18e2174c46b0712254a156ccdb05d2126c1568cfb1946159c5b740cb8326032a1b9c1890c01032e0c480ca85d300ac1a982e885f300bc85d90af218a14240b942e980564f040c142dfa3b6413c14c41c5837a187c30e8227044a114c0818299038a04d2156d30900550a56217909a83bb077413ec0a11afd0866202821884af08cc04542198f0e050a0a2d3b301d604a40a241ef86d6053c9884143905215fa05bc0ed052501262078be0805702dc66d865b00560ba46018cc109421e1c3a087508057196c01580b70332336a015cca3187a02dc66d80490362196c6019261082a1c9c10c8cc106b600ac63a8143178e23fc43b89b71a01050e1ad84a10f0e10542398a5103da206c781891712320b7c16e886910e60e0c1c083c9078e1da409b806504fa0dcc8138b6e80570d6c3c3841508e60b6c13c8699078a21c443a824310b621a4379885710720be41c081eb03de0ab48d0802b028508663938ca30cb6300c20a9261016e336c0248485187a10a41a68c7505b615045e3825718ea3e5c63a82191f4a065c680878520661d3414a9031064a407a393cca30cb6300c20a9261016e336c024848504ae3ef42148cc107f60ba61a68c748093328c05b8cdb15e6105c32d8c03009233043c384a106b60d3497f8c74809302dc66d834d0091095e3299348809302dc66d8af31946105c32d8049187a31d416d84a924c2121417484cf0f961d243a08727178e4d0c680878504ae418c07683df222d1c9e11680fb16de1d6c7af42e9816e336c61e8c7505b612a49308485099a1d243a08075206203b407d934923862f1a024cc7524c2) (ReplayFast.packedGroup 6 0x3f2204c49916e2301c4aa860f08110c4e76c849904e20c646ea821d18822c8c60d89d517a20c4c8928596891b0dc403e8575069a1bd436985c102c206c46128cdf08f61234482890f21de1ff46578b53093e136e10d84cfa1de07b410e824f0625123681293410ebe482c66943a7893221021cdc60719b10dee46a90ef195e342466b43338c0e308218cd0ef110e3b6422f8b251302307215dc49f195d0abe1428ba685030a0446a42ab8c821afc33382a389320dea145ccd311b6209c46b8e3c85030d9421382ae84e318fc3208b2482ef0e94000805681fb1d7c6bc405786ca39d42d481f70919009603e8025005b21dc4fb8629020e026c13881bc804b0d343318de500fa21dc07e81d70d0e12cc8878795005e27dc3158107069a07cc18c81b10cc61f8c75b8f511f12015c0168177071e0e6c1cb91931fae009436c8807050105de33187e30f3e406a07ec0fd02d30d341d340fd80fa0d3433187e31fca1a1c259910f0f2a1e9c017407d86e20bfc1a4807c81030a2c357407d80fa1392038c4a3074d01be037879500e22b3a03ec37105fe133c03e89e506961c0c80593390ca205a42e080fd169a3adc7e482bb010103f66df82ab05460aa47f28fd71f920ccc07e407d86e20bfc2a0807d0ac6025203ec4cf0b6a01f408588d102ed01f62678eb706e20bfc2da85070a8215647a8811d00ae037427485631fe215342a3802709b6350403e80248ac7171437345518dc2153437e86b70d6a32422a0c2e70202154c06a80ba8a1316d48e641278d021a0c09344e1a06a0e7489f43318eba34bc35d8a3c81fb0cc407e406f8bc601ba267c6630fce128e1b8834d05fd11461738dd082d317040b443e78c1e05ca1dfc47f0ead0bfe3038180844718fc5b8418187ce0ef4020801b03020d4c5e18231046a128c0f6847f15e210b41118c391a0a2dac5f68159224233dc05e84ce84472f0c11a823115e24dcc2a48b1e83030ef41a9804100360ef41f38bc3094607b423f818108a210b41118c391a0a0b6c4098b6b02b2448405e82fe84474dcc61c8b6b05b611e446d8825104e0efc1638cbc8303006c02083bd07ce2f0c0c08cf7085a128c8ad84e116d63414111860f19d513863078dc719d506061f38180899f0b6c17fd34108f61c7417f43e7877a138426783bd07ce018c8ad86ee87cf0f9c267c3bd09c2133a273c09b0e31138621686630dea058488287df013637c2269ce0d1e85133e00d8762867b0cf454542ff920a243436b885d06b2363417f41bb82c206ea265c56d09a9125e31f8641161911463088af0886316ac5b243bd80360ef4218823d046e262c5854431976208c4209c98b16a5103e3088ad8881333cc89f8cfe877b0ef41f3c89d00810ef600d8bc30036262c1de8bb116160f9c5e443bd80361bd403186570e7501060208c4686c31dac46d42239b82028c09b879903c9077626381dc80831cfc111804084fb09f48824223885a05846e0860f18c5010639f801b0082088c11b823d0aea2bea111cb910462262c595404180361cfc02082230c7e06c42ba89e918b22ccc24c847108be43bc6ea821d0626209c4168889122211441b0431380be139c10342238c7e0a145c840418e7e006c111831300822e6c1188b3502b24fbc06c8baf1be101061a9842d06aa0102189c313085a11fc33187df1d3e0d547f28c5108122f62189c6f50a5a103a111c73f00360c4c11182370462316c9b98b2a84472e445cd823d04450c4e39f801b077a0c4c62d86070c1e31cc63286ed18da1c0433a85ab11ba4c042ba87ff0f4e47a459a43138dea0c4c30393730a5a2cc410c8c4c877b2e6c30386f517290de63038c7084474dcc57d4051846a08ec57d401b80a2006c1118c4707460de447f842d06aa181c1d4c7490f2a2f541398c4d0bca1024849437982ba0c4e3038c548447014439f41b78d1a46f20a5cc15193a4d04653405184460d4c028822302963d0c48d88630e82305416d835506f22f8c0db8c84829701440a5422380a2006c6474153868a385c070844902f60c4c0a982231c120472028c01b00a20ef4256835506a610b423f84cf0cc61f7c020c1610ef246941d4804126a90ece216911701fe040c08783b28347068c58f43c38c0e4d321dec6630fce0e8c3a4815d0f2a06661e181558f0a1962028c01b00a205544c58355077a0d4c0cc87411e86246c4318b23082606dc0d2441386aa2c621dec4ad08fe198c3ef84cf08463d0c48d8863078a1d041a984a5141203b491a8b22834717c496241558c22262c535405180a20e9c272877902aa233c14c8a090301014600d861115ba1d047a1891f1236218c25284ad06aa11fc0f586630fbe1d241a984cf0846158c84085a108f20b6c91a888301da28243ca90e1077a2b4a00dc1a3188e068c209801b086201448748b3e8863006c20981a301ce2cfa00dc4b70cc61f9c11e801a8827068c0a5c611158901460a5874100a20fcc06b860716750fce3038c1080a3125c16d805106f2321c63f858319010f9e3208284829702348ed876d1671035e98189970c0a052c31080d685f7040c07f8d9702520b1414c41a383460bec1f381c502ba181c59843e785f618444c58a6485f70bec1f383a3047a104a1f3c06307cd0bee71882fb074610c459484b70cc60fcc6f28b3487e7485448b89071636)) (q (ReplayFast.packedGroup 6 0x9460a834b17a210342b891e88417082c010c641241e00841518886841700941058c9c84a333944098cf2849b060c0a080f516462d94105c3a70ce9060e0c185410c0e30e4104860f1859060e126814101ea1504303820b03060e541048d04841719443318183014613a42da86e10a9a1f9c34f834b0df9060e303854104a2194401286630c1e33ac2e0820b196a065c0f7834b0fce060c5fb8703080e0244144807684a3190401283a70cce181c65082090b5a325a126c5410c0e2dac104824b8c1e2d72104c0a309d216d489f854709f604a20a0c0f5005a00945cf8b8d161605045df88db104e235c10341418c0e2f0c32084110c1e110428a8bb681eb08dc0168168817f082c2378641093207b426a8f5d110e258410490ef21d6093c0a08139017e375410e87d70bd603d40049274841711bc23282ab110d081e33a8bbe834743bc8758442829313b42ee905f00a5040e6d3917c80cb153c125402d805a03e403286070206052465e8283030d0526343834d1955040e01683bb01f2181c0328103004a32dc6408c19168a126c208823d116d040e8ef8457031e03fc0f7812906ba009a032c02d01f20eec01286070cee12845b581eb0206052400d835b0346081c1ff8787242a0bf406e89171232246c0b6882710e61fec88b83c701da0194105853f1811082e1268475018e0b7410585d31156183c900859e840f07ac618861718cd068e0f58c210c2e31520a4c87702da03741a68c8a820703e41dd802504be052207cd1db020603fc09480f882ff05b406e40f983220d0413840dd87fe0d6c193402d804a00b400d80e701ba0a0407c82230be503e601280e701ba00b400d80f9040e387207cc28f189d039e328910323be115c0c782510c5203fc07c81ef00ea009c094809b24510376016801b01ce05fc0d1826f050203745b642818cc206442e085fd249209c4158903484df039c016801b02fe068c2f1866305021d240cc8355059e330a0d1c60f18ca16d4157860718e505fe0bf82ba829308f40a4417f805a006c07386630e920afc13784a502fe23fc13983550fb2245c48d8863034607ac65e86f307f62f320bfc7e702fe0662137c2bf004a00b43a4801b01ce198c2f18795033212141f1835504de0b3c60d8be90f0a1d0412d9062859f218448b82cf03d61bcc1fd8bd0859f0fec58c41998f2a1f9c0cc42bf805a1d2400d80e70cc612dc3f382bf02fe09cc1e5823d202d05fe3d8865103e605fa15fc663096e1f9c2f183c5047a453a15dc02d0cc61d2415d82bf059e23fc13987950bca0d5487084cd07510b3e3d8865103e631543f3817e857f00b42f1837885771ec400d865103e6198c25b87e7279a31c40bfc661221e06442e085fd24923a9c22486eb02fd0abe88791db08a60bea140c025035a126c7a1891f0ffe47bc25f83f9047a2d22138c5c10759088e7a182079526245a0e2d10f08a606448ed8641088204dc9b481df01360a620c6c3f90f91061e8ef934301da333c29f8c54828b096c7a040dd83d632fc30b8c3a80e33d0c236849b07f2237a031cf43166500b62a089f7028a21da012c0711316128c0168063004a061c303840e813b03742da809d023901c60168025094638c40388187847a08fc53a407196a608ec56e402d80e20dc400d887713ee00b42a08145831a061c3138182805b0dc4038801b13ee18ac30e8627020e21dc01681c5096607cc3318161220a17642ed838f072e119c17381bd028a13b42dd811c80e3262c03841bb82c23702038c025094601c40b4cb0b047a2ec20a3c5672766460c07540a588da0e42038c98b09460dc417f8663042e00940528237046201c45aa867b028e245c483868914c22a043af8d5507cd051e90a932b10362d0427a8b4e818713544468388804b0dc417f80c300fa00940a3857502d22be423681bb092e0a1458641bb80fa15d4296814915fd05a603e81690376030c01281e38c0e2f0a0bec607178905a60b4814708de030c01281490c820aba0b4c0250186051c03e852d0dea11bc30381491745051e0618025069a2ec207ec905121e43bc3fe84da818701f42ba81470a5a03f4111807d028e109c0b080c30aea0d2c24c83130a5a05a407e8a3f110e43bc6ea816d03c6222448386e3059e35e207ec37100fa15d41a583130186051c296842702d23b640d8817d01fa158a0bec6071a0905a60be82711db212641b8807d02c206c46bc875f02d21eec07e849f120905a63038c3a828f030c24c831306e201f42ba81b102d23b640a38a3f110e22248778827040e06946848b6a840f158c66185a51a09051e061837100fa15d40b48ed909320c4c1a581b104e2310418c8dd501fa051c0bec607163d051e24c84cf08bd030e189807d0aea0d34061852d0da6051c333839b07864c142d382bf0219051e03e828101870c4c03e8575069a0ccc982864101860dec333839b0b4e0f0c40982bf0c0e333a061c07d069a0c4c19985750186199c1e18dc70219030e46a90ef01862d046848b4e8187235c41388d521de0dc403e81b108f2082410380c3017e0aec10e821b00be04840a388190b8e27fc0be8a1286270d2c1b8807d0aea05840d886f50376123476c8313081203f42b1860f16ba213c89f8b648ac718fc24c9259093f133c37240fd80fa0584413882d111224449a98b1b07ee) (q (ReplayFast.packedGroup 6 0x961a48024830f137455441818012198c33d84a315f905a69be8102810f0a04043823114cd04362528e7c8207002427240d580122a2a05fcad9047a29c2043c281003629fa031c741173101063329016805b323c10c8c84801300b41a4802d06a6018c0048087008208c444e40878012129c303808700c6198c3f3802d094e08c43208181066a04348df80af8e823162043c06308ea08c4362841101aa221c4448603104e02fa004c02d0012021c30383bc810f021c5cf4009833205a430380091762198c3f38749015e405c07c8272815f018c0819129120a43ac74380ae8207018c0818cd9057a0a2a057c0f918a900260b4860700c608f491d8889104e0dc40048641015e061a0b4c1690333124c303849b094a31c48878b9082d3198c3f3802d066a05a430380630c82061c086866711aa43ac3ec874104e603e45c84187882248ec443888f21d622cc03187d904e6071410341698c0e018c11e802d0cc61f9c19a874903f231640b492d5030e06620b4c06303f203e40b44181913a27740cd8c5a827306f44ab40d589320352004c02d069200b41a9860f18a6198c3f38063005a04e430381810462181c5168ccb192e066c0048cf3066a339209cc60f0271094e3a4825282732edc1508cca8183194c2ed82a50bad02fe875881b26ba19040f584750c364ef41278033027203da02fc89d18c9002610c86410c0e11bc0f58411241e46642208603017e221c06080c50272017c93a824f00110a86031823d005a021c23a8411229e0714190912c81ef166407b80f1117617242f787550b7d0a2e62d853f19a9035e91d911126d5035620880bf846e4b62031c02d06a600b48c28b53017e00b41a48b3300c6198c1be40bf80c602fc5b2802d0692135c5994063805a46145a9828b00c600b406b8b5280c7035401680d708620d240438b3316ca153c03187410a7e246448d80ed10e61fec8ef91db0b3a06945b585e90bce233206ac02d01d22d4c01680e901aa0a2e11b816881ab156401680e901a9015e213805685131bbc19e4285834e0fd20bec00b02f9082623582088003000418342838d0e0e8a140c37105fd06061b88180849b1ec43a7419d891e06720bec00f0589035606a802d010e0d2423b863f0ece1eec48290eb00c5035606a823d19a6040e11e80bf19bd03565b28b71017f4f1c01640878692006a016c02d01aa02fc043889d02f902be27493bd0c3604dc05e80af1a5a1af4081419ba442066a0bec34d181500b6043802d17190356043802d01aa08c45c640d5810e02fc9b78b22815f34b489385c30ef9021e05f808703c602bc0be8231113a0d3406a424b8a8e231c2a641e381460d540f1417d82fa1edc33187df010e02fc9b7802501460d5421081e30e662cfc5b28b1925c227d20f1c5b509d215420bec0bf26de2dc405f808702fa02fc057936f16ca1a4421b417d890a0d541414087810e0d5405f4087815e078c0be824b17ee08c4603881317fa19442d68086849702bc0be823103c60094331824b192e096c3ef8fc91202111c9208f1320be4634128424b815e05f411881e30cc61c0c3ef86f7201505f60be80be83c702fc0578025090a194c9a4817d0462078c126860f17ed078e3078c9682fb4dbc12540af805a078c5e48281017e4dbc585817d015e2e620f1c281017e4dbc0168025090a194c0be8b0b173207ac16d82fd174a10a41aa934916f6096c20a8285014607940cb81e2850b2edc3818531205d0a0e05183e309d216d437086fd0a990a06012802d173d093612d84150add082e7898f5903cd05f61a680be81eb04ac0d740bf81ea30940be80f5049a02fc33190e904161ccc3f481412021082e303860f199e0a1466241e18dee096c105417d82fa07849a0890d11621c7405f815b0f6640da0f0c0f5049a02fc016860f02e6181c1428cce82fb02fc0be828502fa093405f815b206e0364359417d81ea0a0c1cd41418e3a337a07ac28902fa093405f802505060a2c0f0863d004a06b411b8281111e22cc33385af01ea0502140c28103c300940d68499046e305c22f90ef1baa05b40f083f28517303c5a58c3681eb028c0ad8dc103be0fdc07a428982fa09340168b870c7a00945bf860717120a241418b8f0c1e1d9c1c28b85054204dc051912f17010a260be802d0c0e2e2405f860f02e60a160ad8b1303c240dc27680d101c90a0e87480be8503126411b923a84df065c88441e182b61704108903703c2077c22580d1012201fa0bec17d049a02fc0ad8b13206e012c06886b301ca0d02104c495279d05f612680bf02fa43a43038209050a056c81b90e90716097e0f784c707d6080a104c63f0c4905f605f824d005a08dc0ad90e9206e02f40be860704122eea126d1c5017d082e3818fc283df06240f74087894e19040f591bf0cce20bc46a88d70b32021c36342098e3a150c9a04183894a1dda0a0cb4b185d03d60b68602817f060c0a080f5017e227462c4183828202fc0c18641184a0a2c2a0860719ae08243078cca830702fc5a94141817e03d41188b5281eb00b45d880bf81ea05040c180bf113a302a05fc0f50282060c1058025017e227406ac36118d502fe3288607017e093410484e90b6a03542a98586849b183c12640bf98e202fc650424d913a318a105cb3309962c8a0c1c14101ea060c126820b186a) (ReplayFast.packedGroup 6 0x1f746538583249a3282111c0091752328a104c4a70782245c418881b043607fe3bf87aa810b02149b7802c838b12dc01640858012328c3248085173e24ac90b8271250a009464740858012328c59f802d0fba4a14653924d0e3e191c650806b06a602120a5d0e90fc100b63f08c8f093603dc5cf802d19424c3c48e883527622b148748024805b002407b8b9f191e328c32e924d0b8216e464b8613158a43a459f802d045e065c47683b926161804443870324d642c45f18e210afd03de0048ca301ee328492680f90b722b143098c9681ef002407b8ca2810b00243af8ca30fc24a149268ca10f0a021448290eb103607145cf4085982a329c23d814b22b62cfc32393bf0e2a02141a68c46810b00248ad8b3f19464a149268ca10c92387448b8827010907160048ca303074a1416a41818e8e45320bfc16102d31de42ed4165847208b45d8412d96a608cc58541258b1e3ada06ec65d24890356754852f1fb902ce117849b03d6191c92c90ef21d646ac8c7881b26ba17bc2cc88ba80cf482c05989da8093153c7a189171236247443e87fb106a019a012c00901aa012406e802b193e2da4681841122522414488886f0ffe15fc0978bc118de1a1c43b8cbb004a496a06ec049024a1e4c32692f521ba3284208892b048e1d2413984ff01b9049602480d5093632845b58bc3082215fc44381250afe221c11788b70432050c65e90ef231e03b48d5816d08da44b439c877f16ae4b0c877918f01da33dc0d185b70a890496875827326b90126004804902074f3408192f521ba1924495812481ef192407b410381aa4f3459f849b261e247c3ff8b9f093608bc51f4085804602f42bd808481e7192c73940d581aa03a6004804881ab035407480f280cf09643a080fb00cd03ce3f08ca7167e32843239331122e4ee432490db173e189c11786c681d30354074849b279a2c7c61d8647226e08bc5c492f521923062074c7e1277203cc3f0914f0c9248dc2dc860b11a5035606a80e90205049624d930f123e1ffc3058b370f3a310c23791ee82070024015864d09362cfc650930f123a20d40818b9f0a6e0d246234103994203de495860b192d03a607493cd01e72f0c5b5822f113a0d2463840e980120d24015864d0e92091c49584ff25ea10449e6827301bb1e543188ceb2182424c28c843301423c2206ac0d51829035e2748d310f82175a06ad3cd187102fe05c895d21161e9c86a40b98ebe1e7c4ae87ad2119021e32e9358810b482c2ee86270afa19b203ec3311d722faa028c76708ee12ec891861901e5010672387ba804b00247324021825a4eba00dc35b07fe4c62004c021003608f411b823f0012181c0208a5f14e2253453286e90042006c11e8041047e002411b8a5f0c0e29c40128a672686082453440418042040c3038009003608fc020816515e101060108009003608fc11b8a8a8037006c1a680f68037010430380090042006c11d80f700fa02e2020c0090042006c11d81f9010e01043db82310c8229f471780e88083006c0048021047607e40208051129a181c1a680be80a300840fc8663069a19ea020c01b0012008411d804100a2021405cc353004208ec56980210476181c0fc808703d6485406e891702da091455a86f3154d0216303807da6862bc2028c021003608ec00480410c0e0a0408181f903d6198c56f8aaf0fce02fc2528f43066a4d0c48b81c51591010601081f90511006e03e8009008202141a68021017208d4028801b0301014602880b90c12088c5989343051e2ca2028c0210172088c02840b9804229941118086810b2d4c020c2af0c2201040428009129a181c56c4041855e0354042807d18b21d2433187b70fca1d0402087410e92198c3db87e5219602e41e640d582060214004860705610216004802115ba08d45d8407d80fa02141a680d701aa006c30381a516d605fc12240d781aa4d0c3038b6a81ab00840048288810b2d4c03ec2af02d2337a012c02505010086010800900f900863088009158a02141a680210012035a010c0f701aa02141a48641093625dc00480850c0e049452e8aa900422a2a092c641093625dc0048af081ef18440048adc81ab184406a40d7856e035a074d1511519038687590ef094e463c8d5935d1036093c07b40a98152231206ac00901aa29d206bc6631b950356308816900120abc03e80d5158e09ec55e40d58c0e002406a849b01ae2bd206ac2af0206002456c80e10c1e2b52042c61100122adc30880e9010a00247a18917123a209c45980d50c8229d206ac0d50206006c33385a714ea186c9de80bd026e05f48dc81ff13c9021606a801b01d2021406a867d00350216252800914d61d047a181030c8246fc48b81830b4e209c56a93bd0c3604dc04240e9855e03a4004812482a705940a942b182ca2b62092cf4307fa2b72074c2af0012040c9be80e915be137455540d580120ac421f82b105022e7c09280d5094a0ac403187d9122e2bbc585412585020ac45cf80d5056204941578bb0824b1d0409240d581aa0ac6308889d00122ada070c0e10b6a0ac215dc835123a4c3a158c5090aa644fc274839f012a1a5408f42afa2b6040a155c7852715083e9208f13041d0916256824485470d1433d42a1973e38e460a428b837a0892103c5670d9107165578abd25462a920ccc1891229))))) (q (q (q (ReplayFast.packedGroup 6 0x43c058822b0c9a123c39b81f116c6189c39580c102521cb2115c0b102360d4c91b420d8c422a220f8c6211f150786360924a807300e440b40b181d2028c04d835106a6078438180b083c30a0c16f824505420b3c13d830708e20b82058c02b014602c41a8835303c1007e17e82a105020b3c00f825883c31fa402182812015054e5a9806516d50236116808d01fb262c123408d811a08cc116928508250236046822d1316091c9268b6a811b08cc1168051011a08ac20987dd01fa262c253858306a62c8a07ec98b16e10236119822d13162d4c1df834d034a295c5994051810a334c12b8051000a18341f48cf6810b095c04285b919ca01443098004810b095c3249217177e021419b8b6500a20014119879b06ee2c0467b408584ae126c02880050cba07c467b405184ae01440169381010a02340a982ae811b023412b808500a200b49c082ae811b0144016808d0a5a33fa046c08519a6095c97a8bbf09320144016938116ca1edc3f080fc810b014415d802c80a301445df808504ae08341094085810a12dc1b88cf7004a07e4032405186e2021404684b7042e0f5402890e919fd014604281e119720fe41b8808d096e085c1ea8257175230d424c805083c30dc4042808d096e085c11183d4810b095c66981e1010a2d9432792852495021612b8cd303c2021467f88ff177e1974942924b0c3e44a491084a7120a32e4875819723821f5a0f0ccd303c24dbc5b241e184ae334c1758cb926ce33fc97a81e1177d0bae67b835b05d62efc1ff834085d7095c9b78b65250a4bf417587dd19fd0d0612b89b72571066e701819a85d7095c92681e19c0633da046c02d04ae11ac1758b650c9e2ea461a841100ca33dc046924b177e16e4672860302da376465c8601041e07845fe42eb896e00b40fc802505d6124c24c910f177d0bae20882570cba12dc23a84b9110e0d0410992ab177d0abe6698cb9055e00b46ec83d501f20092157ccb9055e377466940fd82c20dc412b864908de06c49dc88d121b62efc07e8cfe855f095c32483d5242e16e40ae82ae8577095c942842d03764934157d00f19c9054e12b92f5177e0f541a6835318d6152461a410381063bfa032c60d00ca0afc1a280050b6e4df40a982af151501960818065048e0eec17e4065820612dc15d83bb21d24714969898b263e2f2491b8bbf171a00b405e85a700c90aee08182bb1615040e30685e3096e085c15782eb0c9a43a4081852d02c205fc8d287790c4e177439b834126524e9c885856703bd0d163068a74868316e411042af85d60d0425b92370b720aba1a0c2eb042e12dc1a0802d08220d1411181a5246e1e2441985b909890d1625b937500090d069c08e3100090bae12382bf0aea0b16016802b064e12648e292d304ae4cf415842bb862a0abe3058b5c854300ac1934291931600b2147c49b1b9d08ae01587de844319cc915866c8427476c1d6861f0226485a106c8ff0f7d03f632386270bb603f499941f580561ccc3f28335202105de1b28177264907c615d93b083bb0d3412c41c180ae23e20cfc70b177d04c659192e116c9004e115801281b30a6c35140138262004c0cf91168027004c06880d906a6456c11081bd033e3c8c30e916b02563da408c802b069a1d2400483350e6636120cfc10b002712b4241820d04261874791822701fe004c0ab81aa82630884241845702620834109861d1e4603fc0e080e88263115c1a68355095a036410180df01a2067c098836b05d61a4c3458791052104c6256848303e2077479182270262004c233862322d5077625684830c3a18ac0fa916a82b30d9489081590b0212240ee4289883a0b3a135c0db04d50a0617e8247045e0b3a0e2c2af05020a8414785a5051101fe0ec807e81ef472412c4081895e1e3c04040858fba4d2a016c02d01ee2e7a034c2c5005a2e7c32f808521b500b61628069167e00b4116822f158a323c04292fc805b071401681c5191e01a41628341158a4d2c0124341858a0d049a58ca08683071464780690f362cfa0e2c3530389002600492048057002401540058012001219ec00909c5010e0048042866b00248ba433380122b42193c0091a0d0c8600485b0863300246594313801233a2183c0091a01090e004824285ff00245da42fd80122f1a17dc00919910b3e0048cda858b002465142bf80122bca15ec00915c50ac60048c3c855f00245ff42a180122de2147c00917cd0a260048bee8503002458b427b8012300a12fc00917e909660048c7484af002467d424780122dba122c009198108fe0048cf0847b0024677423b801228aa11bc00919c508d60048c94846300246304211801230aa034c009194601a4647864f132e08440e2c217069a311c3a082a080d307141188069194108c6004934b194501a60048231188e328c3278997182a11b40348ac50b0a10641a58be284630024651864f132e30540348257158901a61088231194201a41118c8484630024651864f046908460048ca30c9e08c45628211194208d632e80850cdd08461188ac50422088e98f815b04bd08461188ac50446305464282110922329c1ba91c5193908461188211158908c60048223182a328c3278233191e4a1425382310ce20d3432e8c47194203ec3a081750bbe0962118c009194608cc64784a722b632749428223182a) (ReplayFast.packedGroup 6 0x3eb203bc0350baa249c08a801d03e2043c395865d0196269430e80db1752003c1a88353246e123c152809506ce10ec0538704806b007406580db1752003c1a8834906a601dc08780b114da034c21d849d124e1cdc32e8269013202a426f8034815303fc053c0a9014d040e30f8fbe81ff1d2401a82a7083202bc80240b1803a0d4c058407786a6007406d8351001e01dc058c6490e6e189c0b4923680ef10ec0d440359fb63f642ca8f44803b16dc2dc82c10232046c06580db1752003c1a8835300ee00d40278f310b9a13cc32486830d7202c4334806d03260c5c22784870c7205ac00e85568163192409284df11a602c408140778b6e16e416081190236032c06d8ba9001e0d441a4835301fe442c27986490d021ae43618d83021219bc9a58627002e01dc2ed872508b6121c11583a4821313cc361864922160b04334806d021206a4324843b274a1f82084c5cd247a064c28040ff809e13640d490f3269610ec3f085612349032e00781f30cbe039408c81130b6e16e481e82250582032c258910b0c9200340d585c12696093494440e58cbe038e1a9822081b7003c00280d38b6e0d4c5b19236819f179c2f48fb2819711246e140b184ce137a03bc07709bd02a611c8152814f05945a9405382ca04b2024c2390cf1010e3818043201500d60d38285039606e474e40218d860a7200fc5230a4a3bea007c353001e0584074801f16c64dd200fc00f02be053c0b080e9003e075c01a815b06920d4c0108025007b01445a98c591762335c0f58645009100d614c91d08043003c00f81d702c203a4324835106920d4c926934b0cba170498585ff0b721bac219806d0f1a0f4c1ec81930e921f840ce86370069007e007816101d219240ad814f02be02c41a8834906a6079400f8025249a170430a819101ca06540cb85b70b720b8c14687030d4e3ae401e8bf70baa1c0c0b08331232200840db403d9ec20c5c2478051005a301c17983aa803f02c4007816101d207941a8834906a6007c97a83150426205c0aa879517e231647038cae803f003c0b080e906a60d241a880b103ca007c66f8b630c92008466585b9072600f439485d10dfa1b7c5f8874919ae1e14057827e807b152c2a685050053175405f4021891e1ec4324814f02be05842838703054a0cc4750807b01ca065c2bc81e903ee1dbc010401f81d21edc91b85b902261c0c3c98ccb005a2fc462c8bb123da105407d8f66801f02c40ef803d0c920d4c02986550c420d24007872b01fe007a007c03d0c921954007802906920d4c0674053807a192432a800f005202c41a4835301a6033c0ef403d801e00a4058835106920d4c268803d061a034c18181e703be06f4065801f149e189c315862d0bb612d4233838f086500f6007802901620d241a9803d062a16e452781e703be493408e862d0272216417180a707ae00d491b403d80a6003c23484d1005202c41a4835301d206ec0ef8427015200f49d485db0b8a033c00a872b01fe06ba067c1bd003d00f6015835301d21fa41a481bb084e0d4440b848701621dcc0c2803d027206f408e81c50a7a01da01ec015003a0b8c0d7831705321c3c01e40a981d2003c0dd84270162077c243802b00a613ac234802906920d4c0ae85c101ca176c0fb82e3030a0e3c18b84b5021100f601e80ba80a713449bf85d90c4e18bc0078a4f06a600a4058834900a6044c395828b003d014e125811c805302c41a4800d0016036c276826b01d219242dc8178801f02c41a8834906a604cc071800b01b6033c0f381df0052003c3d8848f0e061d240be805309e202a412b828d08661bd43ca91a509fe0da4378866a84af0f6c0cb83df09fe1bc404940a9891e1c8c34e40938152024a0becd6314da0c0421985d907a20f5c3a94179a42e1fba014c5b702f9003e05881e70266038c1a8800f1ac605e2007c35106a604cc071800b019e02c40f381df0f261c0c007817301b6134401484ff0ace109c1ed83df004a47b412b8eed1d163a6477e85e703f62d3a12bc51920e23cac81f8f9303f60a6c5874109861e1ab2014c7030cba17040cb843300da121c0c983170e2a1c3c9449191005214bc28c8e3e801f033c1a987930162033c09980e301b6002c00684d106a20d241a98109023a16dc007825702f329b40bc85d90eb24a7a12bc1df03ce014c12b85db0576452c15742bb832e10ca157c567004a0f6c4e88bf084af17042e585670e0608ae1ef87a2801f002c0ef81e7001e109c31d81ae8327118417240cf8056033a099c6530c92033a071c22b0266033e074837101620d441a4835303ce077c21387030fd2010c40b8eff20163e540678d6300ee09ea067c2ed0ab2038c0678f34826702c40f381330c4e176c2ec86c309e616dc07189db0ac219ca099d329076e02c41a887370e06044c08c932903be08ac26883530c5e18cc09985c30b821cac7508027037a064c03c82af090e095a157c0b103be04cc39b8119022618bc39580270326079c1a883530865095e03681e707ee358c12b8317266e46dc198817313a22fcc5ba8beb17ca14ec5884257a2161c3c198879102e6274401788f317e508ae058835106920d4c015870303ce077c5b187490e5e189c31781330b86170439b8ea10232044c3958027032601e43ca84330de219ac8d240b18122026c051811b022a)) (q (ReplayFast.packedGroup 6 0x4c3c48f87ff015605cc6cf40ab896e1e4a054cb5d04722b92053c49907dd0276314866e81332eb41168b4e812b4d2c01a408996b22ea4614404382e600d63ca92fb005d00c686e8009811200b401a82bf00860024167823901f90026018824506aa09ec1a68009242a0ce412c4043808600d415f8031048a102c0188245012a0c1c04c82fd141225341aa936104b209ec13c87651f95026601a82bf00624f2c12240958062178c19e40438542010c167403581d200c41228035085a0b3c24a82a1012a091c23e83f7263502560448290808700c41f88244806b00d40ee80430062091404a830710c2245c48380350542128416d847b06ea01448ad824703d6374c3f986f30ebe0d64016847f25ed00d61508095060e00c4122878b09420b3c238932f122e246c48f88630ffe00d412c80010562063416d8375025e00b40428bed048e07ac3f9800923f900d6000802b012a0c1c01882450f160b3c9978917120e0a8404c8247277e1f94158833501660bf443b80351d4208f41a584f704f610048434099806209143c5932f122e241c1a480a7056102560188245012a096404c82cf013a0d2415891bb014f0a849a091c5010902761678d3b05fa00c41228219048d02660ee8095812a03b48ed80fb05f90256149804380020ac2018c02b0062010c04a82cf01320bf41408233057e05641624099859e010c9a1830700ca07e411c82bf0506010c167802526860a02021c0e9012a026412381590085026604c82cf05420d9404a80a905fa1264053809d2356206c0b6877f24f611243e788ee81530a0c021c043057d0276150891721d60272021c02b0085029e150883121de02763e79259090e0ac204cc34d04b211fc1b282a1012a026417e801309a6091a04cc00105620a8421e82c7048e241c8ad934100a1025604e82bf012a026415f809d884e03a204cc099059e00ac17e8233008603a204cc42301d1010e1938031059e11c43f482891fca1094021809505fa16149c78307110e138487781f5069203da04ad3430c1a0c1a044c37101d101fe048807e81071a149fb40778c9a00aa02ec05117a21c74603405380a60cb202dc6d52581014e2bc804f21e500e611a8767047d00de3c38318806b15040838877013a06f2018c0e90fbe0efa00fcab7113a2a2a00ecf3716f5005e7ba82a91ec9003e007852b0a521444776400f879214bc28c90b480030d241a980010056003c00487490fca405a007c00101d2121c0078353002e0a8c00282cf04660bf200bc001001e0d4c00e8017057d0076000835300560d2400487490fca39fc0f980e9090e003c1a882ed1c6239344cb80df260605440b1825508c61874055869b066600e47048f69212a420408e8f0b21860e741cc85bb21be419428386b105360b2a00bc2cf0472091a000c01d003e0d4c1a48ba901b6000400b8063015e1074260888721de4ec49268272803b0d4c1a483511752036c00e8001002e046c08c85b70b721c0c45686cd27aa014445789d101060c2c7558e890aca3ac200fc35306920d440078ba901b6000400b80e50236044c2dc903d115a1c0c05784b10872107406a4017a5c608e40574001803a0004314803700a2036c000865d0cbe00d400f83490e92005c800855d0abe40341888f1e802f036c000865d0cbe00d4018801f0c5a18ac1a48749001e046478f80d30162159400b83d1201a0f5c18240378b6e03ca01ac3531752029a018c01f0002197c1a4874901b62ea41a982ed00a601da00fc0010cba18a41a48749003a036c7f681cf1dca046c08a810f21523db4395801f21ca1654850401f812a071c0df803680030d243a4801d01b6000400f80312152046c01a4031803e00041a48749003a036c0188035839e3b92018c01f00020d243a4801d01b62ea41a88353149e00c401a90a10a261c0c85640379f2204ac7d740359e7e14a4856401f803e046c071401f80020d243a480db17520d441a9801f006a141c28f85210e063bea01aca4f0061007e1a480db0e92000400f81cf1ded007e00083490e92036c5d4835106a616e400f803196ba08e4665401f8e06007a000c3490e92007406d8fed006a02640009001023602c2000cfdf1b660d441a482ed006e3acc29080311fa64f5440b807907c20f948da8ff90002490c02e82cd1f8900c601882ed00b60a7c04482cd100a3f148b1830906163c7c29a900c813300d400e83490e923fb406d800f06a20d4c1768099200202a401bc115021e00da054c3490e920d4c1a8800f01b6007401a8099200236d46d98fed1d6610ec21c92b507a20f5c7e982b524fa016c7e280d91e3d02663a4811b0b723acc0e58f85087610e4381839d045501de08d8115021e400401bcf1f1e9a00dc2af80ad019a203c44c8ab1200a3cfc17a403586921d2406d80e30236034a00ec353003a088401a804f003a032c06d8ba9001e0d241a9862b0c5a19743a4807701320fdc1c680ff0152034c0318273094e11748778887098202ba069ceb303863e7a054c0a901a503fe007801701560f5c3cb40d3839e06fc751409980ee0d243a4865d006a007406580db17520d4c06980990162018c13981751d3a074c7cd40d3809e003c00b80ab247a175408e848706ca0c241d240b19fbe074c7594099813202a60318233015d02660e8809880ef034c03b4099837e) (q (ReplayFast.packedGroup 6 0x182c00940d98a36004a06ac5190025034e28b8012819f143c00940cd8a1a004a065c50b002502e6297801281671bdc0094071819e01c2056c427038102ae2138176815312dc01240618ca605fa02dc06100b501de03b81c8813f01dc9d2409584920972045cb6b1cd23412044c00106ad019e0818066810b16e4081924680e33ec42f590ba80d31c4431c405f85920012021c1e703520012020c0130bf6453419840398a3a15340094037883e10745f840358af21f042fb4021a2160084279403389ee004a007c54b001e004a015c3310025006630980138066332c009802b19d61834572401387d2004c01582bd02e625341189343095a19849f4816d196a00dc90a891906aa21cc04f825e802700241f48019006a004c5ae8039003239a4015813d15c90066004801909de33ca01ac0090032004c5ae90dd006a00b467588ad0fa60d94211847f1c190066020801900121f742db867280332edc1a680190112022c62e4041808200e40098b5d00be162c574864519ce00241e7804280bf017c5db800919320d3462180fb00262d7497487850412324a02fcbb700be0efc0098b5d087a00243ee807100d2339a038c0090fba00e40098b5d11b60004617406980121f740158ae70e120f3c676405f976e00e4004802b00262d7465a8069026e39a403887dd00bd01c604a800880d300d45db8cb5001200ac0098b5d21e61de4104805fa7962b9a01cc34d007200243ee82528073017c0348bb7008200e441290ef104e00240098b5d099208240388c9280d3017c0208039104e32640388bb880bf017c004924d001220948758ceb1c3a4374631405fa50a0022020c02b15c900e600480410072017c41290eb005613bc034808526562b82042c041001200e402f802b09de01a441290ef099233aa034ca830c1a2eca02fc02b15ce010e3068cec808320b4488800900262d7402087dd225233ca020d34b001100e64168911002644a45ae402b847a00ac9a5823d0056004c5ae8039008612a42148e9f25ea4d9c24081731fca1054020835517f101061b887671336406c82f929f05660db201cc02b008205cc01c8c968087010c020c23d00564ee201cc3bf006900ae01c87dd005500e6679803911fe33ac02f8cb500262d7423e86470012197c2508e7d008201a46168c97085a12b42e7834f0e0602e2034c5832652339201cccf300be05cc01a87df176e004c01c405f80be02143ee92f502e602a40348353185d01a60b9806906a62e12034c01316ba10f4516819b00d102a6009825116b9021602f823700262d740008211005608fc409817311fe0c4c9a0890521d638741a6823080bf017c042934302e60bfc059823b00262d7421e819b0469021602f831300262d740428173031e00ac11f834d076608c40868234810b017c059808505fe063c1d9800101cd02160098b5d087a380c11a405f8852192c3ee85b725ea492c1a68ceb172605cc3c2930f005e245c041914d0e9a021402f8bb8810b241c0098b5d1ba622b470c8fde802700cc04281730026332a042c033199600240098ba9176e30b4045937080e34f2c1638cb4808f464c5ab403984122d72019c033008e2eda019c039001200cc25b90dd268622b43a48cb504e22b942018fdf086a36dc0b1846f16b900e600480390b6e00cc0238bb700e2001497a803480e318346754047801200e42db8019010900e6004803919e6011c572860d26a1011e004864d249633ac0198035229e14b40164039801212dc3db9236806700240b9803900662d7423784b70426009467581610df64cfc5fb4039815200ce0b98009006612440238cb5131601c2019c173006605ec65a403381561e1c20283af02e612dc3f18033057a08e45ae898b086a00e47b14033806612dc07c83bb004900ce25b87e30f0e10141d780f900661e5414a825e815702ac0b9407180562ea433f8c97185a01c46314019803202260008c2c803302240668889094e085c0b9802b047e4d04409890b16ba21ac00c8a3f05f5006632a802b131645ac9b78355046a00e409b82bd0032097a044c0cd111220c448b821702e602245ae88db105a24449a0821702e646ac0b684a726561f5c3bf83b919da02b466384d5014a317c1a58bf2815b085c0b991c9015902260668088814f19749554089842e05cc41891ab02da245c253898b0196022438e858308f64d0405387d7121a1dfc42e83b9198e0d347d585bd18bd02264448831042e05cc64c920f23920222066c559042e05cc413890711b62d749a080cd21de221c069898b21d200145ad8709199600ac10b8173113a02b2069c23f10b6085c0b9898b193211cc9078ccd01123eac05e8355028a2fe2066c907268233cc10b8173104e236c5ae80cb842e05cc8d5816d0056262c874802d15ca105c23984c919d619741dc836f0efe0a3c66540b3805608fa056c34d0fba4d2c62f408998ca0d34666403388360a5c25b849b016633b41898a2508e2032c25e888721d619240668bb3006648545ae8089196a2ea44c582231926083c21d9146806711c424d84bd110e43ac9ae90ef1a2e180c4448907104e39a432393bf1ba644dc1a386a90ec200cc0a184cf02e205bc05687830e0e1642066c31321ba3d0c62f40cb816633b423883130936106c0b990dd1be6317a059c41b0166259c11f40b38936) (ReplayFast.packedGroup 6 0xadc13080b080df00440008c2502820142032c46f08da2c8a024c0491d5d017e7f880131d6d007e008801f005f00140048a7526fa2b742db864b0fc2019499d8af0803f007c0008aa8803f2b7400f822f151600c455b80090cbe11bc0f5849b05b63d0c3a08293122e246c48f80ed0fe6218c3ff90f5065247bc25883b115a5007e00f805f15ba00c455b8001030d007e0008aa900de2a2c017805f15ba002400f8077110e43bc87591ab03fe4cba03bc05f15ba1264052920f0f8d01be5698a8b00be2b74002821907e229d49be8af4805f2bc402f8add0012001401785b32662245c4138a4f06360192017caf1006601bc3c28ffd25ce00ba037caf100be2b745458499000a453c998801f00de1f84016891f050e06cc3ff8a9d014a2aa202fc07700be2bc400480050cbe49143c2802f257221b482880331ff21d040188ab680ef2a2c02f8af10f0a38540b3405f8012197400284f900121974002864b00be2a2c0f992b926860374569806d0f0e00bc0c085f510da03f4963866c80bf002402f8a750fba082457a4075840a04fc2e4406b802602e479440679dfa037c77340579dca037c77d404981be3aaa01fceff01a63bca01bc02f0f4e219a00ec01d1d563abc0668eac806b034c06590ae803b00747f580cf1fe9007606c80e31fcd005e004864f0cbe0464089863480230004008801d002e310200ec011002e00d400e8bc8806b002401f80b712f500762a4803e802f00243ee92fc8023005c00880510f4200fa00bc03f00020024252801100a2190c9428649249a30e49878917120e4544016898b01fe1eec3af921702061d140b08066802300dc004864b250a492c01f8355069a1d2400b80110e0603ec3a08bc301d21e1401990d325ce42e2008c037069a0d5400b801d01da002432592850022492c0d88559007e12dc0008971014617b426681f103ca090401a8049102e03cc04782db01ca22e441e87af0485005e01b80090c964a14008924b007e0d541a6800100d601dc00b8075014607942f6824100ad01d6381874901661d047b940178c9601fc266842d041a25c474880750e06005a03bc10f06aa002432592850022492c0f187030aee003a02bc293009100de004864b250a485a008c009007e000401b897b01da00441498aa8802300041a68355007e00244bd80ed0f6a01ac3a484cd021e07cc942801105b20b6c02b8f430656107c19c82771c46032460d82d32575004601f8009002225ea035cbd1115e0ed201bd15b00124a1401f8001006e019c16d87af249a2f0a01bd15b007e000403382db0c1a00dc545406795522e34591822d1139015e18e831f0655012661c8b8d14ae306a023d3b3023900fe1a68009007e1f7463c8001181611ec942924d18e201245cc84a70b0601448ad80468093060c00440479666191c9268c710f0a2e64023881b00d61c5448b875f104e019a023cc7117322ccc9ef932a807f4bf400440378f0a156a01ac3871eae00fc8b34007808e0d341a580090002014401a8c41184a2c8c2378006806b011c028800906ca12bc1a6803106960004024846d000e2f245b8822f1eb6221c01a810715e900d6877822f093211740538d04800f16dc1b28031024e015c0038b1902a62c2c53a84190466180c01a828e800f001c01b405789161ec432585b706ca109c0558057015a239c1c385870b121f041064037824e0d9454e8a8b08364b24117814315e2180c01ac0352259001e11c80370982221c87790eb000d00d60b6877f0e721a3c29c85a2800f08e409387b106ca469438a872100ee2dec3cd8007178619742e08123006901de8d5881b02da1dfc34780928093002402380510b6e0d340188cdf16a62ec42968add045a1c249268cd6808f0d941a68031069600042ac80c50092337c5f88b5317621ec42458047011a0014213805704f9011e253848b0f620d9446d882521de43ac10d821d10364cac9ae816d01da1dfc66b8739008d0126000834b00620d34062849b00922f245b8822f2599012624587b1093611b42ac8365069a00c41a580491632054c58580a50836221c875881b26ba1dfc39c8697000a08cc197860301da05b4023c081008e118431b80070e2a1c4c03b40498ab2031c024852d000903165e88c25171a2c8c0f68499045e191423786791eb6106c06288870c06110409080e0820f109c6d440ff88fa11ec59140f39aee42fc921407f801201fc26683ec80ff01fc051800903b6046c08180f3008901fe03f80a30e0501fe07f80a300fe439407ec0fd1fea032c7f540fd81a6037c7f340e7820e2c62022c0450c920eda03fc1d900fe039c07980a3013603f407f80a9022f0004381810d1eb2439466b8071010613cc08b8c2517e2049612d802c822f40fc06590388223335c0168bb11aca32ba086c153020f041c11780e881fb046c0518009013603cc0ed810301f904263ca815505f2041e0598bf081ff0764051800902361974081837f03c10276310809c81fb19243bd40f7842a0992079c009012207640ed93290c4e16dc91b802304024c8448a8432804716dc33993290c4e192c01187c10bb503a60598b7a80ff00240ed864f0986112c54c811701a2040c03f40e7801207640ed865f044e114c8e8809b02220a64081813481cb141c19040138a4a004a071c5270025037e291801281b7)))) (q (q (ReplayFast.packedGroup 6 0xa41118001004e045401c804b01d602d400793b3021600bc2578fe125860d0a014c011011200240f88103004e088c00b80110052047413280a30136024427380450066062405484ff022e03f2014c027021e00e400781050202043c0048001249a07bc094836302920852013c2230052009c00093b3022a042c0088009011212bc381803707264c4a01bc7030a661ae4025874b2526354407540278022002401480890e06028c08e8101020a0e4c01b81ef004d00de008802901121c0c051811d020a13b49894029a0f60022012c01d0006001401280910236045408780090002040c0f8802909ce16a40cc4029884e0d9405d826508aa11346bf81d511e100960028003084e441200ec003003a0014050842b220900760028003003a10ac05080090022025c1b9826f0086009422c820302ae3b04013844d246e044c05d87e101390076050842b04de0d2c00b8011036a00f2001c0050006007408c931e803b001400180090ce600440a54003803a000c19180088007002400e865d00060fdc00b8011000200a4326924b21ee046c08c8113006e0a5c1a582d105860ae435587490076010402380af00c6015c029803f1d5d015e7a5822f25c5014e029805b10a200fc92b85731e39014e01f8fd0808f3ccc77d90571ee615cc402919b0b82098c02390cc8083010405c8eb31d8e3a342e080471e020bdc59181fb1d361ea42ea8f06808f1f047b040418d5602bc03180650976221c01f92aa80771aac01d80b90092015c0578063007f08bc03e403b807601247478efb1da20c940578063045e2cca01dc06b002642b48378f6b00b647e42b94037803a0014014800300221bd4219403180f202345874029803a00cc004801d00060fdc00280170022000408d873300520b4421786ff006e01bc0cf81310062126425c8887111243bc413803f026e00ec0ef403f929e014201dc16d043500de04080350b8200dc0ca91910d0206dc02940378cba077c2ff8747055900d602380d301723bba014c01100120004399811b003a005c3818035005200c4040838700b2039c3f080768063005c0008030805300a430f8086806b1f84381873321ee187c014803513a201748084035870e017a014c65d102a00ec6a7401d8006001400b8011000200dc020811b00ce0074399803506c61c0c039806f00521f8401f80d51ff901ce38180170022011c0868eb101b23fda01ac00100821ccc033811b002e0044219870301020174037802901fa140c7508ebb13a100760028003006e019c004804102360fdc00b8011000201cc03f807b00ca1c0c3ca801d006a0aac11792c90ad501fe219848b040e008203dc0010022001400180370082046c033807300f500d601a90bb1de2038c851407b802e0044381879502aa007401a810d217501ce75084fd03be1b7403f843280cf010408d801106960b4421780a900e640b4973836302aa02bc0338013216501ce1a5811b0022023a023cef901aa42da020c00100820284168800f09fe15dc02340378006001401b80090b7201060048103002210cc0309236806f000c1fb8005085e02a400b80110221000e0048005002e000400180a1008200dc2dc90e303ca01ec09585670a8e06bc2ea801500e602143e640378082001400180a1006e01ee00b81e5008601ec07a4037800a000c0508041069600dc88280110152023e3a4804c806f001400180a1006d006e66b8bb1195e316400d802c809b1e5405781551e1203548604041800a000c050834b0012000432e81e500860654047864d249616e402688790e8e0ab4020404d867e4a948c882d70d021b740269377013e09d2047c00926961a84001408181023b8c06f8ef88103004c05c90aa80fb01942b481a480f3020458c400d889a450c1a14003800a000c00680790022046c91b800880f3028c38180110112024404d811b022a043c00480170c9a454c08181f104ca13fc2738045021202a40a6877a808b04a402240778e660174868400d800a000c03b8795001901de002803782b6010a006c00903ca005c021812b035e01e403d80730002051c08e85b9001900c603780298062067a006c70300860004014800d04160e8405f40298052010a006c703002201f488280a88007002400280170022000432e8089011e082c01985b902360464089870303ca06540c58003001a0b9c07b862f013a155401d80771d720d0c22484ab1d82008402080371631000e0ca8003008501063a385f50bf20102019c0110065023e0088005011200248279105021e045408d84e703e2099201bc703006e02365f88081845e2dea03bc33b0d9e06843a1403387260022018c22f0261005e00480332686020400b803100220144322808d000a493418a934b0b82046c08987490fc208a40608779005a01dc17780ae811b03e4019c009062a002432f80310022023408991d121ea3a8425881cd0f2a023c0198cd6811f0234004865f022643d425881cd0f2a4744750808100a200c43a48119002e07e40008065011e031c78b8f390b363cb2047cc3912da306a046c2d5001102061ee800880671d240578033218100be0088088802f00040178017164500be04080090062004400b8b3316a6129423681532686084c0d2802f081612ec44392e31001005e00480172045020618a800880ff0e7404f4077886a) (ReplayFast.packedGroup 4 0x441108003001216e400c400b883a000a002c60d0007007c0018005001216dc3398103002201843f040058022002400185b7000a07c408186730c96035c91b4005801216dc325924b00224714054800523ae3cf4005834b05a21d240f2816d001a0904026400d8022002405785b7002e000408e80ed001a380410f400d97220ed45c1400b8e06001600485b70ce6004400280a1021e0454048808908a204a401187e0800b002432585b7249647140548011001e49ac750857703ca0014044802f086500160078ea103ca005c008834b0856006a001c017002200040048005000600740128223004e00a42dc811b0226022400980a90016003400a926b005d0056015910b00690036000826d0022022400b800900de0034281802b09e61b0c04187a3017e043401883db00e2005482c8c2104b6322a006c4af005e00ac279800d004100be973902d1d422d5a005c00b09fe00ac480802f01b63082017c02d17e202cc12d903f01aa3b0a00ac0db0f3e3084092905a8027065c0ef80130016013c015926b2322244c3c78b568027065c0ef8f13095e00bc015926b032e0794036865d0c924d2c2e0857924d21e3c1e987e123221f0c00a806903fa00c46d18013009100be0cb84af09e61a0c9a593d9240649ac3f08343089a0082014c009249a)) (q (ReplayFast.packedGroup 3 0x3400280011872003c0018017001a001400582331785002e007800b131600b4007849b003207b400784c1111221a444390eb21de00044c5801b035a000c147832f23564d74127816f02e21b4400e89650e0e1c6c00f86d706be164c0788767012a172409f82e8803f111416e82f1070601d41c0401d801a0014682401b9316003c0068005000606c400b80110002454c81380bd01a2002c08f805518722f0c016846d04660a3c197801b0c0644b43c08783180205bc1a58c71018603bc39e809480370a5c12d843b1e3500660068005002e2f0a00ac099046608e4583401380061074007c0050022335c006c0090cba) (q (ReplayFast.packedGroup 2 0x43bc4138b6b178607ac8d5816f000e3414045864702760382003c7b70012004c00b8003000a0034008800b002a003c24d801916d622dc02885b70002019425c888721de2f0c8d5816d231e03b48e58cbd21d606c40a1935d0efe1ce41398b570696001c0d1859b258610ec8414019800a00040068c388017) (ReplayFast.packedGroup 0 0x800f0016019400b8003000a003400880150936004c25c88871112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33509 : (runProg 6 (evenMask 217) (s33509,get4 s33509 0) p33509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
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
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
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
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h39 h44 h56 h60 h63 h64 h72 h80 h88 h103 h106 h108 h120 h124 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s33509 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,(R Z7464 u80 80),(R u1 Z3 1)⟩,⟨Z688,Z4471,Z688,Z688⟩,⟨Z1418,(R (R Z5404 u56 56) u120 120),Z1418,Z1418⟩,⟨(R Z2239 u108 108),Z6438,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z141,Z3595,(R Z7629 u64 64),Z141⟩,⟨Z959,Z4926,Z959,Z959⟩,⟨(R u93 Z1528 93),Z5592,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),Z6704,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3866,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u88 Z1122 88),Z5062,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1814 u103 103),(R (R Z5853 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2678 u124 124),Z6874,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z534,(R (R Z4176 u56 56) u120 120),Z534,Z534⟩,⟨Z1328,Z5210,Z1328,Z1328⟩,⟨Z1967,Z6238,Z1967,Z1967⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7191 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3424,Z7492,(R u65 Z30 65)⟩,⟨Z767,Z4547,Z767,Z767⟩,⟨Z1434,Z5458,Z1434,Z1434⟩,⟨(R u109 Z2315 109),Z6518,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u72 Z184 72),Z3642,Z7737,(R u72 Z184 72)⟩,⟨Z998,Z4953,Z998,Z998⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5639 u56 56) u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2523 49),Z6770,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3959 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1165,Z5097,Z1165,Z1165⟩,⟨Z1831,Z5986,Z1831,Z1831⟩,⟨Z2768,(R Z6944 u80 80),Z2768,Z2768⟩⟩,⟨⟨Z556,Z4231,Z556,Z556⟩,⟨Z1353,Z5249,Z1353,Z1353⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6308 u80 80),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u60 Z3056 60),(R Z7305 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,Z7534,(R u65 Z63 65)⟩,⟨(R Z799 u8 8),(R (R Z4606 u56 56) u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u29 Z1473 29),(R (R Z5504 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),Z6580,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z256,Z3719,Z7792,Z256⟩,⟨Z1024,Z4985,Z1024,Z1024⟩,⟨(R (R Z1631 u24 24) u64 64),(R (R Z5698 u56 56) u120 120),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2555 113),Z6798,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z476,Z4098,Z476,Z476⟩,⟨Z1191,Z5127,Z1191,Z1191⟩,⟨Z1860,Z6022,Z1860,Z1860⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z7068 u80 80),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z573,(R (R Z4300 u56 56) u120 120),Z573,Z573⟩,⟨Z1377,Z5298,Z1377,Z1377⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6348 u64 64) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3195,(R Z7403 u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3538,(R Z7560 u64 64),(R u1 Z100 1)⟩,⟨Z904,Z4905,Z904,Z904⟩,⟨(R u93 Z1496 93),Z5546,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),Z6660,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u72 Z288 72),Z3767,(R Z7851 u64 64),(R u72 Z288 72)⟩,⟨(R u93 Z1070 93),Z5015,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1712,Z5755,Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z6842,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u106 Z501 106),Z4142,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u29 Z1266 29),Z5159,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1939,Z6118,Z1939,Z1939⟩,⟨(R u60 Z2947 60),Z7092,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4379,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1400,Z5347,Z1400,Z1400⟩,⟨(R (R u106 Z2188 106) u108 108),Z6388,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7441 u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R Z7477 u80 80),(R u1 Z18 1)⟩,⟨Z695,Z4496,Z695,Z695⟩,⟨(R u60 Z1422 60),Z5425,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u44 Z2249 44),(R Z6446 u64 64),(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨(R Z164 u8 8),Z3615,(R Z7711 u64 64),(R Z164 u8 8)⟩,⟨Z979,Z4932,Z979,Z979⟩,⟨(R u93 Z1532 93),Z5598,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),(R Z6716 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3875,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u88 Z1133 88),Z5068,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1819,Z5954,Z1819,Z1819⟩,⟨(R u113 Z2708 113),Z6879,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z541,Z4195,Z541,Z541⟩,⟨Z1333,Z5216,Z1333,Z1333⟩,⟨Z1973,Z6254,Z1973,Z1973⟩,⟨(R u60 Z3009 60),(R (R Z7201 u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z35,Z3455,(R Z7500 u64 64),Z35⟩,⟨(R Z774 u80 80),Z4568,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1445,Z5467,Z1445,Z1445⟩,⟨(R u109 Z2319 109),(R Z6530 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z191,Z3649,Z7744,Z191⟩,⟨Z1005,(R (R Z4962 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u93 Z1580 93),Z5653,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2527 49),(R Z6782 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z429,Z4055,Z429,Z429⟩,⟨(R Z1170 u24 24),Z5103,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 Z1835 44),Z5994,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2778,Z6995,Z2778,Z2778⟩⟩,⟨⟨Z561,(R (R Z4238 u56 56) u120 120),Z561,Z561⟩,⟨Z1357,Z5258,Z1357,Z1357⟩,⟨(R u39 Z2031 39),(R Z6318 u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z7312,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,Z7540,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4679 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1484 93),Z5521,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6596,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3735,Z7810,(R Z268 u8 8)⟩,⟨Z1029,Z4991,Z1029,Z1029⟩,⟨(R u88 Z1643 88),Z5712,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2575,(R Z6805 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4106 u56 56) u120 120),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5136,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R Z1868 u108 108),Z6030,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7074 u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z579,Z4331,Z579,Z579⟩,⟨Z1383,(R (R Z5308 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u109 Z2122 109),Z6360,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3205,(R (R Z7410 u64 64) u80 80),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3564,Z7582,(R u1 Z104 1)⟩,⟨Z920,Z4909,Z920,Z920⟩,⟨Z1500,Z5554,Z1500,Z1500⟩,⟨Z2469,(R Z6670 u64 64),Z2469,Z2469⟩⟩,⟨⟨Z293,Z3793,Z293,Z293⟩,⟨(R u93 Z1083 93),Z5024,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 Z1749 106),Z5774,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2614 113),(R Z6847 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4151,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1287 93),Z5178,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1946,Z6146,Z1946,Z1946⟩,⟨(R u60 Z2961 60),(R Z7127 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z618,(R (R Z4405 u56 56) u120 120),Z618,Z618⟩,⟨Z1406,(R (R Z5359 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u44 Z2198 44),(R Z6400 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7445 u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,(R (R Z7482 u64 64) u80 80),(R u65 Z22 65)⟩,⟨(R Z720 u80 80),Z4520,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u60 Z1426 60),Z5437,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6498,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩⟩,⟨⟨(R u72 Z172 72),Z3619,(R Z7726 u64 64),(R u72 Z172 72)⟩,⟨Z985,Z4939,Z985,Z985⟩,⟨(R u93 Z1536 93),Z5606,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2514 113),(R Z6747 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3879,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u88 Z1137 88),Z5078,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u44 Z1823 44),Z5964,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2726 113),Z6895,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z545,Z4207,Z545,Z545⟩,⟨Z1341,Z5224,Z1341,Z1341⟩,⟨(R u39 Z1981 39),Z6274,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7253,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,Z7518,(R u1 Z39 1)⟩,⟨Z781,(R (R Z4575 u56 56) u120 120),Z781,Z781⟩,⟨Z1460,Z5475,Z1460,Z1460⟩,⟨(R u109 Z2323 109),Z6540,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3675,Z7761,(R u1 Z206 1)⟩,⟨Z1013,Z4969,Z1013,Z1013⟩,⟨(R u93 Z1591 93),Z5666,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),(R Z6788 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4065,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 Z1175 88),Z5109,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1845,Z6006,Z1845,Z1845⟩,⟨(R Z2783 u120 120),Z7022,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z565,Z4247,Z565,Z565⟩,⟨Z1362,(R (R Z5264 u56 56) u120 120),Z1362,Z1362⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6333 u80 80),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7364,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,Z7544,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4693 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1488 93),Z5530,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6610,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨(R u72 Z275 72),Z3741,(R Z7836 u64 64),(R u72 Z275 72)⟩,⟨(R u88 Z1033 88),Z4997,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5720,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),Z6812,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z491,Z4115,Z491,Z491⟩,⟨(R u88 (R u72 Z1239 72) 88),Z5143,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u109 Z1905 109),Z6078,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2895 49),(R (R Z7081 u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u44 Z584 44),Z4350,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1389,(R (R Z5323 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u106 Z2180 106),Z6368,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3209,(R Z7417 u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,Z7599,(R u65 Z118 65)⟩,⟨Z932,Z4915,Z932,Z932⟩,⟨(R u29 Z1504 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2485 u80 80),Z6678,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u39 Z315 39),Z3800,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1102,(R (R Z5043 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u106 Z1758 106),Z5781,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2626,Z6854,Z2626,Z2626⟩⟩,⟨⟨Z517,Z4156,Z517,Z517⟩,⟨Z1307,(R (R Z5188 u56 56) u120 120),Z1307,Z1307⟩,⟨Z1950,(R Z6174 u80 80),Z1950,Z1950⟩,⟨Z2979,Z7158,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4446,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1410,(R (R Z5369 u56 56) u120 120),Z1410,Z1410⟩,⟨Z2209,Z6412,Z2209,Z2209⟩,⟨Z3320,(R (R Z7452 u64 64) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,(R Z7486 u80 80),(R u65 Z26 65)⟩,⟨Z729,Z4536,Z729,Z729⟩,⟨Z1430,Z5448,Z1430,Z1430⟩,⟨(R u45 Z2301 45),Z6510,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z177,Z3635,(R Z7731 u64 64),Z177⟩,⟨Z991,Z4946,Z991,Z991⟩,⟨(R u29 Z1556 29),Z5615,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2518 113),Z6758,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3883,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1148,(R (R Z5084 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u44 Z1827 44),Z5974,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2751,(R Z6900 u64 64),Z2751,Z2751⟩⟩,⟨⟨Z550,Z4215,Z550,Z550⟩,⟨Z1347,(R (R Z5231 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u39 Z1993 39),(R Z6292 u64 64),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7286 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3470,Z7525,(R u1 Z43 1)⟩,⟨Z789,Z4598,Z789,Z789⟩,⟨(R Z1464 u124 124),(R (R Z5495 u56 56) u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2328 109),Z6564,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3692,Z7783,(R u65 Z233 65)⟩,⟨(R u88 Z1020 88),Z4977,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1627 u24 24),(R (R Z5676 u56 56) u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2551 113),Z6793,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z465,Z4079,Z465,Z465⟩,⟨(R u88 Z1182 88),Z5118,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1851,Z6014,Z1851,Z1851⟩,⟨Z2787,Z7032,Z2787,Z2787⟩⟩,⟨⟨(R u44 Z569 44),Z4280,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1370,Z5275,Z1370,Z1370⟩,⟨(R u72 Z2074 72),(R Z6341 u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7394 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3527,Z7554,(R u1 Z90 1)⟩,⟨Z883,(R (R Z4714 u56 56) u120 120),Z883,Z883⟩,⟨(R u93 Z1492 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2364 109),(R Z6628 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u72 Z284 72),Z3762,(R Z7845 u64 64),(R u72 Z284 72)⟩,⟨Z1042,Z5006,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5741,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),Z6833,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z497,Z4126,Z497,Z497⟩,⟨Z1254,Z5151,Z1254,Z1254⟩,⟨Z1924,Z6088,Z1924,Z1924⟩,⟨(R u113 Z2927 113),Z7086,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z599,(R (R Z4355 u56 56) u120 120),Z599,Z599⟩,⟨Z1393,Z5338,Z1393,Z1393⟩,⟨(R (R u106 Z2184 106) u108 108),Z6378,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7435 u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,Z7623,(R u65 Z128 65)⟩,⟨Z941,Z4921,Z941,Z941⟩,⟨(R u29 Z1508 29),(R (R Z5582 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2493 49),(R Z6685 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u39 Z319 39),Z3830,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R Z1116 u24 24),Z5058,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1789,Z5805,Z1789,Z1789⟩,⟨(R Z2651 u56 56),Z6869,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z524,Z4170,Z524,Z524⟩,⟨Z1321,Z5203,Z1321,Z1321⟩,⟨Z1960,Z6210,Z1960,Z1960⟩,⟨(R u106 Z2991 106),Z7165,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z671,(R (R Z4454 u56 56) u120 120),Z671,Z671⟩,⟨Z1414,Z5380,Z1414,Z1414⟩,⟨Z2235,Z6426,Z2235,Z2235⟩,⟨Z3328,(R Z7457 u80 80),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R Z7466 u80 80),(R u1 Z5 1)⟩,⟨Z689,Z4475,Z689,Z689⟩,⟨Z1419,(R (R Z5408 u56 56) u120 120),Z1419,Z1419⟩,⟨(R Z2240 u108 108),Z6440,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z161,Z3596,Z7697,Z161⟩,⟨Z960,Z4927,Z960,Z960⟩,⟨(R u93 Z1529 93),Z5593,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),(R Z6708 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3868,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u88 Z1124 88),Z5063,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1815,Z5855,Z1815,Z1815⟩,⟨(R (R Z2679 u120 120) u124 124),Z6876,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z536,Z4182,Z536,Z536⟩,⟨Z1329,Z5211,Z1329,Z1329⟩,⟨Z1969,Z6242,Z1969,Z1969⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7193 u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,Z7493,(R u65 Z31 65)⟩,⟨(R Z771 u80 80),Z4555,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1440,Z5459,Z1440,Z1440⟩,⟨(R u109 Z2316 109),Z6520,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3644,Z7739,(R u72 Z185 72)⟩,⟨Z999,Z4954,Z999,Z999⟩,⟨(R u29 Z1567 29),(R (R Z5643 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2524 49),Z6775,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4050,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1166,(R (R Z5098 u56 56) u120 120),Z1166,Z1166⟩,⟨(R u44 Z1832 44),Z5988,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2769,Z6950,Z2769,Z2769⟩⟩,⟨⟨Z557,Z4232,Z557,Z557⟩,⟨Z1354,Z5252,Z1354,Z1354⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z6310 u80 80),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R (R Z7306 u64 64) u80 80),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,Z7535,(R u65 Z64 65)⟩,⟨(R Z802 u8 8),(R (R Z4607 u56 56) u120 120),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u29 Z1474 29),Z5511,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),Z6582,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z264,Z3726,(R Z7793 u64 64),Z264⟩,⟨(R u88 Z1026 88),Z4986,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R Z5703 u56 56) u120 120),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2556 113),Z6800,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z481 u42 42),Z4099,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1200,Z5128,Z1200,Z1200⟩,⟨Z1863,Z6024,Z1863,Z1863⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7069 u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u44 Z574 44),Z4314,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1380,(R (R Z5299 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6350,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3197,(R Z7405 u80 80),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,Z7562,(R u1 Z101 1)⟩,⟨Z906,Z4906,Z906,Z906⟩,⟨(R u93 Z1497 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,Z6664,Z2435,Z2435⟩⟩,⟨⟨(R u72 Z289 72),Z3769,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1076 93),Z5016,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1734 u42 42),Z5756,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2605 113),Z6843,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z502,Z4146,Z502,Z502⟩,⟨(R u29 Z1273 29),Z5160,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1940,Z6126,Z1940,Z1940⟩,⟨(R u60 Z2950 60),Z7093,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z615 u108 108),Z4399,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1401,(R (R Z5348 u56 56) u120 120),Z1401,Z1401⟩,⟨Z2189,Z6390,Z2189,Z2189⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7442 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R (R Z7478 u64 64) u80 80),(R u65 Z19 65)⟩,⟨Z696,(R (R Z4498 u56 56) u120 120),Z696,Z696⟩,⟨(R u60 Z1423 60),(R (R Z5427 u56 56) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z6448 u64 64),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩⟩,⟨⟨Z165,Z3616,Z7720,Z165⟩,⟨Z980,(R (R Z4933 u56 56) u120 120),Z980,Z980⟩,⟨(R u93 Z1533 93),Z5602,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),Z6725,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3876,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u88 Z1134 88),(R (R Z5069 u56 56) u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u44 Z1820 44),Z5956,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2713 113),(R Z6880 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z542,Z4198,Z542,Z542⟩,⟨Z1335,Z5217,Z1335,Z1335⟩,⟨Z1974,Z6258,Z1974,Z1974⟩,⟨(R u63 Z3018 63),Z7206,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,Z7513,(R u1 Z36 1)⟩,⟨Z776,Z4569,Z776,Z776⟩,⟨Z1447,Z5468,Z1447,Z1447⟩,⟨(R u109 Z2320 109),(R Z6532 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z194,Z3651,Z7754,Z194⟩,⟨Z1009,Z4964,Z1009,Z1009⟩,⟨(R u93 Z1581 93),Z5657,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),(R Z6783 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4056,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1171 u24 24),Z5104,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 Z1836 44),Z5996,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2780,Z7003,Z2780,Z2780⟩⟩,⟨⟨Z562,(R (R Z4239 u56 56) u120 120),Z562,Z562⟩,⟨Z1358,Z5259,Z1358,Z1358⟩,⟨(R u39 Z2032 39),(R Z6326 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u60 Z3067 60),Z7323,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,Z7541,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4686,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1485 93),Z5523,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),(R Z6600 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3737,(R Z7814 u64 64),(R Z269 u8 8)⟩,⟨Z1030,Z4992,Z1030,Z1030⟩,⟨(R u88 Z1647 88),(R (R Z5713 u56 56) u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2576 49),Z6807,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z486,(R (R Z4107 u56 56) u120 120),Z486,Z486⟩,⟨(R u88 (R u72 Z1233 72) 88),Z5138,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R Z1869 u108 108),Z6032,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7076 u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4334,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1384,Z5314,Z1384,Z1384⟩,⟨(R u106 Z2170 106),Z6362,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3206,(R Z7412 u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,Z7584,(R u65 Z115 65)⟩,⟨Z926,Z4910,Z926,Z926⟩,⟨(R u29 Z1501 29),(R (R Z5555 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2475,(R Z6672 u64 64),Z2475,Z2475⟩⟩,⟨⟨Z298,Z3794,Z298,Z298⟩,⟨Z1091,(R (R Z5025 u56 56) u120 120),Z1091,Z1091⟩,⟨(R u106 Z1752 106),(R (R Z5775 u56 56) u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2615 113),Z6848,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z506,Z4152,Z506,Z506⟩,⟨(R u93 Z1292 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1947,Z6148,Z1947,Z1947⟩,⟨Z2964,Z7131,Z2964,Z2964⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4406 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1407,Z5363,Z1407,Z1407⟩,⟨(R u44 Z2199 44),Z6406,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3317,(R Z7447 u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R Z7483 u80 80),(R u65 Z23 65)⟩,⟨(R Z721 u80 80),Z4529,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1427,Z5438,Z1427,Z1427⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6500,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩⟩,⟨⟨(R u72 Z173 72),Z3620,Z7728,(R u72 Z173 72)⟩,⟨Z986,Z4941,Z986,Z986⟩,⟨Z1553,Z5611,Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z6748,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3880,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1138,Z5079,Z1138,Z1138⟩,⟨Z1824,Z5966,Z1824,Z1824⟩,⟨Z2731,Z6896,Z2731,Z2731⟩⟩,⟨⟨Z546,Z4210,Z546,Z546⟩,⟨Z1342,Z5225,Z1342,Z1342⟩,⟨(R u39 Z1983 39),Z6278,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7259,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,Z7520,(R u1 Z40 1)⟩,⟨Z783,(R (R Z4576 u56 56) u120 120),Z783,Z783⟩,⟨(R Z1461 u124 124),Z5476,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2324 109),Z6546,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3677,Z7764,(R u65 Z221 65)⟩,⟨(R u88 Z1016 88),Z4970,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u93 Z1593 93),Z5667,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),(R Z6789 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4067,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 Z1179 88),(R (R Z5111 u56 56) u120 120),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1847,Z6008,Z1847,Z1847⟩,⟨(R Z2784 u120 120),Z7023,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z566,Z4254,Z566,Z566⟩,⟨Z1363,Z5271,Z1363,Z1363⟩,⟨Z2067,(R Z6334 u80 80),Z2067,Z2067⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7386,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3506,(R Z7545 u64 64),Z87⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4694 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),Z5532,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6612,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨(R u72 Z276 72),Z3756,Z7838,(R u72 Z276 72)⟩,⟨(R u88 Z1034 88),(R (R Z4998 u56 56) u120 120),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5721 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),Z6813,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u106 Z492 106),Z4116,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R Z5144 u56 56) u120 120),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u109 Z1906 109),Z6080,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2902 49),Z7082,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u44 Z585 44),Z4352,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1390,Z5330,Z1390,Z1390⟩,⟨(R u106 Z2181 106),Z6369,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7419 u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,Z7607,(R u65 Z125 65)⟩,⟨Z933,Z4916,Z933,Z933⟩,⟨(R u29 Z1505 29),Z5575,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6681,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u39 Z316 39),Z3810,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1112,(R (R Z5047 u56 56) u120 120),Z1112,Z1112⟩,⟨Z1761,(R (R Z5784 u56 56) u120 120),Z1761,Z1761⟩,⟨Z2628,(R Z6855 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z518,Z4166,Z518,Z518⟩,⟨Z1309,Z5197,Z1309,Z1309⟩,⟨Z1951,Z6178,Z1951,Z1951⟩,⟨(R u106 Z2982 106),Z7159,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4447,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1411,Z5376,Z1411,Z1411⟩,⟨(R Z2215 u47 47),Z6414,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3323,(R Z7453 u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3413,(R (R Z7487 u64 64) u80 80),(R u65 Z27 65)⟩,⟨(R Z747 u47 47),(R (R Z4538 u56 56) u120 120),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u60 Z1431 60),(R (R Z5450 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6512,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩⟩,⟨⟨(R u72 Z178 72),Z3637,(R Z7732 u64 64),(R u72 Z178 72)⟩,⟨Z992,Z4947,Z992,Z992⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5620,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2519 113),Z6760,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3884,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1160,Z5091,Z1160,Z1160⟩,⟨Z1828,Z5976,Z1828,Z1828⟩,⟨Z2752,(R Z6935 u80 80),Z2752,Z2752⟩⟩,⟨⟨Z551,Z4216,Z551,Z551⟩,⟨Z1348,Z5233,Z1348,Z1348⟩,⟨(R u39 Z1996 39),(R Z6294 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z3051 u127 127),(R Z7296 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3471,Z7529,(R u1 Z44 1)⟩,⟨Z790,Z4599,Z790,Z790⟩,⟨(R Z1465 u124 124),Z5497,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2329,(R Z6568 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z244,Z3704,Z7785,Z244⟩,⟨(R u88 Z1021 88),Z4979,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5693,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2552 113),Z6795,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z470,Z4083,Z470,Z470⟩,⟨(R u88 Z1183 88),Z5121,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1854,Z6016,Z1854,Z1854⟩,⟨(R u63 (R u39 Z2801 39) 63),(R Z7033 u64 64),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z570,Z4290,Z570,Z570⟩,⟨Z1374,Z5279,Z1374,Z1374⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6342 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7398 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3528,Z7555,(R u1 Z91 1)⟩,⟨Z894,(R (R Z4715 u56 56) u120 120),Z894,Z894⟩,⟨(R u93 Z1493 93),Z5540,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2365 109),Z6654,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u72 Z285 72),Z3763,Z7846,(R u72 Z285 72)⟩,⟨(R u29 Z1044 29),Z5007,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5743 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z6835,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u106 Z498 106),Z4130,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u29 Z1255 29),Z5152,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1928,(R Z6100 u64 64),Z1928,Z1928⟩,⟨(R u113 Z2933 113),Z7087,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z605,(R (R Z4356 u56 56) u120 120),Z605,Z605⟩,⟨Z1394,Z5340,Z1394,Z1394⟩,⟨(R (R u106 Z2185 106) u108 108),Z6380,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7436 u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,Z7625,(R u65 Z129 65)⟩,⟨Z943,Z4922,Z943,Z943⟩,⟨(R u29 Z1509 29),Z5587,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2494 49),(R Z6688 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3847,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1117 u24 24),Z5059,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1800,(R (R Z5807 u56 56) u120 120),Z1800,Z1800⟩,⟨(R (R Z2675 u120 120) u124 124),Z6870,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z528,Z4172,Z528,Z528⟩,⟨Z1322,(R (R Z5204 u56 56) u120 120),Z1322,Z1322⟩,⟨Z1962,Z6212,Z1962,Z1962⟩,⟨(R u106 Z2992 106),(R Z7166 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z682,(R (R Z4455 u56 56) u120 120),Z682,Z682⟩,⟨Z1415,Z5385,Z1415,Z1415⟩,⟨(R Z2236 u108 108),Z6428,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3335,(R Z7459 u80 80),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3352,(R Z7475 u80 80),(R u1 Z11 1)⟩,⟨Z692,Z4490,Z692,Z692⟩,⟨(R u60 Z1420 60),Z5410,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2241,Z6442,Z2241,Z2241⟩⟩,⟨⟨(R Z162 u8 8),Z3613,Z7702,(R Z162 u8 8)⟩,⟨Z962,Z4928,Z962,Z962⟩,⟨(R u93 Z1530 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2508 113),(R Z6712 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3873,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u88 Z1125 88),Z5064,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1817 u103 103),(R (R Z5858 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6877 u64 64),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z537,Z4190,Z537,Z537⟩,⟨Z1330,Z5212,Z1330,Z1330⟩,⟨Z1971,Z6244,Z1971,Z1971⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7198 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,Z7495,(R u65 Z32 65)⟩,⟨(R Z772 u80 80),Z4565,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1441,(R (R Z5460 u56 56) u120 120),Z1441,Z1441⟩,⟨(R u109 Z2317 109),Z6524,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u72 Z186 72),Z3645,(R Z7740 u64 64),(R u72 Z186 72)⟩,⟨Z1003,Z4955,Z1003,Z1003⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5645,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2525 49),(R Z6779 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4051,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1167,Z5100,Z1167,Z1167⟩,⟨(R u44 Z1833 44),Z5990,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2770,Z6951,Z2770,Z2770⟩⟩,⟨⟨Z559,Z4234,Z559,Z559⟩,⟨Z1355,(R (R Z5254 u56 56) u120 120),Z1355,Z1355⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z6312 u80 80),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u60 Z3061 60),Z7309,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,Z7536,(R u65 Z65 65)⟩,⟨(R Z803 u8 8),(R (R Z4608 u56 56) u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u29 Z1477 29),Z5512,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),Z6584,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z265,Z3729,Z7806,Z265⟩,⟨(R u88 Z1027 88),(R (R Z4987 u56 56) u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u88 Z1637 88),Z5708,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2557 113),Z6801,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z482 u42 42),Z4102,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u88 Z1228 88),Z5132,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1865 u108 108),(R Z6026 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7071 u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z576,Z4318,Z576,Z576⟩,⟨Z1381,Z5301,Z1381,Z1381⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6352,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3198,(R Z7407 u80 80),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3542,(R Z7563 u64 64),(R u1 Z102 1)⟩,⟨Z907,Z4907,Z907,Z907⟩,⟨(R u93 Z1498 93),Z5549,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u44 Z2453 44),Z6666,(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨Z290,Z3773,Z290,Z290⟩,⟨(R u93 Z1077 93),(R (R Z5017 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1735,(R (R Z5757 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2612 113),Z6844,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u106 Z503 106),Z4148,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1281 93),(R (R Z5161 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1943,Z6128,Z1943,Z1943⟩,⟨Z2953,(R Z7094 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4402,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1403,Z5353,Z1403,Z1403⟩,⟨(R u44 Z2191 44),Z6394,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7443 u64 64) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R Z7479 u80 80),(R u65 Z20 65)⟩,⟨(R Z718 u80 80),(R (R Z4499 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1424,Z5432,Z1424,Z1424⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6494,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩⟩,⟨⟨(R Z166 u8 8),Z3617,Z7721,(R Z166 u8 8)⟩,⟨Z983,Z4935,Z983,Z983⟩,⟨(R u93 Z1534 93),Z5603,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),Z6727,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3877,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u88 Z1135 88),Z5071,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1821,Z5958,Z1821,Z1821⟩,⟨(R u113 Z2714 113),Z6887,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z543,Z4202,Z543,Z543⟩,⟨Z1336,(R (R Z5218 u56 56) u120 120),Z1336,Z1336⟩,⟨Z1975,Z6270,Z1975,Z1975⟩,⟨Z3041,Z7207,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,Z7514,(R u1 Z37 1)⟩,⟨Z778,(R (R Z4573 u56 56) u120 120),Z778,Z778⟩,⟨Z1451,(R (R Z5469 u56 56) u120 120),Z1451,Z1451⟩,⟨(R u109 Z2321 109),Z6534,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3671,Z7755,(R u1 Z195 1)⟩,⟨(R Z1010 u24 24),Z4966,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u93 Z1582 93),Z5658,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),(R Z6784 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4058,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1172 u24 24),Z5105,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1837,Z5998,Z1837,Z1837⟩,⟨(R Z2781 u120 120),Z7007,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z563,(R (R Z4240 u56 56) u120 120),Z563,Z563⟩,⟨Z1359,Z5262,Z1359,Z1359⟩,⟨(R u39 Z2035 39),(R Z6328 u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7349,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,Z7542,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4687,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1486 93),Z5526,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z6606,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3738,Z7833,(R Z270 u8 8)⟩,⟨Z1031,Z4993,Z1031,Z1031⟩,⟨(R u88 Z1650 88),Z5715,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2578 49),Z6809,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z488,(R (R Z4108 u56 56) u120 120),Z488,Z488⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5139,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R Z1870 u108 108),(R Z6042 u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7078 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4346,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1385,Z5321,Z1385,Z1385⟩,⟨(R u106 Z2171 106),Z6365,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3207,(R Z7414 u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3568,Z7586,(R u65 Z116 65)⟩,⟨Z930,Z4911,Z930,Z930⟩,⟨(R u29 Z1502 29),Z5557,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6674,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z300,Z3795,Z300,Z300⟩,⟨Z1095,Z5027,Z1095,Z1095⟩,⟨(R u106 Z1753 106),Z5777,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2616 113),Z6850,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,⟨(R u93 Z1293 93),Z5181,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1948,Z6150,Z1948,Z1948⟩,⟨(R Z2971 u42 42),Z7133,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4407 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1408,Z5364,Z1408,Z1408⟩,⟨Z2204,Z6408,Z2204,Z2204⟩,⟨Z3318,(R Z7449 u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,(R Z7484 u80 80),(R u65 Z24 65)⟩,⟨Z722,Z4531,Z722,Z722⟩,⟨(R u60 Z1428 60),(R (R Z5439 u56 56) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u44 (R Z2264 u42 42) 44),Z6502,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩⟩,⟨⟨(R u72 Z174 72),Z3632,(R Z7729 u64 64),(R u72 Z174 72)⟩,⟨Z988,Z4942,Z988,Z988⟩,⟨(R u29 Z1554 29),Z5612,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2516 113),(R Z6749 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3881,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1140,Z5082,Z1140,Z1140⟩,⟨Z1825,Z5968,Z1825,Z1825⟩,⟨Z2734,Z6897,Z2734,Z2734⟩⟩,⟨⟨Z547,Z4211,Z547,Z547⟩,⟨Z1344,Z5229,Z1344,Z1344⟩,⟨(R u39 Z1984 39),Z6288,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7282 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,Z7522,(R u1 Z41 1)⟩,⟨Z784,Z4583,Z784,Z784⟩,⟨(R Z1462 u124 124),(R (R Z5477 u56 56) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2325 109),Z6548,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3684,Z7770,(R u65 Z226 65)⟩,⟨Z1017,Z4973,Z1017,Z1017⟩,⟨(R Z1604 u127 127),(R (R Z5668 u56 56) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2549 113),(R Z6791 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,⟨(R u88 Z1180 88),Z5113,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1848,Z6010,Z1848,Z1848⟩,⟨Z2785,(R Z7026 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z567,Z4270,Z567,Z567⟩,⟨Z1368,Z5272,Z1368,Z1368⟩,⟨(R u72 Z2069 72),(R Z6336 u80 80),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7390,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3510,Z7552,Z88⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4695 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),Z5536,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6620,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R u72 Z277 72),Z3758,Z7840,(R u72 Z277 72)⟩,⟨Z1035,Z5002,Z1035,Z1035⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5723,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),(R Z6817 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u106 Z495 106),Z4122,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5146,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u109 Z1917 109),Z6082,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2907 49),Z7084,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z593,(R (R Z4353 u56 56) u120 120),Z593,Z593⟩,⟨Z1391,Z5334,Z1391,Z1391⟩,⟨(R u106 Z2182 106),Z6370,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7421 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,Z7618,(R u65 Z126 65)⟩,⟨Z934,(R (R Z4917 u56 56) u120 120),Z934,Z934⟩,⟨(R u29 Z1506 29),(R (R Z5577 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6682,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z317,Z3813,Z317,Z317⟩,⟨Z1113,(R (R Z5052 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1765,Z5802,Z1765,Z1765⟩,⟨(R u60 Z2642 60),Z6857,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z519,Z4167,Z519,Z519⟩,⟨Z1315,Z5198,Z1315,Z1315⟩,⟨Z1956,Z6190,Z1956,Z1956⟩,⟨(R u106 Z2989 106),(R Z7162 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4448,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1412,Z5377,Z1412,Z1412⟩,⟨Z2231,Z6416,Z2231,Z2231⟩,⟨Z3325,(R Z7455 u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,(R (R Z7488 u64 64) u80 80),(R u65 Z28 65)⟩,⟨(R Z748 u47 47),(R (R Z4539 u56 56) u120 120),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u60 Z1432 60),Z5452,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2313 109),Z6514,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u72 Z180 72),Z3639,Z7733,(R u72 Z180 72)⟩,⟨Z993,(R (R Z4948 u56 56) u120 120),Z993,Z993⟩,⟨(R u29 Z1564 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),(R Z6764 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3885,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1161,Z5092,Z1161,Z1161⟩,⟨(R u44 Z1829 44),Z5978,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2754,(R Z6940 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z554,Z4219,Z554,Z554⟩,⟨Z1349,Z5242,Z1349,Z1349⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z6298 u80 80),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u60 Z3054 60),(R Z7298 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3472,Z7531,(R u1 Z45 1)⟩,⟨Z793,Z4602,Z793,Z793⟩,⟨(R u29 Z1468 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),Z6572,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z247,Z3706,Z7787,Z247⟩,⟨(R u88 Z1022 88),Z4980,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1629 u64 64),(R (R Z5694 u56 56) u120 120),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2553 113),Z6796,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z471,Z4086,Z471,Z471⟩,⟨(R u88 Z1184 88),Z5122,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1856,Z6018,Z1856,Z1856⟩,⟨(R u63 Z2802 63),Z7039,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z571,Z4294,Z571,Z571⟩,⟨Z1375,Z5280,Z1375,Z1375⟩,⟨Z2083,(R Z6344 u80 80),Z2083,Z2083⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7400 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3531,(R Z7556 u64 64),(R u1 Z92 1)⟩,⟨Z900,(R (R Z4716 u56 56) u120 120),Z900,Z900⟩,⟨(R u93 Z1494 93),Z5542,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),Z6656,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z286 72),Z3764,(R Z7848 u64 64),(R u72 Z286 72)⟩,⟨(R u29 Z1050 29),(R (R Z5008 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5745,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),Z6839,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z499,Z4134,Z499,Z499⟩,⟨(R u29 Z1260 29),(R (R Z5153 u56 56) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1936,Z6106,Z1936,Z1936⟩,⟨Z2942,Z7089,Z2942,Z2942⟩⟩,⟨⟨(R Z612 u80 80),Z4377,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1395,Z5341,Z1395,Z1395⟩,⟨(R (R u106 Z2186 106) u108 108),Z6382,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3306,(R Z7438 u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R Z7626 u64 64),(R u65 Z130 65)⟩,⟨Z945,Z4923,Z945,Z945⟩,⟨(R u29 Z1510 29),Z5588,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2497 49),Z6693,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3854,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1119 u24 24),Z5060,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1812 u103 103),Z5809,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6872,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z531,(R (R Z4174 u56 56) u120 120),Z531,Z531⟩,⟨Z1323,Z5206,Z1323,Z1323⟩,⟨Z1963,Z6214,Z1963,Z1963⟩,⟨(R Z2994 u124 124),Z7168,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z685,Z4463,Z685,Z685⟩,⟨Z1416,(R (R Z5386 u56 56) u120 120),Z1416,Z1416⟩,⟨(R Z2237 u108 108),Z6430,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3337,(R (R Z7460 u64 64) u80 80),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3355,(R Z7476 u80 80),(R u1 Z12 1)⟩,⟨Z694,Z4491,Z694,Z694⟩,⟨Z1421,(R (R Z5413 u56 56) u120 120),Z1421,Z1421⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6444,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩⟩,⟨⟨(R Z163 u8 8),Z3614,(R Z7704 u64 64),(R Z163 u8 8)⟩,⟨Z967,Z4931,Z967,Z967⟩,⟨(R u93 Z1531 93),Z5596,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z6713,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3874,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u88 Z1132 88),Z5067,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1818,(R (R Z5864 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2682 49),Z6878,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z539,Z4191,Z539,Z539⟩,⟨Z1331,Z5213,Z1331,Z1331⟩,⟨Z1972,Z6252,Z1972,Z1972⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7200 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,Z7496,(R u65 Z34 65)⟩,⟨(R Z773 u80 80),Z4567,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1442,Z5464,Z1442,Z1442⟩,⟨(R u109 Z2318 109),Z6528,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z187,Z3647,Z7742,Z187⟩,⟨Z1004,Z4960,Z1004,Z1004⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5648 u56 56) u120 120),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2526 49),(R Z6780 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4054,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1169 u24 24),Z5102,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1834,Z5992,Z1834,Z1834⟩,⟨Z2777,Z6963,Z2777,Z2777⟩⟩,⟨⟨Z560,Z4236,Z560,Z560⟩,⟨Z1356,Z5256,Z1356,Z1356⟩,⟨Z2030,(R Z6314 u80 80),Z2030,Z2030⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7311,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,Z7537,(R u65 Z66 65)⟩,⟨Z830,Z4615,Z830,Z830⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5517 u56 56) u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2339 45),Z6586,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z267,Z3733,Z7808,Z267⟩,⟨(R u88 Z1028 88),Z4989,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u88 Z1641 88),Z5711,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2558 113),Z6802,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4104,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u88 Z1229 88),(R (R Z5134 u56 56) u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1866 u108 108),(R Z6028 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7073 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u44 Z578 44),Z4326,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1382,(R (R Z5303 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u109 Z2121 109),Z6358,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3202,(R Z7409 u80 80),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3563,Z7580,(R u1 Z103 1)⟩,⟨Z908,Z4908,Z908,Z908⟩,⟨(R u93 Z1499 93),Z5553,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2459 u47 47) u64 64),Z6668,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩⟩,⟨⟨Z291,Z3774,Z291,Z291⟩,⟨(R u93 Z1082 93),Z5019,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1736 u42 42),Z5759,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2613 113),Z6846,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u106 Z504 106),Z4150,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1286 93),Z5163,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1945,Z6134,Z1945,Z1945⟩,⟨(R u60 Z2959 60),Z7122,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4404,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1404,Z5358,Z1404,Z1404⟩,⟨(R u44 Z2197 44),(R Z6398 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7444 u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R Z7481 u80 80),(R u65 Z21 65)⟩,⟨(R Z719 u80 80),Z4518,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1425,Z5434,Z1425,Z1425⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6496,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩⟩,⟨⟨(R Z167 u8 8),Z3618,Z7725,(R Z167 u8 8)⟩,⟨Z984,Z4937,Z984,Z984⟩,⟨(R u93 Z1535 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2513 113),Z6742,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3878,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u88 Z1136 88),Z5077,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1822,Z5962,Z1822,Z1822⟩,⟨(R u113 Z2720 113),Z6893,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z544,Z4203,Z544,Z544⟩,⟨Z1337,Z5220,Z1337,Z1337⟩,⟨Z1976,Z6272,Z1976,Z1976⟩,⟨Z3045,Z7246,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,Z7516,(R u1 Z38 1)⟩,⟨Z780,(R (R Z4574 u56 56) u120 120),Z780,Z780⟩,⟨Z1453,Z5471,Z1453,Z1453⟩,⟨(R u109 Z2322 109),Z6536,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3672,Z7757,(R u1 Z200 1)⟩,⟨(R Z1011 u24 24),Z4968,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u93 Z1590 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),(R Z6787 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4063,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1173 u24 24),Z5106,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z1838 44),Z6000,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2782 u120 120),Z7012,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z564,Z4246,Z564,Z564⟩,⟨Z1360,Z5263,Z1360,Z1360⟩,⟨Z2041,(R Z6330 u80 80),Z2041,Z2041⟩,⟨(R u60 (R u44 Z3072 44) 60),Z7358,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3503,Z7543,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4688,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1487 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),Z6608,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z273 u8 8),Z3739,Z7835,(R Z273 u8 8)⟩,⟨(R u88 Z1032 88),Z4996,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1655 u80 80),Z5719,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2579 49),Z6810,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u106 Z489 106),Z4114,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u88 Z1238 88),Z5142,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6060,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2893,(R Z7080 u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u44 Z583 44),Z4347,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1388,Z5322,Z1388,Z1388⟩,⟨(R u106 Z2179 106),Z6366,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3208,(R Z7415 u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,Z7591,(R u65 Z117 65)⟩,⟨Z931,Z4912,Z931,Z931⟩,⟨(R u29 Z1503 29),Z5572,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6676,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z314,Z3799,Z314,Z314⟩,⟨Z1101,Z5042,Z1101,Z1101⟩,⟨(R u106 Z1756 106),(R (R Z5779 u56 56) u120 120),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2617 113),Z6851,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z513,Z4155,Z513,Z513⟩,⟨Z1304,(R (R Z5183 u56 56) u120 120),Z1304,Z1304⟩,⟨Z1949,(R Z6168 u64 64),Z1949,Z1949⟩,⟨(R u106 Z2978 106),Z7147,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4431,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1409,Z5368,Z1409,Z1409⟩,⟨Z2205,Z6410,Z2205,Z2205⟩,⟨Z3319,(R Z7451 u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3405,(R (R Z7485 u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z724,Z4534,Z724,Z724⟩,⟨(R u60 Z1429 60),Z5441,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2299 45),Z6504,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z175,Z3633,Z7730,Z175⟩,⟨Z989,Z4943,Z989,Z989⟩,⟨(R u29 Z1555 29),(R (R Z5613 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),Z6753,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3882,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1146,Z5083,Z1146,Z1146⟩,⟨(R u44 Z1826 44),(R Z5970 u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2743,Z6899,Z2743,Z2743⟩⟩,⟨⟨Z548,Z4212,Z548,Z548⟩,⟨Z1346,Z5230,Z1346,Z1346⟩,⟨(R u39 Z1987 39),(R Z6290 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z3049 u124 124),Z7285,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,Z7523,(R u1 Z42 1)⟩,⟨Z787,Z4584,Z787,Z787⟩,⟨(R Z1463 u124 124),Z5479,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2326 109),Z6550,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3691,Z7782,(R u65 Z227 65)⟩,⟨Z1019,(R (R Z4975 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1606,Z5674,Z1606,Z1606⟩,⟨(R u113 Z2550 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z459,Z4078,Z459,Z459⟩,⟨(R u88 Z1181 88),Z5117,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1850,Z6012,Z1850,Z1850⟩,⟨(R Z2786 u120 120),Z7029,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z568,Z4274,Z568,Z568⟩,⟨Z1369,(R (R Z5273 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u72 Z2071 72),(R Z6338 u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3158,(R Z7391 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3512,Z7553,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4696 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1491 93),Z5537,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),Z6624,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z281,Z3759,Z7844,Z281⟩,⟨Z1039,Z5003,Z1039,Z1039⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5739 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),Z6831,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z496,Z4124,Z496,Z496⟩,⟨(R (R u88 Z1249 88) u120 120),Z5148,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R Z1920 u103 103),Z6086,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2921 113),Z7085,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z594,(R (R Z4354 u56 56) u120 120),Z594,Z594⟩,⟨Z1392,(R (R Z5336 u56 56) u120 120),Z1392,Z1392⟩,⟨(R (R u106 Z2183 106) u108 108),Z6372,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7422 u64 64) u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3585,(R Z7622 u64 64),(R u65 Z127 65)⟩,⟨Z936,Z4919,Z936,Z936⟩,⟨(R u29 Z1507 29),Z5579,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),Z6684,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u39 Z318 39),Z3823,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1114,Z5057,Z1114,Z1114⟩,⟨(R u39 Z1770 39),(R (R Z5803 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u60 Z2648 60),Z6859,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z522,Z4168,Z522,Z522⟩,⟨Z1316,Z5199,Z1316,Z1316⟩,⟨Z1957,Z6192,Z1957,Z1957⟩,⟨Z2990,Z7163,Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4452,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1413,(R (R Z5378 u56 56) u120 120),Z1413,Z1413⟩,⟨Z2233,Z6418,Z2233,Z2233⟩,⟨Z3327,(R Z7456 u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3422,Z7490,(R u65 Z29 65)⟩,⟨(R Z750 u47 47),(R (R Z4540 u56 56) u120 120),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u60 Z1433 60),Z5454,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2314 109),Z6516,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z182,Z3641,Z7735,Z182⟩,⟨Z997,Z4952,Z997,Z997⟩,⟨(R u29 Z1565 29),Z5638,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2522,Z6766,Z2522,Z2522⟩⟩,⟨⟨Z406,Z3886,Z406,Z406⟩,⟨Z1164,Z5096,Z1164,Z1164⟩,⟨Z1830,Z5980,Z1830,Z1830⟩,⟨(R Z2757 u56 56),(R Z6942 u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z555,Z4230,Z555,Z555⟩,⟨Z1351,(R (R Z5243 u56 56) u120 120),Z1351,Z1351⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6306 u80 80),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z7303 u80 80),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,Z7533,(R u65 Z62 65)⟩,⟨Z796,Z4604,Z796,Z796⟩,⟨(R u29 Z1469 29),Z5501,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),Z6578,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z255,Z3718,Z7789,Z255⟩,⟨Z1023,Z4981,Z1023,Z1023⟩,⟨(R (R Z1630 u24 24) u64 64),Z5696,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2554 113),Z6797,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z473,Z4087,Z473,Z473⟩,⟨Z1186,(R (R Z5123 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1857,Z6020,Z1857,Z1857⟩,⟨(R u63 (R u39 Z2804 39) 63),Z7054,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R u44 Z572 44),(R (R Z4298 u56 56) u120 120),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1376,(R (R Z5281 u56 56) u120 120),Z1376,Z1376⟩,⟨(R Z2107 u42 42),(R (R Z6346 u64 64) u80 80),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3183 u61 61),(R Z7402 u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,Z7559,(R u1 Z99 1)⟩,⟨Z901,Z4904,Z901,Z901⟩,⟨(R u93 Z1495 93),Z5545,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),Z6658,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u72 Z287 72),Z3765,(R Z7850 u64 64),(R u72 Z287 72)⟩,⟨(R u29 Z1051 29),Z5010,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5748 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z6840,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4138,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u29 Z1261 29),Z5155,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1937,Z6114,Z1937,Z1937⟩,⟨Z2946,Z7091,Z2946,Z2946⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4378,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1396,Z5342,Z1396,Z1396⟩,⟨(R u106 Z2187 106),Z6386,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7440 u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z139,Z3594,Z7628,Z139⟩,⟨Z957,Z4924,Z957,Z957⟩,⟨(R u93 Z1527 93),Z5589,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R Z6700 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3861,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1120,Z5061,Z1120,Z1120⟩,⟨(R Z1813 u103 103),(R (R Z5812 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2677 u120 120),(R Z6873 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z533,(R (R Z4175 u56 56) u120 120),Z533,Z533⟩,⟨Z1327,Z5209,Z1327,Z1327⟩,⟨Z1966,(R Z6234 u80 80),Z1966,Z1966⟩,⟨Z2999,(R Z7173 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z686,Z4469,Z686,Z686⟩,⟨(R u60 Z1417 60),Z5403,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2238 u108 108),Z6436,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3339,(R Z7462 u80 80),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33509 ok33509)
