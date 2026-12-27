import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s23043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549404860432) (lf 57349) (lf 57349)) (node (lf 130304007577741) (lf 7379508373079091216430) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 5460866824533992112136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132506990739632)) (node (node (lf 11476770955) (lf 864791194952532022) (lf 11476770955) (lf 11476770955)) (node (lf 6936804533563976614036) (lf 7896107289032050409536) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106603593) (lf 11812306956) (lf 48934106603593) (lf 48934106603593)) (lf 2072701)) (node (node (lf 188435) (lf 1144031961552699459) (lf 188435) (lf 188435)) (node (lf 2056347) (lf 1130533258238197772) (lf 2056347) (lf 2056347)) (node (lf 7047258149) (lf 1044917583902015510) (lf 7047258149) (lf 7047258149)) (lf 3162407)) (node (node (lf 15369347237) (lf 7084324429206577840156) (lf 15369347237) (lf 15369347237)) (node (lf 125907571875973) (lf 11141341222) (lf 125907571875973) (lf 125907571875973)) (node (lf 68727060930605) (lf 127557845188696) (lf 68727060930605) (lf 68727060930605)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 918820090991370268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403519221931) (lf 9298077843139431333934) (lf 131403519221931) (lf 131403519221931)) (node (lf 13624729743) (lf 7305658325498614562824) (lf 13624729743) (lf 13624729743)) (lf 13724904574675183108148)) (node (node (lf 112711552835717) (lf 105564055699520) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957927) (lf 1080973869248577608) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810635) (lf 9002686729286012026900) (lf 1810635) (lf 1810635)) (lf 140204310388927)) (node (node (lf 3825393673) (lf 783720896249823248) (lf 3825393673) (lf 3825393673)) (node (lf 12685058221) (lf 828747553519894548) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 12349472824) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 11879637157) (lf 7896026204447548293148) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453701) (lf 138001057972280) (lf 44535120453701) (lf 44535120453701)) (lf 139104396091565) (lf 3457393))) (node (node (node (lf 11074117765) (lf 918828892922937388) (lf 11074117765) (lf 11074117765)) (node (lf 132503030849709) (lf 900818887158333492) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 891787498379329544) (lf 5839167571) (lf 5839167571)) (lf 17114783975)) (node (node (lf 95667109314694) (lf 963880277192015939) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362543157) (lf 1080981565829988436) (lf 4362543157) (lf 4362543157)) (node (lf 1810637) (lf 107762072190996) (lf 1810637) (lf 1810637)) (lf 3211529)) (node (node (lf 1279055281468375052) (lf 98961684070416) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1040447) (lf 1130494776001740822) (lf 1040447) (lf 1040447)) (node (lf 16577781959) (lf 891820483728162884) (lf 16577781959) (lf 16577781959)) (lf 3293509)) (node (node (lf 15637881009) (lf 9371909845535072895004) (lf 15637881009) (lf 15637881009)) (node (lf 57730333810761) (lf 1130538759554515012) (lf 57730333810761) (lf 57730333810761)) (lf 69826572574767) (lf 3506557))) (node (node (node (lf 10134560903) (lf 1135002771931029550) (lf 10134560903) (lf 10134560903)) (node (lf 12282388627) (lf 7527172402059630149686) (lf 12282388627) (lf 12282388627)) (node (lf 103366625961301253300994070) (lf 129751499767816) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16577667257)) (node (node (lf 14161436819) (lf 1135019264605519939) (lf 14161436819) (lf 14161436819)) (node (lf 516139) (lf 137997836746760) (lf 516139) (lf 516139)) (node (lf 1876163) (lf 7305658333195195957270) (lf 1876163) (lf 1876163)) (lf 3391773)) (node (node (lf 1573020) (lf 1144024264971190288) (lf 1573020) (lf 1573020)) (node (lf 12953559217) (lf 10067337238) (lf 12953559217) (lf 12953559217)) (node (lf 1908965) (lf 1044943972181082182) (lf 1908965) (lf 1908965)) (lf 3211601)) (node (node (lf 11745452171) (lf 8855301941074556616748) (lf 11745452171) (lf 11745452171)) (node (lf 972888033719779464) (lf 1130531064315183192) (lf 972888033719779464) (lf 972888033719779464)) (lf 17114718383) (lf 100066497314832)))) (node (node (node (node (lf 1204357) (lf 878296495806578716) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 7896026214343152943150) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939107644646129676) (lf 6124985639985762959368) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7986896947)) (node (node (lf 1155085) (lf 963870386754863158) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 7896125303430559924288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 9395896332) (lf 14564384969) (lf 14564384969)) (lf 14020088513050138345532)) (node (node (lf 5838921751) (lf 1144052854756982908) (lf 5838921751) (lf 5838921751)) (node (lf 4362575917) (lf 138000521609230) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 10066984982) (lf 7852564517) (lf 7852564517)) (lf 3195179)) (node (node (lf 125906229436549) (lf 8855211860285916020764) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026930679425286276) (lf 138001998282822) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 59930162339885) (lf 3309923))) (node (node (node (lf 4630585349) (lf 963856087936163868) (lf 4630585349) (lf 4630585349)) (node (lf 131404458762415) (lf 8855401021365870575662) (lf 131404458762415) (lf 131404458762415)) (node (lf 13557612686) (lf 7305739390291907379208) (lf 13557612686) (lf 13557612686)) (lf 16980549861)) (node (node (lf 918828891447050372) (lf 963875879145463872) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802505322663) (lf 9298122893429356281928) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056403) (lf 882802293920530452) (lf 2056403) (lf 2056403)) (lf 140204511707326)) (node (node (lf 5972860937) (lf 963864884028997648) (lf 5972860937) (lf 5972860937)) (node (lf 16980091053) (lf 1130512368053829652) (lf 16980091053) (lf 16980091053)) (node (lf 7047274535) (lf 129754184122448) (lf 7047274535) (lf 7047274535)) (lf 3506491)) (node (node (lf 12416589991) (lf 7527172387765978988572) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852103) (lf 1130534360702631992) (lf 48933703852103) (lf 48933703852103)) (lf 130307497500845) (lf 3211639))) (node (node (node (lf 13221798021) (lf 1135001675037114412) (lf 13221798021) (lf 13221798021)) (node (lf 12953460909) (lf 9371846808334429126708) (lf 12953460909) (lf 12953460909)) (node (lf 64327403610181) (lf 972852292208951304) (lf 64327403610181) (lf 64327403610181)) (lf 16577781943)) (node (node (lf 44531361882121) (lf 1080973874818842696) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953526455) (lf 9372026971011221946454) (lf 12953526455) (lf 12953526455)) (node (lf 14832738461) (lf 1044916484390387732) (lf 14832738461) (lf 14832738461)) (lf 3211535)) (node (node (lf 10478164998020038557708) (lf 918834384642424848) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12819292335) (lf 1130512368188047382) (lf 12819292335) (lf 12819292335)) (node (lf 1908841) (lf 972885277557784644) (lf 1908841) (lf 1908841)) (lf 3293511)) (node (node (lf 1044936280432230564) (lf 8855220876281263800364) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 99135164195684672269221896) (lf 1130522267014070342) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16175194347) (lf 3408255))) (node (node (node (lf 13355835527) (lf 864790095440904244) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 9298059833138968330294) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 6124985642184786214924) (lf 135804250415315) (lf 135804250415315)) (lf 135256306680024)) (node (node (lf 5704491029) (lf 117658683621460) (lf 5704491029) (lf 5704491029)) (node (lf 1564861) (lf 1130534357481406472) (lf 1564861) (lf 1564861)) (node (lf 1892547) (lf 11812388886) (lf 1892547) (lf 1892547)) (lf 3522845)) (node (node (lf 417827) (lf 1135019264605519888) (lf 417827) (lf 417827)) (node (lf 581699) (lf 1130537657895387172) (lf 581699) (lf 581699)) (node (lf 1908937) (lf 118760544075846) (lf 1908937) (lf 1908937)) (lf 3424597)) (node (node (lf 24741897609229) (lf 8855337969871575646252) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 1130533264412213352) (lf 1663051) (lf 1663051)) (lf 62129856946257) (lf 109955995164688)))) (node (node (node (node (lf 1204359) (lf 819744752848519196) (lf 1204359) (lf 1204359)) (node (lf 25841409253391) (lf 7527172397661583638574) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871693) (lf 8559955857719852957704) (lf 130305886871693) (lf 130305886871693)) (lf 16577880275)) (node (node (lf 42334217707533) (lf 1135007169977540662) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772698647) (lf 9298122889031309770816) (lf 31339772698647) (lf 31339772698647)) (node (lf 761939) (lf 82472901722126) (lf 761939) (lf 761939)) (lf 1139548161054572732)) (node (node (lf 100065692762246) (lf 783712100156669968) (lf 100065692762246) (lf 100065692762246)) (node (lf 4094074909) (lf 16845488142) (lf 4094074909) (lf 4094074909)) (node (lf 15638241477) (lf 129752439291926) (lf 15638241477) (lf 15638241477)) (lf 3359023)) (node (node (lf 10847144912192639614982) (lf 7527055294175667142684) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 138004548419692) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132507057873069) (lf 3228009))) (node (node (node (lf 2483200005) (lf 1144000075715338268) (lf 2483200005) (lf 2483200005)) (node (lf 7010555477762724118670) (lf 9372026949020989390894) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418185) (lf 7305793433487435923464) (lf 62127843418185) (lf 62127843418185)) (lf 1135041812513980596)) (node (node (lf 1140973579) (lf 1144019869408149568) (lf 1140973579) (lf 1140973579)) (node (lf 9076653869361651925142) (lf 9372081006510169096264) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020867216195738) (lf 1044931880506163220) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3318163)) (node (node (lf 1261056275651919880) (lf 819750793317302288) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362592303) (lf 1130522263658627092) (lf 4362592303) (lf 4362592303)) (node (lf 7986798631) (lf 882806687403638840) (lf 7986798631) (lf 7986798631)) (lf 3408193)) (node (node (lf 15637880999) (lf 9298059818845317169180) (lf 15637880999) (lf 15637880999)) (node (lf 48933166964745) (lf 16845832248) (lf 48933166964745) (lf 48933166964745)) (lf 8855504637150434525356) (lf 3449251))) (node (node (node (lf 2617319431) (lf 864786790463569966) (lf 2617319431) (lf 2617319431)) (node (lf 1080969475564880044) (lf 1080962874132299828) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 102762089264516544363790356) (lf 1107960283043332104) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 135805995245751)) (node (node (lf 1225023080250834952) (lf 1144024269602144328) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12953526453) (lf 1130485978969063432) (lf 12953526453) (lf 12953526453)) (node (lf 1040479) (lf 9002983966861419020308) (lf 1040479) (lf 1040479)) (lf 3440913)) (node (node (lf 8117414155484147122316) (lf 918839882200645648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 1130522263792844822) (lf 1581121) (lf 1581121)) (node (lf 1621353597059760200) (lf 1107993268392165444) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3457353)) (node (node (lf 1044936280432214152) (lf 7896017206044386557996) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128107668906183) (lf 13288824902) (lf 128107668906183) (lf 128107668906183)) (lf 17114734831) (lf 89620666875920))) (node (node (node (lf 1122313) (lf 98966985932852) (lf 1122313) (lf 1122313)) (node (lf 64325255864341) (lf 963870381587464246) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415255) (lf 7305577262904345001996) (lf 135804250415255) (lf 135804250415255)) (lf 135255501242552)) (node (node (lf 99516339626131) (lf 139648916504660) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056381) (lf 16845438984) (lf 2056381) (lf 2056381)) (node (lf 1925283) (lf 7305793441184017317910) (lf 1925283) (lf 1925283)) (lf 3473695)) (node (node (lf 1466531) (lf 1080981565829988368) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 1130504672680280102) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 1062968266563715152) (lf 15906726059) (lf 15906726059)) (lf 3473751)) (node (node (lf 11068316684945203691532) (lf 8855355984270085161004) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1663115) (lf 1130537662727225452) (lf 1663115) (lf 1663115)) (lf 1657386792527921232) (lf 112163272884240)))) (node (node (node (node (lf 1335435) (lf 900805692213190684) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852390) (lf 9298059828740921819182) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062970472097464516) (lf 7305586267904576503816) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 68727329300533)) (node (node (lf 81000834017446539126980612) (lf 900825483422752832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424633258007) (lf 8855355999663247949896) (lf 65424633258007) (lf 65424633258007)) (node (lf 1007711) (lf 7231799298206673846292) (lf 1007711) (lf 1007711)) (lf 14093884496544902529086)) (node (node (lf 117659959222406) (lf 85767544340496) (lf 117659959222406) (lf 117659959222406)) (node (lf 8389107741) (lf 747682760227078164) (lf 8389107741) (lf 8389107741)) (node (lf 15906676901) (lf 6789149506826970382372) (lf 15906676901) (lf 15906676901)) (lf 3309875)) (node (node (lf 15503646887) (lf 7379508363183486566428) (lf 15503646887) (lf 15503646887)) (node (lf 15503909063) (lf 1441947) (lf 15503909063) (lf 15503909063)) (lf 139104396091621) (lf 3285391))) (node (node (node (lf 10000343173) (lf 819749701120606252) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715618958) (lf 7379562419573154644020) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1513271052884082760) (lf 8707745983091911983112) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 13798700558169410289718)) (node (node (lf 3154239495) (lf 109962102210632) (lf 3154239495) (lf 3154239495)) (node (lf 1515577) (lf 9298122895628379537484) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 101165002326036) (lf 6241820701) (lf 6241820701)) (lf 3482023)) (node (node (lf 1286299) (lf 1080959575597105168) (lf 1286299) (lf 1286299)) (node (lf 516151) (lf 1130538756333289492) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 1044936275599687736) (lf 15638257863) (lf 15638257863)) (lf 3522881)) (node (node (lf 15637815461) (lf 963856087936303132) (lf 15637815461) (lf 15637815461)) (node (lf 44535120437257) (lf 1130522266879852612) (lf 44535120437257) (lf 44535120437257)) (lf 1957999) (lf 3391869))) (node (node (node (lf 2617434119) (lf 963865988708352046) (lf 2617434119) (lf 2617434119)) (node (lf 92487031301390908245950482) (lf 9372026952319524274228) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 8707908112678497615880) (lf 1761367) (lf 1761367)) (lf 16577896681)) (node (node (lf 12013707411) (lf 963882476215304259) (lf 12013707411) (lf 12013707411)) (node (lf 499763) (lf 1130504670667014152) (lf 499763) (lf 499763)) (node (lf 106994141370981130044981282) (lf 127553281785876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408153)) (node (node (lf 157236471513110) (lf 109956800512016) (lf 157236471513110) (lf 157236471513110)) (node (lf 175926223028284) (lf 1130534358420930582) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638257865) (lf 9076843027138708570180) (lf 15638257865) (lf 15638257865)) (lf 3457357)) (node (node (lf 7181033515) (lf 8855256905078282829868) (lf 7181033515) (lf 7181033515)) (node (lf 119310502109321) (lf 138004682096720) (lf 119310502109321) (lf 119310502109321)) (lf 140203773485231) (lf 94562496643088))) (node (node (node (lf 109960357789828) (lf 1080962877555081268) (lf 109960357789828) (lf 109960357789828)) (node (lf 99517816152213) (lf 9371909859828724056118) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270019068054) (lf 81373255860236) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2072827)) (node (node (lf 98966516703378) (lf 1135024764781297750) (lf 98966516703378) (lf 98966516703378)) (node (lf 2056383) (lf 1130511268005314572) (lf 2056383) (lf 2056383)) (node (lf 1876069) (lf 891795194960723990) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 10773348923200854310916) (lf 1144046255204073488) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 1130522264866586662) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941613) (lf 15570108496) (lf 1941613) (lf 1941613)) (lf 3473755)) (node (node (lf 11068532865973856010252) (lf 9298122878036193493036) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535388872717) (lf 16846274670) (lf 44535388872717) (lf 44535388872717)) (lf 132507124990184) (lf 117658683621392))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138546787147792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6936768500368374268044) (lf 7896017207143898185774) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344237589254090412032012) (lf 792710509358055432) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7986913395)) (node (node (lf 11476787339) (lf 900827140072210486) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 8855337980866691924032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401685) (lf 101164465455116) (lf 5973401685) (lf 5973401685)) (lf 14020088513050675347548)) (node (node (lf 188423) (lf 1135039055815114819) (lf 188423) (lf 188423)) (node (lf 9224227824150015983770) (lf 1130537656284774412) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852630117) (lf 1062931982679932950) (lf 7852630117) (lf 7852630117)) (lf 3211559)) (node (node (lf 15369412773) (lf 7379472334386467536924) (lf 15369412773) (lf 15369412773)) (node (lf 1026932878649893058) (lf 16845684774) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 62129722466349) (lf 129756868477016) (lf 62129722466349) (lf 62129722466349)) (lf 3195235))) (node (node (node (lf 872488965) (lf 918841536836894748) (lf 872488965) (lf 872488965)) (node (lf 105015240155303) (lf 963865983540953134) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040681615) (lf 96766150705160) (lf 16040681615) (lf 16040681615)) (lf 16980549875)) (node (node (lf 112711552966797) (lf 105558753960000) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091751) (lf 1135017065582329928) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056413) (lf 82473304375316) (lf 2056413) (lf 2056413)) (lf 140204511772910)) (node (node (lf 5972877321) (lf 810742494416699408) (lf 5972877321) (lf 5972877321)) (node (lf 12685058205) (lf 1130504671472320532) (lf 12685058205) (lf 12685058205)) (node (lf 7449944167) (lf 13154779204) (lf 7449944167) (lf 7449944167)) (lf 3424567)) (node (node (lf 12416508069) (lf 8855256896282189807644) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964805) (lf 1130522266074546232) (lf 48933166964805) (lf 48933166964805)) (lf 132507057627309) (lf 3482023))) (node (node (node (lf 13221601413) (lf 963864889196724268) (lf 13221601413) (lf 13221601413)) (node (lf 12953460911) (lf 7896107282434980642868) (lf 12953460911) (lf 12953460911)) (node (lf 5704933395) (lf 7969885227341442498568) (lf 5704933395) (lf 5704933395)) (lf 17114783959)) (node (node (lf 9346855575561) (lf 963880284506996808) (lf 9346855575561) (lf 9346855575561)) (node (lf 106115288719541) (lf 1135024762163740756) (lf 106115288719541) (lf 106115288719541)) (node (lf 2072797) (lf 891794095449096212) (lf 2072797) (lf 2072797)) (lf 3293449)) (node (node (lf 1279072873654419468) (lf 963869282075574288) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953575607) (lf 138000521674774) (lf 12953575607) (lf 12953575607)) (node (lf 16577781927) (lf 7969885260326791331908) (lf 16577781927) (lf 16577781927)) (lf 3342661)) (node (node (lf 15637815433) (lf 7379481350381815316524) (lf 15637815433) (lf 15637815433)) (node (lf 48933703852041) (lf 13154607172) (lf 48933703852041) (lf 48933703852041)) (lf 69826438324271) (lf 3539325))) (node (node (node (lf 11208302727) (lf 1144009973803499566) (lf 11208302727) (lf 11208302727)) (node (lf 16308953267) (lf 900819986669961270) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151126) (lf 792711609138135052) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16443580633)) (node (node (lf 1220629) (lf 1135019269370642508) (lf 1220629) (lf 1220629)) (node (lf 1007679) (lf 1130522262853320712) (lf 1007679) (lf 1007679)) (node (lf 1876131) (lf 91269531746326) (lf 1876131) (lf 1876131)) (lf 3440925)) (node (node (lf 303139) (lf 112155823800336) (lf 303139) (lf 303139)) (node (lf 12953526449) (lf 16845553686) (lf 12953526449) (lf 12953526449)) (node (lf 16175145161) (lf 1062958370958999622) (lf 16175145161) (lf 16175145161)) (lf 3244369)) (node (node (lf 15772016811) (lf 7527172396562072010796) (lf 15772016811) (lf 15772016811)) (node (lf 1044945627757707400) (lf 1130537661385048152) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9372026984762366017710) (lf 105564055535632)))) (node (node (node (node (lf 1335429) (lf 783715955829489692) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 8855256906177794457646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 7231790284410349322248) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16577896691)) (node (node (lf 42332338626571) (lf 963870381587324982) (lf 42332338626571) (lf 42332338626571)) (node (lf 9002857885867424645268) (lf 8855355995265201438784) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777879) (lf 129751768203276) (lf 1777879) (lf 1777879)) (lf 114852565098911132447113276)) (node (node (lf 5838921751) (lf 1144052852273938499) (lf 5838921751) (lf 5838921751)) (node (lf 4362575901) (lf 137998239399950) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 118757322850326) (lf 6778560549) (lf 6778560549)) (lf 3391789)) (node (node (lf 8412526040113556504708) (lf 9297933718055750565916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 16845766736) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 68726792233005) (lf 3342691))) (node (node (node (lf 1409392645) (lf 1080949679992627228) (lf 1409392645) (lf 1409392645)) (node (lf 131403519221903) (lf 9298122879135705120814) (lf 131403519221903) (lf 131403519221903)) (node (lf 15973564558) (lf 828737103596027912) (lf 15973564558) (lf 15973564558)) (lf 16980549813)) (node (node (lf 918828892453707914) (lf 1080969474624847936) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135801968320663) (lf 9371909869724328706120) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728667) (lf 891809493175287828) (lf 1728667) (lf 1728667)) (lf 3162371)) (node (node (lf 5973155861) (lf 1080958476085461008) (lf 5973155861) (lf 5973155861)) (node (lf 16980091037) (lf 85222083919892) (lf 16980091037) (lf 16980091037)) (node (lf 7986864231) (lf 1441872) (lf 7986864231) (lf 7986864231)) (lf 3522875)) (node (node (lf 11879637129) (lf 900805693018800156) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874311) (lf 1130537659237564472) (lf 57729796874311) (lf 57729796874311)) (lf 139104127393965) (lf 3252619))) (node (node (node (lf 1105927) (lf 1144008874291871788) (lf 1105927) (lf 1105927)) (node (lf 16174686381) (lf 7896125296833490157620) (lf 16174686381) (lf 16174686381)) (node (lf 48933972254741) (lf 1044909887320621064) (lf 48933972254741) (lf 48933972254741)) (lf 16577650871)) (node (node (lf 1224988445433233416) (lf 1135017065582231619) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12953526455) (lf 9372081014206750490710) (lf 12953526455) (lf 12953526455)) (node (lf 16980353181) (lf 1062930883168305172) (lf 16980353181) (lf 16980353181)) (lf 3244303)) (node (node (lf 10537312397) (lf 963870381587218448) (lf 10537312397) (lf 10537312397)) (node (lf 17114325175) (lf 85222218137622) (lf 17114325175) (lf 17114325175)) (node (lf 13282160193960349040712) (lf 1044942872669454404) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342663)) (node (node (lf 1044931881714614408) (lf 9297942734051098345516) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 119310502125765) (lf 1130531063107223622) (lf 119310502125765) (lf 119310502125765)) (lf 132507192090799) (lf 3473791))) (node (node (node (lf 11208417415) (lf 900818886352863267) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579237) (lf 9371846809433940754486) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 792714907673067532) (lf 119311441748119) (lf 119311441748119)) (lf 135256306679992)) (node (node (lf 5704687637) (lf 117653516222531) (lf 5704687637) (lf 5704687637)) (node (lf 1548467) (lf 1130537656016338952) (lf 1548467) (lf 1548467)) (node (lf 1892515) (lf 7305739397988488773654) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 1351843) (lf 1144026463994478608) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 11007123492) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 127556637229126) (lf 7449976939) (lf 7449976939)) (lf 3539285)) (node (node (lf 59926403964965) (lf 9298059827641410191404) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679563) (lf 1130538761970434152) (lf 1679563) (lf 1679563)) (lf 62129856913489) (lf 109964249595920)))) (node (node (node (node (lf 1335431) (lf 819740898585133084) (lf 1335431) (lf 1335431)) (node (lf 61026049810447) (lf 900815588623450158) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629957) (lf 81372987424776) (lf 130306960629957) (lf 130306960629957)) (lf 9224480056519836713138)) (node (node (lf 42333143932933) (lf 1144014371850010678) (lf 42333143932933) (lf 42333143932933)) (node (lf 65424767508519) (lf 9371909865326282195008) (lf 65424767508519) (lf 65424767508519)) (node (lf 761931) (lf 96766553358350) (lf 761931) (lf 761931)) (lf 1139548160517701820)) (node (node (lf 117657878806662) (lf 810733698323546128) (lf 117657878806662) (lf 117657878806662)) (node (lf 8389107765) (lf 698140415546802196) (lf 8389107765) (lf 8389107765)) (node (lf 15638241445) (lf 130851950936086) (lf 15638241445) (lf 15638241445)) (lf 3457327)) (node (node (lf 12282355879) (lf 7895990175650529263644) (lf 12282355879) (lf 12282355879)) (node (lf 14430052551) (lf 138004682637422) (lf 14430052551) (lf 14430052551)) (lf 139104127639757) (lf 3309929))) (node (node (node (lf 4630683653) (lf 1144021518205829148) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715651750) (lf 9372080992216517935150) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388905489) (lf 882780299124572168) (lf 44535388905489) (lf 44535388905489)) (lf 2023543)) (node (node (lf 1140973575) (lf 1144019866924638272) (lf 1140973575) (lf 1140973575)) (node (lf 9076626847213796245654) (lf 963882476215369804) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 11812372500) (lf 1810525) (lf 1810525)) (lf 3326211)) (node (node (lf 1261056277933637652) (lf 900815587817930768) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 532543) (lf 1044920335634071572) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 8560172056890246201400) (lf 6912794663) (lf 6912794663)) (lf 3440961)) (node (node (lf 15637733513) (lf 9371846795140289593372) (lf 15637733513) (lf 15637733513)) (node (lf 57729259986953) (lf 1130512371275055172) (lf 57729259986953) (lf 57729259986953)) (lf 9298240007368015970476) (lf 3187075))) (node (node (node (lf 4764803079) (lf 918829992434565166) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 8855401024664405458996) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 9127460872) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204310323383)) (node (node (lf 1543675923) (lf 112161125466188) (lf 1543675923) (lf 1543675923)) (node (lf 1515701) (lf 1130493675550572552) (lf 1515701) (lf 1515701)) (node (lf 1810649) (lf 118757188632596) (lf 1810649) (lf 1810649)) (lf 3457297)) (node (node (lf 6375530511) (lf 963875879145439248) (lf 6375530511) (lf 6375530511)) (node (lf 1441187619047702584) (lf 1044920335768289302) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1621357445551800392) (lf 13153992772) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3539273)) (node (node (lf 1400875) (lf 8855247897879028072492) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 16845946950) (lf 119310502125705) (lf 119310502125705)) (lf 140203907735727) (lf 85766403489808))) (node (node (node (lf 1140924421) (lf 98961684193332) (lf 1140924421) (lf 1140924421)) (node (lf 64324987297813) (lf 1080963973643927606) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 666609716033650700) (lf 135804116066455) (lf 135804116066455)) (lf 134155989614776)) (node (node (lf 99516339626117) (lf 139646433132611) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564851) (lf 96766419492876) (lf 1564851) (lf 1564851)) (node (lf 1990851) (lf 882787995705966614) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 55528894341157) (lf 1135024762163740688) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663171) (lf 1130511269750145062) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 14496235600) (lf 16040943819) (lf 16040943819)) (lf 3539287)) (node (node (lf 11068532865973856059428) (lf 963864884029325356) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1679437) (lf 15838961772) (lf 1679437) (lf 1679437)) (lf 132507192107241) (lf 10939432976)))) (node (node (node (node (lf 1597579) (lf 900809546141335580) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594852366) (lf 9371846805035894243374) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 990904631520952460) (lf 675614716265152520) (lf 990904631520952460) (lf 990904631520952460)) (lf 68727329169461)) (node (node (lf 95118293049483) (lf 900827140743299136) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424633159703) (lf 9298077857433082495048) (lf 65424633159703) (lf 65424633159703)) (node (lf 680011) (lf 7305586274501646270484) (lf 680011) (lf 680011)) (lf 14093884496544902398014)) (node (node (lf 1543675913) (lf 963856087935844368) (lf 1543675913) (lf 1543675913)) (node (lf 12953559221) (lf 1130494775867523092) (lf 12953559221) (lf 12953559221)) (node (lf 16443547845) (lf 11006509092) (lf 16443547845) (lf 16443547845)) (lf 3326259)) (node (node (lf 100617059360903) (lf 7896017197248293535772) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430036103) (lf 2056368) (lf 14430036103) (lf 14430036103)) (lf 132507057823949) (lf 3375473))) (node (node (node (lf 11074084997) (lf 864785697394393132) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959233624260750) (lf 7896071253637961613364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513254010118275088) (lf 9002893888271801679880) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 17114783987)) (node (node (lf 9961448974183116652550) (lf 109956800512067) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737953558581) (lf 9371909871923351961676) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369933) (lf 7305793440084505690132) (lf 8389369933) (lf 8389369933)) (lf 3514795)) (node (node (lf 1269907) (lf 1135002771930857488) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 10403086356) (lf 8523341879) (lf 8523341879)) (node (lf 16577847527) (lf 12348686392) (lf 16577847527) (lf 16577847527)) (lf 3547567)) (node (node (lf 12416491657) (lf 1080949679992766492) (lf 12416491657) (lf 12416491657)) (node (lf 57730333745221) (lf 1130531062973005892) (lf 57730333745221) (lf 57730333745221)) (lf 69826572574827) (lf 3416479))) (node (node (node (lf 4764917767) (lf 963865983540813870) (lf 4764917767) (lf 4764917767)) (node (lf 12282405043) (lf 7379562420672666271798) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 9003056017858387312648) (lf 65426915254343) (lf 65426915254343)) (lf 16577896665)) (node (node (lf 14161191059) (lf 1080976071694614604) (lf 14161191059) (lf 14161191059)) (node (lf 499755) (lf 1130511267736879112) (lf 499755) (lf 499755)) (node (lf 1892581) (lf 129752305074196) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 157236471513102) (lf 963880277192015888) (lf 157236471513102) (lf 157236471513102)) (node (lf 175926223028280) (lf 1130537656955863062) (lf 175926223028280) (lf 175926223028280)) (node (lf 1908967) (lf 127556503011396) (lf 1908967) (lf 1908967)) (lf 3490125)) (node (node (lf 90068884478223274941366282) (lf 9297978762848117375020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 138005084799056) (lf 128106595131529) (lf 128106595131529)) (lf 16040943791) (lf 107213926793232))) (node (node (node (lf 1006739467) (lf 1135006073083625524) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 9298239977124063477814) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270018969750) (lf 675616915288408076) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2089211)) (node (node (lf 98966046916740) (lf 1135024762163740739) (lf 98966046916740) (lf 98966046916740)) (node (lf 1466539) (lf 1130512367516958732) (lf 1466539) (lf 1466539)) (node (lf 7315726437) (lf 8560181045397803286550) (lf 7315726437) (lf 7315726437)) (lf 3260709)) (node (node (lf 10773348927598900822020) (lf 6420241642551826022428) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115943860034904130) (lf 1130533259983028262) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 68726792478797) (lf 15838576720) (lf 68726792478797) (lf 68726792478797)) (lf 3490139)) (node (node (lf 130303739125901) (lf 9371909854331165917228) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162573) (lf 16375832692) (lf 59928820162573) (lf 59928820162573)) (lf 1085498367919587504) (lf 117653516083216))))) (node (node (node (node (node (lf 1106053) (lf 139648916504592) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486564) (lf 8855247898978539700270) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827885064449117683724) (lf 792711608869699592) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7852679219)) (node (node (lf 13624270987) (lf 918834390481076278) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 9298059838636526469184) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401673) (lf 107761535320076) (lf 5973401673) (lf 5973401673)) (lf 14020088513050675347516)) (node (node (lf 450583) (lf 1144046257687216240) (lf 450583) (lf 450583)) (node (lf 1548349) (lf 10403020812) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 1098960780235767830) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 15369281669) (lf 774704903452196892) (lf 15369281669) (lf 15369281669)) (node (lf 918844288368394372) (lf 138001058758712) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 68726792429645) (lf 135255500439656) (lf 68726792429645) (lf 68726792429645)) (lf 3228003))) (node (node (node (lf 1409359877) (lf 85767544659996) (lf 1409359877) (lf 1409359877)) (node (lf 131403519221927) (lf 1080959575597416494) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040648847) (lf 11812274184) (lf 16040648847) (lf 16040648847)) (lf 16443662517)) (node (node (lf 774704907278172292) (lf 963875879145439267) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107859607) (lf 1144024264971288648) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 8560027921910960783380) (lf 1810587) (lf 1810587)) (lf 1148555360443678910)) (node (node (lf 5973155863) (lf 900814488306286608) (lf 5973155863) (lf 5973155863)) (node (lf 16980091061) (lf 1130511268542185492) (lf 16980091061) (lf 16980091061)) (node (lf 7986815079) (lf 13288996934) (lf 7986815079) (lf 7986815079)) (lf 3359035)) (node (node (lf 11208532105) (lf 7379562406379015110684) (lf 11208532105) (lf 11208532105)) (node (lf 57729259987013) (lf 1130531062167699512) (lf 57729259987013) (lf 57729259987013)) (lf 139104127590605) (lf 3277173))) (node (node (node (lf 11074183301) (lf 963864884029186092) (lf 11074183301) (lf 11074183301)) (node (lf 16174686383) (lf 8855337974269622157364) (lf 16174686383) (lf 16174686383)) (node (lf 16309215443) (lf 8560181037701221892104) (lf 16309215443) (lf 16309215443)) (lf 17114783927)) (node (node (lf 44531361898509) (lf 1080973872671359048) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639157) (lf 1144031961552699476) (lf 12416639157) (lf 12416639157)) (node (lf 1810589) (lf 8560181044298291658772) (lf 1810589) (lf 1810589)) (lf 3326217)) (node (node (lf 1279072875734867988) (lf 1080962874132037648) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12953575599) (lf 1130504671606538262) (lf 12953575599) (lf 12953575599)) (node (lf 15503777959) (lf 8560181070686570725444) (lf 15503777959) (lf 15503777959)) (lf 3162439)) (node (node (lf 15637880969) (lf 7527055302971760164908) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874249) (lf 16845930564) (lf 57729796874249) (lf 57729796874249)) (lf 69826438291503) (lf 3359103))) (node (node (node (lf 13355786375) (lf 1144009971319988270) (lf 13355786375) (lf 13355786375)) (node (lf 16308920467) (lf 7896107283534492270646) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038389123694614) (lf 78074720927756) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16443449529)) (node (node (lf 29139004465171) (lf 1144026466477916236) (lf 29139004465171) (lf 29139004465171)) (node (lf 417835) (lf 1130531058946473992) (lf 417835) (lf 417835)) (node (lf 1925351) (lf 96767090229270) (lf 1925351) (lf 1925351)) (lf 3473693)) (node (node (lf 319523) (lf 963882476215304208) (lf 319523) (lf 319523)) (node (lf 869299194305118384) (lf 747687708499165220) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1974505) (lf 13288210502) (lf 1974505) (lf 1974505)) (lf 3375445)) (node (node (lf 8633859947400709554314) (lf 900814489111822380) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258696) (lf 1130538760896692312) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1974385) (lf 105557613084688)))) (node (node (node (node (lf 1597573) (lf 783712101566103580) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488437388) (lf 7379562416274619760686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871749) (lf 7305577260705321746440) (lf 130305886871749) (lf 130305886871749)) (lf 16443662547)) (node (node (lf 24740957921293) (lf 963877534855512118) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 963875879145603136) (lf 1499191) (lf 1499191)) (node (lf 1777865) (lf 792714907807285262) (lf 1777865) (lf 1777865)) (lf 1139548161054703836)) (node (node (lf 118209782145171) (lf 1144052856904466556) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389140541) (lf 1130522263255973902) (lf 8389140541) (lf 8389140541)) (node (lf 15906709733) (lf 8707908120375079010326) (lf 15906709733) (lf 15906709733)) (lf 3440941)) (node (node (lf 1368103) (lf 9371720694350722990108) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 138003206242392) (lf 1630279) (lf 1630279)) (lf 139104396091627) (lf 3178857))) (node (node (node (lf 2483134469) (lf 1134992876326379548) (lf 2483134469) (lf 2483134469)) (node (lf 131403384938639) (lf 9371909855430677545006) (lf 131403384938639) (lf 131403384938639)) (node (lf 15973531790) (lf 8560117987306438590472) (lf 15973531790) (lf 15973531790)) (lf 16443547829)) (node (node (lf 918828892453707908) (lf 1135012670153392192) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7010591510958326464662) (lf 9298239987019668127816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056395) (lf 96766956011540) (lf 2056395) (lf 2056395)) (lf 3227907)) (node (node (lf 5973155849) (lf 1135001672419213328) (lf 5973155849) (lf 5973155849)) (node (lf 1564735) (lf 137998642053140) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 15570698344) (lf 7449927751) (lf 7449927751)) (lf 3350935)) (node (node (lf 15637815463) (lf 7896107269240841109532) (lf 15637815463) (lf 15637815463)) (node (lf 44535120453641) (lf 1130538758749208632) (lf 44535120453641) (lf 44535120453641)) (lf 9298240007368016167116) (lf 3277175))) (node (node (node (lf 1006706695) (lf 810743601377476654) (lf 1006706695) (lf 1006706695)) (node (lf 132504104607917) (lf 8855355988668131672116) (lf 132504104607917) (lf 132504104607917)) (node (lf 64327135043605) (lf 1062924286098538504) (lf 64327135043605) (lf 64327135043605)) (lf 140204310421719)) (node (node (lf 1225023080250851340) (lf 1135017070347386952) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1515703) (lf 1130484879457419272) (lf 1515703) (lf 1515703)) (node (lf 8523604055) (lf 9932767252) (lf 8523604055) (lf 8523604055)) (lf 3375377)) (node (node (lf 12684861589) (lf 1080963973643681808) (lf 12684861589) (lf 12684861589)) (node (lf 17114325167) (lf 82471627128854) (lf 17114325167) (lf 17114325167)) (node (lf 1621357445551800420) (lf 1062957271447371844) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3375433)) (node (node (lf 1044936279761125512) (lf 9371729710346070769708) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128106595147973) (lf 1130533262130511942) (lf 128106595147973) (lf 128106595147973)) (lf 16175194343) (lf 3506559))) (node (node (node (lf 13355901063) (lf 900818892459933748) (lf 13355901063) (lf 13355901063)) (node (lf 31339638464533) (lf 7896125297933001785398) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 6789068428839538032652) (lf 135804250415303) (lf 135804250415303)) (lf 135256306548920)) (node (node (lf 29139004465157) (lf 138546787287107) (lf 29139004465157) (lf 29139004465157)) (node (lf 1548459) (lf 1130538755527983112) (lf 1548459) (lf 1548459)) (node (lf 1990891) (lf 828744800177422358) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 1368227) (lf 117653516222480) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 16845668388) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 135253218738246) (lf 16040960235) (lf 16040960235)) (lf 3408215)) (node (node (lf 59926403964941) (lf 9371846803936382615596) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772262603) (lf 15570526312) (lf 15772262603) (lf 15772262603)) (lf 62129722695761) (lf 112161125400592)))) (node (node (node (node (lf 1597575) (lf 864780749122306076) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 7896107279136445759534) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 6124994647185017716744) (lf 121509793800333) (lf 121509793800333)) (lf 2007157)) (node (node (lf 42334217674757) (lf 1144014369366499382) (lf 42334217674757) (lf 42334217674757)) (node (lf 65424767508503) (lf 918844280784126024) (lf 65424767508503) (lf 65424767508503)) (node (lf 778323) (lf 11812323342) (lf 778323) (lf 778323)) (lf 9335178535360133824700)) (node (node (lf 117659959222418) (lf 900805692213133328) (lf 117659959222418) (lf 117659959222418)) (node (lf 4094009373) (lf 675621316220600340) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 134150485868566) (lf 16443613413) (lf 16443613413)) (lf 3506479)) (node (node (lf 15503581351) (lf 8855220867485170778140) (lf 15503581351) (lf 15503581351)) (node (lf 15503794375) (lf 138005085290612) (lf 15503794375) (lf 15503794375)) (lf 139104127639725) (lf 3342697))) (node (node (node (lf 4630814725) (lf 783720904101576748) (lf 4630814725) (lf 4630814725)) (node (lf 8781442908838841073806) (lf 7379517383576880857140) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843418129) (lf 7969876220142187741192) (lf 62127843418129) (lf 62127843418129)) (lf 69826975260759)) (node (node (lf 3154255887) (lf 918844280247222339) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 1080976068271833164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 828743700665794580) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 1261056277933637640) (lf 918829986595848208) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8523358271) (lf 1130531059751780372) (lf 8523358271) (lf 8523358271)) (node (lf 16040927463) (lf 107764488110136) (lf 16040927463) (lf 16040927463)) (lf 3473729)) (node (node (lf 12416589989) (lf 7896125283639350624284) (lf 12416589989) (lf 12416589989)) (node (lf 48933703852101) (lf 107762542051396) (lf 48933703852101) (lf 48933703852101)) (lf 9298226494919463764140) (lf 3219847))) (node (node (node (lf 1543626759) (lf 95668451049518) (lf 1543626759) (lf 1543626759)) (node (lf 3691421747) (lf 9371909858729212428340) (lf 3691421747) (lf 3691421747)) (node (lf 102762974708232082422267924) (lf 8560262102494514708488) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 140204310192311)) (node (node (lf 3422740499) (lf 112155823800387) (lf 3422740499) (lf 3422740499)) (node (lf 1581241) (lf 1130494775062216712) (lf 1581241) (lf 1581241)) (node (lf 1802456) (lf 8707908119275567382548) (lf 1802456) (lf 1802456)) (lf 3490065)) (node (node (lf 157234323701774) (lf 1080969471201902608) (lf 157234323701774) (lf 157234323701774)) (node (lf 1441187619047702584) (lf 1130531059885998102) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1621357445551784008) (lf 8560262135479863541828) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3375437)) (node (node (lf 3154485291) (lf 7379517379178834346028) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 138004279394384) (lf 128106595147913) (lf 128106595147913)) (lf 16175194287) (lf 107212852920336))) (node (node (node (lf 4899086345) (lf 963869287243235380) (lf 4899086345) (lf 4899086345)) (node (lf 93091568025198314593337364) (lf 8855401025763917086774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108004270019068102) (lf 7969660049559096819724) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1024123)) (node (node (lf 810733704834072708) (lf 1080981565829988387) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564843) (lf 1130504670935449612) (lf 1564843) (lf 1564843)) (node (lf 1990819) (lf 8560172038198548529174) (lf 1990819) (lf 1990819)) (lf 3522847)) (node (node (lf 55528357404677) (lf 1144031961552699408) (lf 55528357404677) (lf 55528357404677)) (node (lf 1728707) (lf 1130512369261789222) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 1062977062656868432) (lf 16040943787) (lf 16040943787)) (lf 3359067)) (node (node (lf 11068532857727317475340) (lf 1080958476085788716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 42336231399437) (lf 16846258284) (lf 42336231399437) (lf 42336231399437)) (lf 132507192107185) (lf 5637693456)))) (node (node (node (node (lf 1335443) (lf 900805692213452828) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594819598) (lf 7896125293534955274286) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1062970472097464460) (lf 8559964864919107715080) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 64328208916533)) (node (node (lf 95118293049477) (lf 918839888039215168) (lf 95118293049477) (lf 95118293049477)) (node (lf 93694038668630720082395158) (lf 9371864833728054919240) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12765696389844770111562) (lf 675621313334919188) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 14093884496544365527102)) (node (node (lf 3825393685) (lf 1080949679992307728) (lf 3825393685) (lf 3825393685)) (node (lf 12953559213) (lf 96767426330644) (lf 12953559213) (lf 12953559213)) (node (lf 16443547813) (lf 8707691956389057855526) (lf 16443547813) (lf 16443547813)) (lf 3391797)) (node (node (lf 127005875364007) (lf 8855247889082935050268) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 1130511270958104632) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132507057823917) (lf 3408241))) (node (node (node (lf 13221568645) (lf 900814488306286627) (lf 13221568645) (lf 13221568645)) (node (lf 11879702701) (lf 8855301945472603127860) (lf 11879702701) (lf 11879702701)) (node (lf 12396716465226405969936) (lf 9076680864566774104072) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 16577880279)) (node (node (lf 11745222795) (lf 109964249694280) (lf 11745222795) (lf 11745222795)) (node (lf 3825655861) (lf 9298239989218691383372) (lf 3825655861) (lf 3825655861)) (node (lf 6241755165) (lf 882786896194338836) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 1269899) (lf 900818886352863248) (lf 1269899) (lf 1269899)) (node (lf 516143) (lf 16845537300) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 118759604551736) (lf 16040911047) (lf 16040911047)) (lf 3195205)) (node (node (lf 15637717129) (lf 8855401011470265925660) (lf 15637717129) (lf 15637717129)) (node (lf 48933166948361) (lf 1130533261996294212) (lf 48933166948361) (lf 48933166948361)) (lf 62129856929839) (lf 3441021))) (node (node (node (lf 4765048839) (lf 1080959579020197934) (lf 4765048839) (lf 4765048839)) (node (lf 12148170899) (lf 7896071254737473241142) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 9076842994153359736840) (lf 65426915254295) (lf 65426915254295)) (lf 16577896633)) (node (node (lf 12013723795) (lf 1080976068271767619) (lf 12013723795) (lf 12013723795)) (node (lf 1007677) (lf 1130512367248523272) (lf 1007677) (lf 1007677)) (node (lf 1925349) (lf 134150351650836) (lf 1925349) (lf 1925349)) (lf 3490073)) (node (node (lf 1288081174635397134) (lf 1080973869248479248) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 175926223011896) (lf 1130538756467507222) (lf 175926223011896) (lf 175926223011896)) (node (lf 16175145189) (lf 129755526299716) (lf 16175145189) (lf 16175145189)) (lf 3539277)) (node (node (lf 11745468587) (lf 7379562415175108132908) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906121) (lf 1269840) (lf 128107668906121) (lf 128107668906121)) (lf 17114718439) (lf 95668450738192))) (node (node (node (lf 2885804043) (lf 1144013272338382900) (lf 2885804043) (lf 2885804043)) (node (lf 103915996881045) (lf 7527172407557188288576) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108003719927611542) (lf 82472767504396) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056435)) (node (node (lf 98966516703364) (lf 1135024766928781398) (lf 98966516703364) (lf 98966516703364)) (node (lf 2056371) (lf 85221547048972) (lf 2056371) (lf 2056371)) (node (lf 7852597349) (lf 108861718052886) (lf 7852597349) (lf 7852597349)) (lf 3309861)) (node (node (lf 12148121765) (lf 6641602571436743295004) (lf 12148121765) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 1130537658029604902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792478765) (lf 16509747280) (lf 68726792478765) (lf 68726792478765)) (lf 3539291)) (node (node (lf 97318390243469) (lf 9298239971626505338924) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458639373) (lf 16846323828) (lf 51132458639373) (lf 51132458639373)) (lf 132507124990128) (lf 131948912074768))))) (node (node (node (node (node (lf 1138821) (lf 139646432993296) (lf 1138821) (lf 1138821)) (node (lf 8707655931444491223180) (lf 7379517380278345973806) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 6051198663690790535176) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7986896979)) (node (node (lf 7453250302387237781643) (lf 100061195821110) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 9371846814931498893376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385289) (lf 1062926485121794060) (lf 5973385289) (lf 5973385289)) (lf 14020088513050675216444)) (node (node (lf 712727) (lf 1144046255204073539) (lf 712727) (lf 712727)) (node (lf 4362575925) (lf 16845471756) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 1107967979624726550) (lf 7852564549) (lf 7852564549)) (lf 3326247)) (node (node (lf 125906229502117) (lf 7895981168451274506268) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 138001864065092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68726792429613) (lf 3260771))) (node (node (node (lf 2483101701) (lf 107212853379100) (lf 2483101701) (lf 2483101701)) (node (lf 105015240155279) (lf 1135002771931168814) (lf 105015240155279) (lf 105015240155279)) (node (lf 15973564614) (lf 7231952413996934955016) (lf 15973564614) (lf 15973564614)) (lf 139104664576181)) (node (node (lf 918820095354028164) (lf 963875884313002048) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135801968418983) (lf 8855401035659521736776) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728715) (lf 8560036929110215540756) (lf 1728715) (lf 1728715)) (lf 140204511772862)) (node (node (lf 3825377289) (lf 918828887084204048) (lf 3825377289) (lf 3825377289)) (node (lf 12684992669) (lf 891797948303196180) (lf 12684992669) (lf 12684992669)) (node (lf 7047274567) (lf 118759067680848) (lf 7047274567) (lf 7047274567)) (lf 3391803)) (node (node (lf 15637733541) (lf 7896071240443822080028) (lf 15637733541) (lf 15637733541)) (node (lf 40136939708425) (lf 1130533261190987832) (lf 40136939708425) (lf 40136939708425)) (lf 139104127590573) (lf 3309941))) (node (node (node (lf 13221666949) (lf 1080958479508570156) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607919) (lf 9298059832039456702516) (lf 132504104607919) (lf 132504104607919)) (node (lf 1089988771729391762) (lf 108860778528776) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16577781975)) (node (node (lf 44531361898505) (lf 1080973869248479299) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639157) (lf 9298239994716249522262) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 108861583835156) (lf 16980353229) (lf 16980353229)) (lf 3178765)) (node (node (lf 1279072875734867980) (lf 900819985864507408) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 17114341567) (lf 1130511268676403222) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266164902) (lf 108864805060676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211591)) (node (node (lf 828759099600830600) (lf 7895990184446622285868) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57730333745161) (lf 138001997496390) (lf 57730333745161) (lf 57730333745161)) (lf 13503521126143666995246) (lf 3383707))) (node (node (node (lf 10134610055) (lf 819754099167117364) (lf 10134610055) (lf 10134610055)) (node (lf 8929043885775664726162) (lf 8855337975369133785142) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748167) (lf 6051198665889813790732) (lf 119311441748167) (lf 119311441748167)) (lf 15638143161)) (node (node (lf 3557007381) (lf 1144026463994478659) (lf 3557007381) (lf 3557007381)) (node (lf 11585104751533025017898) (lf 1130533257969762312) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1990887) (lf 1044931880640380950) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 352291) (lf 1080976068271767568) (lf 352291) (lf 352291)) (node (lf 565315) (lf 1130504672546062372) (lf 565315) (lf 565315)) (node (lf 16175145161) (lf 8560262136579375169606) (lf 16175145161) (lf 16175145161)) (lf 3391829)) (node (node (lf 1417261) (lf 7896107278036934131756) (lf 1417261) (lf 1417261)) (node (lf 1044953874296242312) (lf 16846094424) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 62129856946281) (lf 109962102112272)))) (node (node (node (node (lf 1138823) (lf 810737553593761820) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 7896071250339426730030) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 666607517010395144) (lf 112713566560397) (lf 112713566560397)) (lf 16443662515)) (node (node (lf 42333143965709) (lf 1135007172595253302) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772796967) (lf 8855401031261475225664) (lf 31339772796967) (lf 31339772796967)) (node (lf 778333) (lf 7305577264003856629774) (lf 778333) (lf 778333)) (lf 1139548161054703804)) (node (node (lf 118209782145159) (lf 774704900767711248) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074925) (lf 10403037198) (lf 4094074925) (lf 4094074925)) (node (lf 16443580645) (lf 127553416003606) (lf 16443580645) (lf 16443580645)) (lf 3457325)) (node (node (lf 10847144907794593103878) (lf 7379481341585722294300) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736542807803314182) (lf 138004279984232) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 132507057873101) (lf 3211625))) (node (node (node (lf 4630618117) (lf 1135014318951071772) (lf 4630618117) (lf 4630618117)) (node (lf 131404458745999) (lf 9298239972726016966702) (lf 131404458745999) (lf 131404458745999)) (node (lf 130855441318030) (lf 101164197019656) (lf 130855441318030) (lf 130855441318030)) (lf 139104664461493)) (node (node (lf 1171471) (lf 1135012667535679552) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 9372026963314640552008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1663131) (lf 972874286468104212) (lf 1663131) (lf 1663131)) (lf 3293443)) (node (node (lf 1261038683465875464) (lf 1144008871808172048) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362592311) (lf 972862741596012564) (lf 4362592311) (lf 4362592311)) (node (lf 7986798663) (lf 15839133804) (lf 7986798663) (lf 7986798663)) (lf 3375425)) (node (node (lf 12416508041) (lf 8855337961075482624028) (lf 12416508041) (lf 12416508041)) (node (lf 57730333745223) (lf 12349300792) (lf 57730333745223) (lf 57730333745223)) (lf 9298240007368016167084) (lf 3342711))) (node (node (node (lf 1543577607) (lf 864786796906020910) (lf 1543577607) (lf 1543577607)) (node (lf 16174817457) (lf 963869282075836468) (lf 16174817457) (lf 16174817457)) (node (lf 102762974726248130400632900) (lf 1098953083654373384) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140204310421687)) (node (node (lf 1225023080250851336) (lf 1144024264971190339) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12953526453) (lf 698140414741495816) (lf 12953526453) (lf 12953526453)) (node (lf 778327) (lf 8560262109091584475156) (lf 778327) (lf 778327)) (lf 3408145)) (node (node (lf 14832345229) (lf 900825483422728208) (lf 14832345229) (lf 14832345229)) (node (lf 1144019871287656622) (lf 137998776270870) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 13282160193960349040712) (lf 1098986069003206724) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3424585)) (node (node (lf 1044936280432230536) (lf 7379508371979579588652) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 110514274869385) (lf 1130538759688732742) (lf 110514274869385) (lf 110514274869385)) (lf 132507192058031) (lf 3539327))) (node (node (node (lf 13356032135) (lf 918833290969448500) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864357) (lf 8855355989767643299894) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441649815) (lf 7231790286609372577804) (lf 119311441649815) (lf 119311441649815)) (lf 1108019664322756792)) (node (node (lf 46732801187861) (lf 138551552344148) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548443) (lf 10402988040) (lf 1548443) (lf 1548443)) (node (lf 1925315) (lf 101165136543766) (lf 1925315) (lf 1925315)) (lf 3440927)) (node (node (lf 1400995) (lf 131948912214032) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 138000521805862) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 1044953867785797712) (lf 15906726091) (lf 15906726091)) (lf 3424599)) (node (node (lf 59926403915789) (lf 7896125292435443646508) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925323) (lf 16846225512) (lf 1925323) (lf 1925323)) (lf 1657386792662171728) (lf 112155286855696)))) (node (node (node (node (lf 1204363) (lf 864776894858919964) (lf 1204363) (lf 1204363)) (node (lf 11142112669538808283150) (lf 8855337970971087274030) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886822541) (lf 7231799291609604079624) (lf 130305886822541) (lf 130305886822541)) (lf 68727329415221)) (node (node (lf 42334217805837) (lf 900825489529700416) (lf 42334217805837) (lf 42334217805837)) (node (lf 30239992635415) (lf 7896125307828606435400) (lf 30239992635415) (lf 30239992635415)) (node (lf 778315) (lf 9530114062) (lf 778315) (lf 778315)) (lf 2089087)) (node (node (lf 963870385950048390) (lf 918820090991050768) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107757) (lf 1130493676355878932) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 135249997512726) (lf 15906676933) (lf 15906676933)) (lf 3277107)) (node (node (lf 12282290311) (lf 9297942725255005323292) (lf 12282290311) (lf 12282290311)) (node (lf 13490512007) (lf 138005219508342) (lf 13490512007) (lf 13490512007)) (lf 130307900154029) (lf 3244399))) (node (node (node (lf 9463472261) (lf 810742501865848876) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715651726) (lf 8855256909476329340980) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843385361) (lf 8560172030501967134728) (lf 62127843385361) (lf 62127843385361)) (lf 69826975031351)) (node (node (lf 3154239499) (lf 918844288233209928) (lf 3154239499) (lf 3154239499)) (node (lf 9076653868811560468630) (lf 8855401037858544992332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 8560117993903508357140) (lf 8389369941) (lf 8389369941)) (lf 3449251)) (node (node (lf 1261056277933621256) (lf 963865983540641808) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4228309039) (lf 1130537656821645332) (lf 4228309039) (lf 4228309039)) (node (lf 16577798375) (lf 108863999754296) (lf 16577798375) (lf 16577798375)) (lf 3506497)) (node (node (lf 11879620745) (lf 8855355975473992138780) (lf 11879620745) (lf 11879620745)) (node (lf 57729796874309) (lf 138001863278660) (lf 57729796874309) (lf 57729796874309)) (lf 9298240007367613317292) (lf 3375485))) (node (node (node (lf 2617368583) (lf 95663149309998) (lf 2617368583) (lf 2617368583)) (node (lf 7717953587) (lf 9298239976024551850036) (lf 7717953587) (lf 7717953587)) (node (lf 102762974726248130400518164) (lf 118756383326216) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9372058511608756486326)) (node (node (lf 10134659219) (lf 112163272949836) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 138000521560072) (lf 516157) (lf 516157)) (node (lf 843877) (lf 9003056024455457079316) (lf 843877) (lf 843877)) (lf 3522833)) (node (node (lf 157236471185422) (lf 918844280247222288) (lf 157236471185422) (lf 157236471185422)) (node (lf 1441187619047702584) (lf 1130533258909286422) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16175145191) (lf 118760409858116) (lf 16175145191) (lf 16175145191)) (lf 3391821)) (node (node (lf 7181017131) (lf 7896026213243641315372) (lf 7181017131) (lf 7181017131)) (node (lf 128107668906181) (lf 138004547862608) (lf 128107668906181) (lf 128107668906181)) (lf 17114718443) (lf 94568939094032))) (node (node (node (lf 9740205138888510980100) (lf 963869282075697204) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93091568025198314593222676) (lf 9298122883533751631926) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 972895731106496662) (lf 8559955859918876213260) (lf 972895731106496662) (lf 972895731106496662)) (lf 1040507)) (node (node (lf 85771907383428) (lf 1080981565829988419) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564827) (lf 882790748511567884) (lf 1564827) (lf 1564827)) (node (lf 8929278100447367282850) (lf 107762206408726) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 10773348927599370608674) (lf 1135039055815114768) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1613893) (lf 137999850012710) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 1108013059601662032) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391835)) (node (node (lf 11068532865973856059404) (lf 8855401020266358947884) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928820162629) (lf 1130537662861443182) (lf 59928820162629) (lf 59928820162629)) (lf 132507192074417) (lf 117653515821072)))) (node (node (node (node (lf 1597587) (lf 900827138327379996) (lf 1597587) (lf 1597587)) (node (lf 97318524510375) (lf 8855355985369596788782) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854107422429315212) (lf 82472499068936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13724936101522781798452)) (node (node (lf 112710479093893) (lf 918839882200670272) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407855638) (lf 963880277192114248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 8559964871516177481748) (lf 1810643) (lf 1810643)) (lf 115457101795695841518534718)) (node (node (lf 5972877333) (lf 1144000075715018768) (lf 5972877333) (lf 5972877333)) (node (lf 16980123837) (lf 138000521658388) (lf 16980123837) (lf 16980123837)) (node (lf 15369543845) (lf 882796791798988838) (lf 15369543845) (lf 15369543845)) (lf 3424565)) (node (node (lf 8486322024707295297670) (lf 7379517370382741323804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 1130512370469748792) (lf 1646665) (lf 1646665)) (lf 139104396091597) (lf 3441009))) (node (node (node (lf 10000375941) (lf 900814494413422636) (lf 10000375941) (lf 10000375941)) (node (lf 106114751783085) (lf 7527172400960118521908) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 107761266884616) (lf 1728595) (lf 1728595)) (lf 16577880247)) (node (node (lf 11745222791) (lf 963880282359513160) (lf 11745222791) (lf 11745222791)) (node (lf 4362543159) (lf 9372026965513663807564) (lf 4362543159) (lf 4362543159)) (node (lf 8389369885) (lf 8560172037099036901396) (lf 8389369885) (lf 8389369885)) (lf 3178761)) (node (node (lf 1286173) (lf 918833285130780688) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 738675561106538518) (lf 8523341871) (lf 8523341871)) (node (lf 16040911015) (lf 127555697705016) (lf 16040911015) (lf 16040911015)) (lf 3227973)) (node (node (lf 12416589961) (lf 9298122869240100470812) (lf 12416589961) (lf 12416589961)) (node (lf 57729259970569) (lf 1130537660042870852) (lf 57729259970569) (lf 57729259970569)) (lf 69826572574823) (lf 3473789))) (node (node (node (lf 9597689991) (lf 1135002774548742190) (lf 9597689991) (lf 9597689991)) (node (lf 16308936883) (lf 8855301946572114755638) (lf 16308936883) (lf 16308936883)) (node (lf 65426780905495) (lf 127552476479496) (lf 65426780905495) (lf 65426780905495)) (lf 16577798361)) (node (node (lf 14161207443) (lf 1080976073842098252) (lf 14161207443) (lf 14161207443)) (node (lf 516147) (lf 85221278613512) (lf 516147) (lf 516147)) (node (lf 1990885) (lf 90170020102166) (lf 1990885) (lf 1990885)) (lf 3375389)) (node (node (lf 1581213) (lf 1135017065582231568) (lf 1581213) (lf 1581213)) (node (lf 12953575601) (lf 10403102742) (lf 12953575601) (lf 12953575601)) (node (lf 15638241481) (lf 972886377069412422) (lf 15638241481) (lf 15638241481)) (lf 3178833)) (node (node (lf 15772000427) (lf 7896071249239915102252) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296258756) (lf 2056272) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16040911023) (lf 98966985670672))) (node (node (node (lf 9597722763) (lf 1144013269854871604) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 900825484228100160) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 96766419140620) (lf 1777753) (lf 1777753)) (lf 2056427)) (node (node (lf 1237015) (lf 1144031964036055126) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 137998105182220) (lf 2056363) (lf 2056363)) (node (lf 7047258181) (lf 972859988790345750) (lf 7047258181) (lf 7047258181)) (lf 3326245)) (node (node (lf 11611185285) (lf 6715389547731715719196) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 1130538757541249062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727060930637) (lf 8707908156658962727000) (lf 68727060930637) (lf 68727060930637)) (lf 3318163)) (node (node (lf 130304007577765) (lf 9372026947921477763116) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 16846340214) (lf 59928551661581) (lf 59928551661581)) (lf 132507124957360) (lf 131954482479120))))))
set_option maxRecDepth 524288 in
private def p23043 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39c2761ce310aa13b0673c854e9d7f0fac21347678f761d9a738c36709fe39c275ec6e106a50dfe1b3837e9d4305940c84e9f82ca14a47504e8782ca3a7c10a8e869d77030c03b419f80d605b4155819e9d73149c1c74eb789fa395a75ac0bd00411e562938e7a8d8b1b143ca854e8d4b1784352474980da1d22759c37100da11cc1ce470780a214c43834eb1827e3abe1a881609d5b0fac2584eab8a0e113431047978f561e5a754c03d00f11c963e3872505cd0a2619082889d4f0a447454783807201e2383ce370c0618e43c187069d37192c159445b80ba116a3a5c05d0e9638da1c4c36f07111cf639e87b500ba3a6a752c2ed04613a8e01b80789d430a440c84e69894e11d222dc45b082a38da731c3eb085538de0b28e368e9314e41b883d11cc51c161b4829b1cd23a2c20ac7050e91103e20a840f09611d2e3a587069c0b0dc429b83d11c093a7e296838e9d3b052c01f80a68f5f18ec27b42a98c1e0c0a153c2a705520c0a3c1c72d0f5d1d063da878309b11ac635887409d371d1c3d24e898a223a2274cc16500a238de2988e369d2f15b42d84e9588b20a3408b4e8986de3a22749c6d50dd93a460f183028d831b0439e4e8f805239d2746c1650a620a6c0c84e89808e3a22745c1650a660642744c3d707113a1e3a48705031d1d2e396874b0f49116e1b4852f08b60e426d7c005002a36ba742c005002203da741c76f0e8d39de00280111ced1c163bf87049d0313b42f14e7f89f6154273ec5511cf70e3c73cce230f1939de0a580f69ceb0d9c283844906fd38a61b883cf1c5139ce305851b09ed39c6225837e9cdf146c7154e6d86de36ba735c03f029638e272ec29b1cb939a6297845f07211b0e3bf86c2856b1504032839c85670acc17982b49c37058c70d4e5d82ca3972733c117001201e2732c1650526064471885528d971eac36544f389e6139c731c46f0739398600480050221397e00281129cbb14a402c81908517190c3228114850f0a2c17582869cb736640ac4e07872611d26f0c5d10d4504661a68de0822b046400881148b6f191470345b387d610a226ec5b709ba16ca72cc67509760244349858b03ee1efc387c7a30e1d02162168427010a030272bc5270aa139560ea821a9ca715b42f14e5180fe0292727c3490559393626d84dd0bc5392e36b84050e761d726d2c21b0cee36923cac72d0f29392628b8dd09c8f035c07d4e4580fe0302721c07f015139060b6819f8a86067a205c345081538fe3e7872b85ce1cec39547238f621c8a71ec67b1b9138ee1b7851f071538e603f80a68d7f014c35f4e378526064271ac01309ed1e96299838f86d20e3a37dc6fb0f321e92719c04701ed14fe0b6853f09ed11ae06f846b088d1be603b86f90d831ed43604e319b561e323afce230ebd1afe1b4838f00ee1d143d986be9c5f2eac1368b368ed31ec43b44e2d8bc203042144e2b86de0f64714c03d0711389e27b867d0c2212c2712c33106a90df61b3837c9c471ecc3a2417982c605e2342c6750d09388603080788d0719d43414e1d8cfa387270fc36709fe0edc1be4e1d8c1a12c270dc26d0a0200c40bd4e1989fe0eec2a8408383ba020c06040ad81ae03da055c0ab000e02b232ac67b0caa1a9a70bc339020a05626fec3311bf91a4e18b858b0d11124e33d83470d4e14ec18f84c30d2615b407e440b83ba08fc11b4405880a124c2054d9f897615fc6cf4e158cf60d1c3544e1388c6384635b86ee9c1f131c3494e0d87de19fc2eb86a905ea15da07ec6790d221a4c305851509ed03e607c800901f9382e02383848db71ec436d46a5869a1a92704c5110705381e1a586a49c0b11b41ce4e03898a0582700c263060537fe12d82ae9bfb0c341ac4dfb8f661e326fcc0d7022d37de28b841307051e9e28b841307151ac635887a69beb37c43c74df38222005c0604df18f6a1be237fc0d7008a09fc07d46b58d6a1bfa043c13d010d088e111821f060537be29e8545046537b62608deb87d6106a6f4c17f0041379e2dc82369bcb05b40cf4de381ae04426f0c67b0bc21aa26efc4c3064a377633c86928edf1ed439e470b8f761c2a35bc6b70edd376e12183648dfb1d043bf86fc9bb30c746e34dd78e3e1ec437146a58cf61a926eac73d0f6a1e3a6e9c335067e28326e8c56d0b5d1e6e3cd85ee9b9f07741194dcd8dce1f023e2c0890af2371a3cdc7c50f8e1e6a3d0c5ef0d731ae43d04dbd862a36f26e5c2b705f608ea6e4c16f02e20c0a6e3c1dd041136c633a8db09b8b1ae436980cc8dc31cc436ac7bb0dc11aee35d86d49b870c3418489ea9b8309d4398871d8f761c726dfc37306ea12c23cec44108c517c63ce85f09b7b12fc2c086889b73096c6dc4dbb861a0c2c4d84db983ba0c841814db7897e05126dac7b90e6136ce198832f140d36c625f86869b5f146c1c44dad8dee36ae3d987009b5336441ad4da78f9e1ce61aa86bd8d7a1ce26d2c69d0f961c4e3d187129b47086c3cd87118f8e1c426d0c0d70041367e2f786890f3b1e743dcc7bb0f713676199835902b6366e39786eb8f8e1baa6ccc7cd0de71e043794d978f8e1f126cac0890411364e17582ae9b231f143e3872e9b1f0c2c1ac808d0e6e051c373c6bb0dcd363604681471b1703341aec6e10f761b3a1adc35d05ae0d6a6c4c2bf065e0d6a6c3c3ef084d) (q (ReplayFast.packedGroup 6 0x10ba7b9c5e1046908e632186a6846b08e417a82349ee3190c6f04f6f8c861a927b6c06907393dae0c982b28ba7174c6c8471b8e361a220aec0ff015e0572119ce71046536461a686a886ab0d546c8869a9ed3130c6ee4f6783aa1e027b2c09119153d8e24f84789e9b3acc3d682ae8f7b3d343de4f618b823d7e1a084d10d39021e1f880869ebb0c5c18a89b09e6b038c79a4149862a052430d86e90f860e42740c4e71d013d6e25d86889bcf02bc6f34f598e2a086a7abc6450d4d3d5633b867515611c5637987149ea7147428c86949ea307540fb43918b1612ec1c8470d86563772345c4bb0d150b7e1848f510e620d5417082df03ee09d438f870c9ea31c2c38e81f705ca09d27a7c62b0d213a5e28a8e96892b12542294f4d8ed2114a3bcc6af0ef116462ce859109ed3d2e19a869a9e930c4c30d86869e7b0ca479e4f4784b60a123e0c51707111c6e38d87c09e8b18cc7a1c0ff056536d66da86889e830ca426186909e7f1cb42004f3d89863cc279dc6e90ed53ce618c84bf0af21a2279bc17d05053cd630a82849e43137c7904f33886a1e22798c5a11bb91e6e3cd869c9e5f0d0434d8f2d9b32056a795c0e702893ca624b8406846f0d1411b4f278c6e1a6a792c2550e493c2678484009e473c8c2014149861e12d404b80ef02913c8e3ac86e48e5b1cb43e047bb808e1eea790c4ed0b593c7e07f8633056133860c9823098431b4c3784c1586920a8411d405b99c2308402e805b182930866708c2100b23062670c04f00a2014c6704e7387aa39ca6d0c0671b410596299816481b3036413345758aea0c0a39ec4350e793b562268ed49e3b09a40bd4f1b8a52386239ec73d06f91d1628587448c1f0c0c30782669e33010c1c24f1787960e2278ac3cb07093c4e28d838a9e23110424e46c58a4e0ecc01385010d8915d62ba81e49d77008c0268eba9e1f147c02483888d8b1b1403b4ec188ce12c2291c5231d813c360238e6c9e17101c784c7590e513c1e21084b09e0b052c7284f0184de3c02781c50b06f93c06284817a9dff0e9c1c74e658a163992363c52d0046032435f43ed87da15da355c25b0561026635586c701313bf62a5837c9df701641488ea08e87096c1a482b08d6b1d0c35a817a9df300ec03c4ef78a1605e437e837e9c7f0bd410446999c7e1a623a2c0350e8a05ea77ac62309ed02060fd857101013bce1a183649de3105c1c54eef894e10aa776ce0309a939f629384ff1cf93bae27285ac9dd315d4040c08103c9152e6ea854a9dcf0fdc70f4ee587d61062771c4c30d193b863d184d49d3f016474f4e9589fe3a52760c38f0bd63b0276fc78d1dbb388c3d24edb89f617b42a74ed989fe064276bc4fd0aa136360178d8c9dab141c1bf4ed3820e041453246c98212063a05dc6c90175000e00180ba870f00f428883869da300f4753c06500f11b2e148841480071b2c00145558ec61cfa2a9c55509ae154a743c5171d9139ce03287aa9b970d246e54e6785f60ada732c3f906f939660308e210012044a71dc72f06ad36f66de84ff00661e3c3b7837e9be71bac0ac4dbd89fe153a6cfc53d073910563d284151d1536361fc8e1e8f8f19cc30586708f77145c1c347b58ac2197c331861309ed1ece25384288f6314441c447ad8a8a0e723d5c53907391e8e25084288f33019c733478b8a5239923c4c6751b3d1e1e18a8d8c8f0b14b47434781862e39623bfc0491c751df60338df28e0f0a4c383475b86de39ca382c05d0e091a4e02e8ea68d1719d43494493892638521c8c6750d1505de0b1817682f7058c0bd437b86ce0dea0c7c369072105960b2818e8d3319dc34c469f8cee1a7a34dc6770d351cee33a8dbc8d0f19d434346898cea1a2234ec6770d391bd639d86f48dd31cec37446d78e761b5a38dc7810e351cb63c0875a8dbb1e0436e47098e5a1c22359c72d0d651abe3bf86ae8eb31e8c3ac47518f461d42369c7a30da51d3e3d8874e8e3f1ec438f47198f761c6238bc7bb0e2d1d5e3dd87568e4f1f1c39347218f8e1c82356c7990d591dee3cc87ac8ec71eac3b141db8f6a076a355c7b30d5513663c584d88ef31e2426c47778f0e13623bac78509b112763be849c8e531de424e47278eea127238dc77b09391c663bb849c85cf1ca417347178e4e0b9a12cc71904b11c2638d82588d5b1c5c12c41db8e12076a001c6ad00051aae35580028d5f1abc00146b38d66000a761c4ed0b5d13ce03684f29d170174745446b86ea11aa6f0c67b1bc11e9602e87a49c1f19e47074e0b86de382a6fbc36f1bed1e9e1b787a69c130dbc70446138cfa184a0f2c16f03c91a8e33d86a28d4f19ec35346a98cf61aa20a8c13902a1062e0b5818a870b0dbc1c2438b86de0e2a2bbc67f0aed1a4633c86908d1f19e4347468d8cf21a321cec3710739099e0b88266888f0dd422346958cf21a526d8c3191b610e1e1b7838687070dbc1c14eb38a823aca32ac34b0ca939c617d82f5055d08361dd8e70832314a40b28ec30321081e10382ed04193b3e250842a9d9b005c0524e958a4a3b0c72e42b587a60dc423682b49bf715b42d647018a4e1c046fd8e569b730d246dc474584d203ea380c16506d21c043a281911d2a0e42765c459022d0a8615083029d930fac20e4ec780be01e26c3c56d1b0d3b1629d856d09ed39c60198e191baa) (ReplayFast.packedGroup 6 0x12fc18c903102893e360798f8ca06702d419e9016a06337346d8502f8e1e1b92816c7110dbd03c607880f3004140ae6cd8154a0531b841ac50279fb240966cd83589b7b11346de4eab888e12c2309c25f0c251cde7558ed48dbb1b7439b4fbb87de15da35dc25d00410a5e10b829702a9194e26481508c9f194c32744af8d761cda252c4a5095e3eec20e50238dc20d6a810c5630bfd407e05a815a9f5f0dcc7d7501d9f66385a80dc61109ed40660628c808c9f193c27b50038b16400a80bc4cf02b540562dc85eea0270c9c05182088f7702d43dd5011861a1a2c3c087c305c2403e35e8358a01b0ae41ad500b8216133c0ac45f18afe10d42f88f5b8afe3d6a804c4bf1f15401e39d84bf1b9a3e2a802c4f70c7e0674157463f8c7e192427b5003812207da2e7c5c90b9a13da2e5c5cb0b9e13da800c2bf06a51cf621b873c9fff0e843ca454b878e152a7e2c3ab1f893ede2948fb68a470eac2914ffd87763b6273ec3a51cf93e3e28d8f8e9d0f0fac7434ffb89fa3e9a7e3c5091f8d3bfe0298efe9e570c447954f3786423cda7fcc067022539960168e6484b305a412c470982d21c22356c1690d59076e0b381da9fef0c547cc4feb89a23faa793c33b1e4d2d3618c8b4c9feb13047644f03806a3c0a0b2c05d02c93d2625b8f489d1f0ef47474ed580663b521c8c31707213fce0238f169f97146c7e54f7f863e3da23d6c4cb1efd0e1e1ed838680df01bc3d64ec5868e385476286a69fe30d043758d9709a23fac0ac863301fe11e27ccc4bd1f313fbe25e83570dc23e627f6c7c30d7a37f27f5c3410d353cd618c84bf0daa1ee40a28f351b613fa625b80e9063205127f3c1931c9d3c9e2668f269fcb0c241a94f8f870613247c74fd189723e2a14ac4d10dd6365c0ac82950d35349e25e8fd099cb349c0918ce49d0f3a1c20d4fe389821352709ce1302b13f860ad8c21019d3f7621584a109a93f66267810702b13c46057815a99c30d246704b4d897e051a320c5dd043b190435141d183a20d1c196834d1fb22a045a6821d1e2217446f085f90cbe1352788ca0d129e02d4267815b0de21b4c7f08f110b7229f47ee8ec883a30d1c196834d141a253c05a8fd91502133c0ad86ef0db60d2c52d810b169a087417480891d9229f40478091134a27740a880e3022a377426a8a8508fe04c40e880c9150615fc6814fe1941a253c05a8f1114fa0fac7e7841c9fb32d347ef4f11929e2a0c77bc43501992d361a3834d141a253c05a834b14b60cb425984c50982130c4d28a7d150a023c18c81470dbe1bac3ddc10502a908761a3894f0af23f6453e821d0966131426189a5150a023c18c86a1828e1ba43e1868887fb12f404780cd0d9a1b3c37587571e52056a10ec3fd043a118e32186a287fb0d1c7ec8a7d069a28344a780b50696296c1968a81099e042c0ad86ef0d6e0ff421a8a831bc21354319847f08c6110453f43fd868e3f64196834d141a253c05a8a81099e056c37886d30dea0d2c52d810b05d204540b08b4d14fa033c0668ce500460224048815113ba1eec0ff8cf31a360fd41fe8f111ded08761a38fd914fa0d34506894f016a0d2c52d832d05d216e42e886a1150610d47ef8a81099e042c0ad86f10dde1b4c38986db019a0874044808f134a054408a80e309aa341c23f829302653f7e24584d49fb30d1c1a68a0d065a0fac2608fd90f8237ac7e785b909aa3f742458a809fbb253c05a84cf02b61bc4389821b03aa27747edc0a302c13f3e7e7842a9fb313041f5834d05ee19ec0038005018210ac2d98d9f1f0213527ebc0470f813f562d58e0e9fa7175c27b4fd1811e051a7e7ce4500d2109a3d7c6410f5d074652d813302620ae415e8071147215940be824b03a13f36172832f06a60a3c10b4413881a104c258472985ba1ca22a5c4ff0a963a3a3a2cdf10e893f2e023838a9f9314447144fc784e605ea7e2c05d0a453efe3b78fbe9f4b01b47d24e358522064209ecb9917e600fc09e41798a1600d40bc478580ba1e1237ec0151c6905e61be86fd02f13f0e2d680a10b5d244e07580e912253f0608884789de3145c0218ef09f7f13fc1be413d827204f47df4fa3808e3e8a755c6b11d553efe10080a49f7b00e407b480b9016023441a46f98df205e27ddc4af0272129409e80ab014a010c20c4fb989a2056a7dbc4fb0a9d3ed625f83190d113ece6cd83569f6304e40b046c7875a1b1a7d7c371084d3eb64ab8915012e24925a9c11b16a53cbe2688f2e9697046c5a54f93808a3e4a7d5c09712411b1602986c49f53014c0c74fa78a4a15427d2c13b08de044a7d1c13b027203da7d0c4e50b693e7e4928983011e278a7cec3ff077e0df2152c2a51cc13e6e09e80c0976b0ccc1ab4af7976a0fec1fb8af6976b2bf41ff8bb48fb7023c3ed4f99812e051a2c7c58f0b3613da7cbc37506e211da7cac32b09963dfc6ee86230c5d15ce33f857309613e4e13f8f769f230dbc1b984188c5f16642c684f68c4f189c31784f69f1f146c78683891f1b027c0a841f9894e11e20fac1f905b607d27c1c2451f053e2e18a808d028d3e266a58c4b074e35827c3c3b9076e317a7c2cd53187e0f146ad4f83832608d238dc6750e353e0676084289eff0cac3484f7d8882120c229470d89961c327bdc3091ea13de627686309eef14740c54f758736))) (q (ReplayFast.packedGroup 6 0x45262d3868f8c521a3a8a3c5150c61194e1938652a03f02d47f0472b867e407a135ce870b5d07a618781e904de09ac395412f825e05628a2c64b0225450e18f90f8a2830c1c13a5053860e414a89fc30706b144f61868688a1b343647514e278a82389a89dc43301a144e60758f7ca26f1bbc391906aa26b07541878716a027168c809506b84aa0af48354f799ef216d27f3c2cd1fcd44ce15e8274a263001c00b80fa813b02740a8512f8f723d6a81fc34903260d042688fe7207e0aba883cdd10ada441a896ce1d0c613f561948fd4a0470b048118f2aa2570ca43118690a2530aec7d9418183020722893c2030ada14642d650e58622439487651258032004c0605123857a0a7a6ebcdd71e5543ae18c90eaa2430d1c87d47c5847e0d1418e87c4a1a30d04868511f84c60aba88ec23d03260d24659511b847a064c1a48dce9b4f0cd46d34c25984a32040648d2aa18343040e342658cfa09941815119802e00240534de78dd6365c6f3511786160d62827c30b209d44561898f5aa22743b46e68f48a2230b0475e8f2aa21f05ac0b681c8a21b192c33850e581de4392885c31d049243e2884c037014d441e26d85e2a1e343c439751058b3e1a32880c6eb1b2e3ee47af80af22013bd63d784c71de9440e2b386009eef07247bb81cea20316e411d50ff833a372a87ec345048643ee16a83649deb1694314868c9c1f131c70786910b26169477a50f986860b241b250ab8a7213da817c4c70b3e3b227ccc3eb21553d467a8902f1f3143de0c98dcaa1eb1cbc7f242338692064c12182c921ea1bcc3e68feb1ebe18cc2dc8232a1eb0b24121834109a23ee40ac80af01fe43d467050359bfa3674398848f206943d617d8fe6a17b42f437150f3845609427bbc03b1eed1ace07280ed0d651cae39587c30d09087e10f8e70a1e31bac7dc47c583ba1f143e486ed1bcd43be25f8f2aa1db0c4425c80ef02891f1618c84bf0daa1ee43e24de78682379a875d08b1b9a3d6a805c33920151f165a687c50d1143a63198f4aa127091c84950e78e3e1bba872cdd704e9438e00c800b014d43862ad86470732151a86fc50102f543762b7842ea1b7041467450d9801e001405450d78036003405250d589a20d040ac429586820a527dcc3411f713c0e1cf8f02a1a7398471050d186ae366c83250cf8baa398a2dbc58117e9089611285b6984316e40578234831330840aa40f381e606241434da79b4e1a72866c1e1010d432e28c8b909e5b3d7c1a084d11e59432628c85aea18f0c6c84950c584b618b431290049d2319fc74845db8bb6177c27b4c0389ca16ba14cc33b09a23fac14c81588d331a6460180c3018e31fa7c6c4c906463e32861c30906b143062b48078a17f1bbc85ec6db026542ee30a80e31ef93c7e26883410dd6365c78f4f5786963d5a85cc2810a3a0a12690c2511a41427603681168e131c2426c45c987d610ac2e4909ca16b42d480f50b78b723852842c4cf090642127acc1d5067a02d47ac901ea16b1bcc173412f8dde1b6c09750b381b603da858c01701ed42be28c8dd0a15b0cd41ac50ab9d921064854c0431ca1429e2b18672a14b39140028e50a14715942fc44958dbe1b8c6cb8769092a1a72839c33d0e2241cc10d50a18aca180284fc3472099427621585cd09ee163c28d8418a1371b7c19f86eb203d384e2678e12a12b12e484a50999c8a001471c509789720c2c84ac0e90289424e1a28364a12303a47be508f868a08fc1b2464f8d521a9c2eb864ea07f18cc07f903e87fb10d41fe508d811e050a845c3191a4d42262dc8f5e9b6f0c646db508781c604ba1cac395085918f60828c90888b111431e86250c253eee2c88fbb09ed42162208e129cb70d042688e5b1ebd1e862bc87a0a1071bac0aa4d99874a3102659c3411b31324e21a840698c72d8c08d8b3c98473094659811b19d11a8618c84bf0d41301608f8c129807301463180c919251a666028c03018a308a147c28f0d3142061c98426a0ff03dc140435d800e0302065cb4d06ba032a7e9c6411fa61aa283ec4cf06823c9c0858e5aa0f70cf4836427984f20c0a83cc437019d41de39086de8d330cdc14982110d3141d612d8645055d41ce2dc86a8a0e32e646dc4d9983ba08c46e780af0b7236647dc506f8ece1b62836c5c1203e36666cc8f5ea01f403c3e14137890e04da3cec4830f3941ae082829ea0d310cc067506786964132832c4d11c2d418e05184c91d9141663d98476a00302d4067418784b6061c6dc867d20b11bee19790008c431bec310506184ba0a0a343c30d0d0d417e38786f09eb317047ac505d8e5e0d6a823c5b9208d416e75e8140a0b3096c6dc83490cfe401282bc2db06a5415629d86568d3f18cc2dc869ea0a7409480f50518c5a060c1434f7b9ef60c24385903ca09f40a46934d8b9d7a349a352c6330d4916f60478d8a83b307642de821aa09b1744354504b8b3e383a824c30b1a4d411e0578e62a08b064c15750438ad219ca820c43306f2101281fce5b1fd53c7e7f58f1f02b117ee2b285faa07b1cc41ac4739866a1ce26f3cf5f1bce3ee2179c2f30501061e19081870c5a0a0a14bc6eb0e220a5c392501f89a2407a39cc7b70f860a5439c46538146194a81dc2fb050937166e286f0a07340ac1a95037867a056a81ac7b90d113ad605f8eb4a063) (q (ReplayFast.packedGroup 6 0x36ac3c6847d11852b7638285e515ba154c1cf83bf1e1e2f1256ec78d1b563a643d2488d831e015c3828b83111a01443c583c502422d3a461c12116ad22363d285e50eb614940288e371b561e340908b5916ae39fc2f683bf07661c1c5a4475b8cfe19e446147078a7a46b45db4705837200ec5728ad515a222343838ae315d214f456e875b0e091c1e72e8dab0f1a0164294803b0f1615341cf84ff0e0d2b8e33f86790bca179c57388c383fe4322446c03b235a2b6c74a8799876e2b820c7c05703720bf417c82ad007619f433d818f0f322b9456a8ad115da14a474f85411b5646b432b878d15b611b470c8ae28f331e9444685410f31223602883710cfe19f433d816b235a13dc27c851d111a2c245a0865708da230a5a0ce3516b9230e29480511c6a15445a38b5b16a2230c3c74b0982422d52461c76f1d1d223633e867b111a2fac5dd8657077a11b45f0488d8cfa19ec1e383bf17822ee422dc46d0cad063e02b81b905fa0be4156803b08b646b40c78bcb111a0ecc1df8bb2911b00ec3ad8adc831f016c0c7888d15ca2b5456d82911db12236090818f8cfa19ec5aa8b5d16922d1c8d5865708b2063c73c91a488b700ec22d8ad50f4b04845a0445b8076116c29d8aed0f3304845ae445b8076016c02b82fd05f20ab422d829116c51d6e1cf803b15ca0e94383cf0f15b5116e2908ea11b561e3426d81b9007619fc33c8bd316c6116c11e82450b5e04845728ae915ce11f627d85e70a99116e2908ea11b561e340dc803b16c6116c2f2847d02422b941d58ae088fb00ec2a9812115c9116e22d839f0d95116e23e845b02422ba222dc67b0e0e116c53547078b82116c533447d940e116e5f783b315e1015e01d81cf0ab6015a0d2cbc5074e2bc202bc16b05fa0be4156803b039e144c02b867f0cfa12a48d684f706e211f40d286630ad2116c3ad879917a61e941d38b47173a2efc22f87068f4b2b64568829308be22323cccaed179e0e9c5e0475b95aa2dd41d38b728a6f2dc45a28b9f0e0a2eb20d2c371034a15a422dc4a906e211f417e82f9055a19ec44188c311a218dc5d68b7f05222d720d2c1a515c62f241d38bb8834b069456d83b1176506961d183bd15b9015e33f867d0cf614dc32b84f70cbe3e5a01dc1a500760e7c02b8f0f08b60eac1db8bb288b72f1c1d28bb686f70e7c78741a5837a06dc5c7405780ca00ec1cf8ef8807706dc0de8b8f0eb606ec0db81a51b560be417e8b6f170a14a474f8b4308b61e3c3b7837b055e2e5c1498e371d16015c5c48b0900760f4c237879880772e3401d8b870a3e38a201dc0010076083473a8b1f172a09fc723437b970a116c3c7876f1c4619fc2568301094605ac78d8b8d0f4a2e241b885411c4e46b428c851d170e2e2c5c8837b17293c6e71182b50f4a2e2222dc52902d6116a3adc1bb036e06940de816b0f1a2e3c5b78b850a52116e76b8b9508b62e5c3ad865b17191d6e2948ed7172a19fc78d8b870aa61d6c29d8b93972617ac5c5445b8a523b5c5ca85530aa213fc5c391ad1cde2e345c5845b0bd62e2429e8b92a35b19fc33e816b06de147c27b437b8a0611241fb837aa357149c2948b7497972f2c5dd83a715c946a618f8690a34f137c223509385a2424a4b3d1a712ee162c4b351a78b0616044b451a589fe0e9472b51a38a52154239bc2710e6d4686199830704aa0d4c108872ea33f03a485e90949e9f0c942618f4ea33b041470b82bd217d466e0e18ce8a333466462b812b18254666096812719a5464e8c98d651a8e0ed46b45193a326355c1d08d72a3270e341d49192a32f0a346f15195825232e28c9cd53074635928c8c44d19a519168c8864b0c8a2aaa8c8ca650c8629aa8c7c4c502a13a4e6db8e9302b146367958e931fb143c6878835aa3170c342c08db52185462618f904a8f7b3d2430d87bca0eb0b1c83a508d897a42328a4c32922913f1e0188fc6a19b02f4866470180ba1c0238dc30d0e351ed62ad87b49e9b01b47a64265827609928c3c46f22fd461661a83b718a9460e2a086569b9b37343454d9586663f6217dcf35169a0bec6ca5037816a40da8c0c34f060545fe036839ca2fb003c00280a49f77151427b41df89ee077c7dd517b89b60e728bcc017001202a28b7c16b22dd45de2658694826b01d409a5175877e35228b9c043071145c61858146a2df05bc10250ad861a42b27f7c335201d3aae18a8fee84bb097417e825f1d5545b60b5816d03993e8626d8fa092630ccc1ac40c19262402c49b4007800e0014060516b9abe35bc1d98c4895ef2bdc5f951698a2e0e0a8b3c3ff13c54176375905ca2cb0e742738446a2c70c241868848a2c31bac70b46bb864604e46e486bb0605457e2d19062a2bb1284213500f861a403c343515b8f721a2a8acc39d084d10be253842ea2af43b477ace932015084619e82108dc33fdc37090c29c1b190477a85931c193bd67078ef505d21a9a7a8c0970b063d4274bc7ad1d2e1c328aac5150b6104be07f812e84231bac390872502aa084414e5137867244da6e8c50d1ba1454e1a386a684cf0b2416782668dfb449437e84f686bb017c1ae80789ce30b340c98e7119c115d600b82610ae941461699050a2a317b4695514f806e38e28a6c0170022030280dcdbf203612c21fec33d016a0ff237ec6fd003603028a5c42507bd) (ReplayFast.packedGroup 6 0x2ff4258454f869641d223ac47509aa153c364470186f620ca37fc8b7119213bc270837306ea23342d6857f17e62fd4258437f827213141bf46f9847e3762364c4c3098a23341bd881e8d8f0c6c31846c3898613522f3c37b104515462608f9086f70dec2a5c54b06e20dcc1ba854f0a32134c1d08bd117a612c22a7c37106de464a2a5c37106de464c151c36f09a60a8a2a1c3bf1b3114de6e68ff68a530c74124912089f313e4845451f8636424a28ec4bf1e7e3ed228cc4d317ba2f7c6df45138c2a40c227dc255224513e60478f2289af1b8c3b4845086f70dec246847488fb0cd41ab447586de0dc42b483de88b71854071903086f70c6409f800d00360dec45b87eb014e023c69386e90f863ed41b78c8507ee32221bfc67b1b7d0dee260837306de3e4420d857901121a82151cbc3178a36fa026c3c509fe00a41be86c100990a8615182a083fb136c27285b080ef42c474e404d809a031c1e28076836b014c01386f8834f14042a741a3806a0dfa0d0c4c3235106163238474830739d46ea8e18809319f433d854108b500ee01d8049034e060c2898545235a06140d08ae507722f520d0c3bf0f31061656d847d1775060e024818303422e2a0c1c537009206d40b581830a3a11cc0d18b9f02422d2409386ff1651060e29b8049034606840d3816b03fa135c289854508e646b427c818503060dec5c785ed0a9e1e3c3b784fb173a04845a3437b9c8e14641bd851f174a2e745d58b230bda36f228fcb87172e2e5458f86030e6d146672385e7174a2e745d58ba30bda152a289c1b5009206845c444fb80523b9a26bc0490342432c0da8049034205ac5c484738cfe19f41b88fba83fb01240d381a1034606d429b8521235a07f40da8049034219fc2568301094605ac239852517122e5c5c883710a32389a239c0490342069c5c741fd83fa17b45c741fd89ae2e745dd8bb30a4a2f040908b4708e607f226bc4d700520fdc1be876f0f1e154c5c741b58092068401d81b515ad0dee23881fc836b01240d081a7171e01240d0867f0cfa0ecc0da836f0a3e14fc0c78b930aa506d602481a303422e140298e7d036a2efc0938121164a1bfc5a341fd8cfa19ec2a182ab0cad06d61d9852700a639ec75b4049809206d45cd419182362cd2024c04917de156c0b5851300ae06e40c88bb10cfe19f48d684f717120be417e8bc5074e07f41578b970ad2220c1498b8283fb2f141d386590cbe15a445e8be708922ff20c8c04900762b940dc8ad680af19fc33e83712155012629b8049007615240e7805700a639f41d98527031e07f42a9418f8766014c3ca4057809200ec2a481cf1762015c0b5818f16e601440c88e991b561e341bd847d878a2eda1bdc5290f1607f673f85e50eb62ef20c8cbb30cfa19ec5e081fd08e6150475984f90cae0e7c1468190831f00ec2a481cf09fe0efc0c7876f0f1e154c8d185e50eb62dec2f68b76831f015c5d8818f09f60efc23e837b0aa22df476a8b1a8aa30efc27f867d0cf601440c8828d024e179c5948471230511f627f8029077e0df41f980571762063c27d867f0cf205ac02280d70aa201440968191051a03ec07b818302fa16d43618bcd029611f457d46c38cfe12b418084a306e24274713846f17c9154606b80450cfe12b418084a302d62dd45bf83711c4e060c07d44fb877e13fc17c82fd0c66149415785510f1e1e343b78dab1d322dd45be806d1d1e3b545bc8b1b08de37e20c7c3bf09fe19f433c851d09f614942a8878d1b563a64318827f031d13ee28e867f095a19f418084a30cf205ac27d83711c4e0dec13f863089f72f3c096865b17910dee0938b3883fb19fc256830109462f045d983711c4d063e0938b1a80932ec40c7853700921b1c02b85e701ae0dec0fe84fb09fa04b45f144fb8766468c3c9812d0d861c0475d8067161907f601d8549039e1b248d6867909f613f45818bf103fa105c7d046c99762063c29b804906f60ecc76f91a28d8f147c33e86790c6209fc2f3c12d024e2cc2024cb830a6e063c8d68bb100ae179c29d865b235a148402483b30d92049c59b4049876646b4290851f0092035c1c586c717b22f6c3c284fd1616019c38046c787663b743c68ed717ee17ac3638fb71606105c5f845e7831e14dc5d885e717fd1b2676f8ed68bcf0ecc3a5453780762bc20c7cbd30a92147c1b7867f095a0c04251816b1c4e063c338437b825a2de20c7c3cb1e1d008e01180c900ed015e01d867d05f219ec17e82ad00ae06e40c78ad916e22e945a2852906f62eb429b85e7173a1c143648b9f0a82048c32b846d17451c1627f85508d9314a4028878d1b56388c3648e8a8bcf46b429d8ba902d60dbc251867f095a0c0428f8e27173e00ec56c81b9174a1c142f38baa8e0b13f47e28ba08bcf048c32d8ba28a6f0efc1d98b9d173e15048d6437b8076063c56c8b71168a015c0dc8ba51cba36ac3c6837b0a6e0e7c1df8f0f173914de7fd8bab1f26046c591437b80ae06e40c78ba516e22d1472e8dab0f1a14a401d8ad903fe0dec5d383c51db50dee02b81b9031e2e945b88b451cba1c0c3b7803b15b207fc0fe8ba715ea11f45ce837b09f62dc45a28e5d1b561e3431985290a6e153c38385e7175111f601184fb1f39063e02b81b9031e1c145848057031e1c1444687a515ba1d6c29287051d32)))) (q (q (ReplayFast.packedGroup 6 0x3e9c3c68dab034a2d8c23c8e5d00de2e0a0d2c04b032e0594024806d034a2bc40d78b8303522e6a0d7c03b16da2ffc5f785011f4e1e346d5852500a204a47509197167906960368ea882cb065c0b28bee832f01240e08b9a809701243308eb316c6012c5f78be7009207140918af0809701243308be7009605961e08bde809701240258af1035e2e0c01d8b6d00ca14048d1878f1be219745fe8fc708dd012e7598b63009219840918be680932ec420f8af102ca2fbc024804b17a63acc364404b80762db428080270766395c096878f17ce37c40cb404980762db40b28bef0a02012c0248bb1083e2bc45ff8525051a06945e983b31cae0484093878d16c62cf471180d71d963ea2146c1650076107c0e641a582ca19c4245806e82cb2ec420f8af102ca04b45f3416582ca197c5ff4165801a2ec401d8b6d083e2bc4013867f05fa12a43318bfd1e021bdc6d58e99170605b43da404b809605945e98545083e2bc45d88121025a2d8c8c38be682cb012c0b28bef035a2e6a0b2cbb1083e2bc40b286c8832f1a4c0bd41658a4e00ec5b68501083e2bc41d980491762395c093878d167a388c06b8fa908b2044a025c28d176200ec5b6841f15e2009c17c82fd17060abc1568eb3032d01265d8803b16da107c578802705f20bf4024828d009605945c182ad00da065e5e98e8b0e0637c4780812d17fa2f9c32c869321be2fba0b2c1970091012e17c82fd055e01ac15840499762107c578804900d61b22024c00d0096004c5d8867f095a0c042518b83034a2ffc0b28bd300da01247138b6317ce1584339851b05222fbc7fe8bc482cb2e0c29981a517fe2ec401d8b6d083e2bc4013867d0cf604b45f3865b17fa3c0437b8dab02ca3bec5b1806708e22c4432b82150a762fe20d2cb8300962ec401d8b6d083e2bc401382931c6e1c0c6f88f0117fa1b2c0368bd3034a1052365cbb1083e2bc4364c12116c506966d781a4883f107c5cd469380762db4137865b17f911be3c18b3c883f107c0e18bef0d2611bc5f383bb1d522f12237c69303862fbc0d58b83083e2ec401d8b6d05f20bf43c18b3d1c361bdc6d58e9f16c63884004803d178a0e945e982b508de0abc08b469383862fbc0d58b83083e2ec401d8b6d05e20bf4008800500ca01845e98b63074a1a4c5e287031b5e37c41418e1b0e09107e20f86c903862fba364c03b16da14045d886c9167a386c6f8878f23451b265d880390f0638840328b630d962f4a20fc1ab17050bfe5e28bf500762db417f84ad05e2128c583820b083e07bc8b346aba052051a2f3c2c11119154607481428a9737f46cd872a8a330034104820500fe37a2277c0091cbd058e0b1850b006a1de2274c335218511f6185847c86e70d0c1b944e1858637fa23ac345047e373a1bfc31d21f90dd618a909486e70b0c355437186823f621b7c5630ce10a8e18f90fa840719dc1a090b4838f07bc69440f7868a376a00fc2ff15b9006e1d583c5186100367d7801b02be003400d84c5027236fc23a837106de2f145e98bdf0742123444d400d801a006c1bf84750a961234468400d801a006c26284750b72146415180f70c2a007c37f87b6803f0c3434286870af20fdc25b855111ad005625b844101d61ef2006c01b0e0e11d4245848d11fa233400d84c502720dc400f8015001a0dbc6df811300f2041c36440f781ee0dd200dc01b0982071c2a885a306de0dcc86b841a80371c0400d85e711c5006e3a5870102c211d40e384ef09c200341b7801b09a6029c10185b515ee36fc27480970fb513a61b784e916020fdc57c474b8e02058423a81c7001a006c26980a70faa1d2c101c24d04051d2e41784ef09c20dbc2da880915ee162c0488b011b7d080e5cc8dbf05e20bfc01d82028e0311d426981c70cf236fc1778b990bea3772274c47515fa2bfc56c442986361d2a117c0af1e59071e41981c6845b0ccc86141c7838e13a427785e309c20dc41b984c10aa210a4117822d04562e646df86790b5e22f465987008dff365c7af46c9834a2d220e3c4e909de178c23a837106e62434214822d0456071c00a800d091a01e436486ff119222dc21a85188dff208c219843711bd1b263f587ff0fe210c441141c79732005400686c9073e199c03c81c700762b62364c48d0d921bfa56ec03b04092b662698dbe95af3e1c7c2490d89d213bc2f1837306e210a433c822b1732130c6df48ef862a3d42380c7011219230e01d82ff05e208fc10248bd86e60dbc26480a3083522366ca8d9b1769220e1668f6a8f2b0c6c3ca483386e200541b9801b1c5a109a411c37106de208c7c483a5104f0ecc619482386e20dbc6a085431ac1207e1948ddc8f4b03ac8ce4799867a46323cac2d106c904ce07381328f270cf480f42f385e60d923c5c59f0e191e161948f3088a743b479d84528eb7365408390be82a30cac0a8474b85863bca39bc66303991c1e33c8139099636fa35ac30d0df50dee12d82c303470d0c15640f7803e00341b781a31b7e04e41778bc30d2203dc59d844d11de0dec41341a38346007c006836f178a113459e873701f5068e1b78bc50a0e1c1c0d1839f0e95068e1b78bc500762db401a86b503451d2e1b88bd306de0054006807903491cde01d82f105fa0b4c141470780762db400f800d04d209cc382c0fb16790dd61b9837517f6) (q (ReplayFast.packedGroup 6 0x3ac3ef886910f60ccc25b850b10fa13442a5884d0c3a21e439b8837215a1cbc8078739a022172c2bb4737861a05b4120832722de32cc2bc83490d121ce4433461da316403c35d88370afe194c2bb450b90d200d443d830d066604e433d8f5710ce041417b818f069a174c6e48879064e462c41b418f866620cc81c407391d2004c00e848b09aa127c4788f570c863f0202ec0e901d6203a01ac6c3091a002c0098079117213ac245839d09c60e2400e80fb006a21b446480e90e6e203a01ac48d0016004c03c84eb09160e74271838902da05ac07588c90fce01cc6068c0b180e302460780350a161cf4462805d0aca3042039c48d0916138c0058389002613ac1ce807901d6232445f84410fce13d400e844708fe130c039818f0e6e206c45e80ef0c2a18747a0883f119a023463948cd82da05ac0648c6f18ce31a4137805d18da199c63b4737891a002c009807902da05ac3d686650e6d063e33c800b164e330c25880c9018e31c46558c8f117a1c34208818e919323244668cc3077232ea466c3a7075a32f2464cc0d18160e8460748b98d86122c24688e9002613ac1ce801d020e044c45c84e300160e2400980790fe601d460b8c190742306a09bc075026d22f60058019014a3f5487148b781fe435244dcbb11b91204618891108fe31f0c35e913e85ef0af415f886884db002c009801d027221bc07a82f702221fc4136880f020a2c4c074887084db007400982f702222ebc0b6816b102209b459f829116c9204658c829116251fc600e801305ee0444005813910de03d4408886701ce2c845898125020e2cbc245888885ef0bdc0b68013003a05c43f8486f801600740b8816b20fd20ce05a884c905f1cbc2478df2904713443a54809869205b40b791008fff440439747f1855a451415747eb90f60b04456457790de186c46942f58b1a1aa417482f51bba12842bb47db832637fa3eac091011e26323dec967124e24ac2bf892c8f6b1ed460d8ced024e32723dac7b5181e048465a47b5823a046c615400f801e001405347af872616ca3c7cfb302b11e3633a84b70e31126e25e80e90aa20de437286e30eb21da4201849b08a11b8619886e08e970ccc81290368e8b162c35d44a78dd6365c7f88fb91ebe129c05787078b7210aa12ec25d0d911c1605a902a8d834164216828581fe16e472d425d929a13140af8a5f027211fc245848d14ea29cc533844100ea365426781070dda1bbc3dc86db026a04c415c82c101c61b0451b8a7b064619d425b871907d2097414286150d0d1c061bc84331aa51bfe24f84d48d770c346da83588b57132c2d580a31d9102f67be86bb1fb1026e32186230bba1a8a043c1dd013602f404346f789a240940ac46cb89961c343d6865d22a91b067a786c1146d1b2626284d48d8303ac53940fd89861a9c07e86a888a73af484a40ef897203bc22946bf820e421235dc7690ddd17762ee85d70349008e1dc80228d270eac21c875f1d710bfe27282c704b6139c26d82fe8cbb0ca489591491bba16540d240fd8a7637742b680fc8cb315b429e81a48c9f0c34498463f8aca17fa317c4d10b95189e36f87b70bb72d347da80890b9f15e47fa45cb86821bac6cb8fb9208e1a722e4c5b91cc516460218ef10716146c34a400d801a36820efc00d03bd163e00686ba81e300340784545801a383229fc00d1c1d14c600690c489ef00342ed4493801a1722239c00d0b9d11c60068fd288df0034327445d801a3ad20c3c00d030d107e00687ae882b00342c842ff801a401217ec00d0b950bce006863e856f00347624293801a3e52146c00d0c5d09c6006858e841b003431341af801a1ed20d4c00d0a7d069e006849281fb003407e41a5801a13da010c00d0041065e18d82f2831f08047214183818e1afa0bcc2c71bfd0176299805d0e7a3ffc0d34165807e3c12026c03d0709012e15f90d0809300ec0248b6716d209c458b40499c5e09bc1398b22804739943608022804f065c0138bd3034a2bc41d9803b16da14040c78e56804f01240b28be7009a009c5f787491d122d8c59e81c502362bc2013c049004e2f7c1e281ae804f00ec5b68501009a05945f3804b17fe012425684a302f22d8c0d48183167a3fcc28b8e0b083a39dc751814b15e203e40138f1c83531bdc6f88dab0f1e39747fd8b8317fa05b428d8472830700ec5b68fc70cca2ff20bcc16517ce01340258bff009200ec5b6918709b619947f98bfd167a3fec6fa8fc6809b2e6c5ef81a515e2060c1068b07034a2bc40c1803b16da2f14285803500962ffc02481a903822e0c5f7853102f20fcc0268efd162217ac2128bf882f3012c5ff804903522e0c29881c117de060c5e2816517ce19e40bc83f717ea08047d091871d2a2d8a0bcc03b16da142c01a867902f22a6c77e81e70bca160426e8bf4841b2f7c5e284ad0946022406483f90836255a0d2c1a50091060e5e2804903062fbc1df81af95e206960df8b9a83072f140c18af107722f7a0c1c1c5009105960258bff05f20bf4254847f02ca2f140c18b6308f211740378b83056e0a6c53283bb077a2fbc7398af08307012c5ff81650306065e0cb8bee830700ec5b68bc5006a012433e86790a4a0eec0c1820d1c322ff459e878f04f6035c3a2803f228e0bfa0b2c47f00962ffc01d8b6d0952065c5f7850102ca) (ReplayFast.packedGroup 6 0x5ac342887b1b9220145c1828f042a1f840d18e5a82d719d43eb800b02d6006409c8b6b175e02943e88b0508b607a43ef4227810a0d841af884d0016006411382951b9204e4052880b16090a5641a885f09e2138c12785af0b6e2172113c4f509c613c427586fd010a0d7c1b080b503d72c3c5888dc8810b094427a84e309e213ac37e884d010a20043eb87e30fba37f439787310f721a2c3f682290c5e2012042c84d010a20ec42481eb0536212a042c251109a15dc042884f016a0cf414a84c509ea138c27884eb0dfa22c47dc8715044d15de4268295098a458c14d833306b21cbc37587110aee02d442f8863202218bc429457789ea138c27884eb0dfa089c7dc8862844f13c4271800b0032075410d85b91cc616d4054822685372134128808589ea138c27884eb0dfa004c11485b50109089e11388ad1212458c41142279ece089c2a58ec911c90a5627a84e309e213ac37e800b0032029475787e31076213c40a80b5011a3192042c5d11fba02146f08e050bf108a62e88e6283d7152c41a417183d60cb4174884d052a08a440087d70fc61f744028675061a07541ac817106961cbc3ef8f250fc10a564268245069a0d244588909120a212c4498105105d08a6196884d04a24494114916306b21cbc388829510c62424425901103aa02d447285c904350a568b1832d06b21cbc892834b0ba2398c337829510be21240ea874b016a126414b4295852a20d48088852852b1bac8b1829520663dc442142958cea40440ea881b052d08a6456883b1162213c2e88f67044f398c44e41eb83d62134456883b062e0a541228227045222ac43790651cc61bb4897889c852b20ec42688ad0fc6094442791251ece22742648e6309c617d42fb8ee5052a45b20f5c1eb109a458c19683590e5e1a5c0b6826d069d0a5671485b284db365c37584d111a205620f5c84d22c60cb41ac872f1b2e1bac33b84f109c605b40b58245069216bc1368849111e134414a81591fd60a6414d87251a3207ac68e426d8452089c122884d22c60cb41ac87310f720ba4731826d0aee3d6c2c0884090f70d7c1b0889a82e305c40b5828308b618543e881390fe612dc43d8fef065a38f4402487b861a0d6439887b902e205ac25b8f49201e1f7c30a82d310f60a0a105c16f02d60c9c10548d19e8a3faa02ac30d0095000e02a807b0005233627685b083070eb40c148c58f461df423b48bf8482371a45ec32b22ed045e0048005022d20be19990c3105e462a0e3c1c718fd14c616385308bcf0c1c2f34551897215422a1c3b70a8522e60578698916f17cc6e848a7863a423a270c34309c10bc612e89a2803f0bc400f41ef80762b4a0f4c1ef03d10a3e10a828e852f0cdc14b42d985b23f322bac13b0ae914c61a4853091430cc47bd41df88e6077a44bc3172005061e163818691130ce48354885849e43ea237c34b08dd08e61a3823890fb0774809468582de05c433d8347060515de0b8816b0d0a44f430a84bb050615da404c809176921ee1918eae90f30ccc894900a90eb36a47b04867857609548a0484790ce211a438c2bb1d5521be196888106920d2c423486d8622349a434c6eb116d219e19e884e90b302d42dec4350b7a4122426cf4f0069211e42787e3115641b4458483f816a371230cc30b097a051230bc16d063a0d7c5c18b811b91136630c861709b120e60b8816b06420a0241bc321058e21ba419cf6309a9206e42980b50fd90a260b8816b05110a1e330865b050d203e22080ee8fb70b143ed445b82e205ac141845b0501202639786eb1b2e2022229c30b08a520267dc8c211ebd1fe662b8d0b0236334a3f8c62f0e5d131e26391048c3b18743f5c2d30069050604681408f5f1ebc2234151899605420d1c0ff03451f9e5cc83028d6b0b54821466f911e20e4808888484db211c34588da81eb0aec1ad40738e62017636a87b90bb5012609f8160806b00d4271800b02de007427a817100e6057c07a86310cde0d8c1b0835f04da0c0c33d804910fa21c443d880f0682134402e8e9301fe04140d188668cdf01cc16a861d82da002c009816b2182443a289c4bf2319068e0b68171034501ce03982f789163bb20c7c0e70a2501ce00e8013022600d430e80730fbe21a443a81071b2a1bac379872f0f9a063c17b8feb10f90bde4348f570d6a219a0c7c869061a18cc337887d1eae1a9c433834d05ee063a337c30d02da05c42a58637176a213443382b91c9d142e31b84fa80e701cc28588a080e700d430e83130a1619bc34b85e700e519be01a861d062619bc2f387f88cdf0ccc01a861d0fce44fc397854b0c3a0c4c37582c10cdd1f9e18985e711fd19be6ca885921a22024444461d90f61fac45688f9060e2232285c1610fce002c00e80fb09c613d401a86310026142c3f888ad0c36187440d8ca10226122c3258cd1090e225c16685690cdd206e0b680ff020e229c1668e9a8c3b004c00e81110c3a22023f8c013003a0b0439c88010fe224247ab8111111e041458a91a10232217a3f8c4d106660b04183816d02de44fc868874b0e5e223c42f834922011cde19a87368e730ccc39bc7f11e9118760828ca08a171f9c005801d01f6138c27a80350c621f7c434887b066612dc285887d09a2152c30e884d10f21cdc66e8837215a1ce439747e78016007407d803500ba))) (q (ReplayFast.packedGroup 6 0x1f8c23f86cb086e01d41e485b70e9a1d4c3a780890dd61b5c3cf80cf015e11dc7fa8e630af2405223bc30509160ccc23b47f3916a1fcc400c48711a91fce18282e3116a01d437ec36706d21bf23f6ce630fd7367c2d947e3860a1fbc26084d508fe122c3f0c4910ff51b2e3f0847f09161b2a3f0c3051fc623720c4c0b50312033a182c3050fbf13542628eae8fbb120c46047d7890e121447547d19c163c648c7478d8ba237847ee84d522ba15047b6477d812e3c2a3aac4bd10211bf662b8d571da235a226bc4330fa50c1623f84d709160c142488900860b0c142e9848b08fe0b8c7ab83330922230442d888b0ff610cc1e480b5020a420c3a643c986ce0da403a83c88da3124447d4305891611fc18286cb892223da32ec385070600148bd45b780ea0d9c1b480d107921d3c36844d7891611fc24884d1066a19dc1b3836d06d623ac25a84d70e4e1274414872f0eca041489f844f08a2222c43b861501c60c8c1638f46860b197419984d10b6e1bf418284b505c61aac45d87f500ea41ec7f08857015e1b2c39786eb1b2e43548328f5f1fd603fc443871b8b7218cc87b46cba27e3d3c439430586ce197433b836b06da134439387550d9610042bc872f0b6e1bf4261833306b20c146ee45b786da0dac2db46fd85c6232c21883671aa6200c17188cb00ea0da46b28ed118a51976365865d0dfa242c7ab88910666041415f811910c20d6c39786eb02aa02d440146fd8d963abc19582e306ce1eb47c78d528cbb0d9c1b5865c8d970b8c3554491899e12447088d948d83121c41246ab886210d43f4451d86ce0dac28e46859e9e21fa07ec34d01f9197618684bb0cb9135e1b3836d097203a426b90968cdf1cc46fe465d8afe3cfc7ad44f189e21db423046598daa422a31ec48d1fc518863f281a5100d185e19580fc896713441a084b28bbb412c195816089673f64241862088ef3f6446c42e385c6130c0b542e388ee12cc24682e30d92177448088eb10523fa436f86eb0232216c7ab833d111604140aa80b50ff5177633a836d06d6133c08385c911e6209425f8727093a1b7c19c8f570c791726267836d06d6120c3c68616896711dc24682e30cea0db41b584d10966041c47584b70e4e1b7c7f486c9105112ce2688341091a0b8c33a85dd093911de24682e30cea135424f84b3072611dc07f85c90682134424e45c9891a172426a83930f4602bc24f847701fe381c26282e311e620c47f4864b0dbe2254375833902a918f64098fe9110d12761b6836b093a1bd40ac42e3891a0b8c47d84d50982131447688e1105a200c07484b30942127c1b3836b011e42343728759080610d448183932102381c2ea84770f46192c3be42e3891a135426784b311da120c24882e30ed915de2bb80af02b63cbc37986330f9a42241c98e692101188637786b709211876199830d2079185e3b684908bef1f4c81b81191019177625984d48b930e4c26a81190caa127c46245b7897615fc38d45ad86da0dac24e86f50dd2056c06281468b1f12fc25d88208a3b15fc28e457787261b022a2c0e908a114fe26784910ee61bd419580fd065a3f62298c4cf09221dcc37a837085c7133c24887730dea13c41718fd88a330d2c07e449186da0da4083846088af18540d0421f83260b341a48e71043e08ea22ac4550922115a27dc1dd05d6098410288bf0082008227bc08f107e40da27acf2b20ee13ea278c36b06da1c62275c30701ce416a271c0690f550f6e01e83db0f6101de01f807685c308f467041ed85c207b43554493861a19d419982bf052e38ea00cc57f003111ce23980e701d626aa239c99901d22902238c1a30b6216b43118f4084e715b486e417b84e618840bd446f8a2a15bc0d1400b8016196222ec00b0bb9116e005865c883f002c365409b8016026a07ec00b01f90bfe00582fe882b002c28c400d8016003202bc00b00ad077e00581de867f002c80d40f1801603c217ec00b0a890bce005853e856f002c29842a9801613da14dc00b09250a5600584728527002c2384291801611ba147c00b08b9061e0058186851b002c20f428980161052138c00b05f9089e00582f2842b002c15b420d80160a4a105c00b051907a60058270835f002c10641a7801606ba0d2c00b034d068e00581a48043002c010405980b23a320b8c2a90d21002e005861c82df0cfc6d241118d7a42b2042ce171b36362201ac30710f100767c28ad71af20efc629401989761aea005c00b048a0072009c48b1fc5002e00e823d0fd621340428111001605bc009801902e2068c2c780348347009c08884c502d7123426a41119d5e205441d88ab0fc6401c4564085848600760428249109a05ac00e81a3010a07a4423401d8346021442681e90222082c00e884e8223068c0428249110100764268085034607a410587e3016a068c27a84e309e213ac37e8013003a044431e420b802600741b183610d0a185c0888baf05222d7a0f4c33303d2200442f888f016a07ae6c48105205507a6199830d03d2123c25b87f30e9621520f4ceaf0d76403c2bc86150416052c1448034834705ac0428035058e20e427884eb1eae178c42684e309ea20dc0a586fd0416398c2d6416d820a0afc81c416b8496021642684f109d6138c0b684f50dfa02141b1835f06c207ac11388010fae1f7433a8317067a) (q (ReplayFast.packedGroup 6 0x1bac6cb82990e49100e18b8003126e07544ba83410cee14dc4b286270dd6365c392829904a6252c1a182c91e3d0dae18d825b1e6a0daa1e4d0ef01db057c48d4093820a252a03ec25b058a40fa001c9750126000c0768953079225cc19584cb0cf2250c09c84030f0a25c4160807c88071c343d6851509a20d044a1830706b21cbc6cb869d0b721bac7dc80af080618bc227c5b107de10aa217c39d0022111a201c70d0b3e25944b68157048a4084691837912b50f264a1895309a20d0418383590e5e365c34e85b90dd63ee439887b9079218bc4b28f5b097625c435d82410af217ea1e4c5b9015e24a41b9c68b041f398c4b240ed92ea090c11980e59296045486d4003813e024c4a1820f12ea0d043fb891b06220dcc4a983590e5e1cc437586d521aa3ee43178965097a18648b880e501da000a03dc09f06220d6439886d5097e403c35d8b4d1b6e15ac03d86b309b10dce48d8093128625d41b981ed12e50dce26887c5125214dc4b283c9097e0d142688341048e039c7958e930dbe04146f3894b05da43e20f6c31f21f9024e4ba809303da13440af8953215a0c34025872f12960d2412d83731e3d024e4ba891b012607b67a789728127024c494826909a21fdc29b896503da254c28f83c992e21cec2e587b683db027c25f831509a20d0433b90c30d76403c39785870afa07b43758d970e4a435434d869d01aa0a64302852b0e110dce16382d1129602144a94093813e083c1a087f706da254c18583590e5e1cc437586d521aa3ee41b9862f12ca186404980d300050dce8b884b912d90db611f80bb85a2431a03ec875126e077426886770666079c878808506b6252c3978db906921bac6cb89430606435434e830704a6040c2dd872500fa02ea060c327018225cc28c80fd0f5a252c49b870d022a041415f8b6119de46846748943040209ec8c740c18182250c7ab894b022a041415f82d319dd0306186867506663d5c4a582bb04aa2ed439786eb0e42041414e81550422063405780c1047a3dca1b5c6ed0f923fac86a863301fe0dca1b4c24d21f1076e18586fa8177076c05d43678c960dca19bc5a70d290616198904e82bb0e640c2847b02ba10ba171d0c304da1cba16cc1f9085502a619582e31f1e0b640a8409b899619e409c82fd0f5a1c34320845b0c4618a4237809b0962111c00b800901b602a40a842e3808e3c343e088bc85b33bc445e426d832609b214fc2d9053d055e19584cb0b2205440238fcb0716145c45e40cb8cca1a4204fc33702ae027c0af80cb05c60d9c41484b310610b8e0ab833705c61f5c3ee436786d2055c25c83c906ce0db41b586770e4e1d942a243698792032c19b8901020e0da21e4c0cb066e134426789008197027c0af80ca86d3055c25c809f06ce0db41b4846109e21db433a87671216115c227409f82ae0cdc04f88a905c62264240836706da0f2440b84b901d211443b2876b0dd61ba40a282d71fb10f260ab8337013e22a41718899090212cc2e488b30a7e22ba0abc09f1146100c19b82e306da0da40af80cb1202233c40384cf020e121423087710ee61d4437a83c902ae40cc2198437015e219447390cf120d032e8a98633034a0cdc171836d019623ec23b81071c260cf408c88608197385419b82e308ca230441487fb097e01d484f85e111ee216c21b80b5031213e43c380cb111623644228089052216a47fa4465a2a618cc267867506da0da41b5810708ca1db43b987190dea12fc2fb4403866e0b8c47588bb0fae14c219bc48b013e100c24e849f1166135c4514189866e04140c444d7813e0b8c44c87e500ea121c1e481190ea6214436b9000893b100c04f849d1fc6227a24ec403013e0b8c24e8898893f027c171840311323f8c44f849d0806027c3f28403013e3f8c44f867705c622641b6836b09a2127c1e4874d0e4e12d4451449f813e0b8c44c84871145127621987e48807057c36882e3093e14742c784d706da0dac25e84030cea13e440384d106821c9c24e86df0d9635ca201c4bd06da0dac201880710061ff433b8f7f1e7a13442bc877d0fb1100e25e836706da0dac04784030eba1d643748d270e521b0c268890a8a3b127c36885ad097a147434283f306ce0db41b588030c423dfc33b84d10af23c22342c4bd06ce0db41b5808f08061d743ac86e91a4e21b4394823909a21a1448545ad85c6135e40e87d300ea1b0437e449f8da20b8c35584d7097a127c21988c7213e135426185ac893f1b4425e82e30d560d9c1b687e90ffa135484f849f0fea201c07484871fe21d9422845ad8866232c4678f5509a20d0418c85ac89af135c40e458f85c6163c3cf909f0ff91e7e219909f118d163e0d283f30b1e427c48187fd105613e61b3836b09f11d3e0e6836303951b461718fe3116a1fbc03a88010df91b2e08f8db68c43027c17187ef0fa61884355851d1005163e2c7882d097a2382278c36d06d213c22eec62f0c4d12463f8822c88ef23ec24288ca860b3844230409f860a1f7c23f809f0916124446c409f8fbe122c3ef847f08ee0d442ee86d10fc21f7c23b847f09820d4417181610b6e1b2c2bc8ff51dca027c1c4855d0bf2175424889010a96216a365c333092223ac25b86ba8b6f174411486411eda3afa23bc7e308ee0c141718fe30fe511de23f82e308ee124424588c088ef) (ReplayFast.packedGroup 6 0x2ec1bd89c0862726d4001898709ba02ac7b240bba0f6264c1a2823f03ba379c3db8f5b062602ec4cd437b9c2a04642dc899306e702d41b5c57f086a1e242f782db05ae368a1b1c1d5112d0b26312862d05290ab60478433090e126a14cc07522750a4e19c810504f703a474941d782c203c60af80f082eb2b2455d8435159228b455d84bb0afe0332081cdc51f7103c60ba810303ae174c54990cf015e3ee437687b901e208a62468eec81e3433c2ea8ebf09c617542fc857901e1075e0ba81d70205080e00387c083af027c507915f13be07540018317016a0fcc2f288a5098a04e40eb8229073e07d421c8a930ec2134431782031e5e05bc3db86090b8a170c3a085870d1212dc5464229941e457c4ef81d507d6131409c80270962000c50780b50b6e2a4c268816f0b72398c75f914d00d245920fac3eb0cf6378411484b10c22453422341d78006283c05a8fe3192e12341ae81d71501040e0ba81030525075e03a8c528207027c00185d31526134454484bb0cea175413d89df0d16162c04887b70f7e1bac6cb870f0eb243547dc8f5f1fd6040408180af016214ac21583e908121c9c0fa87810c0e075c0b142938006283c5448f6713be09ee1938a8900063bb4546848d150209663e8870082eb09640ba8a8f04f60464549862f0f6e03c213dc5790b02418c4ef40f1951a12dc7a4868914760c5c7c689df0146194c83180871bda03c43e080bf072e16ca0baca8d00062a3c12c827b091a04645498a890afe10d40ba89df09ba1a2c0488d710f6e1efc37586d321aa048c0684175951e09ec246811915262a2421a8175047a447408a8ce482eb021c547811915260d04544857f09a210d43cd85b904f612347f080af016202cc216842b072a0e5c1f483ef02ea0f3c626851708e105d604f81dd068215fc26884350f3616fc2dd84bb0cea0a4c51d83131e9217c43db87bf0a92365c0ba87270eb20f9c7f58607088610040db81631a350a4e09c818701e2045452e810519fe33cc2258c9c84f72a242bf8435150201d45408a89151a0de46a99169070a00f4626418980ea10dc0c4426b886a062403a816b150109665478003141e41ec54984c504b2135421b848d1501033605a80cd0d9a1b3c37587571e5240da12ccf57022a29740828d08843b090443e42199bfa42b45164213866228b2107d05704350826804908b13dd07ce4cd8f49137107c6126879483bf0afc80e41758dd6379c832834914b905ce4fd89c70a96277a0a9c25b1e69051e161836a81db1cac8328a0881cb045486d8a7681ab28ac83d8ac681a70a2427d40c18e1a08342fa821c817344dc70b40b78012111a03dc6a70c760a4a015c4e30bf1000e015807b0006025626180938c82116a03dc02b000601ec049891a80f725cc04a8953016e25c403d861c816f00ac00180999bc2174431d86410512077c2ae85f8812b00ac294800280f70c6403d40938182025203dc6d50f723d6c2ed89648057000c494802b0126254c199830900f625cc19580990932146407e87ad0e1a252c49b857903aa228486180890e5e0544392829704aa054c08a8943057e09ec6774099805601ec4b9832b0126254c0018519010a252a03dc9290126254c1848333000619d403d848f231625c42e885d30d5224dc1a581d51bfa252c35d872f052e162c057822912c901ee494809312a60ccc03d8971231612dc4b6407b8126254c49480030ba624dc6fe807b0e62456c4b2409382be00ae0b0802b034a000a015c91b1252000c4b984bf0a6e259401589530666462c4b885d300ba19bc49b407b8666000c6fe872f0dd63c44114402b923624a44b9853712ca000c2608e15213e175c4b885810d4202241358ff4800725d41a08003126e01ec4b88f610f9e1af401589730126057c4a98359060e3d3c4a1409392ea000c49b807b12e23d843e786bd0682246c049911712a5024e0158973012609248a180e480571fdc04981e700f625c44ba8003126e170472d8f610f921b543dc87cd0de63ee405c80b70056246c3e786bd1bfa02560af89528057027c18c84bf1b6e051c7ad80d30056026203dc09300f63cf44b9407b813e024c4ba8003126e13441a086770fee02544a990ad1fda0c3439787310dd6365c86a8fb90d361a7405c852b0426170c14c871701aa182403d891b22be259425d913d0d0e140c3a087a90c7101ee04f8db11f6a01ec2818708812b03b4049824d063a000c49b897509a20d0418c80950dd6365c7dc869d042643e414c894a812b024c126831d0dbe1edc5a68db7079236c47da808901c6250c30a857905a240ec1044093813e25d4001893709a20d0433b87f71252075404989530612430c39787310dd6365c39282990e1643547dc869b0d3a3d8406a80af017202dc29586090b72170c4b8820f043225cc265832b02ea398c6ee89650af222840f9809502e61de20bac09f0fee096435686af0eee05d40f981f10b12022481789648433430c39887b906e5083e48d86e1041d024e0018937125207544ba834106c625c47b085c10f921f2c72d871301fe08640c68093126e25d4494867706860dec4a1913504a60b24156436382be100c4b9918912ca000c49b892903aa25d41a08677123602ac18a80971fee320436f836306be1c9414c82531e3e252a201c929080603b214cc3410cee))))) (q (q (q (ReplayFast.packedGroup 6 0xfac7f183951ebd056e015834702b600ac515800300f6061631e8f571552062453b416f82de055431986f10dd61a8c389872f0b72083a0b7c333057e04140aa86f10dde1bac38987230e5e0a7a0b6c17d032d050e11f85d5036217fa03dc02b00f6039654883330006039408c8acb09a2021453b814313f2430c39786eb1b2e3ee410d90d4828700ac2688085223a29da072ca2b016a039456584d101aa1d2c16d830902de27e412581f281cb02d40688f5714ed034619981ea80f700ac55c807b1596000c0b6834502be26fc04780d1158e091c5cc8b9b190202ac18e81dd114e32cc15080e481a300ac55c800300f62b2c0b6815f137e12f404785e5086a03444fc80ab09ba160c64540d1820602bc1a281dd047e102c6f385b90d9a1b7c72d80d10236050a0b6ca2b0e561bb436a815f137e023c2a88ac280f700ac001834702be26fc03d8119145501ee04780b500f63bdc0add04d158d01ee05a86cd0d9e41cc36a82db1a4d01762688333003212ec18686bb201e0d642c2857b0e5e365c7a58f5f0a56180c0c240498aca19aa015c07b009201740ad811904b20ccc86187310f721cbc1a88313069600ac14c857902d90d2e3178ac88057433c2ea822900563afa189c33321861cbc8c584b7053318bc562425993f642b4221872e84330214538416d896e44f20adc00300f60174024811902b605b419a830d06b21cbc37582190baa3ee40578f82830b171c3cb818484330cd4186800306b21cc43dc872f1b2e1bac0b682191eb627bc4178fb904373d7c7f5817381fe02bc38d416d861a05b4808804b14d905b602589d682b72aec80889fa80bb01ec024805d0232056c75741638cfa38020adc333061a0d6439787310dd6365c3dc906302b615e42dc913d091e12dc34e8ac482b7418c7318579015e44f4247815a80bb01ec024811900ba090418b405d861a058c199805c82c72aec025911d14d9017618683590e621ee43978d9709763d6c35d900f11ea2b242bd85851ebe3fac025852b0c0618e43bd8172809301ec024825902c6086c19984c1061a0d6439787310c5e0174516816d1325086e18984c11bfa1cbc22181d5000637f4397871107d60cc414c8fcf0b7202d410d429986620c34764857905321aea189c4c106a205840b6c13903e9058e12c804900f60ccc0b18a29138e462c25b8a2282c7000c6fe834b02c61cbc189844282c7000c1a8825102c605b21a5c0031bfa1cbc38886eb07d60ccc4fb81d5016a40dc10d848f0b721aec7e785ce86271604189416d82da18f47ab8d2b022a10dc7698ce8816f02dc1c44259809201ec1a882588533123c3a542598c7a05841bd80a30721058e0398dfc813f027c0b14185813e1dd20b9c09f0eed012603d81850092000c0b98a1d13de07542a580b50926096455d417382e640444e3417386660d44225901113ae419c0b9409988660de4725829880930d44024809884b341341a58a6c8133000c12c8a1d0a96026455d425980060d4404c82290792264c5118a15064e09621e4cdfd095e152c05a8aab00ea41a20c2c18500f50c4e18680b52069086655b901113ed061610c800306262adc0c28a288627000c1e490eb1bfa0bc639886d5212e2aca10cc003043205b61868a29067a02d42a58ac91eae05b41784219861a0c4c10c87310f723d6c50e854b15750c4e7ab8313143a29b4198844b9bfa04143824313861a075e25d857f1e661aec2dc832d0d5105d61238457062503c60448ff48177023c066407b81e2075c0ba80bb00f6091c22584578baa3f8c75f83d10bfd112e05d807b048e0c4c0ba44039d9a044a05dc1750176100c03d44438c5e27ea201c00302323f8c246805d0c4e1b643178ac915562b1480380e9026e27ec15c88a680f702ec03d817486d301d483c407b80f6000c1f58fe3091a0dec1c880891f9e2d3436f86eb08060b2c1b4840306860c74124836487233fd43e08dec86f7001400387ec80f718f470a8347098201ec743852906d34294145d17d0fd506c645381b108e905d60ba80bb06f6000c1458a1d016a427c55d8fb90dda1b547f48ab28517000c84586df0dca1ba4375870f0f86427c20182cb06d20a2c1c8861506c6102450a82ad1445102624690a686d30c741b4440381da29e451683390f750a2e4e3872b13f508262bf8c9282eb000c05d8175041204641454209813e0c6433a87c50682082436f86e90dce1bac6cb87c320ca3fac7af8db11f6a14ac2b585030c0618e43d4874102ce05a41734175800602ec1e481750e5641ec3768659156d05d60ba80ba85172b248758aba82eb000c0ba800322a60a2c7ab85290156100c55b900713dd05d60ba808f1575100e875808f14ea041463e43c9945243ac50e439781ce03a452743138baa433c2ff84e31d7d080e7fa82031bd902ee05d8313213e3f8c4e08397048e175486785ff1d7e0f44271439789a20d041f584c10006264c39586f30f9a1a741cac5b91cc63afc7e780071bda3a1c78b4385804e3c1a189c003017626d4189899306f7091c18bc5d50c7d0c4e84f89c109a20d043958f670de6261c3e6824d0d3a07ce2dc863e817726f405d80030626270431787b703e6261c18b85810d1212dc4dc41f3a0f6264c31787b706da07ca189c0030232264c7ab863d134206244d640bb937a000c4da857f0626) (q (ReplayFast.packedGroup 6 0x13aa13ece81053107de18881f6819b09f40664313848a0c5a00ac48300290b6e19d82da85ff0f3c76842e183ba0b8217dc3490fb50bd611f90c685e30d2417f42bb8576468216fc3330f1d0b6e084850a855b083420f41af864a06bc34842a1857e11f2072c32101c90a7e19890c285370c24712403980723a9a0c5c18b008a01040a84039806e00e214cce4d00150a5e0e48ef9039d034e0ee80d281cb1ee4072428d807a0e2a072cf3901c909e6328911e84ef19e438684cb02e20752131c56d0a6a17cc2f1419b999a342408d8c5281db03b464a40d38336034c3f34175847e077418e817481a7098c0ce80d282eb1be40ba820484b319cc12bc3df07ca00f47894251a33230bc8ca8d3c8127024c677423b89b63baa10dce4500ce0e6c23d410f8336043c74d4219895a420401341f784aa039c89941f5878e0eec61941f3a166103a0ecc3df007a0f920c2c5ff0bfa155c14441818ac206020bac0411c7105be48a895921da24f20adc3290c520cda0abc9131232039c4a040d181a2194a088c11d1a79034626480a307d60342080c1110f9d03ee2d48597034503b680c8d2a81a3106c7eb841c819f3334684811d1a75033601d827881773e242a188271a8102c62ac855f0345027e1cc864708f500e601c81508133004400280fa8127046c65c407b823a342a027c15f003b00ac261801d1e7a013c2cf878b0d1a1294764821b21523b92027c161000600ac00e8f3d009e3d3c261816b04260ccc10685570b9a17fc03d809f0656135406587ad0cb60914268800301260b047f2872f0dd603b40ac81991e85024e5258a031486024405a8433020501ee4f989d100f6279a027c01d0056000c5448f3d13be0244386857909862a340b58099150100760b08093009e04e401584c30cf20fac25885ab1e9e1eb40b5870d1fc618543118663015215e42238ded001200440448079003a2a7c52181f713cd024e0b0804f0056000c1958a8f098619e47a787ad0c4628ec546813907d605ac2588a811f1e111c21b8ded00ea03ac00880db1d46303a027c04f005602ec0018ab7098605ac5538093137a0ab456040939e9e294c3d6861515820de424380eb058211548378136809f000c01580bb009e02c408c84c302d6033455d8335012503367a780cd066a413c4cd89ad00f626e2066c9c114aa12f481140b383a607aa058c4c302d60ccc7a780b114962acc03d8a9681630cac07e8f4f0666130c0b5809f09a21eb431486230552055c21a80b1060e0b0489f8d9d0f1e1cbc05780ff1b2e096434d845b0c6602cc87f8ed28167077403d82e1043102c65278a4306f2354a04fca55158a2aac03dc307058203ac1a986dd026d013e05d802b0006013c55b8a29066201ec82789bc811702d4198810502dd01ee1988f4f0136294c8298ac8809f02ec027807b0115024e7a78a4b136a204425c8ab2811726d41858a1d06620bc41ac407b809e287400180bb00560cac0f98519016a0344536404f800600ac05d804f086a130c7a781f500f60cd4045904f06b20ca44c987351bba17043d0407b800602ec027807b13822164516407b81760ccc0158f4f0006013c2618f5701260944055807b15e6027c4c98a03138e21c4504409f83ea02d42de899b130e06144d0408b84a2056a027c003017600ac027833509860cac34886151bba15e421a8f4f02ae134483d879b1406288c2df85bb060e0b0489f80eb1b3a1e3c39880b30162040438e914104ee095c04f8d52809f00ac05d800309860cac34886151bba15e421a8f4f013605d45168a55158a0c1c25a80b5019a0224048808b02a227ec071845b0a420b041a9872f0e621cd437587110e3a1d5c369903702aa07648a08277019e125c027810104ae027c20040bb8176000c5478a89086a00ac11d89df0122160c14689a7097a3fdc3c386e5015e1d6435c840707d21c1c2f7428d95122a3c001802b017608ec4ef8583012210d419580fd15260d042688103015e1e6c2dc870d0f5a1454227426b8ade10aa12cc7ad0e1a18a431181fd08de0aa4215423b951e2a2421a832901fa2a4c2618f4f08b6377451d85df151a15e425a823b134e023c43681030dca02bc3ac840707d210aa11dc13906522a34261845b0bbe3d3c51d8ddd225603f454984d10cf203ac12c919d14ba0d240ce823b1b9e08040a8425988fe135211dc1dd0606446c06c40bb80062a3c54484350056130c507823b134e12f447780bb13be15e440f423b951e08ec83d8a928477130c5478a89065614641358a5c84370fac70e829a842717448268de10c820bd4174863b051a082c347420fa2920a320fbc0eb05820b7a0fac30b060e266a0f9cabb20f628720f1c23b03c616c20f5c0910b0607da0eac5a70b2a068a0d8c4df1d8506266cd90ac830b075405a833105760a5c87a4175866a084a0adc003015601ec64040e58daa0bea06ad09b211501ee03d8091011e261a03dc9ef011a26d2015c02b01ca035403d81750056000c03d80d5158e0464565815b015e398c2dc8e5b020a08cc53b415b89a2172c36683690c7a2aa206ac0d5005628ac001815b06a201ec0b08185159613443a5915f061227e20c2c15b06a201ec0b0813901aa13040fa40d580562b1c515800300f603540c28aca82b700ac548802b145601ec260800302b62b2c39586f30f9a) (ReplayFast.packedGroup 6 0x19e4121837b07de13b48a68d8709aa01a47cd84b11d82111a10ac1b1064a09241278243139624840d28f7f098608544e28435139a0c7c0af8317020602bc1bd4215939a13441a083eb02d6270c21b80751fc202bc101c5b304fa10aa0d8c3250492093c1218681040624840af897b09b2273433d8e15068e1a9c26b84c11fc60d841bc81b1042a13c474344d792421a0426b84dd0156271421a8317190d13662ee90eb13890d7e2608f988407057c19285810492093c12184d909823f8c1f5836106be080c5f98ff517ea3b942588fcf214a45f43d98f810796367a101cfe30d0213c46f68e491d7e398c1e5820289e31a0420c83eb1fc63f3c77490a522fa22dc8578e530b6619ec353846d056a00ac3a781071bca0a9c0cf8b5e89b3160434084dd0156322c18b8935200e264220cc4db18050c96121824f04920c9420c8a2f1c2a28c449c815f09b22652275c4c11dc9106649c89c91c2a28c47bf85790986057c4ca808d144a3f4436f86e50dd61d647dc80af1cc6287c0b59041142d0c96121824f0492057c1928a31034a28bc4ca893913923d5c11c8a0b00563bd4804437987d63fd420c84a51dd2429420783031f0218441bc4325849e090c4ca86971c9a24e412489c909b228bc7bf856d04fa16c42d980af1f721bb41928a2489b3272404690090d421b7c31784d71392162c50f44d78b0215fc4e244159276265c04689ca87370cf405a839b20650b8666c8d0f0503047469f427b84862e62102cb4b1655014602880228397082439691148303133c083827a82ff05fc07e816082ff251407e899d02fe29640d28e1514ae16e425f8119140a06240c089d2831302d419e8f8b205a39520c0c17f0a5229620bfc0fd133a05fc0748a5082ff134407e899d02fe1b7c3759065206e28dc1198a0482ff36dc8468a57149a3f544e98141862a050207ec0fd09161b2207eca5301fa057c51e40fd81fa29641a08fd90de61f347f58633020e396c2dc907d146e1bac39786ef0d6e1344116817f13a6295c22d8a510332156c24184410502151a0bfc0fd0312296207ec15f147a05fc19580fd0a32281451b894501170afc045417f928a057c51e8f57146e0afc0828a57061a0ccc0bf8a531ede281405a903882ff29440af8a3d1eae28dc15f8a57061a0ccc19886bf0d4a28120b1cc531a76034e0df8d2a808313442bb400f801e446c11e804109ae0c9c069400f801e0d2419381dd0272058c11e911b03260b340c082a8801f003c069c31d02c101062ea911a801f0b8403f823d03ba003c06982050082029a069c59d1732034a007c23d22360b840c981dd00fe003c88c8e39221210540bf8dfb0a1a072a26bc1dd224e371a265ce0b008e0e4225ac50d1bf512ce33e867f0345116e261845a88430ba471f441d80ca0e721b5c4211d810b662dc80af05b107d620e81f509660dac1dc8d5489670f148ba44af86661ffc1ac42e3866a0b8a198c3311f6640ca256c4cf0e951216306844681b303648c042898c964112138c6eb06e105ee0ee817a810f0c9c09c808681a707741a4816304e2034a043c0870baa034e12081dd0692058c242819d01a60a24102449f8b820eea24ec0ff1105126e083801c83d317446f08641214618ec0f44493a2fa3a8a030c061022512161208dce84a7094c1b142b385620acc175819905e50c060848300852342e4148417b864e05ea240c43509ed0ade25c909083eb11fc0fa41a99e7a06a213bc4b7056d0576323815c82f704e413b4031806205ea0e3c1c71a350cee122833a88fb03fc16f447b9dde09f43d94225844a153a237c3ad1acd024e049846e86970c6c1a544778cf63ab21f6c3ed034511c6163910c8127024c0938121194511be60f8c2f023a304a232c91d08ab3fa44b7444f81d2289a225c0371ca1110e4c68f2712fd107e0d88446883b10740fac41f03ea0daa20fc3b507820f0c61b43af989645ac1d78c40883b4614624441b80da044a205c11b1995100628a8f7887eb14ec0d142f1899a0bc21e4d06521ce219a19dc3410dd6365c7dc90d5015e03fc7c1869f06750eee0838e5a87371c5472a43978906467a1cac72f093245821b1c2c11b8244fa19dc3490675062e19584cb1ea6062a107c0810c1d002e23d8f63001637720b4c34d1b221a9c2ec820e82cf059c0b487248417138c21541a99efe0684311820b0aae16342cc8f4f05aa093c7bb81a90c7d061612085d5030906be26181ae832b1cac82f836282e306847bf8515063e130c33c8345047e07745cc817103aa0aa40ca847486f71a446ee85150b6215b4135437981c2111a1b5cd4b1ade0ef462543379a6a320c1fc8d3a864716e41b54301857a0c04795417b8a1205ea0a9c2c702a504ce16081328603039c85e42f1821218dc3ce42c5855e098408940498c56377c16385990b1a089c02442b78c3644e2140c38d08c107861cb899b01d626e20bec25b058a05f414090bb1e6d043e18f8884821b0fd422840f3830e0c0483840cd8c960d2409c8323058e0bc412d8445066e043c74881a3021a0adc85c80f300420a0c0f080cc83bf0ccc0ef435386120c1c491434b859e03da19dc1931cce3382069c03b01a50cde1638742864b1b541ba41b58a020ecc0da4317862e023c048897a862f3eac48840978faa247c04b892e841312ec10442998582))) (q (ReplayFast.packedGroup 6 0x192c3388f6308f207e4336850f095644b209bc17f01622afc03a8a8b02be26dc86a83110dda1b5484a8ab4816301540588119143d02c603a8a8b02be26dc0d28abd097e38542dc81890a5227c203ec249085101d603a817f00fa287c02a8f4f157a02c42a58abe816301f450f80551eae02c203ac05500fa287c03a8ab705820c1c198407d826e2afc03a8ab70bce41f40bf807d14dd04de75889b7069a185c55e830d00ea2adc7ab8a6f025f133c0ef40b1811629ba03acab500ea2af41868eb1136e01540588abf0e6e152c025819e816301547ab8f6f14de022c50f4075956a3ac44db832b1e9e3da40bf80eb016227c42ca8075012a2afa058cf4f02fe0b040758eb1136e0ccc26280551fca1ccc0b586db026e2a6203acf4f02fe3ac44db87ad0c2a0f2453784d105820ccc311848b00aa0ab40588a9900ea04bc04f40b18c9602c416686708363023414c419f82fe287c0668a6e831f057c4db413d82fe03ac4dd40b9866a0d5202ac055031e000c05c85e712a902e60c78003099e015409e897922a618cc05c8f57129904f60c78003027a25dc02a834102be144c48e418f833e255410f818f129a041419c819f12aa04f44bb8055097e039c27a8e930c6613448a98978831f067c4aa813d12ee0154245864b0596057c336818f1239067e09e897700aa1ce44b7413d827a0606001817389161b0a09ec13d12aa179c02a413d80aa04f400181a10c2a25bc241815f101e247209ec21f034a25e4268831f00aa122c4b790ed0dbe1bac86a8e1701fe253487c82cb0c96042e74d81ad0ce101560bf813d12aa3d3c4bb805504b63d5c163819f12f203fc08380030c961d0c49c896f1fda12dc0c08687227a1cbc30a862f1e6e1ef202ac94d036201544bc848b088a118c32182d302e6042a02acf4f12ee04f402a895483633d3c4bb813d12aa0c3400184cf020e067c0ef894c833f04f40cf8954827b06c409e8979068213441018215043f057c48e42159e9e25dc74980e912dd080e0828107129a0d9c00141b181fe04f44bc90d50dda1b547a7897702be11920cfcf5712f24354375872f03033d3c8568976827b057c48e81a512ee0c6c08c8939067a04f44a6865504b60b0c00184cf020e3a4c0718290827b057c48e81a512ee04f437686d508a905ce336850f08b904f680582390005043e69791511a59042e169867080830cd41a4807d0326042c0c089cf015e3cbc87880bf008218cc15c82c51ed5042e085810f033e0202087c4d106660c2c1ac872f0dd6365c86a8fb91e9605cc34e410b8bca043c1a8801d027a02bc085836901de0d4a0cfc10f019a067c05790f106d20b04491419f8c96220c142821e830304f40c08333008106061a484d1066601f40c989cf060e0b0489f84af05be2024397822101fe365c87490f6827b13441a8801d06e2041c3798e5b0f9a16e47a581358c66087a087c3350d9a1b4c13687352019042e1999025202d03be05280ef1e9e27e4085907d00fa276a085cf4f13f2127c4e540ef86a2007485682710e5d02964fb80ef010202944f08d950dda1b5484b89f4814b03bc052817f06360b44085832d06820ce419e836513fe276411289c8821703bc052817f1e9e27f44fb8081030227d2077c9f7098a27d424180ef027903f6241810a81df03bc040810702be27841998d950d7e1bbc36d810f01d603f44958135033e0afc4ff8f5704b9067e7a789fd0c6618dc12e82fb0a962722087c4cf020e1104077808102be27846ca86ef0d6e118436d86ed0ece1d6c09882c1074e03f42288f4f096e27f2077c13f014a05fc7a789fd03020d0419e89ff02322722052c0810622029423f848b13ee27d4083880f0972467c30d918d0f320b044fe832d13c2005c15140a5810227d487686df0dd602944fb915706e227647ab89fe814b0c4487686df014a03fc08289d90c9611e421f8f63021e18540778487027b05ac4f4410f859a19b2052c6eb21aa27fc7ab8f6f13b2272412a82bd1c2e1264108404189120102040ceaf130202044c480a5131a043c487813d1306261424384d1086e01d43c9897b09160b541a582331a7a25f415e897e827b122c1a08040821f243c4c38107014a263426883411d5e2604040898902b21bcc3e6907b088608cc4bd40a59d5e260411c80a5130d03d608280f5072a0aea085c2c101d61d6a052cf5712fe133c70b86ef0d6e042c8a986330f3a2612040c161130a043c4c38081062625ea040c0a50101043e2458fe30d86093c16a85650c7e428433982c908010296487872b0dde1adc376876705e225fc1a180a512fa09dc087898a814b0d0c18d88848103427c4c64017842a06c41928249049e090c13e8081002e057c18b401782be13041f5813d1fea0d7c2528ee51f9e16cc0218e4d1d0214f405284b3002e12c43d78388827b28cc49d8997040602bc7dc86ed0daa3f445134081848606c413e8215064a0924127867b1c2a0d1c353815f0a76265c18b84c10bae3f8c1bc90c90b5e0d842bc88b71d0e42948be80810b660ad4236874f00563794153819f020e04f42278b1286f3130412482431fc60d841bc4317882a24ec51084dd015610d42c18c8684fb130c7bf81a50492093c121827d02be080c00390a502d60e42101c3eb04050ade3b382b684fb09247bf81a10a2a093c2d884c3063e) (q (ReplayFast.packedGroup 6 0x30e04f90a28167155c2ae809f098e412c31182ed07d9027e04f87ad0342058204fc6230c520a52046c08d1f3d02067a7833306a22abc0bf8eaf0f5a185455080fd01d600741e480d50102414c50b408186660d2418382cd04a60a2200cc09f066600640598ab10102046450c40b38666006483d8085209e286406a8015017202cc52340b98272179406682c7030e0b8c07740b3810a035483d8a1909a20c1c16082df017203fc3198882813f0ccc827801501360ccc82780150e1a15e43d6861501663d3c21a835114922a9418382c1227e179c07583630e5e1cc4399801d05ca1bac38587570db6122c0f580c313da03fc04f845a816741ec199904f002a0cac09c86790bca021406a812f05823d3c50080b3223a0102097c08501aa1344199835106b61cbc3758d971fb2435434d8f5f003a03fc31985b90f5a122c386862302ba0b3444181d51a41030e0ac8155092e123c20380890186421c0a840b389a210d419983090b0608b41718d9d0f361cc405785b90e1602cc60a41018916013c7ab830d025e035207ac0f50916013c7ab80d5057e0404045cf5701aa0cbc4af8aa301161afc3528a1882030c3444640f59eae0354197809b01ea3f8c08c8a19142e006450840f5802e3f8c040cf5701aa0cbc045803592be00644ab40179eae03540458054802b005c4d98f5701aa00544d881a5134a3d3c4cc80f5006a263c7b789ac802f134400a89b11e9e266475789a5063e26ac48a810108fe1e9406a81a921f2092400b89af1eb20202080c0150d8626c2035c0ff020a042c06a4015820226940a489ad002a035483e89b322a618cc19c86bf135500560a489ad099e009c08089a506863d5c16589b306820dc437886f30e261f3434d8633122a06bc87c806b04b60052035c2af05620634035811302760c0c11181d3131e02d410b41af820226940a489ad063600564cc80151355052624581488313074482641498d0206244d781af010216040a480ab09ba02346454149831226bc0d780810b021a047ae8149136618bc3db8689096e26aa0d7c149136606244d78fe3122a41ec4c78101134a0d1411f81dd1bce1edc4d4911506da26620c4c101134a3f8c4d4814913660624040868b094e1eda0c4c915049a050c4c780b51e5a3cbc2dc86331fba086c1ae8c2482933f8c08089a5068e38542dc904d135e24544d4811906e6263a080c189131e05244d980f1122a19540804189829226cc7b780f0829324542a58819215a0174397862f1351040604580d481df3d5c07789ec81e30d4400e8333061a409a06ac10114b6251c06a8a69034a29ac078899f029227540c48a67231229840558ff70dbe1bac3958fb9140e02bc12385d5117217fc0d98234831303c44cf814913aa0c544a3810114b6035453481a514d606240d78f59140d06be7f1847f1efe164c0d28a6b09a20d040d084c30cf206bc7318ebf015e09ec1c68f0706d63ee421f8a651da60c120d7cfe308fe267c30a85b90bbe06bc53184730972125484a41898202296c4a3814913aa03c44cf80d514d217947bf81a10a2a29842d884bd086a23bc2b685710f0e281c0578017046d05260808a5b01aa29a40d28a6b09a203c44cf89471e7a3f545338a6102e2120450340f18202057c52d40d58202296c06a815f133d03560808a5b128e12fc0a48a0701aa275480486df0dd61cac0c490b714d503560a48a07128e075c39580d520f61bb45308a670daa168c0788b4c83af040452d8149140e29ac8a9864522a618cc19e825c8293040452d814906fe27520a4c14914ce401c4a341498202296c2e9851f14d628d487786df0dd6075c4ea814914c23ee405790ce8293052453141d78202050c52d4101842629a4186894702020894530827103ae299a138c1010ba636cc7b88de114ca18cc12ec6bf14c50896199821314d20c341ac83330e5e1bac7f18fd909162992109c213020304045354213842609744a380b501360bf4112426d8c523b8a12ec119140d040619a825d058228d47a78a69061a040476986f682030b0451a8f4f14d20c3419a81011fd618cc13680ff0ded04061608a351e9e0404534426d891620ca12ec4d1066a09b451a8f4f14d20c3412e888d06ae02e46d38a650e5e18cc24586eb05b23ee2136c335060e223489f8a650e6205cc3dc8a691e92298a12ec4d108f9087e013808e842b04fc2398db7148d043625e87670daa4254074848308820b740868718810b1344042418f9bae07da05dc0bb042a063c10f8c42811f1304756408d83ce023c7d6808d135104f60bf80e70279023e0478fac8223342c0888cd2824b32f408e8cf280f7097403d81250256328a03dc07b19a5097669e8cb9023e33ba04ec3270139023e0478091010108ce82482bf1d7908965338a61133e16f44a34221a0ba3f6210fc2150756315210ac0bb031e0f041d48c44831f0f141e1846e81770ebc8b583c70762358200dc18f0176150c00d42039816303c1db8c1083f33b048b2418f8176063c1dc83a11889063e61b83ad1a8904de0588abf026e29bc0fc8abd00ea2a2c268815f136e0a4c55a413780ea2a2c0fc8abd026e02c455f8147031d07e67a7813780ea2a2c09b80ff020e041455b8a6f03f22af4085c48b0596192c085914283f304dc03a8a8b01fe041c55b810514de1a040cfc48b0596) (ReplayFast.packedGroup 6 0x645438435006a16e402480af2236277404881028093005c0af800d129e003c00c80350b721bcc3e68a870682134409a869a806b1bcc3e6801702be003c7af8a868033005c543907b1419003e00b8018801b005c0af894f14fa2a140068a0d20f602d454381d106461aa2006c01702be003408c8a86801b057c00b894f14fa003404889dd006a003c06a403582be131483e8fdf003900360af8017129e29f421a8a85098a012406a803520ca41f4082814b0dda007472d8c7d219a1d5c2dc8e611bc6003410483e91ee9012600b8a7d0bca01240a58c8b001e1372024c017129e2a1409c804900560dc437687b9222a1a2c51c818713b9012600b8a850272033453f8a39039603ac30d83e919b6337470e9146806b12ec00b80d520ca41f4376801d0eae1ee424584050d0629fc22491908033074430b4017803200d47578049002e179407a404986a2026c0b0401780960d440248f5701aa36cc00b80150616017415f806b0916007407789591b162a52035c04900d63dc43c6406b80ba005c00a830b009601247ab8db301aa257411980b080bb005c00a830b00923d5c06a835103d23f8c2458aa101de007200bc05d009213141a880171ee2026c26a801d0202022a02ec049098a012c50b803909aa040450c404b8232012600c803581860d4417b4019803200d4039854b00d60cd44e1901121861fc4508401980e600d42a5806b003220f4856805d0e5e18bc4f1401980e600d4268804900d6370c00c83352022430c397862f00ea012c19d80d480e700d403589250182255c31785dd0e5e005414f893300d601246e1869700e624f402580d5019a0202039c0350e6e256201ac0730dd61cbc024806b006901ce0248019155a257c3958313143101ae024801900d62ab404284d100e636ec3a58a190482021c523835101e6035483e801d088a0612039c351010e1a5c17b808080d701ac00a8073014602547c68390812b01ac00a8073061a021c0428019148a0874268874b140101ce1868087010a01cc4358a3f09a21d2c02e4073861a0364856872f00d6005409c8027010a36e418683350cee13443a5816700ba2842035c09501aa0a8425f80850e621b54039806a812b0254186808700920cd41ac87310daa085204ac321061a0cd40a9903c810f3ac400a8307010a012400c8095155a13443a581df1432021c06a40959d62005439c8307010a0064268874b03be284c06a808715410216024895f010a1ce44ac408586a20bdc49e83210092257c1a8801d066a1a5c7ec80e501020052024c049010a00543408019066a00e47ea8f4f0212038c522408580320d443c58133154203f40b9801c80830d7c764828b1cc500d611689ea8033006419a80351faa025483d8491138618bc042872f01aa44fc02040959faa12444924035812a00d44af40f18e5e193a04ac335006a021483d80d5143218bc88e872f218627aa01ac7f121590066024803500322a6c186809501b3012c06a4095a15a1cbc375833501e213442a581590c9612745084035866a00d2035c335061604fc04a806b06b102568248a9b1fd22a52035c7310daa00548249171011a012404a8a9c809305241a88133058200e4097400b802a3d3c23980f9001629fc5208a950342069418884bd0c2a2a940a2818f06821b7c06a918d0dd6450c035823f0091002e00a800b01b2058487686e30ed21b7c37584b900723dfc0d081a50af2185489c815b00d62abc50d83fd153901ae0ad872b21aa01ac50a415b834a2584001806b21a903667a780390d0205fc51c8a3f1402069452484d109020362005cf4f001607b451c400b802a12e426190ed0dbe1b8c375876900923d040ad832908b644ac0b881690c2a2a1c0c791391f72435406a8a81015e03fc324819d0916002c6e54151947e43b454a4149802a0cd41a881330eaa0b042298a9482673d3c01c868102fe28e40a489cf09d21cbc317813282931a047ea813381b2006451f40e38362015205cc15f08e502061a880c3068200747ec86eb0e5e42b407182bf01aa0d047ec86eb0e5e041c72d822d0b720364040907b0172273c88d8a00817302e47a78a18810303640848081155a159412585fe810300e4040410993d200e44f540e38682088206cc95f1e9e24f2061caab01b2005455280c31562038c0788a8681c703640af801481873d3c52480fd0185036655580d91562130c7a78a4906222a9424184b9212a203c18086e30daa185406a86db0e6206847a08691150e27b417582c102660a6c07f8fe71435036655580e3150e042452480d912c1042687786e30ed209dc55240e381c62aaa077c109057e0e5a071c0e312c1039637686eb02a61cbc0ed80d481c712fc18c83331b2a22342f384ad1b1e1bb415c8a49143627b411e80e481b3041c267834b143640cc37686d501b22ac40d08615056e2a9206cc34b14360cf416790091d2627b4071824902d9030e0af8a8681830ccc25d874481670e0c8b4826c813f080c04f8cbd078a32fa04fc3bf07723322024c0ab011a31e201cc09f0aca17e431f8245035201240b0858d00723cf47a7867902720cac3d680c10c460d3c05981512262079406c40b3a2f2083a024c09f0b3e02cc2fc403981861684077809f0b3216341138049031608342ab82cd033219c42a381cd091a00e2077c1a902c1)))) (q (q (ReplayFast.packedGroup 6 0x441c20c915882170e4c1ef41098ff204246028c1e821304a40918ca2820733cc67c80951a01030e04f80ce8037030c00d800281fb040c39f40f1820e00aa06cc0fd01b1006e00d8158817f02d404d807d186101d609f80be805f04640d68470800700bc4b580f1099e01d400140f181e22544017896b034a25a40af89171eae042c4a4402f805e24fc7a7896902122524078895109a2057c48b810b8526258a084c02f127e03c44a8815f028e245a078c33306a203c43758fd905ee000a078c02f127e3d3c0788968805f00bc4a48255021225a408681a10c2a258c0af82bd21ca245a017c10912d204344b181a512d6057c48b802f21da000c36f886902150436084896912a2179c0c041098212254439c89628213057c48b911312c503a67428782817b34fc69a80951a6d025e74b84dc805f120c25c80e908821334083834106e2463435f80bd0dda1bbc31a86d50ece1b6c35b855108a204c4230810d0a0e00bc04b80e30d62187a07bc3fb026d030e06080c3026d02fe05f8d52815f042407b4091881604ca005c00b1a9230cc0578d408017024400580971abd024662080911891056609b80c300a90556212800c82a70b3408a415196a62cca0a7cd5318a603346bc41499822027c60641458292051405d80b9185905266988c2b019a34e20a2cc27011234ca0a0cd01017633d207ac4c101ea3fd41c88419000a0e7475f413f827e02340518c3e827f311c05d8d46826b02e40668c4e826735c46b191871a0504be6c080891ae504b60968d571ae602ec62b412d825a354c05a8c3e825b01f40058c528233192c0bc40bf98a6025c6b2404b8982050c86785d5048e135422b80bf04f60d7c2ff8ebf0b36015c025410985d23a92082c5170519040e3b180e6820317b434940ff9c3e03462aa80d081fb1d7c07340f5a20e3b22079c4ef22fa100a075d021091a1024881856d01d60dba077c53d22fd03ae30583f481cf0e7c21d40e5873e10f2071c39f06f903661cf838e81ab0e7c2a940d1873e10e2005c3bd001503361df800a818710cc00540c1886e002a05dc3b9001502e61db800a816b0f0c00540b18766002a057c3b10015028e1d6800a813f0eac005409b8752002a04bc3a7001502561d2800a81230e8c005408d8742002a045c3c7001502261e2800a810f0f04005400187560002042c5f309690206259833e80eb122c364807480fb0ed4005407584720582039c1dd063a0d14181406b89163f8c1c9816b0f46128484084251c0615a412b86b480bb053c055404f89a60daa025c53906d60e72024c1f507ce002a01acf0706d6121200dc4310015006623d82a91ddd005e6d68058802b002c04f87ab1191004e28b8e2a800310e4349876100023efa007c3e50176002a006c3e30036002e005800d02c1002e009800f001600340b740138026003c005800d002a02e4846814102a23f544f290ed139d004e007800b001a005410a800b001a005487790ed1545003e7a7800b001a00540078b4d01120b440098fe912b2422c8048a9513ca0bd4509907b154207c412685a30841004e00680150016003c7f48aa512b20d1c804879504922792007c00b001a00544af8aa3212a03a41ba855105ae42344f580891536004c55891531c2a18cc29d86bf1552193400740138016003400a837513d603a48468a9b00fa035483286ef0d6e0bc40098aa8801f03ec7fa400b801e069400586df1b2e1bac00c801714923ee486a8feb1ebe419405780ff0c6616e487b80d48033003c0d2800b0dbe1bac00b893d14921cac50040179e9e003e36f86eb001e116400b400f80161b943ac86df0dd60034015848b0472003c06a90650672385c0828ab112c229240aa8497016a286c7f1851f06da2a7455780970411003e24582cb0c9619c40078429035a1382007c23900161b7c3758a4921aa03fc0cf400b8dbe1bac007800b0056005e805837101aa3d5c061400b801e1b7c37581a501860c7c006801721aa03fc769800b06860b2c17986490565003e00780d5091608e4371871f001a00540fb861503423d5418882bd04aa1b7c39086eb0dce041419c888920ca084414e82e702aa18cc50d818d03a602bc334866d068a0704118400f89163f8c165834304d2003400a80e70032122c165864b0ce200340d681b321f20c7404680ab01f231b40078c748033122c32586710cda143c13c800d002e002c318400f825a3002006c15f002e253c00684c902723f8c0078a870232074423b80d1141a1aa435389dd0b7211a41cd804e801f003409c821f002e00347f183eb099204e4254800f0b720eec540822f1f01003e254843f09a211fc1f584c902723afc215838d1d8202bc0278fb9020e0c12006c15f002e253c0078a0d001a2a0c53e84c500322a1c6e9803909aa122c5428a7f009e12ec39586bf032a1bb431b89dd0ece0354193827702fa28e200cc0170311003e0af800d002e0c4c541400d802e057c53e800d0af215fc3868a84801b005c0af894f001a1c343d686150a2a003c5438019068200d406a9065020a1bb437781330c461c743918a7f01d6095415e82db055209d414e801d061e06344ee90e108b500d600b815f129e00340078a87003217941a480351f7202bc0248e970bbe05ea024c70d0f5a14541a481932236078a01ac15f002e29f44a7800d001e) (q (ReplayFast.packedGroup 6 0x13400a8177007a137c03c80551d8e004416a80ed088e3ec4207401582d238ac026400d8062003433180150f5a058200ac00d002a0104275848b091a00846f680311fb622da010c3eb04163afa006c015008200c4246848b00c600340a2806f007604fc08e8021024204947d88ded011e39dc06d916480773e94279846b039a00ec047403780ca367c01b8e6280c70054031806500be16ca031c48d1d4601046f68014809b05cc04a40458172317a00ac48b002a018c018849a804305140c2812115c10056026848d0916134c00a82f902810056246804d09e611ac7d28f0709620fc400a848d0916396200ac48d009a1d248c384db091603bc036806f008205140e781cd004200540938c53003600e42fc824b0261008606b80450041018e026848d0916018c0498e730f56134c04c809102722b3c74280bb0f6902665a780bb15a10246049848d09160134739809101d21ed2048c48b0126123402687ab002214e42718e730cbe198c03180611d0a39dc04c814d0122111c25883ef0346157400d8d088123097c30982831dde06e404286990122000c1fb83ff18f5024e031848d00eb342405c8d0e80c7010467b404d8082123402680bd0062122c24d40619e9e1eb407c404d8082123403a848b09de123476380610276037c06e84d300821234031804d02e5018e2698041091a0254026c1a70ae610b2020c48d0082018c0268e091c1606240b5406380821234031809302d102c60bf8c18815302c467d808919f1024e01e80be80c7123401880411d121ec402181610152194c75f88b71fe90106020848b091a197403180050f82009c0bd40638916123432e84c1073a367c27384db1cc602dc1c240419f6200c6246848b0062018c037804101263c3c0e64093808200c40c5848d027e00c40c5848d012606847a78663028a047409080f1024b1ed4081cc0b01723042078c15f01f1024e24580f080c700c424680750062062c0318e890125018e2468f0f0062062c0b58f0d02be03e4719831b20c101060af80310316122c246865f22a6010427187ab1d0a1ed403180e98aca006a031c0050f620e4473184eb22fa229c13140418cc60684018848d00ea1ec470485b30086001c7fa83eb084e229c2ea8e4880631234245804102be03a40a38031032e06f409e403189161234020814702be03a40c580630cc6197c1ed81bd0aca06840158107020604946828c9d19e6346c6838603089a00c2092c0c1011a3262081ccf90182326a05ec15b19f9018e245848d0082051c0af80e90316040c03181c91e1e02f2081c079007a02f609980bd023a049408180b919cd051e0328e7300de0a5a020c48d0316122c12782490486070c1ae804102be124c0ab818d056a10743358ded09ce136c0a3863082af12340b381768083057c2458f4f0316123412181b70492093c074828722a6010209ec18b091a41447158133017a047409281030172023467d40c1827a03040ab418d81f204cc05e813d02ae047406081028317122c2468e590916062424681150686050403a4189891613bc24687b10311051e246848b03423dfc31481fd0b6210741394041819e010400d41258266049408e814682d705ac0a441899e1e07342778115055639b4335416b82d61ed408d8127014633aa0bfcc1d013e306a0b5c14902fe1ed408e8c1d013e30620a4c14902d633140518cc882d705240b580891985061e206916882fb45fc077865d09b6398c1c480091ff105ce0be808d017235aa04acd53012a35e2099c173026506160c28ae501722b6a0c2c08901762eea0a0c41b022a09847a6413f827e0504066808919e502c605180b11a0105a60c38169030a028c62f41879af235940588c52830b027c0b4417f985630a404f8c2c82fb354c6a3809f1ab505e622f8c40812b02546b241299b3e17fa08cc3f9025102466308091017635ea048cbf3012205e40bf817d1fea13ac02181810f6204620c0c4eb07d61304760817a82ff2fa45de851100ad05f66ae865d02f202441cc817d230e382c7048cd5023634320bece09023304646ba4179812230e462c8511070614448b98ff481233184044817902fe024432e8bf302f90246044808b071a2fcc233809117ae023a048ce0b0706136c048417f8116360a0becbd702f73fd404780430712137c26d842e82f302246a6417787b201320b7c03d1e29031617f80651d4632b458f8b1d196232a46358e7300fa0fe46f68caf000603140278c8c805b0e340168cad1962026c0b785611c5632ba016c38d038606ac0db81bf194a33246538cb7013605cc2998ccf1cde00f47108cd71d8e327c284826f1df61c0c6f88f0102ee00b40f38c770b6643620b9c173013e02e465d4173998a023465f416f9952023465541498292303a0b6cd851ada027c6be416b8162027c60741699ad602246234167807a0e420aec2cd022d056e67b808d1a11056665f80891815029624580a4826704cc664414799e2027c67a413f9836305c05c8c1c826b316c09a8c3a8267330c04a8cbc826309ac2da40bf9d8e16ca005c00b017e002c0988c35011a310a098c00b014602ec6a14129818a000a091c0470f4d046605a8d7e81eb03d408c8c510172317208cc0cd017635da086c1f9011d03d66ac8c3d0112354201bcec7006e0bfc6f6404187d6130407a804122fa) (ReplayFast.packedGroup 6 0xc43b08ca30ede00ca00ccd0f0bda34442f285eb1a2633a4100802300ea0fcc00c90af19be03f478140199a1e17b468885e50bd6344c6748201004610445af8b630f5a1694260808f02be3874879845d0031000603a8d0f00720fcc0008c1f005203fa000c0391fc600e41f98d0f00ea0f4c0008cfc8073001401b8d0b19d206fc677812b1946052c03b4037983e00dc63e8039018e32447358005021100e60028c1f09aa000c1fb8d11006e31f402e820119d100de06483f9000500d60028034804b00940b78cf7233601d2012ccfd017a027c1c38d0e8047025c055401b8bca33a400d80231a22009400483d107ba33dc67e8c1f07ee141401480030e7a06b46714025804a33dc01ac3870a220e2c0238108804b179467480231a2217a4689837707ee000c0e18c1f0016031c2128c908047006c01184d50942130c04284dd084e08040ff81ad079a0f5463e8cdf19c633dc0288c1e8047143400d800907a20f740d68cf71b0e307c02d85b1040207fc63e802319bd00261ec8c1f079633f40298d0907ae343c00483f3004a032463e8ef102023442012c00907960f641eb83f3183e33f4029803680130f6460f80391946009426983cb19fa014c1eb8d0f0a4e34242448b5f16c61dfc66f85010306148c6488d13084612c401d80350d8a06d400483810bca17b40f38447119a344201dcc1f019231f4611804304560e2c8a691a6807334241e58cfd07ae343c0238039006a03240638c7d1cd6324201cc0471a122d7c5b18039019231f40a581f280730fcc1e58cfd00a60f5c01bcd0f0a4e036468440358efe0e2c66f85170d8a17b46884021807e2d7c5b1814b004201da019c03301c5007e03f815f003e02ac88c914f014e39ac84c803702e208fc02181751e4200d423a88a7054a00e45788b6302362c7a01cc27b007100d60428154803f057c00f80350082017c2258e450bbe00ea020c035084a007c20b800500170f840054035803e0fac260815f1d7e3f3c025827b0082394400480450a1a015c78380350dfd0116260801f082e3afc0af83eb1f9e012c13d8041089639440048165009200d410c815f01e6318c5784035809e3c1c01a81a1083d01061a2806903f608046f7803a803f057c1af84eb00860104722806700be007c0228e7715de2d7c08d8b3a803f092400f4045811e001437f404184f6230c147807301c2023a01dc345063a028404180fb04ca0a3a01cc26700e500de0af80ab02864262017c429068600ba018c0db216638cc01f8dec804342cc047401d9e9e03e200bc3431b2643e200ac0f904a10036006909f045100360068013049e0b2c88184090a2a03aa009c16100230014364400d8ac600147f1800d0ce21f1c12c85410726195a006c2d50451001e3618005801a19943308667091a122c00385e5000a0044037801301ea005400e806d027e008404480cd002e347a010c09118a5007627f84fd026a02246a740178a4a15347188058802b001400686671ab6001c245800d0cce12340088013006200343338d78802706fc0328128802300343338005091a0132002c00d091a199c003801302d20044246800d0cce001c00986650cc2122c32e817d002a197400b8089003a0544002401d83222d5200bc06f002e19745778004802f2bac5688ad5159a07bc57680171f8d0016260817b08261f040c38009000a07e200ac4c1091a122c0238ff30f82136c00a839c802312340068667000e004c24580111c16011c26087c10bf2018c6cf80159cee3b22009c1bf00261802008c00d0cce1234245801102922cb459584d30cba00dc0bd4011800e00e400686610cce12342458011005601b400e80210cba005401d8180802312343e08041003a00441028ade803b2b8408d8b4e802312343e08041000a00248b48df7030e003433086670916004400e81e1021a0082020c00d0916057200ec48d0f82001400491691bee061c00686610cce122c0af806d003a104c0fc802182da015408d817880230b4c0064007801a1994333848d0916001c33c84c301963b8c03082ef002202cc3e085171c5600dc01082cd022e066a01bc7c1000a002428b8e2b030e05240fc84128043003433287ad1e9e12340604011801a199400387ad00c23b8c7a08f4f0cce12342458011004200dc0608132806f107401b81fc804300840608102804301c405d80c102b1004600680070cca0184333848d002201c4020806d027d004600682b902c5001e008804500420034245848d000e1f0403c8667029d0086246848b0022011400387c100f20034333809301760082049c093091a122c008804500f200343338c5e812712342458011008a001c3e08079001a199c048c0b9004101e620e8037047501b6006848b02a5001e246848b00de00141ce8d9f09b6139420c823b1cc63f0c2608deb099602740b08475000d01160228063891a0034333816880ab02a4058404580220034333848d00260132020c11b1992033465e403b9f463e9410240158cba2b8456f817a80230034333848d0916009c0088015007635e45ee8c53019a354c0bd865c8077009c01880210cba05ec577808917d900c605d8044804330fc0448d5a802b0034333848d091606fc032810f006e3a8c0dd8207014a006c0e34011801a199c2468169037e043c006848d0cce05a40df80270916))) (q (ReplayFast.packedGroup 5 0x1c002807a800f003c00280071cb20942003c00509aa002c0038ee11fba128c009841b001a0d0c7ab80051ce6442c00c90430f8e15d472686c6801700140338113229a229c0058243069615a40c98f772085004e002800f04a1002e0028fe309de0d0c0a08e5900260e2c00540198486064c0574013800a1584339851b0091003e277815f0159000601581070001002616a80128007003c00480190386000c3c180651a56348c0468d248007002400c81c5001e000400d80cf0222000c00f811d198e0234660401f9a6e023469a4003838a070c2a4802700ca39cc7518b991bda013c07680c50006047419b40198012003c02680650f06006406980ce8033003c0008009009a01943c18019023a007c05c8d35037e348a00fc00f00120134032878305c206fc69640198032330200dc11f198201f4666401981723362007c00905fe003c0df81c51a4a34b404f8d2a801f002417f8001001e0f6c00c80c3050200b200cccc7023a34da007ce0b001200f417f80be801300140968009001e00646bc80b518bd0066045808718a5003e0968009025e315a004c4d509823822000cd09000233dc00c8035003600340008cf70036002400f81d9001e343c00c84d51dc204142628e390045007e00d800119ee0f3c0048d0f0212006c0008cf70012007c26a80190042048c011cc7d1a2217b407b401f8036000467b83cf183e00242f28109008e008463e80c901aa1e443b180e509aa0fec3d38d10803700640008cf70036343c044809f010e307c67e816f1a15006e00c8001006a33da00cc00119ee006c00f8511003233f404d80a31a1638ac60f4019803e006c0008cf71f92307c05a8018803f006c0008cf71a1e022404f8c1f1da233f200dc00119ee00247f14001800201f400cc0051a15000600c84c107e600041bb8b5f16c6006c60f8029003e0f4467e80231a2614d427583eb011e14346c381a30102183468b8d150a5e141c77f8e8301c5008e00c83f3000214b477f874719d21dbc0dc8f0319bd007e7f180188037006400083dd1fc50066000803700320f741ea801f0036135409b84c322ba0fdc0428d10803f00042b38019806e01f40128d0a8003343c00c8ce9003e324408c8c7d000217942f68d110bd608040118d12803f006401b8075003e0f4c68783772296135468984c50bd6453c63e83f901a2363200fc07506ee00141ef401986ee37b400c80751a1e00042f285ed0bd634446748d1304023f8c01885b3003e43ca018c42507a632440638c1e803300c400c800080630ddc6f640199a1e33a42f58d130bda34442f284ff00ea2d7c5b1820100460fcc00c808f01ce) (q (ReplayFast.packedGroup 2 0x1400387c70ce219cc0018fe30002057c07c8e851f9618b413f834b1c8207347de914d02161354767845d20a9002e0358114800f15a4001c15f000e3a140008de30005001e00280010006434c1284001800e0014000802f02be0052003c0010c96001433881c30366005a000c007001600040af801c8017) (ReplayFast.packedGroup 0 0x440b080090002000c005800500f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23043 : (runProg 6 (evenMask 217) (s23043,get4 s23043 0) p23043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h64 h72 h76 h79 h80 h84 h103 h104 h106 h112 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s23043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4042 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1137,Z5511,Z1137,Z1137⟩,⟨Z1945,Z6714,Z1945,Z1945⟩,(R (R Z2892 u104 104) u128 128)⟩,⟨⟨(R u65 Z226 65),Z4470,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1354,Z5711,Z1354,Z1354⟩,⟨Z2244,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2244,Z2244⟩,Z3158⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4691,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1498 93),Z6084,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2526 49),(R Z7371 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3498⟩,⟨⟨(R u84 Z922 84),Z5091,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1754,(R (R Z6446 u64 64) u128 128),Z1754,Z1754⟩,⟨Z2749,(R (R Z7822 u64 64) u128 128),Z2749,Z2749⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4155,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1178,Z5557,Z1178,Z1178⟩,⟨(R u103 Z2016 103),Z6809,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2970 u60 60)⟩,⟨⟨Z292,(R Z4526 u106 106),Z292,Z292⟩,⟨Z1388,(R Z5770 u106 106),Z1388,Z1388⟩,⟨(R u109 Z2315 109),Z7185,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3255⟩,⟨⟨(R u12 Z573 12),(R Z4799 u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1531 93),Z6190,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2575,(R (R (R Z7642 u24 24) u64 64) u128 128),Z2575,Z2575⟩,Z3572⟩,⟨⟨(R u84 Z1016 84),Z5132,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1819,(R Z6504 u104 104),Z1819,Z1819⟩,Z2775,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4334,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1231,(R Z5610 u106 106),Z1231,Z1231⟩,⟨(R u45 Z2084 45),(R Z6848 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3030 124)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4567,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u12 Z1425 12),(R Z5839 u106 106),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u112 (R u109 Z2357 109) 112),(R (R Z7256 u64 64) u128 128),(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,Z3352⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z4831 u72 72) u106 106),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6244,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2615 113),(R Z7733 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3639⟩,⟨⟨(R u84 Z1033 84),Z5182,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1835,Z6564,Z1835,Z1835⟩,Z2796,Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4415,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),Z5663,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2211,(R (R Z6877 u64 64) u128 128),Z2211,Z2211⟩,(R u124 Z3088 124)⟩,⟨⟨(R u65 Z452 65),Z4615,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1474 29),(R Z6000 u104 104),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2509 113),Z7323,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3452⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4867 u72 72),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u80 Z1646 80),(R (R Z6291 u64 64) u128 128),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7770 u104 104),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3690⟩,⟨⟨(R u93 Z1082 93),Z5460,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1866 u104 104),Z6632,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u103 Z2833 103),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4132,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1145,Z5526,Z1145,Z1145⟩,⟨Z1949,Z6751,Z1949,Z1949⟩,(R u49 Z2908 49)⟩,⟨⟨Z247,Z4490,Z247,Z247⟩,⟨Z1358,Z5719,Z1358,Z1358⟩,⟨(R u112 Z2273 112),(R (R (R Z7015 u64 64) u104 104) u128 128),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u12 Z522 12),Z4730,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1502 29),(R Z6124 u24 24),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),(R (R (R Z7376 u64 64) u104 104) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3519⟩,⟨⟨Z929,Z5098,Z929,Z929⟩,⟨(R Z1762 u106 106),(R Z6460 u24 24),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2753,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4167,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1183,Z5573,Z1183,Z1183⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z6830,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,(R u124 Z2983 124)⟩,⟨⟨(R Z296 u72 72),Z4531,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1404,Z5777,Z1404,Z1404⟩,⟨(R u109 Z2323 109),(R Z7228 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u12 Z580 12),(R Z4807 u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1535 93),Z6200,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2579 49),(R (R Z7662 u24 24) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3595⟩,⟨⟨(R u84 Z1020 84),Z5148,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1823,Z6520,Z1823,Z1823⟩,Z2779,Z3852⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4362,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1238 84),Z5616,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2150,(R Z6856 u104 104),Z2150,Z2150⟩,(R u124 Z3034 124)⟩,⟨⟨Z366,Z4576,Z366,Z366⟩,⟨(R u84 Z1444 84),Z5859,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2364 109),(R Z7266 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3384⟩,⟨⟨(R Z696 u13 13),(R Z4840 u72 72),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1590 93),Z6260,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2628,(R Z7741 u104 104),Z2628,Z2628⟩,Z3649⟩,⟨⟨(R u84 Z1037 84),Z5427,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1840,Z6576,Z1840,Z1840⟩,(R u103 Z2816 103),Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4426,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,Z5670,Z1307,Z1307⟩,⟨Z2218,Z6904,Z2218,Z2218⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u12 Z472 12),(R Z4650 u106 106),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1484 93),Z6016,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z7342 u24 24) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4874 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6392,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7781 u64 64) u128 128),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,Z3710⟩,⟨⟨Z1101,Z5469,Z1101,Z1101⟩,⟨Z1871,Z6656,Z1871,Z1871⟩,Z2843,(R Z4011 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1160,Z5542,Z1160,Z1160⟩,⟨Z1960,Z6758,Z1960,Z1960⟩,(R u113 Z2933 113)⟩,⟨⟨Z263,Z4507,Z263,Z263⟩,⟨Z1368,Z5741,Z1368,Z1368⟩,⟨(R u45 Z2298 45),(R (R Z7067 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4754 u72 72),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1506 29),(R (R Z6168 u64 64) u128 128),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2551 113),(R (R Z7391 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3536⟩,⟨⟨(R Z960 u20 20),Z5106,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1789,(R Z6476 u24 24),Z1789,Z1789⟩,Z2764,Z3795⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4187,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1195,Z5583,Z1195,Z1195⟩,⟨Z2042,Z6839,Z2042,Z2042⟩,(R Z2997 u106 106)⟩,⟨⟨(R u15 Z302 15),Z4550,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1409,Z5788,Z1409,Z1409⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7232 u24 24),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3326⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4814 u72 72),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1555 29),Z6208,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2590 49),(R Z7689 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3615⟩,⟨⟨(R u84 Z1024 84),Z5155,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1827,(R (R Z6532 u64 64) u128 128),Z1827,Z1827⟩,Z2783,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4379,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1251 u72 72),(R Z5634 u106 106),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2158,(R Z6861 u104 104),Z2158,Z2158⟩,Z3041⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4588,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u124 Z1452 124),Z5968,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z7275,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3394⟩,⟨⟨Z722,(R Z4850 u72 72),Z722,Z722⟩,⟨Z1606,Z6268,Z1606,Z1606⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7746 u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3656⟩,⟨⟨(R u84 Z1041 84),Z5437,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1852,(R (R Z6598 u64 64) u128 128),Z1852,Z1852⟩,(R u103 Z2821 103),(R Z3978 u72 72)⟩⟩,⟨⟨⟨Z141,(R Z4442 u106 106),Z141,Z141⟩,⟨Z1323,(R Z5687 u106 106),Z1323,Z1323⟩,⟨Z2225,Z6908,Z2225,Z2225⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨Z491,(R Z4670 u106 106),Z491,Z491⟩,⟨(R u93 Z1488 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2517 113),Z7353,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4890 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6408,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2714 113),(R Z7798 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3721⟩,⟨⟨(R Z1116 u24 24),Z5477,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6680,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R (R Z2866 u24 24) u64 64),(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4149,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1170 u24 24),Z5549,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1971 u104 104),Z6770,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2964⟩,⟨⟨Z270,Z4515,Z270,Z270⟩,⟨Z1376,Z5757,Z1376,Z1376⟩,⟨(R u45 Z2304 45),Z7178,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4761 u72 72) u106 106),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1510 29),Z6182,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2555 113),Z7490,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3560⟩,⟨⟨(R u84 Z971 84),Z5117,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u103 Z1808 103),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2771,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4322,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1199,Z5598,Z1199,Z1199⟩,⟨(R (R Z2051 u39 39) u48 48),Z6843,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u15 Z317 15),(R Z4562 u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1413,Z5805,Z1413,Z1413⟩,⟨(R u45 Z2336 45),(R (R Z7247 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3335⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4822 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6228,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2604 113),(R Z7706 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3619⟩,⟨⟨(R u84 Z1028 84),(R Z5172 u106 106),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1831,Z6544,Z1831,Z1831⟩,Z2787,Z3874⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4398,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1278,Z5649,Z1278,Z1278⟩,⟨Z2189,Z6869,Z2189,Z2189⟩,(R u124 Z3080 124)⟩,⟨⟨(R u65 Z440 65),Z4599,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1469 29),Z5988,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2505 49),(R (R Z7282 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3433⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z4861 u72 72) u106 106),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6280,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u124 Z2662 124),Z7757,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3675⟩,⟨⟨(R u29 Z1057 29),Z5450,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1859,(R Z6616 u104 104),Z1859,Z1859⟩,Z2828,(R Z3991 u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4454,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1341,Z5697,Z1341,Z1341⟩,⟨(R Z2238 u111 111),(R (R Z6916 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4686,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1492 93),Z6064,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2522,(R Z7362 u104 104),Z2522,Z2522⟩,Z3489⟩,⟨⟨(R Z906 u20 20),(R Z4900 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1723,Z6424,Z1723,Z1723⟩,⟨Z2734,(R (R (R Z7807 u64 64) u104 104) u128 128),Z2734,Z2734⟩,Z3738⟩,⟨⟨(R Z1121 u24 24),Z5497,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1937,(R (R Z6700 u64 64) u128 128),Z1937,Z1937⟩,(R (R Z2887 u104 104) u128 128),(R Z4026 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4043 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1142,Z5515,Z1142,Z1142⟩,⟨Z1946,(R Z6719 u24 24),Z1946,Z1946⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z232 65),Z4476,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,Z5713,Z1355,Z1355⟩,⟨(R u12 Z2246 12),(R (R Z6991 u64 64) u128 128),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4715,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1499 93),Z6092,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2527 49),(R Z7372 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3500⟩,⟨⟨(R u84 Z924 84),Z5092,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1759 u106 106),(R (R Z6448 u64 64) u128 128),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2750,(R (R Z7826 u64 64) u128 128),Z2750,Z2750⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4156,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1179,(R Z5566 u106 106),Z1179,Z1179⟩,⟨(R u103 Z2019 103),(R (R Z6821 u24 24) u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u124 Z2973 124)⟩,⟨⟨Z293,(R Z4527 u106 106),Z293,Z293⟩,⟨Z1391,(R Z5772 u106 106),Z1391,Z1391⟩,⟨(R u109 Z2316 109),(R (R Z7187 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u12 Z574 12),(R Z4800 u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1532 93),Z6192,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2576 49),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3575⟩,⟨⟨(R u84 Z1017 84),Z5134,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1820,Z6508,Z1820,Z1820⟩,Z2776,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4346,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1232 84),Z5611,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u45 Z2090 45),Z6849,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u124 Z3031 124)⟩,⟨⟨Z354,Z4568,Z354,Z354⟩,⟨Z1440,(R Z5841 u106 106),Z1440,Z1440⟩,⟨(R u112 (R u109 Z2358 109) 112),(R Z7257 u104 104),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,Z3357⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z4832 u72 72),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1580 93),(R Z6248 u24 24),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2616 113),Z7734,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3641⟩,⟨⟨(R u84 Z1034 84),Z5421,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1836,(R (R Z6566 u64 64) u128 128),Z1836,Z1836⟩,Z2802,Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4418,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),(R Z5665 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2212,(R Z6889 u24 24),Z2212,Z2212⟩,(R u124 Z3092 124)⟩,⟨⟨Z459,Z4616,Z459,Z459⟩,⟨(R u29 Z1476 29),Z6004,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2510 113),(R (R Z7331 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4869 u72 72) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1649 80),(R (R Z6292 u64 64) u128 128),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u124 Z2671 124),(R Z7771 u104 104),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3691⟩,⟨⟨(R u93 Z1083 93),Z5464,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1867 u104 104),Z6644,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2835,(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1146,Z5528,Z1146,Z1146⟩,⟨Z1950,Z6754,Z1950,Z1950⟩,(R u113 Z2921 113)⟩,⟨⟨Z251,Z4491,Z251,Z251⟩,⟨Z1359,Z5721,Z1359,Z1359⟩,⟨(R u124 (R u112 Z2274 112) 124),(R (R Z7030 u64 64) u128 128),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,Z3183⟩,⟨⟨(R u15 Z531 15),Z4731,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1503 29),(R Z6140 u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2532 49),(R (R Z7382 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3528⟩,⟨⟨Z934,Z5100,Z934,Z934⟩,⟨(R Z1763 u106 106),(R (R Z6464 u24 24) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2754,Z3774⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4175,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1184,Z5575,Z1184,Z1184⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R Z6831 u104 104),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,(R u124 Z2985 124)⟩,⟨⟨(R Z297 u72 72),Z4538,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1406,Z5778,Z1406,Z1406⟩,⟨(R u109 Z2324 109),(R Z7229 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3317⟩,⟨⟨(R u12 Z581 12),(R Z4809 u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1536 93),(R Z6202 u104 104),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2586 49),(R (R (R (R Z7666 u24 24) u64 64) u104 104) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3596⟩,⟨⟨(R u84 Z1021 84),(R Z5150 u106 106),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1824,Z6524,Z1824,Z1824⟩,Z2780,Z3854⟩⟩,⟨⟨⟨Z88,Z4366,Z88,Z88⟩,⟨(R u84 Z1240 84),Z5619,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2151,(R Z6857 u104 104),Z2151,Z2151⟩,(R u124 Z3035 124)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4583,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u124 Z1446 124),Z5862,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2365 109),(R Z7267 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3385⟩,⟨⟨(R u80 Z708 80),(R Z4843 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1592 93),(R Z6262 u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2649 u60 60),(R Z7742 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3651⟩,⟨⟨(R u84 Z1038 84),Z5429,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1846,Z6580,Z1846,Z1846⟩,Z2817,Z3884⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4429,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1309,Z5671,Z1309,Z1309⟩,⟨Z2219,(R Z6905 u24 24),Z2219,Z2219⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u12 Z475 12),(R Z4651 u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1485 93),Z6020,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2514 113),Z7344,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4875 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6398 u64 64) u128 128),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2682 49),(R (R Z7786 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3715⟩,⟨⟨Z1102,Z5471,Z1102,Z1102⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6668,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2846,(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1164,(R Z5544 u106 106),Z1164,Z1164⟩,⟨Z1967,(R (R Z6763 u64 64) u128 128),Z1967,Z1967⟩,Z2942⟩,⟨⟨Z265,Z4510,Z265,Z265⟩,⟨Z1369,Z5742,Z1369,Z1369⟩,⟨(R u45 Z2299 45),(R (R Z7110 u24 24) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4755 u72 72),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1507 29),Z6170,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2552 113),(R (R Z7394 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3540⟩,⟨⟨(R u84 Z967 84),Z5109,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1796 103),(R Z6480 u24 24),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2768,Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4188,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1196,Z5586,Z1196,Z1196⟩,⟨Z2043,(R Z6840 u104 104),Z2043,Z2043⟩,Z2999⟩,⟨⟨(R u15 Z305 15),Z4551,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1410,(R Z5796 u106 106),Z1410,Z1410⟩,⟨Z2329,(R (R (R Z7237 u24 24) u64 64) u128 128),Z2329,Z2329⟩,Z3327⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4816 u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6210,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2591 49),Z7691,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3616⟩,⟨⟨(R u84 Z1025 84),Z5156,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1828,Z6536,Z1828,Z1828⟩,Z2784,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4386,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1254,Z5639,Z1254,Z1254⟩,⟨Z2159,(R (R (R Z6862 u64 64) u104 104) u128 128),Z2159,Z2159⟩,Z3043⟩,⟨⟨(R u1 Z408 1),(R Z4594 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5976,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u112 (R u80 Z2474 80) 112),(R (R Z7277 u64 64) u128 128),(R u112 (R u80 Z2474 80) 112),(R u112 (R u80 Z2474 80) 112)⟩,Z3395⟩,⟨⟨(R u15 Z742 15),(R Z4853 u72 72),(R u15 Z742 15),(R u15 Z742 15)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6270,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R (R Z7747 u64 64) u104 104) u128 128),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3660⟩,⟨⟨Z1042,Z5439,Z1042,Z1042⟩,⟨Z1853,(R (R Z6600 u64 64) u128 128),Z1853,Z1853⟩,Z2822,(R Z3979 u72 72)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4443 u106 106),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1327,(R Z5689 u106 106),Z1327,Z1327⟩,⟨Z2235,(R Z6909 u104 104),Z2235,Z2235⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z502,(R Z4671 u106 106),Z502,Z502⟩,⟨(R u93 Z1489 93),(R Z6055 u24 24),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2518 113),(R Z7354 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3465⟩,⟨⟨Z901,(R Z4892 u72 72),Z901,Z901⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6412,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2719 113),(R (R (R Z7802 u64 64) u104 104) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3724⟩,⟨⟨(R Z1117 u24 24),(R Z5488 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1924,(R (R Z6686 u64 64) u128 128),Z1924,Z1924⟩,Z2867,(R (R Z4022 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4150,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1172 u24 24),Z5550,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1972 u104 104),(R Z6771 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2965⟩,⟨⟨Z281,Z4516,Z281,Z281⟩,⟨Z1380,Z5759,Z1380,Z1380⟩,⟨(R u45 Z2306 45),Z7179,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u12 Z567 12),(R Z4762 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1527 93),Z6184,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2556 113),(R (R (R Z7545 u64 64) u104 104) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3561⟩,⟨⟨Z979,Z5121,Z979,Z979⟩,⟨(R u103 Z1809 103),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2772,Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4326,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1200,Z5602,Z1200,Z1200⟩,⟨(R (R Z2052 u39 39) u48 48),Z6845,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,(R u124 Z3026 124)⟩,⟨⟨(R Z323 u39 39),(R Z4563 u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1414,Z5806,Z1414,Z1414⟩,⟨(R u45 Z2337 45),Z7248,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3337⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4824 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z6230 u64 64) u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2612 113),(R (R (R Z7711 u64 64) u104 104) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3620⟩,⟨⟨(R u84 Z1029 84),(R Z5174 u106 106),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1832,Z6548,Z1832,Z1832⟩,Z2789,Z3875⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4399,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),Z5653,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,Z6871,Z2197,Z2197⟩,(R u124 Z3081 124)⟩,⟨⟨(R u65 Z441 65),Z4606,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1470 29),Z5992,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2506 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3434⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z4862 u72 72),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6284,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7758 u64 64) u128 128),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z3677⟩,⟨⟨Z1065,Z5452,Z1065,Z1065⟩,⟨Z1860,(R Z6620 u104 104),Z1860,Z1860⟩,(R u103 Z2829 103),(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4462,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1349,Z5703,Z1349,Z1349⟩,⟨(R Z2240 u111 111),(R Z6924 u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4687,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1493 93),Z6068,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2523 49),Z7364,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3493⟩,⟨⟨(R Z907 u20 20),Z5088,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1733,Z6432,Z1733,Z1733⟩,⟨Z2742,(R (R (R Z7811 u64 64) u104 104) u128 128),Z2742,Z2742⟩,Z3739⟩,⟨⟨Z1131,Z5498,Z1131,Z1131⟩,⟨Z1940,(R (R Z6706 u64 64) u128 128),Z1940,Z1940⟩,(R Z2888 u128 128),(R Z4027 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4046 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1143,Z5517,Z1143,Z1143⟩,⟨Z1947,(R Z6736 u24 24),Z1947,Z1947⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z233 65),Z4478,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1356,Z5715,Z1356,Z1356⟩,⟨(R u12 Z2251 12),(R (R Z7000 u64 64) u128 128),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4718,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1500,(R (R Z6098 u64 64) u128 128),Z1500,Z1500⟩,⟨(R u49 Z2528 49),(R Z7374 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3505⟩,⟨⟨(R u84 Z925 84),(R Z5095 u106 106),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1760 u106 106),(R Z6452 u24 24),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2751,(R (R Z7842 u64 64) u128 128),Z2751,Z2751⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4163 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1181,(R Z5568 u106 106),Z1181,Z1181⟩,⟨(R u103 Z2022 103),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z294 u72 72),Z4529,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1394,(R Z5773 u106 106),Z1394,Z1394⟩,⟨(R u109 Z2317 109),Z7209,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u12 Z575 12),(R Z4803 u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1533 93),Z6196,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2577 49),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3589⟩,⟨⟨(R u84 Z1018 84),Z5138,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1821,Z6512,Z1821,Z1821⟩,Z2777,Z3847⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4347,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1234 84),Z5613,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u109 Z2121 109),Z6850,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3032 124)⟩,⟨⟨Z357,Z4574,Z357,Z357⟩,⟨(R u84 Z1441 84),(R Z5842 u106 106),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u112 (R u109 Z2359 109) 112),Z7259,(R u112 (R u109 Z2359 109) 112),(R u112 (R u109 Z2359 109) 112)⟩,Z3359⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4834 u72 72),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),Z6252,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2617 113),Z7735,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3642⟩,⟨⟨(R u84 Z1035 84),Z5422,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1837,(R (R Z6568 u64 64) u128 128),Z1837,Z1837⟩,Z2805,Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4419,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1299 93),Z5666,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2215,(R (R Z6900 u64 64) u128 128),Z2215,Z2215⟩,(R u124 Z3094 124)⟩,⟨⟨Z465,Z4618,Z465,Z465⟩,⟨(R u29 Z1477 29),Z6008,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2511 113),(R (R Z7335 u24 24) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3455⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4870 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u128 128),Z6350,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u124 (R u84 Z2672 84) 124),(R (R (R Z7775 u64 64) u104 104) u128 128),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩,Z3707⟩,⟨⟨Z1091,(R Z5466 u106 106),Z1091,Z1091⟩,⟨(R Z1869 u104 104),Z6648,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2840,(R Z4007 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4135,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1147,Z5532,Z1147,Z1147⟩,⟨Z1956,Z6755,Z1956,Z1956⟩,(R u113 Z2927 113)⟩,⟨⟨Z261,Z4492,Z261,Z261⟩,⟨Z1360,(R Z5732 u106 106),Z1360,Z1360⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z7041 u24 24),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,(R Z3205 u128 128)⟩,⟨⟨Z554,Z4732,Z554,Z554⟩,⟨(R u29 Z1504 29),Z6144,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2549 113),Z7383,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3530⟩,⟨⟨Z936,Z5101,Z936,Z936⟩,⟨Z1765,(R Z6468 u24 24),Z1765,Z1765⟩,Z2762,Z3793⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4183,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1193,Z5576,Z1193,Z1193⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z6833,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,(R u124 Z2987 124)⟩,⟨⟨(R Z299 u72 72),Z4546,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1407,Z5784,Z1407,Z1407⟩,⟨(R u109 Z2325 109),(R (R Z7230 u24 24) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3321⟩,⟨⟨(R u12 Z585 12),(R Z4811 u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1553,(R Z6204 u104 104),Z1553,Z1553⟩,⟨(R u49 Z2587 49),(R (R (R Z7677 u24 24) u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3613⟩,⟨⟨(R u84 Z1022 84),Z5151,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1825,Z6528,Z1825,Z1825⟩,Z2781,Z3855⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4370,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1242,Z5621,Z1242,Z1242⟩,⟨Z2156,(R Z6858 u104 104),Z2156,Z2156⟩,Z3037⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4584,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5964,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2394 45),(R (R (R Z7271 u64 64) u104 104) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3392⟩,⟨⟨(R u80 Z709 80),(R Z4845 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1594 93),(R Z6263 u104 104),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7743 u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3652⟩,⟨⟨(R u84 Z1039 84),Z5430,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1847,Z6584,Z1847,Z1847⟩,(R u103 Z2819 103),Z3885⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4430,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1321,Z5674,Z1321,Z1321⟩,⟨Z2223,Z6906,Z2223,Z2223⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨Z476,(R Z4667 u106 106),Z476,Z476⟩,⟨(R u93 Z1486 93),Z6024,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2515 113),(R Z7345 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4883 u72 72) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6400 u64 64) u128 128),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2708 113),(R (R Z7796 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3718⟩,⟨⟨Z1105,Z5472,Z1105,Z1105⟩,⟨(R u109 Z1905 109),(R (R Z6670 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2852,(R Z4014 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4146,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,Z5545,Z1167,Z1167⟩,⟨Z1968,Z6766,Z1968,Z1968⟩,Z2946⟩,⟨⟨Z266,Z4511,Z266,Z266⟩,⟨Z1370,(R Z5754 u106 106),Z1370,Z1370⟩,⟨(R u45 Z2302 45),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3209⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4758 u72 72),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1508 29),Z6171,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2553 113),(R (R Z7396 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3542⟩,⟨⟨(R u84 Z969 84),Z5111,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u103 Z1797 103),(R Z6484 u24 24),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2769,Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4314,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1197,Z5588,Z1197,Z1197⟩,⟨Z2046,Z6841,Z2046,Z2046⟩,Z3011⟩,⟨⟨(R u15 Z308 15),Z4555,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1411,(R Z5798 u106 106),Z1411,Z1411⟩,⟨(R u45 Z2334 45),(R Z7240 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3328⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4817 u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1557 29),Z6212,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2602 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3617⟩,⟨⟨(R u84 Z1026 84),Z5159,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1829,(R Z6538 u104 104),Z1829,Z1829⟩,Z2785,Z3868⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4394 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1255 29),Z5642,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2160,Z6863,Z2160,Z2160⟩,Z3044⟩,⟨⟨(R u1 Z420 1),(R Z4595 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5980,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z7278,(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128)⟩,Z3397⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4855 u72 72),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6272,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7748,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3671⟩,⟨⟨(R u29 Z1044 29),Z5444,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,(R Z6608 u104 104),Z1854,Z1854⟩,(R u103 Z2823 103),(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4446,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1330,Z5694,Z1330,Z1330⟩,⟨(R Z2236 u111 111),Z6910,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z506 u76 76),Z4677,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1490 93),Z6060,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2519 113),Z7356,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3467⟩,⟨⟨Z902,(R Z4893 u72 72),Z902,Z902⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6416,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2720 113),(R Z7803 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3733⟩,⟨⟨(R Z1118 u24 24),(R Z5490 u106 106),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1931,(R (R Z6688 u64 64) u128 128),Z1931,Z1931⟩,Z2870,(R (R Z4023 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4151,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1173 u24 24),Z5553,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1974 u104 104),Z6773,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2966⟩,⟨⟨Z290,Z4518,Z290,Z290⟩,⟨Z1381,Z5760,Z1381,Z1381⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7180 u104 104),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u12 Z568 12),(R Z4764 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1528 93),(R Z6186 u24 24),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2557 113),Z7583,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3564⟩,⟨⟨Z980,Z5123,Z980,Z980⟩,⟨Z1815,Z6496,Z1815,Z1815⟩,Z2773,Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4329,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1228 84),Z5604,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2056 u48 48),Z6846,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u103 Z342 103),(R Z4564 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u12 Z1416 12),Z5812,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2338 45),(R Z7249 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3339⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4828 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z6232 u64 64) u128 128),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2613 113),(R (R Z7717 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3633⟩,⟨⟨(R u84 Z1031 84),Z5179,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1833,Z6552,Z1833,Z1833⟩,Z2791,Z3876⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4406,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),Z5657,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,Z6872,Z2199,Z2199⟩,(R u124 Z3082 124)⟩,⟨⟨(R u65 Z446 65),Z4607,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1472 29),Z5996,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2507 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3437⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z4864 u72 72),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6288,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u124 Z2665 124),(R (R Z7762 u64 64) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3679⟩,⟨⟨(R u93 Z1070 93),Z5454,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1864,(R (R (R Z6626 u64 64) u104 104) u128 128),Z1864,Z1864⟩,(R u103 Z2830 103),(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4466,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1350,Z5708,Z1350,Z1350⟩,⟨(R Z2241 u111 111),(R (R Z6931 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4688,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1495 93),(R Z6070 u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2524 49),(R (R Z7369 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3495⟩,⟨⟨(R u84 Z920 84),Z5089,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1735,Z6440,Z1735,Z1735⟩,⟨Z2743,(R (R (R Z7817 u64 64) u104 104) u128 128),Z2743,Z2743⟩,Z3741⟩,⟨⟨Z1133,Z5504,Z1133,Z1133⟩,⟨Z1942,(R (R Z6708 u64 64) u128 128),Z1942,Z1942⟩,(R (R Z2890 u104 104) u128 128),(R Z4035 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4047 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1144,Z5522,Z1144,Z1144⟩,⟨Z1948,Z6750,Z1948,Z1948⟩,(R u49 Z2907 49)⟩,⟨⟨Z244,(R Z4487 u106 106),Z244,Z244⟩,⟨Z1357,Z5716,Z1357,Z1357⟩,⟨(R u12 Z2257 12),(R Z7011 u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4719,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u29 Z1501 29),(R (R Z6100 u64 64) u128 128),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2530 49),(R Z7375 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3506⟩,⟨⟨Z927,Z5096,Z927,Z927⟩,⟨Z1761,(R Z6456 u24 24),Z1761,Z1761⟩,Z2752,Z3771⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4164 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1182,(R Z5570 u106 106),Z1182,Z1182⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z6829,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,Z2979⟩,⟨⟨(R Z295 u72 72),Z4530,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1401,Z5775,Z1401,Z1401⟩,⟨(R u109 Z2322 109),Z7221,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u12 Z579 12),(R Z4804 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1534 93),Z6198,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2578 49),(R (R Z7660 u24 24) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3591⟩,⟨⟨(R u84 Z1019 84),Z5142,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1822,Z6516,Z1822,Z1822⟩,Z2778,Z3848⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4354,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1236,Z5615,Z1236,Z1236⟩,⟨(R Z2133 u106 106),(R (R Z6855 u64 64) u128 128),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u124 Z3033 124)⟩,⟨⟨Z360,Z4575,Z360,Z360⟩,⟨(R u124 Z1443 124),Z5858,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2363 109),(R (R Z7264 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3372⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4839 u72 72),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1583 93),Z6256,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2626,(R (R Z7740 u64 64) u128 128),Z2626,Z2626⟩,Z3644⟩,⟨⟨(R u84 Z1036 84),Z5425,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1838,(R Z6572 u104 104),Z1838,Z1838⟩,(R Z2810 u39 39),Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4422,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1304,Z5668,Z1304,Z1304⟩,⟨Z2217,Z6903,Z2217,Z2217⟩,(R u124 Z3098 124)⟩,⟨⟨(R u12 Z471 12),Z4619,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6012,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2512 113),(R Z7337 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4872 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6360,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2673 84),Z7776,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3708⟩,⟨⟨Z1095,Z5467,Z1095,Z1095⟩,⟨(R Z1870 u104 104),(R (R Z6652 u64 64) u128 128),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2841,(R Z4010 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4138,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,Z5536,Z1148,Z1148⟩,⟨Z1957,(R Z6756 u104 104),Z1957,Z1957⟩,(R u113 Z2928 113)⟩,⟨⟨Z262,Z4506,Z262,Z262⟩,⟨Z1362,Z5739,Z1362,Z1362⟩,⟨(R u45 Z2297 45),Z7044,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3206 u128 128)⟩,⟨⟨Z558,(R Z4753 u72 72),Z558,Z558⟩,⟨(R u29 Z1505 29),(R (R Z6166 u64 64) u128 128),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2550 113),(R (R Z7387 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3531⟩,⟨⟨(R Z959 u20 20),Z5105,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1788 u39 39),(R Z6472 u24 24),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2763,Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4184,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1194,Z5582,Z1194,Z1194⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z6838 u64 64) u128 128),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z2990⟩,⟨⟨Z300,Z4547,Z300,Z300⟩,⟨Z1408,Z5785,Z1408,Z1408⟩,⟨(R u109 Z2326 109),(R Z7231 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3325⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4812 u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1554 29),Z6206,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2589 49),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3614⟩,⟨⟨(R u84 Z1023 84),Z5153,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1826,(R (R Z6530 u64 64) u128 128),Z1826,Z1826⟩,Z2782,Z3857⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4378,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1245 84),(R Z5632 u106 106),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2157,(R Z6860 u104 104),Z2157,Z2157⟩,Z3038⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4587,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u84 Z1450 84),Z5966,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z7272,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3393⟩,⟨⟨(R u80 Z712 80),(R Z4849 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1604 u79 79),(R Z6264 u104 104),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2651 u20 20),(R Z7745 u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3654⟩,⟨⟨(R u84 Z1040 84),Z5433,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1848,Z6596,Z1848,Z1848⟩,Z2820,Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4434,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1322,Z5676,Z1322,Z1322⟩,⟨Z2224,Z6907,Z2224,Z2224⟩,(R u124 Z3102 124)⟩,⟨⟨Z478,(R Z4668 u106 106),Z478,Z478⟩,⟨(R u93 Z1487 93),(R (R Z6026 u64 64) u128 128),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2516 113),(R (R Z7352 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4885 u72 72) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6404 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2713 113),(R Z7797 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3719⟩,⟨⟨Z1114,Z5475,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6672 u64 64) u128 128),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R Z2864 u24 24) u64 64),(R Z4015 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4147,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1169 u24 24),Z5547,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1969,Z6769,Z1969,Z1969⟩,Z2953⟩,⟨⟨Z267,Z4514,Z267,Z267⟩,⟨Z1374,Z5755,Z1374,Z1374⟩,⟨(R u45 Z2303 45),(R (R (R Z7151 u64 64) u104 104) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3211⟩,⟨⟨(R Z562 u76 76),(R Z4759 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1509 29),Z6180,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2554 113),(R (R Z7397 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3559⟩,⟨⟨(R u84 Z970 84),Z5113,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z1798 103),(R Z6488 u24 24),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2770,Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4318,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1198,Z5594,Z1198,Z1198⟩,⟨Z2049,Z6842,Z2049,Z2049⟩,Z3018⟩,⟨⟨(R u15 Z314 15),Z4556,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1412,Z5803,Z1412,Z1412⟩,⟨(R u45 Z2335 45),Z7242,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3333⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4820 u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1564 29),Z6224,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2603 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3618⟩,⟨⟨(R u84 Z1027 84),Z5161,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1830,(R Z6540 u104 104),Z1830,Z1830⟩,Z2786,Z3873⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4395 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1261 29),Z5648,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2162,(R (R Z6868 u64 64) u128 128),Z2162,Z2162⟩,Z3051⟩,⟨⟨(R u65 Z434 65),(R Z4596 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),(R Z5984 u24 24),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2490 49),Z7280,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3399⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R Z4859 u72 72),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6276,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u124 Z2659 124),(R (R Z7753 u64 64) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3672⟩,⟨⟨(R u29 Z1051 29),Z5448,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1858,(R Z6612 u104 104),Z1858,Z1858⟩,(R u103 Z2827 103),(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4447,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1333,Z5696,Z1333,Z1333⟩,⟨(R Z2237 u111 111),Z6911,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4679,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1491 93),Z6062,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2521 113),(R (R Z7361 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3488⟩,⟨⟨(R Z905 u20 20),(R Z4899 u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1712,(R Z6420 u104 104),Z1712,Z1712⟩,⟨Z2731,(R Z7806 u104 104),Z2731,Z2731⟩,Z3735⟩,⟨⟨(R Z1119 u24 24),Z5495,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1936,Z6692,Z1936,Z1936⟩,Z2873,(R Z4025 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4152,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1175,Z5555,Z1175,Z1175⟩,⟨Z1975,(R (R Z6778 u64 64) u128 128),Z1975,Z1975⟩,(R Z2968 u60 60)⟩,⟨⟨Z291,Z4519,Z291,Z291⟩,⟨Z1383,(R Z5768 u106 106),Z1383,Z1383⟩,⟨(R u109 Z2314 109),Z7182,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3237⟩,⟨⟨(R u12 Z569 12),(R Z4767 u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1530 93),(R Z6188 u24 24),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2558 113),(R Z7589 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3566⟩,⟨⟨Z988,Z5128,Z988,Z988⟩,⟨Z1818,Z6500,Z1818,Z1818⟩,Z2774,Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4330,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1229,Z5608,Z1229,Z1229⟩,⟨Z2083,(R (R Z6847 u64 64) u128 128),Z2083,Z2083⟩,(R u124 Z3029 124)⟩,⟨⟨(R u103 Z345 103),Z4566,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u12 Z1419 12),Z5813,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2339 45),Z7251,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3351⟩,⟨⟨Z671,(R Z4829 u72 72),Z671,Z671⟩,⟨(R u29 Z1568 29),Z6238,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2614 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3635⟩,⟨⟨(R u84 Z1032 84),Z5181,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1834,Z6560,Z1834,Z1834⟩,Z2792,Z3877⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4414,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),Z5659,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2209,(R (R Z6873 u64 64) u128 128),Z2209,Z2209⟩,(R u124 Z3086 124)⟩,⟨⟨(R u65 Z447 65),Z4608,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1473 29),(R Z5998 u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2508 113),(R (R Z7319 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3451⟩,⟨⟨(R u112 (R u80 Z819 80) 112),(R Z4866 u72 72),(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R u80 Z1640 80),(R (R Z6290 u64 64) u128 128),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u124 Z2668 124),(R Z7769 u104 104),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3689⟩,⟨⟨(R u93 Z1077 93),Z5458,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1865 u104 104),(R (R (R Z6628 u64 64) u104 104) u128 128),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u103 Z2832 103),(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4467,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,(R Z5710 u106 106),Z1353,Z1353⟩,⟨Z2242,(R (R Z6974 u24 24) u104 104),Z2242,Z2242⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z512,Z4690,Z512,Z512⟩,⟨(R u93 Z1497 93),(R Z6072 u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2525 49),(R Z7370 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3496⟩,⟨⟨(R u84 Z921 84),Z5090,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1736,Z6444,Z1736,Z1736⟩,⟨Z2748,Z7818,Z2748,Z2748⟩,Z3756⟩,⟨⟨Z1134,Z5505,Z1134,Z1134⟩,⟨Z1943,(R (R Z6712 u64 64) u128 128),Z1943,Z1943⟩,(R (R Z2891 u104 104) u128 128),(R Z4036 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23043 ok23043)
