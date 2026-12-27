import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s36443 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 1099008059235991584) (lf 57349)) (node (lf 128105521160357) (lf 131952335093872) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035271) (lf 7379562419573154644020) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 1130533264412213352) (lf 7449927751) (lf 7449927751))) (node (node (lf 40134926082057) (lf 107214463729688) (lf 9076861034940148318264) (lf 40134926082057)) (node (lf 1466419) (lf 109959484866584) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 918839885421969472) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211023) (lf 8781388844198808289288) (lf 7584211023) (lf 7584211023))) (node (node (lf 12147925139) (lf 1080958479508570156) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558553) (lf 900812289685913640) (lf 35737953558553) (lf 35737953558553)) (node (lf 65427317907527) (lf 1130531058946473992) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023543) (lf 7674674273965792755724) (lf 2023543) (lf 2023543))) (node (node (lf 88255274414894044227608610) (lf 918841539252813888) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564855) (lf 8265060173910305767468) (lf 1564855) (lf 1564855)) (node (lf 15101321431) (lf 107756703186971) (lf 15101321431) (lf 15101321431)) (node (lf 3277079) (lf 1153012774138593302) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3195235) (lf 1153029267752779812) (lf 1335443)) (node (lf 59926403964965) (lf 900814488306286616) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 963869282075787316) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 630578716770140168) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 123156241842200) (lf 1153049061109858372) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 1008923970718318616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 918844283468480584) (lf 6510223437) (lf 6510223437)) (node (lf 1974385) (lf 9002839845076273135624) (lf 1974385) (lf 1974385))) (node (node (lf 12282159251) (lf 107214061289518) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719529) (lf 8265096200508301541416) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116066455) (lf 1130537656284774412) (lf 135804116066455) (lf 135804116066455)) (node (lf 1112522164304265398) (lf 140747018076174) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1368103) (lf 105564056027200) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 7084360467899201519662) (lf 1614019) (lf 1614019)) (node (lf 17248821457) (lf 936838887815544859) (lf 17248821457) (lf 17248821457)) (node (lf 3326247) (lf 828752495148040224) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 9076626837863919976486) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 1080959575597105176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 7822284278442500816950) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992018976014504) (lf 7305577260705321746440) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 95667109314694) (lf 900827139132686376) (lf 9076861042636729712710) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 6641611585233067819048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7718215763) (lf 8265105227498765598796) (lf 7718215763) (lf 7718215763)) (node (lf 141303419363537) (lf 8707800026287440527368) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 31337759285257) (lf 918833290969448500) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548459) (lf 6715425585324827770924) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 137998641659924) (lf 680011) (lf 680011)) (node (lf 14020088509751603462204) (lf 8707908115977032499214) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 8486322024707362447522) (lf 963882476215304259) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670170696942895236) (lf 7822284274044454305838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 1130538757541249062) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 891813885987192864) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 7674728341350577111096) (lf 4765048839)) (node (lf 1071952929991475342) (lf 954863182198259736) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629901) (lf 8265096208204882935862) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792233005) (lf 747672307484590088) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 663561) (lf 819749701120606252) (lf 1153056758496673872) (lf 663561)) (node (lf 105015777091751) (lf 810740300225347624) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308434414017740820) (lf 1080981566635507798) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007157) (lf 1153055654153191432) (lf 2007157) (lf 2007157))) (node (node (lf 14899724438) (lf 878307492667850806) (lf 14899724438) (lf 14899724438)) (node (lf 12953559221) (lf 7379562415175108132908) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 1130493676490096662) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 9002893894868871446548) (lf 3350935) (lf 3350935))) (node (node (lf 2751766537) (lf 963886874261880899) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453701) (lf 95665833754670) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 1130537660042870852) (lf 15906709733) (lf 15906709733)) (node (lf 3391821) (lf 1044943972181000224) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 140753461166112) (lf 1106053)) (node (lf 1044936279962468516) (lf 819747494782369816) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595147913) (lf 7896071253637961613364) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 140754334580840) (lf 6912794663) (lf 6912794663))) (node (node (lf 92368171745412) (lf 105564055535640) (lf 8560181070686570725444) (lf 92368171745412)) (node (lf 12148170899) (lf 1008918473160097816) (lf 12148170899) (lf 12148170899)) (node (lf 44535523156041) (lf 1080969471202017344) (lf 44535523156041) (lf 44535523156041)) (node (lf 61030076637231) (lf 7305658325498614562824) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 14295670933) (lf 107213927448620) (lf 14295670933) (lf 14295670933)) (node (lf 3825655833) (lf 8855337967672552390696) (lf 3825655833) (lf 3825655833)) (node (lf 12617996332616565440534) (lf 1130538755527983112) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 974951) (lf 8707800028486463782924) (lf 974951) (lf 974951))) (node (node (lf 99517413531813) (lf 954868679756480547) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806208975238779568160) (lf 1008900880974069804) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1585320401457348688) (lf 138002668584992) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490073) (lf 8707745990788493377558) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3211625) (lf 8707800041680603316260) (lf 872488965)) (node (lf 7315234829) (lf 963864884028997656) (lf 7315234829) (lf 7315234829)) (node (lf 15772262603) (lf 7896161325630509187124) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 1152998479547695112) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11610988683) (lf 10939760664) (lf 1153052359644790852) (lf 11610988683)) (node (lf 134702591025331) (lf 123153624596504) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965257) (lf 109959484915784) (lf 7583965257) (lf 7583965257)) (node (lf 62129856913489) (lf 7674728314962298044424) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429642887) (lf 1080959579020197934) (lf 14429642887) (lf 14429642887)) (node (lf 101717040857256) (lf 963862687556223016) (lf 101717040857256) (lf 101717040857256)) (node (lf 15101255881) (lf 1130493675953225742) (lf 15101255881) (lf 15101255881)) (node (lf 7986913337) (lf 1153012773601722382) (lf 7986913337) (lf 7986913337))) (node (node (lf 88859811120682653817520134) (lf 918844288233209928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 7822230230848925761582) (lf 1613893) (lf 1613893)) (node (lf 827427) (lf 1130534359360454692) (lf 827427) (lf 827427)) (node (lf 3391797) (lf 1044925280483049504) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 1153030367398641702) (lf 11074183301)) (node (lf 3154436111) (lf 900818886352863256) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323595) (lf 7822320307239519846454) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 1153002877594271752) (lf 15906726091) (lf 15906726091))) (node (node (lf 122889) (lf 954855490918711336) (lf 1153056757825585222) (lf 122889)) (node (lf 31339772698647) (lf 7527055300772736909352) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 963886874261880910) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314385) (lf 1153035862943596552) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10330428900450345598984) (lf 954862082686738484) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2056383) (lf 810742496161595436) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 1130511268542185492) (lf 1810635) (lf 1810635)) (node (lf 210014103650366) (lf 1153052356020912142) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1384489) (lf 1080976071694614604) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 864786794288775214) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990819) (lf 1130517868027969592) (lf 1990819) (lf 1990819)) (node (lf 3227973) (lf 1071957873766367264) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 3441023) (lf 7674737348549831868472) (lf 13355786375)) (node (lf 385069) (lf 100063880069144) (lf 385069) (lf 385069)) (node (lf 8707854109071898132620) (lf 963870384137617462) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873069) (lf 936823494652723208) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1543675923) (lf 900814494413422636) (lf 1153052362060709992) (lf 1543675923)) (node (lf 135802505322663) (lf 819747496393097256) (lf 135802505322663) (lf 135802505322663)) (node (lf 117112149942421) (lf 138005084799003) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329415253) (lf 1153003977374351372) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 6509830169) (lf 954863182198366262) (lf 6509830169) (lf 6509830169)) (node (lf 1548469) (lf 7896071249239915102252) (lf 1548469) (lf 1548469)) (node (lf 15101305037) (lf 1130512368188047382) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 1153035863748902932) (lf 3547567) (lf 3547567))) (node (node (lf 57727112224777) (lf 116559172304980) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 8265105211006091182126) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 1130531063107223622) (lf 16443613413) (lf 16443613413)) (node (lf 3359055) (lf 140750776483872) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 7674593222366639472676) (lf 1597573)) (node (lf 1044936279962452104) (lf 963862685005709336) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15638012101) (lf 900818886755680308) (lf 15638012101) (lf 15638012101)) (node (lf 15638257831) (lf 140754334613612) (lf 15638257831) (lf 15638257831))) (node (node (lf 109962438189190) (lf 112155286855704) (lf 8560226106682844512324) (lf 109962438189190)) (node (lf 16308920467) (lf 117653516173336) (lf 16308920467) (lf 16308920467)) (node (lf 53331750412361) (lf 8265105220901695832128) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090799) (lf 9002758780282980319240) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 30238247673875) (lf 819750794189783086) (lf 30238247673875) (lf 30238247673875)) (node (lf 3825639465) (lf 7896125290236420390952) (lf 3825639465) (lf 3825639465)) (node (lf 14430134471) (lf 1130494775330652172) (lf 14430134471) (lf 14430134471)) (node (lf 7986896983) (lf 9076861010750892507148) (lf 7986896983) (lf 7986896983))) (node (node (lf 125906229469349) (lf 963875884313002048) (lf 125906229469349) (lf 125906229469349)) (node (lf 140750441922748) (lf 8265096202707324796972) (lf 140750441922748) (lf 140750441922748)) (node (lf 1585320401457250336) (lf 138005084799008) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227941) (lf 8707800033984021921814) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 8707908128071660404772) (lf 2483134469)) (node (lf 103915460010125) (lf 810743593928343576) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710789) (lf 8855401024664405458996) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789388457) (lf 7231763262812585050120) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13758472325) (lf 878296496611885096) (lf 8707800060372300988486) (lf 13758472325)) (node (lf 101716973625493) (lf 6715389554328785485864) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579145) (lf 1080973870054113352) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584194665) (lf 9076680864566774104072) (lf 7584194665) (lf 7584194665))) (node (node (lf 18143619768341) (lf 819754099167117364) (lf 18143619768341) (lf 18143619768341)) (node (lf 499763) (lf 6715398563727063498796) (lf 499763) (lf 499763)) (node (lf 14363033800) (lf 1130512367651176462) (lf 14363033800) (lf 14363033800)) (node (lf 206716105719864) (lf 8707745986390446866446) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 127005338443943) (lf 963880277192015939) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 7379517380278345973806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 1130504672680280102) (lf 1925349) (lf 1925349)) (node (lf 3277113) (lf 140748494503968) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1153035864956862502) (lf 1543577607)) (node (lf 96218744414351) (lf 963869282075574296) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 900819989354315830) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722712141) (lf 7231799291609604079624) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 663567) (lf 1008913530189774888) (lf 1153049061915164752) (lf 663567)) (node (lf 34638307581975) (lf 783718702461075496) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327135158341) (lf 1080981565829988430) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731804368) (lf 1153049057083326472) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12617678988) (lf 963877534721294388) (lf 12617678988) (lf 12617678988)) (node (lf 1126004373065187498) (lf 8855247897879028072492) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1728715) (lf 1130531059751780372) (lf 1728715) (lf 1728715)) (node (lf 17248944320) (lf 1098959680723746836) (lf 17248944320) (lf 17248944320))) (node (node (lf 57727112241189) (lf 112163273277516) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023060679) (lf 900815591307804718) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 1130537659237564472) (lf 7852597349) (lf 7852597349)) (node (lf 3162439) (lf 891820483057057824) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 116561319460899) (lf 8560226100085774745656) (lf 11208417415)) (node (lf 368681) (lf 954868679756480536) (lf 368681) (lf 368681)) (node (lf 52232238784583) (lf 8265042170506912530496) (lf 52232238784583) (lf 52232238784583)) (node (lf 1080994218402152652) (lf 1107960283042938888) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12013723795) (lf 107213927071788) (lf 1153055660864077932) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 7379562412976084877352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443416725) (lf 1130485978969063432) (lf 16443416725) (lf 16443416725)) (node (lf 7852564533) (lf 882782497342226444) (lf 7852564533) (lf 7852564533))) (node (node (lf 319523) (lf 1008913531129298998) (lf 319523) (lf 319523)) (node (lf 532543) (lf 7527172396562072010796) (lf 532543) (lf 532543)) (node (lf 1810637) (lf 1130534358420930582) (lf 1810637) (lf 1810637)) (node (lf 3293449) (lf 9076861015148939018260) (lf 3293449) (lf 3293449))) (node (node (lf 57728185999369) (lf 1008923977362178134) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 1008901982364893230) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 1130538759688732742) (lf 16443547813) (lf 16443547813)) (node (lf 3244369) (lf 1098992666072973344) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 7674674287159932289060) (lf 1597575)) (node (lf 11745452171) (lf 783720896249823256) (lf 11745452171) (lf 11745452171)) (node (lf 14027399305) (lf 7896125296833490157620) (lf 14027399305) (lf 14027399305)) (node (lf 16577781959) (lf 1130538762775740532) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 116553870237720) (lf 9076734940747651481668) (lf 9597722763)) (node (lf 64325255864357) (lf 963886874261880856) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965263) (lf 1008911877969543232) (lf 7583965263) (lf 7583965263)) (node (lf 1080995317913796782) (lf 7674674271766769500168) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10256777027746147745798) (lf 900815593925050414) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3825541145) (lf 963862685006020648) (lf 3825541145) (lf 3825541145)) (node (lf 14967038103) (lf 1130517865075179532) (lf 14967038103) (lf 14967038103)) (node (lf 135805189939383) (lf 882783596853854222) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8412526040113757855906) (lf 1008911876090257472) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 963864886579478572) (lf 565315) (lf 565315)) (node (lf 141302345490641) (lf 1130494776941264932) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162407) (lf 9076861016248450646038) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 9076861023945032040484) (lf 4630814725)) (node (lf 846771849111306380) (lf 95662746484760) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162573) (lf 1080962874937835572) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992019110461608) (lf 1152999579059339272) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1171471) (lf 819747502097350696) (lf 1153035867104346182) (lf 1171471)) (node (lf 134702322458773) (lf 7895981175048344272936) (lf 134702322458773) (lf 134702322458773)) (node (lf 131955422757064) (lf 112158508171340) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419363565) (lf 8707754990291166740488) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 31338296188951) (lf 878307492533633076) (lf 31338296188951) (lf 31338296188951)) (node (lf 417835) (lf 7895990184446622285868) (lf 417835) (lf 417835)) (node (lf 761939) (lf 1130537656418992142) (lf 761939) (lf 761939)) (node (lf 1711436585663037532) (lf 8781587005880947834894) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 100617059360903) (lf 109959484866627) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 819750798014988334) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 1130531060959739942) (lf 1925351) (lf 1925351)) (node (lf 3375425) (lf 1098969576328445984) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 9076861025044543668262) (lf 2617368583)) (node (lf 131404458746023) (lf 864791188308672536) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323533) (lf 918834387863830582) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930637) (lf 8707538817509052563464) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 270349) (lf 783720904101576748) (lf 1153051260938453072) (lf 270349)) (node (lf 93696104703966975552176150) (lf 7527082322370501181480) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 8265105231896812109908) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 1153051256106614792) (lf 16577896691) (lf 16577896691))) (node (node (lf 120958896734348) (lf 1080962877555081268) (lf 120958896734348) (lf 120958896734348)) (node (lf 8389140541) (lf 7527091331768779194412) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 1130538756333289492) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 9002749779680795328532) (lf 3162371) (lf 3162371))) (node (node (lf 31338833174537) (lf 123151745400899) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035937878814244998) (lf 954858784151945262) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693605) (lf 1130517868833275972) (lf 7315693605) (lf 7315693605)) (node (lf 3293511) (lf 1098986069003108384) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40133852209159) (lf 95668450738200) (lf 9076734934150581715000) (lf 40133852209159)) (node (lf 532521) (lf 105561438289944) (lf 532521) (lf 532521)) (node (lf 61028197556295) (lf 7822338327135587500096) (lf 61028197556295) (lf 61028197556295)) (node (lf 1067481769849749676) (lf 7305649318299359805448) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 963864884029186092) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 8265006128515753967656) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 1130504670667014152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706416615604) (lf 1107962482066194444) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1466531) (lf 900825489529700416) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 8855337969871575646252) (lf 12953575607) (lf 12953575607)) (node (lf 794719) (lf 90162369658907) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 140747554947094) (lf 3457297) (lf 3457297))) (node (node (lf 101716168335497) (lf 117660831416406) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512069) (lf 7896026217641687826484) (lf 13490512069) (lf 13490512069)) (node (lf 7449944167) (lf 1130534362313244752) (lf 7449944167) (lf 7449944167)) (node (lf 3473749) (lf 1071984262045827104) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 1108015258624950304) (lf 286725)) (node (lf 128104447385737) (lf 131954482577520) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 7527136372163099492404) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 1130534363923857512) (lf 7449927719) (lf 7449927719))) (node (node (lf 79791760605869319544422404) (lf 100066497314840) (lf 1153055657374416952) (lf 79791760605869319544422404)) (node (lf 3691421747) (lf 112155421147160) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 954868679756595264) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 9002749773083725561864) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295408787) (lf 1080971124496269356) (lf 14295408787) (lf 14295408787)) (node (lf 4362543159) (lf 7822320299542938452008) (lf 4362543159) (lf 4362543159)) (node (lf 52232641372183) (lf 1130533257969762312) (lf 52232641372183) (lf 52232641372183)) (node (lf 974963) (lf 8560117989505461846028) (lf 974963) (lf 974963))) (node (node (lf 88255274378863047984037892) (lf 105564055650368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564847) (lf 8855355984270085161004) (lf 1564847) (lf 1564847)) (node (lf 1843423) (lf 138001863180320) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 1153022669743390742) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597587) (lf 3309923) (lf 7674737337554715590692) (lf 1597587)) (node (lf 4094009381) (lf 918828887084204056) (lf 4094009381) (lf 4094009381)) (node (lf 5302231115) (lf 1008905279020580916) (lf 5302231115) (lf 5302231115)) (node (lf 7584161865) (lf 6789032397843495747592) (lf 7584161865) (lf 7584161865))) (node (node (lf 909820592747806859) (lf 123151745310744) (lf 9003074065242245660740) (lf 909820592747806859)) (node (lf 93091568025198314593222676) (lf 1080981565829988376) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965261) (lf 954873077803106376) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946281) (lf 9076626821371245559816) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429642899) (lf 1008901984982138926) (lf 14429642899) (lf 14429642899)) (node (lf 106115288703145) (lf 8855392010868080934952) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798001593970114710) (lf 1130538755796418572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805122822326) (lf 7674584203072756809742) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 88858040197222780681601030) (lf 105561438314560) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 7379508373079091216430) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942032) (lf 1130517866685792292) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178801) (lf 882795691481792544) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 7674728331454972461094) (lf 10000375941)) (node (lf 1062952877763625100) (lf 95665833492504) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114947084) (lf 7896071254737473241142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 7674512142180183867400) (lf 1925227) (lf 1925227))) (node (node (lf 122893) (lf 918826688060915747) (lf 1153051260267364422) (lf 122893)) (node (lf 9002857884217955877012) (lf 6715398561528040243240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 963882478765523020) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347177) (lf 8781587002582412951560) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 31338296188937) (lf 918841538447507508) (lf 31338296188937) (lf 31338296188937)) (node (lf 2056381) (lf 7084360466799689891884) (lf 2056381) (lf 2056381)) (node (lf 12765570287955020955674) (lf 1130493676355878932) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 210014640652382) (lf 1153049057485979662) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 8486285992611741450374) (lf 1008918477656555596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 7896071250339426730030) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 140754334040102) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 936849882931986464) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 8560172056890246201400) (lf 9597689991)) (node (lf 1071961176664260750) (lf 963870381587218456) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898132676) (lf 954863184882860086) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824881924623630630988) (lf 828737101985218568) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 663585) (lf 878301994438541356) (lf 9003074085033454960744) (lf 663585)) (node (lf 101717107859607) (lf 7084369471799921393704) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509764628) (lf 1080987064193646688) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389566579) (lf 1153056753664835592) (lf 8389566579) (lf 8389566579))) (node (node (lf 14899724430) (lf 900827140072210486) (lf 14899724430) (lf 14899724430)) (node (lf 12953559213) (lf 7527136367765052981292) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 1130494776001740822) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 7674737328758622568468) (lf 3416479) (lf 3416479))) (node (node (lf 7046766629) (lf 963886881576763476) (lf 7046766629) (lf 7046766629)) (node (lf 57729259987013) (lf 7896161322331974303790) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 1130538759554515012) (lf 16443580645) (lf 16443580645)) (node (lf 3440973) (lf 1062958370958917664) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 1108019656671526944) (lf 1138821)) (node (lf 1044928033423917192) (lf 864783491727163416) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027399365) (lf 8265006135112823734324) (lf 14027399365) (lf 14027399365)) (node (lf 16040927463) (lf 1130534364192292972) (lf 16040927463) (lf 16040927463))) (node (node (lf 109960357789828) (lf 105557613084696) (lf 8707755023276515573828) (lf 109960357789828)) (node (lf 16308936883) (lf 1080976068271767576) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412365) (lf 105561438404672) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927759) (lf 7674593206973476683784) (lf 7449927759) (lf 7449927759))) (node (node (lf 117110136283269) (lf 810743601377476654) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542169) (lf 900812292772921384) (lf 35737953542169) (lf 35737953542169)) (node (lf 12618104422856248672278) (lf 140754333794312) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974935) (lf 1153035863212032012) (lf 974935) (lf 974935))) (node (node (lf 95119098552453) (lf 954868685058244672) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744825) (lf 1080958476085739564) (lf 141300197744825) (lf 141300197744825)) (node (lf 12986944728738600452128) (lf 138004279394336) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522841) (lf 1153029266813255702) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409359877) (lf 3228009) (lf 8781587017975575740452) (lf 1409359877)) (node (lf 59926403915789) (lf 1008900880973791256) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 8265096207105371308084) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404841) (lf 639585916024897544) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13758472331) (lf 8322048024) (lf 1153055658179723332) (lf 13758472331)) (node (lf 99517816152213) (lf 131949717749784) (lf 99517816152213) (lf 99517816152213)) (node (lf 7584096337) (lf 954873080487510088) (lf 7584096337) (lf 7584096337)) (node (lf 7584211049) (lf 8560172030501967134728) (lf 7584211049) (lf 7584211049))) (node (node (lf 14429905047) (lf 1080971124630487086) (lf 14429905047) (lf 14429905047)) (node (lf 105565532897448) (lf 8855446054063609479208) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101239497) (lf 1130494775464869902) (lf 15101239497) (lf 15101239497)) (node (lf 7986815033) (lf 7674674275065304383502) (lf 7986815033) (lf 7986815033))) (node (node (lf 88859811120685952352403462) (lf 109962102161480) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 7896017207143898185774) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 1130537657895387172) (lf 876647) (lf 876647)) (node (lf 3424565) (lf 1062939679260966944) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 8707800042780114944038) (lf 13221666949)) (node (lf 7449468967) (lf 918833285130780696) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082829) (lf 7896107283534492270646) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 675614713043927048) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435940873) (lf 954870334661230632) (lf 8707908152260916215888) (lf 5435940873)) (node (lf 65424767508519) (lf 7822203205952626606120) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309182611) (lf 1008922871206674510) (lf 16309182611) (lf 16309182611)) (node (lf 1153054011731837160) (lf 8707908112678497615880) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10330428900450345582600) (lf 954870335466537012) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1466539) (lf 7822230229749414133804) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 1130512368053829652) (lf 2056413) (lf 2056413)) (node (lf 1720439936224313406) (lf 8707538824106122330132) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 2751782949) (lf 1080976073842098252) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 900815588220796974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 1130531062167699512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260741) (lf 1098979471933243424) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134610055) (lf 3473791) (lf 8560181064089500958776) (lf 10134610055)) (node (lf 385065) (lf 900825483422728216) (lf 385065) (lf 385065)) (node (lf 8707854107422429315212) (lf 1008906380411404342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823949) (lf 1044909887320227848) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10134659219) (lf 900827139401121836) (lf 1153056760107286632) (lf 10134659219)) (node (lf 135801968320663) (lf 7896026211044618059816) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832803989) (lf 1130480481410842632) (lf 14832803989) (lf 14832803989)) (node (lf 8389566565) (lf 738667307118886924) (lf 8389566565) (lf 8389566565))) (node (node (lf 53330676293657) (lf 963877534855512118) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548461) (lf 8265006130714777223212) (lf 1548461) (lf 1548461)) (node (lf 1843421) (lf 1130517865746268182) (lf 1843421) (lf 1843421)) (node (lf 3383707) (lf 8707908119275567382548) (lf 3383707) (lf 3383707))) (node (node (lf 3825541129) (lf 116556554731587) (lf 3825541129) (lf 3825541129)) (node (lf 57729259986953) (lf 8855401021365870575662) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 1130533262130511942) (lf 15906676933) (lf 15906676933)) (node (lf 3408207) (lf 1044949469739221024) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 8560036937906308562980) (lf 1138823)) (node (lf 11745468587) (lf 1008898681950502936) (lf 11745468587) (lf 11745468587)) (node (lf 13490495625) (lf 8265042163909842763828) (lf 13490495625) (lf 13490495625)) (node (lf 16577847527) (lf 1130537662861443182) (lf 16577847527) (lf 16577847527))) (node (node (lf 109962438189188) (lf 112163272884248) (lf 8707800059272789360708) (lf 109962438189188)) (node (lf 8929043885775664726162) (lf 123151745400856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465225) (lf 8855401031261475225664) (lf 5436465225) (lf 5436465225)) (node (lf 132507192058031) (lf 1153012773199069192) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47832447000599) (lf 878301994572759086) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 8265060171711282511912) (lf 3825639449) (lf 3825639449)) (node (lf 16577650899) (lf 1130504670935449612) (lf 16577650899) (lf 16577650899)) (node (lf 7986896951) (lf 7674512145478718750734) (lf 7986896951) (lf 7986896951))) (node (node (lf 99517413499013) (lf 963875879145463872) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922744) (lf 8855392013067104190508) (lf 140750441922744) (lf 140750441922744)) (node (lf 1585320401323032608) (lf 135247849324571) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3260709) (lf 1153035863883120662) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3178861) (lf 9003056033251550101540) (lf 4630618117)) (node (lf 130304812884133) (lf 864786790262095896) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 963869284625989684) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108474212521) (lf 7674485120582419595272) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112711552835717) (lf 783718705078321192) (lf 8781587036667273412678) (lf 112711552835717)) (node (lf 134702591025317) (lf 7084324435803647606824) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353741) (lf 963882476215320652) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194641) (lf 1153029265873731592) (lf 7584194641) (lf 7584194641))) (node (node (lf 13745439023113) (lf 878301994975412276) (lf 13745439023113) (lf 13745439023113)) (node (lf 499739) (lf 7084333445201925619756) (lf 499739) (lf 499739)) (node (lf 15034138824) (lf 1130517865209397262) (lf 15034138824) (lf 15034138824)) (node (lf 206715971502136) (lf 7674737325460087685134) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 100616656707719) (lf 963880284506996808) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 7896026214343152943150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 1130511269750145062) (lf 1990885) (lf 1990885)) (node (lf 3473723) (lf 828753594659684384) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 8707908129171172032550) (lf 2617319431)) (node (lf 131403384971431) (lf 1008905279020367896) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510062301381) (lf 918834384776822838) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792478797) (lf 7305586267904576503816) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2214699017) (lf 92367298560035) (lf 8781713142954398154832) (lf 2214699017)) (node (lf 65424633159703) (lf 6715425583125804515368) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 117656066375758) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011597586640) (lf 8781713103371979554824) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14765162636) (lf 1008905283517022260) (lf 14765162636) (lf 14765162636)) (node (lf 1548349) (lf 810742499248603180) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 1130533258775068692) (lf 2056403) (lf 2056403)) (node (lf 17248813248) (lf 1107966880112705556) (lf 17248813248) (lf 17248813248))) (node (node (lf 3825541159) (lf 116553870327875) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044231) (lf 8265060175009817395246) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258181) (lf 1130538758749208632) (lf 7047258181) (lf 7047258181)) (node (lf 3211591) (lf 936856480001851424) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355901063) (lf 107213658325016) (lf 8707800052675719594040) (lf 13355901063)) (node (lf 7583670313) (lf 963875879145439256) (lf 7583670313) (lf 7583670313)) (node (lf 61028331806791) (lf 8855337980866691924032) (lf 61028331806791) (lf 61028331806791)) (node (lf 1080994218402152620) (lf 140746615422984) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14161207443) (lf 954857684640227372) (lf 1153056760375722092) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 7527136365566029725736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330671253) (lf 137997836353544) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852433461) (lf 936825693675978764) (lf 7852433461) (lf 7852433461))) (node (node (lf 1351843) (lf 100066497888310) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 900814488709169196) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1130537656955863062) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 9076897043945958047764) (lf 3326217) (lf 3326217))) (node (node (lf 101716168335525) (lf 1080981571400237142) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 7084369478396991160372) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 140754334302278) (lf 15369543845) (lf 15369543845)) (node (lf 3375445) (lf 1107999865461932064) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1153022670682914852) (lf 1204363)) (node (lf 15772016811) (lf 810742494416699416) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035209) (lf 8265060178308352278580) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 140754334679156) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 116561319460888) (lf 1153035866970128452) (lf 11476770955)) (node (lf 64325255864341) (lf 1008922871206674456) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 1080969472007602240) (lf 53331750395977) (lf 53331750395977)) (node (lf 131957436268718) (lf 8560117987306438590472) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10256777044238889312274) (lf 900827139535339566) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 94298575369917379513745432) (lf 1008898681950814248) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 16577650887) (lf 1130531059214909452) (lf 16577650887) (lf 16577650887)) (node (lf 135805928259798) (lf 936826793187606542) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 8412490009117514285188) (lf 1008913531800387648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 8855446056262632734764) (lf 581699) (lf 581699)) (node (lf 15101305041) (lf 1130504672546062372) (lf 15101305041) (lf 15101305041)) (node (lf 3211559) (lf 1153051257046138902) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3162479) (lf 1153052357497307172) (lf 9463472261)) (node (lf 1062952877763674276) (lf 954858784151683096) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59929625468997) (lf 7379562420672666271798) (lf 59929625468997) (lf 59929625468997)) (node (lf 8855486620552901755048) (lf 6051198663690790535176) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5301985295) (lf 864783498371137576) (lf 8707908146763358076998) (lf 5301985295)) (node (lf 6936804533563976614036) (lf 8264916056523206393896) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 131956429430988) (lf 8265096220299510841420) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192107217) (lf 9002902895471056437256) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759301641) (lf 900818892459933748) (lf 31337759301641) (lf 31337759301641)) (node (lf 11584834534455200006170) (lf 8264925065921484406828) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761931) (lf 1130538755930636302) (lf 761931) (lf 761931)) (node (lf 1711436585663037500) (lf 9002947934765865107470) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 127005875364007) (lf 109964250021960) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 7379562416274619760686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 1130533259983028262) (lf 1990887) (lf 1990887)) (node (lf 3408193) (lf 1107976775717404704) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 1153052357631524902) (lf 4764852231)) (node (lf 131403384938639) (lf 900819985864507416) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 963870381587415094) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930605) (lf 9076473698983914684424) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 663565) (lf 783720897659125804) (lf 9076870055333542608976) (lf 663565)) (node (lf 93696104730989123407757334) (lf 7822230227550390878248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262509879364) (lf 1008922873085821012) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662515) (lf 9003083039456151584776) (lf 16443662515) (lf 16443662515))) (node (node (lf 12819030159) (lf 98966986260532) (lf 12819030159) (lf 12819030159)) (node (lf 4094074925) (lf 7896026213243641315372) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 140754333892628) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 9002758786880050085908) (lf 3187075) (lf 3187075))) (node (node (lf 57728185999399) (lf 131954482479182) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486466154191170060422) (lf 963865983540903982) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 1130531062973005892) (lf 7852564549) (lf 7852564549)) (node (lf 3342663) (lf 1107993268392067104) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1677795333) (lf 107214061027352) (lf 1153035866164822072) (lf 1677795333)) (node (lf 925737) (lf 918844280247222296) (lf 925737) (lf 925737)) (node (lf 61029271330887) (lf 7896125303430559924288) (lf 61029271330887) (lf 61029271330887)) (node (lf 1080994217999302828) (lf 7674584199774221926408) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 46732801155093) (lf 1008900885470511148) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558581) (lf 8855301938875533361192) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 1130511267736879112) (lf 1761367) (lf 1761367)) (node (lf 134706416484532) (lf 7674584201973245181964) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1351717) (lf 900825483422752832) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 900814491796176940) (lf 12953575599) (lf 12953575599)) (node (lf 6376054863) (lf 137999715434528) (lf 6376054863) (lf 6376054863)) (node (lf 3522833) (lf 7674584207470803320854) (lf 3522833) (lf 3522833))) (node (node (lf 128105521160359) (lf 123156242071648) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147973) (lf 8264961099116549947444) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 1130537660848177232) (lf 7986815079) (lf 7986815079)) (node (lf 3359063) (lf 1099005860212703264) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155655) (lf 3359067) (lf 140753326932000) (lf 155655)) (node (lf 128105521160329) (lf 774711497837576216) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638012103) (lf 864790089736650804) (lf 15638012103) (lf 15638012103)) (node (lf 7986798663) (lf 1130537662458789992) (lf 7986798663) (lf 7986798663))) (node (node (lf 110512261111943) (lf 100060054863896) (lf 1153056756886061112) (lf 110512261111943)) (node (lf 3691405331) (lf 954875276826345496) (lf 3691405331) (lf 3691405331)) (node (lf 100949364644900102929432590) (lf 963875879145553984) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856700463) (lf 1153011673687425032) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12147925125) (lf 94568939749420) (lf 12147925125) (lf 12147925125)) (node (lf 31339772715033) (lf 7896107275837910876200) (lf 31339772715033) (lf 31339772715033)) (node (lf 65426780905495) (lf 1130534357481406472) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896983) (lf 9076626823570268815372) (lf 7986896983) (lf 7986896983))) (node (node (lf 88255274414891845003001860) (lf 105558351306816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 918828890305691692) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 108856349032475) (lf 1827031) (lf 1827031)) (node (lf 3408153) (lf 7305793441184017317910) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 9002902910864219226148) (lf 7158066364012550996100)) (node (lf 3020201997) (lf 94563234840600) (lf 3020201997) (lf 3020201997)) (node (lf 7181279307) (lf 1080962874132250676) (lf 7181279307) (lf 7181279307)) (node (lf 7047028777) (lf 7674476113383164837896) (lf 7047028777) (lf 7047028777))) (node (node (lf 1155085) (lf 123158389325848) (lf 9076861041537218084932) (lf 1155085)) (node (lf 101716973740197) (lf 117656066375704) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192777) (lf 1008916274136858696) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 1153022668803866632) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782145171) (lf 1008901980485607470) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992488) (lf 954855488301465640) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101255893) (lf 140754333827084) (lf 15101255893) (lf 15101255893)) (node (lf 1112522164304265398) (lf 1153011674090078222) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88859811120685952419553314) (lf 107215269625920) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663171) (lf 7527082325669036064814) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 1130531060825522212) (lf 843877) (lf 843877)) (node (lf 3244337) (lf 891802890870751264) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 1153029267886997542) (lf 11074117765)) (node (lf 1433647) (lf 819754091852234776) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 8265006136212335362102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976939) (lf 8707529810309797806088) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435940877) (lf 918841537642201128) (lf 1153052359779008582) (lf 5435940877)) (node (lf 9002857885867424645268) (lf 7084333443002902364200) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 8855446073854818779212) (lf 14295916691) (lf 14295916691)) (node (lf 132507057856721) (lf 9002947931467330224136) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330428900450345598996) (lf 98966985883700) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564851) (lf 7379508371979579588652) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 1130494775867523092) (lf 1827037) (lf 1827037)) (node (lf 210014640652350) (lf 9076861011850404134926) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 8486322021408760414342) (lf 1008918473160097859) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834058006599) (lf 8265006131814288850990) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 1130511270958104632) (lf 1925283) (lf 1925283)) (node (lf 3178821) (lf 1044936275599491104) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 9002893914660080746552) (lf 10134560903)) (node (lf 1071961176664227982) (lf 1008906378532012056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117504253868195217548) (lf 8265105215404137693238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016382146554406048989228) (lf 882780298318970888) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10035389081661311385608) (lf 864785697394393132) (lf 9076861061328427384936) (lf 10035389081661311385608)) (node (lf 135802102669479) (lf 7379517376979811090472) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916741) (lf 137999849668635) (lf 14295916741) (lf 14295916741)) (node (lf 7852679253) (lf 639588115048153100) (lf 7852679253) (lf 7852679253))) (node (node (lf 122058542596238) (lf 918841538581725238) (lf 122058542596238) (lf 122058542596238)) (node (lf 1581245) (lf 864785691690139692) (lf 1581245) (lf 1581245)) (node (lf 8389369933) (lf 1130504671606538262) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 8707754996888236507156) (lf 3449251) (lf 3449251))) (node (node (lf 31338833158153) (lf 1008922871206674499) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 8265096203806836424750) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 140754334285892) (lf 15638241477) (lf 15638241477)) (node (lf 3457357) (lf 1098987168514752544) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 140753863868448) (lf 1204357)) (node (lf 8560118005452542083208) (lf 900812289282998296) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035269) (lf 8855301945472603127860) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 1130537662727225452) (lf 16577798375) (lf 16577798375))) (node (node (lf 900812293645844612) (lf 107215269134360) (lf 9002902928456405270596) (lf 900812293645844612)) (node (lf 12282388627) (lf 112158508154904) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434573) (lf 8265096213702441074752) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449731119) (lf 8560036922513145774088) (lf 7449731119) (lf 7449731119))) (node (node (lf 954862087049461892) (lf 878300895061114926) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543157) (lf 918826688195428392) (lf 4362543157) (lf 4362543157)) (node (lf 12618104419007622332438) (lf 1130484879725854732) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974903) (lf 8707908114877520871436) (lf 974903) (lf 974903))) (node (node (lf 125905692598437) (lf 954868679756505152) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115624304824) (lf 94566322126892) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585320401457348640) (lf 138004547862560) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3178789) (lf 7674737329858134196246) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3260777) (lf 9002947946860493013028) (lf 2483101701)) (node (lf 95119232770189) (lf 1080958476085461016) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053954476615417994) (lf 8855392017465150701620) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 128108608430249) (lf 6051171642093026263048) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552835723) (lf 13087244312) (lf 1153056757691367492) (lf 112711552835723)) (node (lf 103916265447589) (lf 6420241649148895789096) (lf 103916265447589) (lf 103916265447589)) (node (lf 101553901350691461298487368) (lf 8265105225299742343240) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584211025) (lf 8707745983091911983112) (lf 7584211025) (lf 7584211025))) (node (node (lf 118209782145159) (lf 95668451377198) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532881064) (lf 1008898683830009896) (lf 105565532881064) (lf 105565532881064)) (node (lf 123159665344712) (lf 1130504671069667342) (lf 123159665344712) (lf 123159665344712)) (node (lf 7852597305) (lf 9076626824669780443150) (lf 7852597305) (lf 7852597305))) (node (node (lf 100617059377319) (lf 109964249645128) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115943860034904130) (lf 8264952088618760306734) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 1130538757407031332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 1098968476816801824) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 8781587019075087368230) (lf 13221798021)) (node (lf 7449468943) (lf 98961281417240) (lf 7449468943) (lf 7449468943)) (node (lf 130305886871749) (lf 8265042165009354391606) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 6124994647185017716744) (lf 1941613) (lf 1941613))) (node (node (lf 270351) (lf 1008898681950502947) (lf 9003056057440805912656) (lf 270351)) (node (lf 65424767508503) (lf 8264925063722461151272) (lf 65424767508503) (lf 65424767508503)) (node (lf 8929188018558074372242) (lf 116556554731598) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1085498367919587536) (lf 9003056017858387312648) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 221195) (lf 963869287243235380) (lf 221195) (lf 221195)) (node (lf 2056371) (lf 7896017206044386557996) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 936830091722448916) (lf 1827019) (lf 1827019)) (node (lf 141303419248833) (lf 1153003977911222292) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 31338833174565) (lf 112161125793868) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 8265042160611307880494) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 1130533261190987832) (lf 1876069) (lf 1876069)) (node (lf 3293509) (lf 1107986671322202144) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 9076689898154307928120) (lf 11208351879)) (node (lf 532527) (lf 918839882200645656) (lf 532527) (lf 532527)) (node (lf 8707854109071898083468) (lf 900825483825446976) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057823917) (lf 1062924286098145288) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013707411) (lf 918828892922937388) (lf 9076870070726705397868) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 8264961092519480180776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443416773) (lf 1130481580922486792) (lf 16443416773) (lf 16443416773)) (node (lf 8389566549) (lf 747674506507845644) (lf 8389566549) (lf 8389566549))) (node (node (lf 6510092321) (lf 1008906383028650038) (lf 6510092321) (lf 6510092321)) (node (lf 1564735) (lf 8855301941074556616748) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1130531059885998102) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 9003056024455457079316) (lf 3178761) (lf 3178761))) (node (node (lf 7046897705) (lf 116561319788628) (lf 7046897705) (lf 7046897705)) (node (lf 57729796874309) (lf 963865986091106350) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 1130534361642156102) (lf 15906676901) (lf 15906676901)) (node (lf 3440975) (lf 1062963868517138464) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 8707610890496253411364) (lf 1204359)) (node (lf 11611234443) (lf 1080956277062172696) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 8855337974269622157364) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 1130538762373087342) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 5235040280) (lf 8781587035567761784900) (lf 1138699)) (node (lf 1482805) (lf 131948912164888) (lf 1482805) (lf 1482805)) (node (lf 62128917192783) (lf 963875881695756352) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957436268774) (lf 7231952413996934955016) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 47832446984211) (lf 864786796906020910) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362543145) (lf 8855355982071061905448) (lf 4362543145) (lf 4362543145)) (node (lf 14430134423) (lf 1130511268005314572) (lf 14430134423) (lf 14430134423)) (node (lf 7986667575) (lf 747675606019473422) (lf 7986667575) (lf 7986667575))) (node (node (lf 125906229502117) (lf 963877535526600768) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441906360) (lf 954857687324721196) (lf 140750441906360) (lf 140750441906360)) (node (lf 15101321425) (lf 138005219033120) (lf 15101321425) (lf 15101321425)) (node (lf 3309861) (lf 8707908120375079010326) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3195245) (lf 1153049058962374692) (lf 2483200005)) (node (lf 130303739076749) (lf 900815587817930776) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 8855446060660679245876) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789159081) (lf 8707502788712033533960) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13758734477) (lf 810740302842593320) (lf 9002947965552190685254) (lf 13758734477)) (node (lf 134702591025301) (lf 7379472340983537303592) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353737) (lf 1008918473160114252) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584161873) (lf 7674737322161552801800) (lf 7584161873) (lf 7584161873))) (node (node (lf 31337759301653) (lf 864790095440904244) (lf 31337759301653) (lf 31337759301653)) (node (lf 516147) (lf 7379481350381815316524) (lf 516147) (lf 516147)) (node (lf 15034122440) (lf 1130531059349127182) (lf 15034122440) (lf 15034122440)) (node (lf 2056435) (lf 1153030365788028942) (lf 2056435) (lf 2056435))) (node (node (lf 127005875314855) (lf 1008916280780783688) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 8264961095818015064110) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 1130512369261789222) (lf 1876163) (lf 1876163)) (node (lf 3522875) (lf 936839987327189024) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 1153049059096592422) (lf 4764803079)) (node (lf 131403384971407) (lf 1080962874132037656) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 7896125297933001785398) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478765) (lf 7674521149379438624776) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 106505) (lf 92369916493864) (lf 9003074071839315427408) (lf 106505)) (node (lf 93696104730989123407855654) (lf 7084360464600666636328) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327672045637) (lf 1080987063388209230) (lf 64327672045637) (lf 64327672045637)) (node (lf 1990771) (lf 9003074032256896827400) (lf 1990771) (lf 1990771))) (node (node (lf 14765490324) (lf 1008905279020490804) (lf 14765490324) (lf 14765490324)) (node (lf 4362575925) (lf 7084369473998944649260) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 1130534358286712852) (lf 2056395) (lf 2056395)) (node (lf 141303352131776) (lf 140747420729364) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 2751782921) (lf 116561319460942) (lf 2751782921) (lf 2751782921)) (node (lf 1035945575462789314) (lf 8855355985369596788782) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258149) (lf 140754334187576) (lf 7047258149) (lf 7047258149)) (node (lf 3227975) (lf 1044942872669356064) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13356032135) (lf 94568939094040) (lf 8781587028970692018232) (lf 13356032135)) (node (lf 532525) (lf 1008911876090232856) (lf 532525) (lf 532525)) (node (lf 44535523106831) (lf 900825486912454720) (lf 44535523106831) (lf 44535523106831)) (node (lf 8855504637150434525356) (lf 6125057697579801018376) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161436819) (lf 954870334929666092) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 7822284270745919422504) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206549) (lf 1130493675550572552) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329169461) (lf 1062926485121400844) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1368227) (lf 100063880175670) (lf 1368227) (lf 1368227)) (node (lf 516151) (lf 7822320301741961707564) (lf 516151) (lf 516151)) (node (lf 6510338135) (lf 1130538756467507222) (lf 6510338135) (lf 6510338135)) (node (lf 3457291) (lf 1062931982679539734) (lf 3457291) (lf 3457291))) (node (node (lf 92919941079177) (lf 117658683932758) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101424440460528091144) (lf 7527091336166825705524) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9003074085041038983332) (lf 1130531063778312272) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391829) (lf 140751447654432) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 7674728330355460833316) (lf 1335435)) (node (lf 1417261) (lf 819749693805658136) (lf 1417261) (lf 1417261)) (node (lf 15638012041) (lf 8855355988668131672116) (lf 15638012041) (lf 15638012041)) (node (lf 15503777959) (lf 140754334695542) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 117653516083224) (lf 8707908145663846449220) (lf 13624254603)) (node (lf 64324987297813) (lf 1080980466318344216) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 918844280381472840) (lf 5436448841) (lf 5436448841)) (node (lf 131957436235950) (lf 8707691939896383438856) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 84023517546404981246148614) (lf 918829992434565166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719541) (lf 1080956277062484008) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430036119) (lf 1130533258238197772) (lf 14430036119) (lf 14430036119)) (node (lf 135805928259766) (lf 1071934784021987342) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 8412526037914533249156) (lf 1080969474624847936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 614467) (lf 1008900882853265452) (lf 614467) (lf 614467)) (node (lf 17248821469) (lf 1130511269615927332) (lf 17248821469) (lf 17248821469)) (node (lf 3260711) (lf 1153052356557783062) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 1153055656032239652) (lf 10000343173)) (node (lf 1062944631225090188) (lf 963865983540641816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51132458639373) (lf 7527136373262611120182) (lf 51132458639373) (lf 51132458639373)) (node (lf 1049465172316979368) (lf 6124985639985762959368) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11745222795) (lf 900812289282998307) (lf 9003056051943247773766) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 8855211866882985787432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131956429430984) (lf 8855392030659290234956) (lf 131956429430984) (lf 131956429430984)) (node (lf 141303419363561) (lf 1153030365385375752) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 18143619751945) (lf 900818886352986164) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564861) (lf 8855220876281263800364) (lf 1564861) (lf 1564861)) (node (lf 761883) (lf 140754333843470) (lf 761883) (lf 761883)) (node (lf 1711436585662906428) (lf 9076734911060837531662) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 127005338427527) (lf 112163272900684) (lf 127005338427527) (lf 127005338427527)) (node (lf 7822338331541218279556) (lf 7527136368864564609070) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 1130534359494672422) (lf 1892547) (lf 1892547)) (node (lf 3473729) (lf 140748628738080) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617434119) (lf 3473789) (lf 1153055656166457382) (lf 2617434119)) (node (lf 855780147877691534) (lf 918834384642424856) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121509793800333) (lf 1008906378532208694) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722466349) (lf 1153003977105915912) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 270345) (lf 810742501865848876) (lf 1153052360450097232) (lf 270345)) (node (lf 101717107957927) (lf 8264952085320225423400) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544200348022960848916) (lf 1080980467123880020) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880275) (lf 1153052355618258952) (lf 16577880275) (lf 16577880275))) (node (node (lf 12751913102) (lf 98964368547892) (lf 12751913102) (lf 12751913102)) (node (lf 8389107765) (lf 8264961094718503436332) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 82465519788054) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 8707691946493453205524) (lf 3195139) (lf 3195139))) (node (node (lf 57727112241161) (lf 8322138179) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 1008901980485697582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 1130533261996294212) (lf 7852564517) (lf 7852564517)) (node (lf 3424585) (lf 140750642249760) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2751668233) (lf 98966985670680) (lf 9076843020541638803512) (lf 2751668233)) (node (lf 925761) (lf 954873077803057176) (lf 925761) (lf 925761)) (node (lf 61028197523471) (lf 8265060184905422045248) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 8560027915313891016712) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 1008900880973979692) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 864783495753891880) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426781003847) (lf 1130512367248523272) (lf 65426781003847) (lf 65426781003847)) (node (lf 1103514964915290292) (lf 9002749775282748817420) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29140078370853) (lf 900827140743299136) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581247) (lf 918828887218683948) (lf 1581247) (lf 1581247)) (node (lf 778327) (lf 137999849668640) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 1153011674626949142) (lf 3277077) (lf 3277077))) (node (node (lf 128104447402121) (lf 123153624596547) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514274869385) (lf 8855256909476329340980) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 1130538760359821392) (lf 7047274567) (lf 7047274567)) (node (lf 3408215) (lf 1108013059601661984) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 1108016358136594464) (lf 77978150488493595035746308)) (node (lf 828755251310133384) (lf 810740295393411096) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490512009) (lf 7822284277342989189172) (lf 13490512009) (lf 13490512009)) (node (lf 7986798631) (lf 1130538761970434152) (lf 7986798631) (lf 7986798631))) (node (node (lf 110512261111941) (lf 107214597963800) (lf 7674737355146901635140) (lf 110512261111941)) (node (lf 12282405043) (lf 963882476215304216) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 1008911876090347584) (lf 1712209) (lf 1712209)) (node (lf 7449960527) (lf 6789149491433807593480) (lf 7449960527) (lf 7449960527))) (node (node (lf 14295408773) (lf 94566322036780) (lf 14295408773) (lf 14295408773)) (node (lf 3825655849) (lf 8265042157312772997160) (lf 3825655849) (lf 3825655849)) (node (lf 12618104422856248672326) (lf 1130537656016338952) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986896951) (lf 7674737324360576057356) (lf 7986896951) (lf 7986896951))) (node (node (lf 88255274414894044026257412) (lf 107215269249088) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362543137) (lf 963864884029276204) (lf 4362543137) (lf 4362543137)) (node (lf 1843297) (lf 138001997414432) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 7674728322658879438870) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3178857) (lf 8560226089090658467876) (lf 1089541)) (node (lf 7315234853) (lf 954857684640038936) (lf 7315234853) (lf 7315234853)) (node (lf 5302214667) (lf 98964368638004) (lf 5302214667) (lf 5302214667)) (node (lf 108807456308923179341512744) (lf 8707493781512778776584) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5167751181) (lf 131954482479128) (lf 1153051260133146692) (lf 5167751181)) (node (lf 101716973740181) (lf 1080987063388209176) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223433) (lf 1080973869248528456) (lf 6510223433) (lf 6510223433)) (node (lf 7584211053) (lf 7305793433487435923464) (lf 7584211053) (lf 7584211053))) (node (node (lf 12282159239) (lf 1008913530592428078) (lf 12282159239) (lf 12282159239)) (node (lf 105565532897460) (lf 8265105207707556298792) (lf 105565532897460) (lf 105565532897460)) (node (lf 14430150857) (lf 137998239006734) (lf 14430150857) (lf 14430150857)) (node (lf 7986913385) (lf 7674593210272011567118) (lf 7986913385) (lf 7986913385))) (node (node (lf 88859811084653856798556166) (lf 918844286085726280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 810743595673223214) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 1130533259848810532) (lf 876645) (lf 876645)) (node (lf 3375413) (lf 936838887815544864) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 7674737338654227218470) (lf 13221601413)) (node (lf 3154468903) (lf 864790088797028376) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082885) (lf 864791192335286326) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 8781316786604770230280) (lf 16040960235) (lf 16040960235))) (node (node (lf 2214715401) (lf 92364211552291) (lf 1153055658313941062) (lf 2214715401)) (node (lf 1499191) (lf 7379481348182792060968) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 1008918475039309900) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347153) (lf 9076734907762302648328) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10330428896601853558792) (lf 954862087988478004) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564843) (lf 7527082324569524437036) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 1130504671472320532) (lf 1810643) (lf 1810643)) (node (lf 210014640521278) (lf 1153051256509267982) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 8486322024707295297670) (lf 1008918479804039244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768226848834) (lf 8855301942174068244526) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990851) (lf 1130512370469748792) (lf 1990851) (lf 1990851)) (node (lf 3195205) (lf 1062950674377408544) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 1153029269094957112) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 1080963973643681816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 8855401025763917086774) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873101) (lf 891787497707929608) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1204243) (lf 878307491996762156) (lf 1153051262549065832) (lf 1204243)) (node (lf 135802102669463) (lf 7527091329569755938856) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916693) (lf 138001057775643) (lf 14295916693) (lf 14295916693)) (node (lf 7852679221) (lf 7674485122781442850828) (lf 7852679221) (lf 7852679221))) (node (node (lf 4362346521) (lf 107214598160438) (lf 4362346521) (lf 4362346521)) (node (lf 12685058221) (lf 7822284272944942678060) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 1130511268676403222) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 8707800032884510294036) (lf 3482023) (lf 3482023))) (node (node (lf 57728185999397) (lf 1008922877850550356) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 954858786836348974) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 1130517868967493702) (lf 15638241445) (lf 15638241445)) (node (lf 3490125) (lf 1107994367903711264) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 140753998102560) (lf 1335429)) (node (lf 1044936279962468488) (lf 954855485616750616) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912455598217) (lf 864790092823658548) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 1130538762238869612) (lf 15638257863) (lf 15638257863))) (node (node (lf 900812293645844612) (lf 109964249595928) (lf 1153030369411907652) (lf 900812293645844612)) (node (lf 16308953267) (lf 116553870327832) (lf 16308953267) (lf 16308953267)) (node (lf 5436465229) (lf 954868682440998976) (lf 5436465229) (lf 5436465229)) (node (lf 110620845065368920025317422) (lf 8707610875103090622472) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1237015) (lf 819750800632234030) (lf 1237015) (lf 1237015)) (node (lf 31339638497305) (lf 7822338313941447966760) (lf 31339638497305) (lf 31339638497305)) (node (lf 12618104422856248573974) (lf 1130493675819008012) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986667575) (lf 1153049057351761932) (lf 7986667575) (lf 7986667575))) (node (node (lf 99517145063557) (lf 954870336271843392) (lf 99517145063557) (lf 99517145063557)) (node (lf 1153027620231151800) (lf 7896161321232462676012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944728738600452128) (lf 138004682096672) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195173) (lf 1153030366324899862) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 9076734923155465437220) (lf 4630585349)) (node (lf 130303739125925) (lf 94566321848344) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 8265105214304626065460) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 6789041405042750504968) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11610988677) (lf 774711505823563816) (lf 8560226107782356140102) (lf 11610988677)) (node (lf 103916265447573) (lf 6641602578033813061672) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556937) (lf 8855401035659521736776) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 9002893888271801679880) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963870385950048390) (lf 107214061666350) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516157) (lf 6641611587432091074604) (lf 516157) (lf 516157)) (node (lf 15034138836) (lf 1130511268139532302) (lf 15034138836) (lf 15034138836)) (node (lf 206716105818168) (lf 1153022669206519822) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 96218610196615) (lf 954873077803057219) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926090784102505085681668) (lf 7084369475098456277038) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 140754334023716) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 1107975676205760544) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3449251) (lf 9002947947960004640806) (lf 1105927)) (node (lf 61026049777679) (lf 954862082686615576) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 8855337975369133785142) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930667) (lf 6789077433839769534472) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5436088335) (lf 1008898686447255592) (lf 9076843033735778336848) (lf 5436088335)) (node (lf 30239992635415) (lf 8855220874082240544808) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 1008923970718318670) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837136) (lf 9076842994153359736840) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12684796045) (lf 963869282075697204) (lf 12684796045) (lf 12684796045)) (node (lf 2056363) (lf 8264952087519248678956) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 1130517865612050452) (lf 2056415) (lf 2056415)) (node (lf 17248944352) (lf 1062930883167911956) (lf 17248944352) (lf 17248944352))) (node (node (lf 22542605918217) (lf 112158508154947) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821735768159698950) (lf 8855337970971087274030) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315726437) (lf 1130534360702631992) (lf 7315726437) (lf 7315726437)) (node (lf 3342661) (lf 140749836845088) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 1153030368606601272) (lf 13355835527)) (node (lf 925743) (lf 105558351282200) (lf 925743) (lf 925743)) (node (lf 44535523139655) (lf 7822320312737077985344) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057627309) (lf 1098953083653980168) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161191059) (lf 918841537910636588) (lf 9076897092324469669996) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 819747499480105000) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295802005) (lf 1130484879457419272) (lf 14295802005) (lf 14295802005)) (node (lf 8389566517) (lf 828739301008474124) (lf 8389566517) (lf 8389566517))) (node (node (lf 303139) (lf 1008906378532118582) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 864785694777147436) (lf 4362592311) (lf 4362592311)) (node (lf 1810645) (lf 1130533258909286422) (lf 1810645) (lf 1810645)) (node (lf 3211529) (lf 1153049057888632852) (lf 3211529) (lf 3211529))) (node (node (lf 7046766601) (lf 1008923970718318659) (lf 7046766601) (lf 7046766601)) (node (lf 44535120437257) (lf 8855446057362144362542) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 1130537660177088582) (lf 16443547845) (lf 16443547845)) (node (lf 3457359) (lf 1071971067906097184) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 9002758795676143108132) (lf 1335431)) (node (lf 15772000427) (lf 92367298560024) (lf 15772000427) (lf 15772000427)) (node (lf 15638077641) (lf 7822338320538517733428) (lf 15638077641) (lf 15638077641)) (node (lf 16040911015) (lf 140754334629998) (lf 16040911015) (lf 16040911015))) (node (node (lf 80396297311661228071944203) (lf 13086867480) (lf 9002947964452679057476) (lf 80396297311661228071944203)) (node (lf 31339638464533) (lf 8322138136) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223439) (lf 8855446067257749012544) (lf 6510223439) (lf 6510223439)) (node (lf 1080995317913796782) (lf 7305739390291907379208) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10256632912558071889926) (lf 864786790463569966) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4362543129) (lf 918826691282436136) (lf 4362543129) (lf 4362543129)) (node (lf 14967038151) (lf 1130512367516958732) (lf 14967038151) (lf 14967038151)) (node (lf 135805995245751) (lf 828740400520101902) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6641602578041397330052) (lf 1008911880586788928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1597507) (lf 8265105209906579554348) (lf 1597507) (lf 1597507)) (node (lf 17248821471) (lf 17181925408) (lf 17248821471) (lf 17248821471)) (node (lf 3326245) (lf 1153049058022850582) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 9003074047650059616292) (lf 4630683653)) (node (lf 130304812884109) (lf 918829986595848216) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 1008905280899776564) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 9076437670186895654920) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918828891447050372) (lf 878300894658461736) (lf 9076734941847163109446) (lf 918828891447050372)) (node (lf 103915996881045) (lf 7527046293573482151976) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 1080976068271784012) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507192107241) (lf 8560181037701221892104) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 18143619768329) (lf 864790088998453300) (lf 18143619768329) (lf 18143619768329)) (node (lf 516123) (lf 7527055302971760164908) (lf 516123) (lf 516123)) (node (lf 778333) (lf 1130534357884059662) (lf 778333) (lf 778333)) (node (lf 2056427) (lf 8707800029585975410702) (lf 2056427) (lf 2056427))) (node (node (lf 127004935774343) (lf 1080973874818842696) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111747322053) (lf 8855256906177794457646) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 1130517866820010022) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 1044926379994693664) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 9003074048749571244070) (lf 1543626759)) (node (lf 105015105872015) (lf 98964368424984) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724033677) (lf 8265060179407863906358) (lf 114912724033677) (lf 114912724033677)) (node (lf 59930564993069) (lf 8559964864919107715080) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 5435924489) (lf 107213659013160) (lf 9076861048134287851600) (lf 5435924489)) (node (lf 93696104730989123407855638) (lf 7379508369780556333096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995510293) (lf 123153624596558) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986913395) (lf 9076861008551869251592) (lf 7986913395) (lf 7986913395))) (node (node (lf 14765490316) (lf 1008913530995081268) (lf 14765490316) (lf 14765490316)) (node (lf 4362575917) (lf 7379517379178834346028) (lf 4362575917) (lf 4362575917)) (node (lf 1126021967398977738) (lf 1130537656821645332) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 141303352131776) (lf 7674584206371291693076) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 7046766631) (lf 117660831105102) (lf 7046766631) (lf 7046766631)) (node (lf 963880284776317062) (lf 918829989817319470) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693637) (lf 1130512371275055172) (lf 7315693637) (lf 7315693637)) (node (lf 3260743) (lf 1062957271447273504) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 107213926793240) (lf 9002947957855609290808) (lf 1122313)) (node (lf 925741) (lf 1080969471201902616) (lf 925741) (lf 925741)) (node (lf 61028331806735) (lf 918839882334961728) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218401956012) (lf 6789140484234552836104) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 945853788350218387) (lf 963864889196724268) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653868811560468630) (lf 7896071247040891846696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 1130494775062216712) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706416615636) (lf 1098955282677235724) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1400995) (lf 107214598537270) (lf 1400995) (lf 1400995)) (node (lf 516143) (lf 7896107278036934131756) (lf 516143) (lf 516143)) (node (lf 6510338127) (lf 140754333909014) (lf 6510338127) (lf 6510338127)) (node (lf 3490059) (lf 1107967979624333334) (lf 3490059) (lf 3490059))) (node (node (lf 128104447402149) (lf 117656066375747) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 7822239241346715402292) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1130533262801600592) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 1062977062656868384) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 9002893903664964468772) (lf 1597579)) (node (lf 3020251173) (lf 864785690750451736) (lf 3020251173) (lf 3020251173)) (node (lf 8560226109437932765320) (lf 918833288352202804) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 5239505895649074839560) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 117660831105048) (lf 9076843027138708570180) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 116556554731544) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192781) (lf 8855355999663247949896) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407344877742) (lf 8781478916191355863048) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10256777044238889312262) (lf 95668451000366) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717107974313) (lf 92367298871336) (lf 101717107974313) (lf 101717107974313)) (node (lf 16577650839) (lf 1130534357749841932) (lf 16577650839) (lf 16577650839)) (node (lf 135805928128694) (lf 1107963581577822222) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 8412526040113556504708) (lf 105561438289955) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 6715425586424339398702) (lf 680003) (lf 680003)) (node (lf 141302345474257) (lf 1130512369127571492) (lf 141302345474257) (lf 141302345474257)) (node (lf 3309863) (lf 747687700647411744) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 7674674288259443916838) (lf 11074084997)) (node (lf 1062952877763674252) (lf 1008901980485435416) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551661581) (lf 864791189248278582) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110232232) (lf 7231790284410349322248) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11745222791) (lf 900812295390167080) (lf 1153049061244076102) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 774711503206318120) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 954875279510765644) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 8560226073697495678984) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 31338296188949) (lf 900827139937992756) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548467) (lf 783720901484331052) (lf 1548467) (lf 1548467)) (node (lf 778323) (lf 1130485979774369812) (lf 778323) (lf 778323)) (node (lf 1711436585126035516) (lf 1153035863346249742) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 6715398561535624495238) (lf 954875276826345539) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412634141899923931268) (lf 864786791201767470) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 1130537658029604902) (lf 1892515) (lf 1892515)) (node (lf 3506497) (lf 882806686598234144) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764917767) (lf 3506557) (lf 7305793459875714990136) (lf 4764917767)) (node (lf 1071961176664260774) (lf 100060793061400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886822541) (lf 100063880265782) (lf 130305886822541) (lf 130305886822541)) (node (lf 59930162339885) (lf 738665108095631368) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 5436088329) (lf 878300894926897196) (lf 1153055658985029712) (lf 5436088329)) (node (lf 101717107957911) (lf 8855247895680004816936) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308438262509879316) (lf 1008923972597448790) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9224480056519836713138) (lf 9076897037348888281096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14899396750) (lf 864791188510081078) (lf 14899396750) (lf 14899396750)) (node (lf 8389107757) (lf 819749698503360556) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 137998775877654) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 7674728321559367811092) (lf 3219847) (lf 3219847))) (node (node (lf 3825541157) (lf 13087244366) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 1080959575597367342) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1130534361507938372) (lf 6778560549) (lf 6778560549)) (node (lf 3457353) (lf 936857579513495584) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4899151881) (lf 98960543219736) (lf 9003074058645175894072) (lf 4899151881)) (node (lf 11216124835161132335144) (lf 1008916274136809496) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 100949364644900102929465414) (lf 8855355995265201438784) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211051) (lf 8707601867903835865096) (lf 7584211051) (lf 7584211051))) (node (node (lf 10182981059645083369476) (lf 1008913530458210348) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3825655861) (lf 7527172394363048755240) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 1130517864806744072) (lf 47834326425623) (lf 47834326425623)) (node (lf 134705476960436) (lf 7305739392490930634764) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 88253503491431971867082756) (lf 918839888039215168) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 7822338316140471222316) (lf 12819292335) (lf 12819292335)) (node (lf 778319) (lf 138001057775648) (lf 778319) (lf 778319)) (node (lf 3162391) (lf 7305658333195195957270) (lf 3162391) (lf 3162391))) (node (node (lf 101716168319113) (lf 123158389555296) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027399367) (lf 819754096549871668) (lf 14027399367) (lf 14027399367)) (node (lf 7047274535) (lf 140754334384208) (lf 7047274535) (lf 7047274535)) (node (lf 3424599) (lf 140753058463776) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p36443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c3b8c80f0ee1496e032808e85eb186403483da85e70bcc1a282f4a4b300ec90e405780ae046292bc5e30c7946ce0b791b2a4a705c492952558a3a0f6a8f8c17103b2069c8f88082a4a717fc02e81a887ab0e8c1ea525182e203a409a82c90352493e08e879d249b20fc3c0524b840a107404842c580de0f62160c2c5067e0b028aac07522a9492628d83d4a48f4914607835f168549161ac835506ae2d4a921c173008a065a37fc319062a291a37dc6ff0b661bea33dc01b0156444233bc67b0b6219da920c4190b4548fe37786f3191d48f60a980eb222148ee91d8a95091e2a2a91dc4a309322a0a91cc5f3033d48de17582e7041113a62748556a46b191c34b52338db21be2918c5ef0df148be19e922d8b06058a0e3c3810706071a915c37f05d948a62d785b10d2d489e3f088590fd532d624c84ab094632d20c1c16f006208ac0c1522586fa44040b0922381d60432910c109057d487e04c80c0a43b026405b471f8e3e16ec391521b84ee28aa88fd11f0aad483e081920ea43305d490bc61b038d459e1bd9166a42b09bc64b48a1914205b40b488889143265c0b388a0a4270d8c908c37d07211ed6437833b0f861ed216bc2d710d21ebe42787aea41f15bc0aa520d8b5e1a5a905d0f70ce148260bb82150049481e3058694a40b0b2c0d4520386f60e32900c2450d3147fe00b85caa3fb18248fdc39b079547e630a8694a3ef0e6c03083cca3eb014c0308ebaa3e705d430b85caa3e31a743b651ef83f2185c03381c2a3ab185c8ea478f8f1e214c3b747a5908e1e928f6c627034e218e34e88268f4721443d147f390c621943f951eb8dda1c2c70c51e99bf6479e3938dfca3cb0fcc1f38cfca3c7084c12e51e19ba20a5c6ab51df8dda355a8eec6ed15b5476e26d91d990b61fde42787f6a3af0e8420980410781475635c86948dbb172c39a86dd0aad474e1cd81710f321f440d4870f079947462088636a39f182c31c485786120c5c61d418782de451c0c3476390ae1d8c409858c909b216c39787658eca21328e6c55f0e71472e1cc83b0878f0e6c1e351c98f1a471e42887d09f5347147db81cb1f5147160f181d71f3d470e1658ae4a38305bc0c151bf80ca022a8dec25d0d3146ee1ae873aa373182c31b51b79b12038467951b58732174c1f683b0a3670a5c2ea803503093b9677280db01863c6a772cee501a23bca8d8c4230aba11028d7c56d076e11928d6c70b0e8546ae1af86610e7d46a640c881b0f7d0e5624a868121b90e4e0b9803f0be20acc0ff819c81270e5419e83928123024c00480908ebf012c1de475d800e1d7c3ae51a7813a112c05b43dd80e60f728d2c58f0e92468e88188108f0f213c3c343dd8746148430c83dca34317941dd519f82ea0b8c0fd81c4a33b17540c15181874646028cdc4f10a5d466628d83daa30f0bac8c35197851e0d428cac04b0219464e3e383b2a32303ac09747b1907e1ec28c2c3a32309463e2618556a31b0fec8c1483b90a220ea8c5c5f3009a0efa3e6c80f0f994626429878ea30f1b6439051858a3a0ffc1eb51838c1e45da8c0c51d07fe0f6a8bfc0ed06a145f6075917b80920ae408647978a361c823b0c7610f2d45e61d183d6a2ef0e8c1ec51738c2a187412f510b874645ca3f7d10b0fdd45d63238694a2e718741ec51718c3607128b7c175038d45b62b590f48fd31fa44328810a2d7041c0818024a2d3170437c51678426098a8b2c3a307b9458e8a8858ea2c30e8c30e83dca2bf0d941c8477d8efa03f28aec8650fd1456e41f877c906f211c41b51598db21bda8abc8530f8d455630e81c4a2a720dc42387c88ff721943fd47678ece1fba8a8d1051025453e3fd886510a9200e40d8802a29b1d943ff514b8ae245261b28156a28f1f344078794a2730d8c89550f78ae243da40fc7c710a620a23e0c6ef06ba1cf23d3c7c1096612bc2b487a7103d32c61b2838c982b191c33947a786ca0e3417c8c1519624404190827721ee055489c8b4516e62d5c07c86ef06ba15fc1ba870d05061e9a60ac365071a0be487b8b7904e22c248808321182932c613d827721ee2ad260acca719623054627857f02aa1bbc1ae83750e1a0a0c07c87a78e8e0a8443188650f4d4516109825ea287183431b51418dde44fe386900a8c8316bc38e463f8c7e16bc320513d8b76170434a513b8b5e16c434a513984ee2dea884c57f221144de309871ca26b440c42a51338afe1a043a1512786c60e3240fc4b3095e15a4893881ea2630bdc1a58266a24f43dc893512f8162055a896c17702f20d42894d129071144ae109823ea25343e43a4512784fa09d45bc47ad8682097a3b5c76b0f5a0b5a892d1130711448e0c483670471448605f8162a23f03cc0b047a990b21ea288ec3a5074e155a88dc4bf09bd446625f850aa22f0a1c88ac21306ce0d42889d1050f7544460ab815306d20432887c5e30c6d44362f783c098e71e3434ec8510f311a6e34d85b90d39207e63990f704ee2d823e0c4af09660df440f8c73070609b45e747698ed21f0240fc4af06fa09f41c1826f17751d6e3ad881f0b59442e422886aa2131a043a4510781d60092882c85910ad440e4328862a2030c8c87fc361071943f61b3823aa1f716b44138851103d43e643188650f7143de05a90f586d6055a2c9c5770b1d16462c985370b21) (ReplayFast.packedGroup 6 0x20bc91b81d71cf620b480e8a110a3e40bc3838642a46f409c0eb928aa2e313ec8b886d52592409c0eb8a088dab043c81386d525f947b697d902ea34b092c35591ec8e0b218c31346d59cf607240b890270bfa0e6c932901d0ba600dc38283cd0fa61f64429880f10421f1c41783b30c4e133c35890290c8617a436a86f68e0b07240b884fb0e0a4a2c8b8c2c70e1e4afa382ce7b24ca407401b90270ba617f46d0879b0f420f2c42987b70e0a20843e388310c8520b6020841324b5046673d81b503f2019c811902702320f7c1f1808f0082407208cce7b036a07e40339297205e3d5c81390230bfa0aa47bd80e90a0a0462154d0271cf607e40339297205e1c9c81681752046368c17181bf038a0ca4195861706c20aa41bd902b06a20944791847d0e1a297a390ce7b025e003404444d781420302174c579234906d680c9027204639ec0da83e3203a499498441b5a0323d5c81390230bfa36840da8f7b05d240742e98721202205c40ed872b205e0f2c0d482c725110f2e01b839b0f361e8442987b70f8e1f6c1d883b3079a0f2c26b84d30af6108c3ffc5430ffe142a390ce7b036a3dec813806520321c8441692f69493022451ac00b018120b60ba82eb22e11c8681392f7204e188428f92370c364c3a174ce7b24ca104c52441b5a0323d5c8118e7b0e42404403381b505d11c8681381db0e410ba67ab80e9203239ec81381ed0e4240440ba8a0d08264074416902f0c3607141748fa7070e32c450541b5a0463e9c98e8e7b1eae40640e48721202205d407490270bfa0e6c51a84130369485e93886268e43409c2fe839b1cf64ab495a872d205e1e6c3d0902d10a61edc93287c7106240742e9803724f20ecc81484cf261906d680e85d3006e06d4416902f0c36485c12d902b0d56189c414882710a621443e387d107660f3426c84fb0e4120b616687d6836b409c2e981c9058e06d44168117907e1e0408b482da04e17f441692a7a54e189a51ad0270c4208247ab80e9203239ec0458a49008240742e98a3514b60b34817861b25a128d60e482c7035a28d413786270eff045c3bf8826a63b0334791531b859a141462541c182ea0b9430d81c08cf715c433d529782ea4a5a924c61924914c6640987f590b21fd298bc6a30c4d458603a916089e703bc2ab44e989e613a2328c171049e069a321d0270732174c1d885ad0c4e10bc32186a10ca240a42f48670a62b0e641d9531382e206a295ac1710bfe4ad2941c17125b2093c94152f9a5f2494a988c2eb261f409c39687218e421b64816530d8bd24562936c17124d94c2e2778530a6131cb481653078a861ffe3ff884f10114c16393902ca60702742ab530180de459297fc5d30bf21aac31352fda05a4bec393902ea5f70b9c94452f9858e1c7a94bc61b252d4bd681385fd07360f3427d92f4a5ef1cac81752a7a04e1a8435886ab254e40a297ad0270e5a1cac816902f0db24bce30d871aa5e317a4977c6470ce14bb63588626a5d713c437d52e98f4216b43db8824a4ab01cc92a52e789ce155a972c3a300e614841ed525180ba4942971c60f07b30e8c03483d8906b214c41a483d908e20f2970c2290bae10fc959524f80aa04cc07482d30a0a493c94552df807a023a96ec4ed0a61210e34787a10f6e210a943c5e5250d4b6e10c825ca5534b4c7ab528789de4a1a813d0271cf6018c79180cd1f4d4a1695491d7203949be0b881d5250939ee9378e7aa5b3180423e91faa5af0df40ae52d585924a2a969c03d0115409e9378e7b25a6409a967d2cf01114b4e967841d01154b4636c871c9df7036477d52cf80763bec06c8fa6a59b0e8c307840907b145560ba9154a59700f40444a499eae406481682c105362922964c2e70e1640ba963cf57258b04c47d352c38b0a4b061be8162a57f1c7c81743c187420f0295ec56f02a54aee1b28150a573471c1e647a38f461e6295bd13720554a8630881fd082a4a823bfc8510efd16a62d485a5256b0b240d452ab8742011c95552a989de13c4954901c855f0ad427886fc854f0abc1538350a40b05c490252b38c8a1992958c0e90239495630783a3080a4952957c24501814ab61cd82d324c24a2c93dd27b0fb14aae22f83be88bb11742278556a3330e8c306840523314aa62ed902ca54f45d481552a590a620842d652a382ea07121fdc60f07f64a862f2863ca53f1f64347880f10814a760b88053240b181c902529b8c8e19d294cc24b0d1d4a5e17281c4a52b0e6401783b2a5271adc3058698a50f0e849435291a4d219c227ac4f50ded4a3e0b8860705a606a218dc38706354a3636c871aa50f012c943528b82e218240d4519f8c22467a944c51f0e3d4a1e20883c0a50b09240d352838fb249ec0d35281801200642f784ed078149fe8ab87d2a4fb13c415a810ca4f7203c3cf527982e20f8c1cc86270d421a8c81592770f361e8442987b710421f1c3ed83b1079a498432884fb205e16b430986d50e3549de0b881a924c6069c163902f048a184c89b85c10d2d49d6309872524e7170434f45198a32145628a8556a4e3471c413526f81ba3e9a936c24b034d49ae33992698b821bda933c07522151f5e1cc805f07c6141493087d7023949962f784ed23ad44361d0910ca4c70b4c929411987360f3408c87d7a49a1f5a930c6050a0a0f3292fc82f24bb)) (q (ReplayFast.packedGroup 6 0x498240dc06125a920660b7919c901f15f48d6480d891646c2405c5e523a120262b8912e830305bc0c0417f82de05fa0c2c16f03090eb61cc83ac875f0e641d743b587320ed20d5c1710355068e0b881a2879b0e6c1e641a782e2069a0d2c17103491f0e1c1912087930e6c1e443cf87360f3a3c5c7c30f151dee3e1877a812f206c04b47e7903620623dbc81b0fcd1e2640d87888ee71edc3b947d9901e1f623acc8450eb11f9642287e48fbf21143ef4779908a1de23eec84f0fb91eae42787aa8eeb21643ba47e190b21f823bbc8650eed1fc642387f0800f214400345ad904a16b2403c8230b59150e4068542900b20242a147b39016150a3bbc8050a851dd6403854286771ecc19d40978eee025a3acc775012d001e3ac80069cf717a49354da38c12018423a91fa9b4318541ea4a0f80b64b62429c06125150b161d182c4838f05d40e3483f82e648e20c1c5d9030520c603091fc8faf079c8d9475f87421d7a3e3c37b224d1e8603991848f030e848d0477f80e6460236fc7350dbd070e0ba81c2885b0e94216419f82e6067a0cec173033906660b98198833705cc0cd41bf82ea06fa1dec3a107790f6e1d183da852705e414944cd874e13320cbc173032d0efe1d083be87770e841dd477d8c324b92391c071233d1c861d0918a87af115c1df43b186960d1c17740579cf60ec403292cf07ae408c02b8061202239ec1d881f90e4640621ebce7b0762090e03283a3080e090a1e5c6a10d29090e28e83d6847b08f41a0824287631c8473d83b100ce3dec02f83cb20451c8673d83b100ce015c1e5c61d080e45da1d9c3fd22ed0ec67bd9011076239ec02e805700d2101c1d992c525510ece73d805d00ae045c81782d3204e075c929879d107e1e041d9811d01ce03a47ab803d24fa4c121d9ce7b080e01a41d184fb07ad0ec67bd90112032409c02e80571cf6045c97b42f583ae1df2154c407038b01a40d4c61522ed045e20383a30a360bd202bce7b204e408c08b805707c64074932902d0e5a1c9c8f6901880af045c02b90190fae3d5c1549027204617f41cd8e7b035240bc393902d24ca407401b81c52022075c3be91d3205621443e2882707623c8c313842f20521a8497841c5822e015c80c87d71eae39ec8138727205a499480e803705520194811839b02ea1c840fc82e30fa6071442985bb0b5e1f1c1d984cf0ded06a602b901925f6045a02bc117021e015c81390230bfa39ec6d0872d0e560c64184902d0552499480e8723202206a494583cb1ead1c8e3919026822f015c7bd92c71cf600f481190271b46045c1ef83e3203a0e8493284ef205a20c41de41179ef6283c80881172046409c0eb92ad205e015c2fe839b0efa40ac309877f0f6e1e849458113079a1f64407882f22e1283e73d803d00ce283c80c81f9011109662f592aa84a70dfc88b41b583f2019c0ba91ef0c2e094c12c81b49df70a5408647219cf61e6481781f900ce409c81185fd07360f3493084fb1ef60b8c39042a99cf6409c2e885d3205a499480e405780ae408c73d90271b460aa41ef83e3203a0e8493284ef0ebe40b4418c5310a6a15a43938581205e144c2ab8fa7089e3bea3ccc06703f24a5a154c057022e408c1549011035240643eb8f7b106240bc3cc8851104e45c681385fd03ae1df4313902b0d42184c93b877f0fa31edc3d04799a04e06a480c87d71ef620c481785fd07361e643e883cd09f6409c0eb92f89e47075c9764831a04e075c95647d79cf600f4813806501d649f48168727205e0b9c28f91908353045c81385fd07361cb439581db205a40bc27886d9261a40a40d48f7b256a1e843db87db10620f3431384fb0d46208481541a9822e39ec81385fd00ca03ac28f81a9104221448158827262d0aa673d8057007a408c813806705523dec791901903f24a5c96f902f08261c9c80e902d09e20ad4194810d058e039c3eb4f2380ae283e08b9027204617f4396872b205a40bc27892f50fb2203c417930d20521f2e0f692ec8553409c15490190e471cac817861b0a3e4c42321c1db256906a60b8839b0f321f440d483cd058e13ec09741b5838a046616e8350822f39ec81385cd0ba64a1202bc119202206d481190270c860f7c1f1901d0c4a409c73d9265205a1c9c8178f5725f63dec0748057058e494c08b879c8dab17242df871a80af409c2fe86d50f3a20fc3c08f5701d239ec020808b00c63c8c38f84fb00ad1b560b881a7048a092c815861324e644da321ce7b036a04648088f57204e408c2fe839b0c863dec3e586d5205a1744393902f03ae1df450691712056104c1638613203a1c8c26c8527141d45c681385d11cf6283492984130f364074429803709b2464a36ad02703ae1b52410c6130e351f2e81385fd07360724956902f0daa40b42e8877d2056184c3bf87b70f42494c93b82c70d421c7c31384fb2572209a3bfd0270bfa20c495346d5a55a40bc07490270bfa39ec93286d9203a174c01b86d5058e4adc3bec17123491b5681385d3255a40bc2fe839b24a61dfc3cd927910a640a43e385e90766133c8ac46439cf63d5c1cd902700ca1b54416901d0ba600dc321902d0e4e136481783b305ce147c3e58329025e20fc14a80e70ef9190e7ab8e7b0daa20b480e8037204e05c42fe839b22e20f343e987d910a6203c41087c70f3e) (q (ReplayFast.packedGroup 6 0x3e6614c8f98a0b301cc8c150398bbe472a200c60f08013e662ee818481fb4afc07e4f718bca104431e4f4585922b92788c5e70c79169620b863e8803100416244058c1e101431e42a98c3a070a118c2ad0461001e2d2800700760aa40e4841d21ca075c82c80670111169615481c901210aa6003803b05524304034840701150aa6003803b055242042d285fd0c12439482c841d040a464a2d2c2a92102169492590e48b4b001c01d82a921024c742d2801300ce018c82c8f45222e1e6c34e9189104e485c86b8419012207fc81c8f1107c6429422b83bd016e13bc10e8f71006a2062788d31d0b4a019c82c80631e8a445c34e8827242e435c20c879f0fb2013c1e684fb256e14ca2d2c0070076022c98e800707be106420990d7214a485c964882720b21a74030901d034e3d14122921e800f0aa48408f1121da3e642d281c903fe08140fc903921ca416411280310bfe017440c878d0d3a46e47a28063262e0f7c203800721814c5e2d281c9055242040fc905921da3e6402e820521ca17fc0ff90391e2200c411288190f1a1a748dc8f4500c6069c12292e5946a022a90bc6b507ce189a2d2c5a521ae442e20c8090a1db3c448768419221543b67888091055242040e481ff040a07e481c90e520b217542ff93270f1a1a7488b8f4521da442e06d90d6a1db106499087a12181126e1bc91008553126c86b92e50552107403190ed21df00ec04550ed8936435c2d2c0db1e21126e15485a5256e0aa420e84bc8553439439690ef24ca429424d90c107c60aa224dd0ed20b2019c872849b21ae106488550f3a42e47ea154d0ed20b2019c87290f30936435c2d0872d21de499485281ed0552106498e92d3096e12f47b8842f0d4200dc962d1cb103e189a876d0e521e6126c86b85a108321cb48779265214a07b4962804f00d2018c8608f4507c6213c87652c5a1ca43cc24d90d70b42106439690ef24ca429498e92d31ee24b1486083e300c20bd4876d0ed0d8212f2962c49b21ae10640f682a90f424b14215449b8e5a43bc93290a503da0aa435a83ed205e4a2c4138f110936101c86092c920b2218c7a2931180c6026495552c987da1ad49458f11007640bc41391c700ce4c5c8fd805b26223d1224dc1ed0e5a43bc93290a505520fb435a928b1e2200ec24d903925924164033932983ea0232964c1ed0e5a43bc93290a505520fb435a928b1e2200ec4318f451c1f018c045449b855207b439690ef24ca42941f686b5205e20a48c4931d0fae00e40c28f71052a4baa154c49b21ca17e42fe90ed0552430224dc5f7083a383c86b849b0392077c31e85e72071383e20e92c920b207f431f85a58d9243ca24dc41d09364164304860321820714876449b883a17dc2d282f91c1e019c95081fd25fa429496f9257207200e47b882c121de4c9414b84d915ae1e5456d83e10f9a43041da8f230936149456e52c9883a18249645327806208948e05325806e0a5c0c25323883a00fc101925aa6430184032808b0016009c01f803b20723c4411291c125534aa43c6531f80ba0b24989531d8ba61744852926521dd4c468fe931101114c5e35a85fd00ce11cc23a90ed1e8a47f47ab931183ea40e2987c7f710094c362f8819ca61316bc8bb530586ce44aa97ec203007e019c96c52fb8bce066a97cc37b22014bde1588150a5eb46244148626a5e318741d952ed8f9e1d840c252e780c2182493642318462065a972cf45019e400a8cec60b23394b8601f823ca5b318442f392d5a546070c0ce825303354b462f9819ca59f17cc0cd52c9a5c64302963c06925994b1627d92511f314afe8ad8792a573010420a808ca56f168487952b58ae205528fec0390baa189c41491572312472c8e0842f043a496277dc039262a06142678efa90c717fc431446d8bfe07740d3446788ce152423640958d3a4aac429801b23f9001e304806102e20e6c34e91c72556214c1e68095022a001a956c60900c2092c2398f7aa557182403092a98d3a4abc0d352a784b6185c8b74f5784b63d5a945d12f20514a2627592e6a30f186c8c352858b1a1dd440952838436172a91cd1c7247149fe93f8a0ea4fb16e43385279899e14ba93bc60b0bc21adc31c52738ae24692937c4cf006e4c52935c43523690b7e16f812e8c87017432152618c2a459280ec059203948e6413902e90c7445c35a8862a46f15a423151fd858e04ba814c033205147c636c8820a3df176c98a51ed903e0eb28e9c1130799474627783c0a37309240d351b3867a0bda8d8c5e5077d46b6306863ca34b0d940aa502d859240b28d0c28901ed467e2a28154a33b1af431b519380ce02328c5c60d251946162b88152a30349fc1e6510d8b06057a27bc4f7221910ae0349178814710ac05151719b3e155a898c37f226144f61a582f6a25f207c817486390c640ba893d02f0ba600dc4149157262944862fe91faa22f016412485ff034d40be2e98626a05b20c4815d27b10a540a621b91b49ef73dec41850278bd60efa811c6b50d6640c280ecda30c1209247bd5019a27646e2808d13d10413e9e2b581529ef71f6c3e881a69eaf185c0e14f238c3a0f6a432c60f07b52166031917690a3014c8f842f58bfe0bd23e5c5cf0f95213e300928287af0e841eb48478d4e4b82422c05324dd16a602e85a8904b018495648238736) (ReplayFast.packedGroup 6 0x8e2a43c15502ae02648b55485820e0562915c1ad24554d562be93548caf197432b53e9877615c49f454838af21632a40d47f0b961cd41459114a8ff06c43499144a8fb0d1c19e823aa8f705ac2c854798b061d342d154778b1a51d68d187469c9b0dfc7264543884615842a1547386960cfc0c4823aa717097c1318099271551c61ac9366a8df19bc11f546d80da4862a35c57102ad503e27e877488b7011411a819e889b113422d855685b717a4a0742d985b60cd416c5469838e0582236c05308d9519e2019434846717b4119819a9df7455c8c48efaa8cb00e42ef9314a8c701948c854618a361c7a948c5e92521517e2d0874ea8bb0a740c2545b852a1beaa2cc00922ed515e26c829d15b5515694091768e0b1c140d3545388aa19c28a3c5df228d4bb62ef803925d93dee0308f7aa28f00e48a3484f80c2213a976d1ef053a4bb2a09c60900c21a74a0954518072177c8e051ff803247fa8a3d1cb228e4702a06c40d28194976992814124ba1e527bdc6091ef5513e33880b30ce54c962ef9324880b07ec202544d81f60612a25c42f2893174c8e548458c122112a23c6470d721a5aa20c3f72881511632386150d761a628b1d1630e7d510e8a8873ea8831154390543f808a50faa12c5e1284950fe2f68235033550f626c8bd881fb177414e80fca8770804202543998e64702a1bc3e523f550d601d808ca867173c0ee8626855301d4154543184922ab2a17c6bf0d3550b635589b6a85300e42ef9429059d50162f58041081e5012a15c41b0c7d50a68a391caa5eb4cac2ea92f4a84f089402b54258d8618e2a11c6472525508614c8aaea83f08e433b541b8c22506aa0ec2010b4945a68b48672a83707ec31c53718bc24dc433a541998e6430294dc5eb2535505e1718210a82b018417a532b83c64caa8bac61522e94a6e22a929aa82748040d3541180aa0f32a07c64723e550362f59404a8170b9438e5409832608e2a03c5eb0816501622a83bea80716e433c54018bc21b1420b863695a70b2c56953ff90721f348e552b180a204cc95853fd8c22070a9fdc51b05e14fe60f192f510314cce30e80752665066615981988ccf199c33585caa7ef15bc05080990aae4fd61a18156a7e7048c0948024a7e3148c2618534a7df0e841d28462a68f15749e2465f8af24eb48d1858c8caf197c32b9346a7db0e042c2812b02c11bf62dd85af0df94fae1c0812702b91dee3bd881ca7d317bc27b83c1212302c40ac4ebfa1223afc1f290aea5371aec94d53e787c20fbc74b53e5835a09829a3d0fb0c4d4056324842c8e8315949a3874084cb39fc81881dd20290986132834704c146ae2ae938523554f8e0d682f2a7c300942e2842c876306b41d8825ea7bf1c2c88c4cab8dde1bcc65553dd8abe1f0207bc4c901ed4f6e03681bea7b31bbc39753bfa77e216a9ebc5ed03354f562b2873e8f6b1c3414187b50e8d4f4e0d781b906514f46397935d0e8d4f3e1bc8cb0a79b06b412f53cb8ab616223a0c6610aca1d029e4c56523554f1e19a82a0a78b108c22153c38dda1cba9e0c5810b454efe3fb84dea77b06e491553bb8cda19a42e553b986e24e562be9394a76f1c2c9dac3710e8d4ece401850aa7630c841c653afa2064eb62bc9350a7571c3439747f3897e1c2c26f87f30e8d4ea6385872ea74f17ac1e053a583660bb29d1c2830dea4e4a9d0c5630e5e4d3c39e539f8aa211a29cec28327270d749c9539ba2ba120a9ccc56b02a94e5e14684c501ed4e563858746a7270a843d5939190b61cf29c7c18905794e362118482a71701b40125389819a4e1e06e8e38a70b217c9c1c7e70b114e06386935f26a14dfe184870d26a21bb49af537d8ac61f029bdc61907a94de62bf842326d14dde3268442a6eb193411f53738d1a1d229b1d36308fd4dc62dc8636a6df219c9b6d1050f814dae58e868d159d4da63a487ef09054d9e2b186ed0e794d9624193638fde1d2a9b0c10902a94d7e397935d8eca21a29adc7f709b54d6607c8154a6af0dec1c853558e2a1d1a9a9c57f26a30dd43868746a69f1d9442d534d807e023a401c80310d91ede3db885ea697216c3b28732a69310b42ab534790ba1f9422153458472085c33853438096409a7bfc379063a43fa744c049032d39360d6825c884f15ac0ab433b80e645e2168c2d10676018402f8e4c86770b44744805d1ca50b46028805300aa3dfa167c5df264d088e01f819a843f077c993411582de0e6c3b7876d23121a748e391c110a647ec1e68223043e0b44167811506761d742138758a20f01ac88353418c12069a953c06d254d4cfe278917aa67b096c06041a980de06a299dc6bf0c7547be26c91eea6731a8434d47b38ece1eca99bc5f308160f5a7abc06d1ead4cd6022819aa5b317cc96c50a58092429277dc5df1df54cce2f9804d25a94cc603882e325454cbe02485f105720672996c047077947461fc91d0a65717549935321805e020a98ec5d50bf21aac97a9326a62f03ac158810ca5b301341e052c98a2e14442ab40fd81fa0612879c3f707ad400e277875e9daf17e4354847321e5001e0038ed701ba400a95fc5df23964704217821d24394ade2f2840d07ad49b602690d689ef012c27b43d7808e0f5a876c4430fca1eca872c5dd264d435e0fb92d8a183180c93650a58402179c840c2b10339)))) (q (q (ReplayFast.packedGroup 6 0x542a98cd7d19e61d3c12580e11b1e1b046c455299e2e0c741b3834b05120a9411c95292a5f487c0ae5529825e1614a825523924e09ac46854c980760222a62ccf903da34028cdc3672aa145be37b82bc9f9318ac2e54f17a93e3f2478b818906ce0a1c15d931d27da466a78bcfc903123c5ca6282110c2245bc0369528a98b0d9c1c68fc91e2e265c4cd80672992057490f94c522455326a91818906ce54bca9885852992058aa91c18906ce00f401d953aa9934fcc90494c8a99f1a348034fc986ce0e34a684f1786ce0e345e289971336533c0c482091e2e311414382ef263a183436c85e3042e172a78bc367071a2f14a6781890412081c53a83091f6609bc124824b192e3c5c7e486b70c6a018c8779522a99f0d9c1c694ceaaa74d9c9ea8c8d18fa526e2b7949aaaa306542f182bcaa9f375470481e71b5d553630d806d0385552e306871caa93018c90f4f9faa9207940ec8f9eaa9339840e68e5eaa8f0ddc9ca554580fa342a66ac68d19a929260ae80631491550e1b38193020a0aeaaa0c07f18e154c6032812eaa2331147e794db861229d28b3d49f193254441918b2d22ce0decaa042d98f5e0b628b3d5430426527c64c951106460c746358b2d15520be44ff89fb06ce09ec671828b04be459c66b83750e1a15fc0d0915529b61d1c43487af05b254c416a810f19be0a042c283510aa6148aaa1d49f193254441919542a89f064c11d944f04715446a88949f19321f1caa1cb2d2a8309ac5f847858fea1e12a9fc00d025d54f60dd825e8d230df41c6428ba9221a44349828b28b906fe0df93db2a5301c40ae428b8e6a0a2aa83d1230152541aa88d49f193254261be9100a90352443349480a9fb08441048067243153a601e82c0a93f0e14a84949f04fa338a9d2c1272749527ea4f821306b20d9c1b894e905f20e243dc87bb22064414a7e8189063e08eca92864d2a7953f6a74949f065654a412954e986e2527c1ac950929fa53a44308769071209f418b8aa6a9d3062410983672a220424a7454fdaa121d54a7e552586ce539405a82b1047154261b3949f042654244fd89ff292254940c4823b0cd20e0ca40511587064452a48c66d29215496a929509a93e084c1b39509031208ec3269123016a54d41ac950106e20e243dc87bb22064414a9ec73f0a6e15943a3870d18ad542613c94fb06e20d64a848388a9d308e411d80b50c9a53a439f5537815e08e2a4fd49f04da2fc2a7bc10f02c1527e1b88359293e21843b4826d29ee0e22a4fc371297a0d64a9b950107121ee4881826d176a4d44a38853717ca0424a4f553ba2460d2c15d553980fe052aa9bc31f06ce062414382bb02124c74370873d0e7615942b1864d197602d4a91549f8e7e1cf432686e1293d54263dd910529425422a9ac37f04260d9c0c4831f035a08ec8a286b7041154ce1b78301071154c6089871505b154be14480eb057554b61ac873caa571d4c7e755298ea6365aa93c2751739549613c8b2caa47062411e5521996a52e4a8fc48f19a954760c782baa6e715fc9b9551ba94e21baa8cc7530da5545e0bc94ea842f1cdc10b8350aa2b018c046551186ce0624a8854e5816a5392a89c3eb20e1544615d82c128e61b84326873aaa1f441439f550d808a4872a85c289222953d605f94f4a7431bb49d054ada7921edca565091820a4242a84d4711641541e0578024aa0b058c04c94c2a2a7454c3325503820204140125501862e0c0c53254ff862a0c0c576522186d24882a7ecfcf29f70c5418b8a12a95b159433094aca9f34fcc0b054f7862e28faa7ac0bd0049447e0b0911f025d53ce376900ca9e323ec47f85caa9df1e243df54ed96ba0c0451554eb85120092145c367222a44b414585caa9d315942b18cbaa9cf528464654e58ae205620d7c1af017e09829b0c57106d24d8440481550f8619eca71c1010049538613c82751575537e12f94d904c5535e0aa94d702ad4a0e896928306a1537613682751675536e0369296a9b301b495154d7808602daa6ac36929a7055c0aa8043243953465e294cf84d62be2a66cfb71f761c9c7dc54cb8312082aa64c0992245531e1458350a92f525c16154b386ce52caa62c2150181530e0b08163298301ac06054bf803604baa5ec27904da2b32a5dc067037d52e605a8cc4a96f0edc23154b584fa09d45cd54b3847652c61528350a90f15bca4354af862e3f3aa56c0a7278b123c9e254ab8e7e52a61b79124a94f1da41c454a586d602d411f54a387020d42a50c36926c1527e1b3818928e60b0aa4ec55108c5526e1b38109016a05629eac65927a9526610c8e4ca92f0d2c12054958dd24a92a49c36902a952461b38195291f084c11d545d8d221a4c2e554338bfe50ca9f0c3a527c13b5e1f38ed6a42f17f490b528b87da4a2a431c3ed10c519ee005867aa7d317bc9f454378bba51729c7c055286d4d1e2459346a63b0d9c9c751b983c64c7216fc0f105bd053602c91b8812f053404b4759829a1d629aac37526a9519e0349466a07300e481c54478c26511a9a0c061268106662f88198a3df00dc8f753618ade4d828c3c51f230d474602591d084630114118511783ae445a924c3a32491208e02f8822a91b0df4916548b88fa1a9c300824d0c8a1a3a22dc5ed08b54b3e02692ce9e4701d4791483f809a20faa44c72104b2) (ReplayFast.packedGroup 6 0x53663869530a9330dc488453c3a10a54fc05b53bd8baa061247fc99b04ea23fa65accb52a3e3312842c013001202da73bc71f210906560ca8e77173a4ef413a8c98a77b558473bd3bd1cee4f0c0ca9500a8db12c47fa53c3a7860d7c9de8275294251b29e1d3bd1cee0654a8093bd032a39dc17c9566a77b4ef41af8e7706460c7417c827115da5284a8e53bd9cee0c7417c819516ba2e249a9870d10d21d949e194a1172115462b6846b0aa213e273bce772ade549a73bd49904ea39dca6c828729324ef4ab79572a933065447d88ff1cee536414393bd2ade558c91594ed024253d4a4c54d9aade39dc0ca94e3294255d43e1858504ea5362abad56f04ea55ce64394ad1336265ca6e8c7ca9b7536cab954e3a9c6559aa93cc99032a549aab0c1952ade0c8cab05501863e558aa6dd50129b555cea808c44aae30d84901556f86d2480c73b556d8e163b8a285c5390a15028e10c80ab014555ae22c8676aad352d45b58277192d559e5b58b5d17120d64ab2c3710afe0e2487c9350aac75384aadd55b16d555865ce827116594ef609393bca9335264012555f990e52b463e555d8bd219caaadc27115f1555e0388260a8db311453a946d19195366a6c8c44aaa705dc0ba825eaa9f19cc23555458bda19caaa0c7150e9554962dc8672a98f049c0908024a1ff43fc038825c97371cd4a6342c1808601141604b2b97362aec13b8b2a973709c413d8b9aa1ff098c12e8617254539de0ca8e7721fd463e2b6918eaa430024060551da97a2c8273bce7706465202371c6e30eb542462b883692121544636c86410ded541e3868fcca1ff065487f9480a9ff200c28354fb8992155aa76c369020a5472a71d4ed16d55376a5083690ae2202433d94e32925270e4e189c70049536653a8c8d192253462be871526aa12fc08993b2a8db1c34a365335a9464cd415d54bd8e1a4e82a51c2bb0be20afa9d2c3812749527e14394a2a903537497bd2f7178951b618493a0a89f0d7c9b352f784da4a4e1348b6aa4330c6490ac07d0295466e0318088a2cf550453a51238b0a04ac0b250ff86fa43fa78bc6190e393b9630d871c9cef39dc134826b157539de56682711675392e08781448f5f14fc3fa84de8cd318a436643058afe4da20ded4ff037a2be216ad4fb15f20c6453a42a5a97a5342145c23502b10a261b382a51c95094e1b381932a6d06fe2de85c30d2906f6183831914c906560ca8383032a527c0de81bf04a60b8462294d103f21d4c3868e73201e0324a368f2084a7527c0de8bc5242a0d9c0ca834504a6062415d83472246010c11d81bf293e06f45e28997133619a408080a9004a01b40338211190e4a4c05d868d1e39094ea4f81bd29a106fea4f81bd178a459c0df826b15f20c7c3a98c450e1a403c7de94a10496323480486ed226e1b6480641bfa93e06f40ca83810ea654420dec37d032b0654144949f1dca06fc10981bd063e06e453a921915f21d4caa28252837b0654144949f1dca265c4cd81bf042606f430b8f1705161a520decee5293e06fc1098263188a0dd40ca899713364bdc64b948106550656772949f0512265c4cd81bf037a0a1c0dd81ad04a6541c57c8753032a466caa741bd9dca527c1448997133606fc1098c4505aa520414594df04c606f43088af9132e266c1098a75243201f418294c51d36542c0f18e7729e90b56772949f188a0dd414481a1037e084c8b38c9725ee098c33e870d0e8a219c43491050f5e554c53a833106120b5297bcee5037e527c643868109324bda144c1bf04264514a6c949f1dca265c4cd828b1e2e321c64b84991336265c8a2828b0426097433e869525ee184ca27837529ea3114144812105ed5366a4f8ee51336265c0df91450516325c109825d190e126433e913b25ee0dd4622828705de184ca8352f7990e15fc05c899713360d9c9b4842318fa5394082810129e946de34090089e2f1cdcaab4ee59e2e46dc0ba81bf04260d9caaa8ee50b7a185caad938b25ee08e2772cf17037e084ca92831d064646dc0ba94d92546537c00c8067051612ec77295211cd2032478d555b8202542caacc54b2925555e32394b2a4330d9ca649218aaa34cc4a6c815ca903084c1b38189290208eaa98c70b18c939de0c98e76aa0f094c39a87370b95513e2dc85af06ce513aa04c3e31d6946de88091b6a433502404451b79e2e06fc109825d017e45141b383910e9e084c35c86c1260a52cca6491b69e2f1f1c0df4a49850e0bb20dfd49f1e2e29240df9507063e31143868753201e554490c5507a9a206fe191831d037d2926a4f8a49178a09aca4f8a4915f254c4a839551a93e3c5c18f8c452a521614386871f201d541ea4f8a4915f254c4524949f1e2e0c7c622899713360d9c3868d97201e1c7caaa95070b0a0d440b0821527e554c65248752aa0f0d2c1449506aa47128c2214e4b845e0d42524cf17063a0c8ca9195290b0a1c7caa88a492a6209ac5da8a3f17d201f40898e4aaaa301940359551159a2ed451f8be900fa1c3c738555184d62bb45938b1b0e1e02ec78f553194262bb4593870f02263ddaa94c16100d6058aa91cf170646548c1b383912a5254ecaaa9531225a0d44904810102a254bc10a95552942548caa855319afa33cca9881d5159955561b38105015e0542aa8d3f30a5d54ee04494c9007a)) (q (ReplayFast.packedGroup 6 0xac4aac82acabd30dd45d743db8a3a0f6aae5c3a302ea572aaf3c2bd09ee0aeaaf2c35f0e79543e1ac950eaba71794ae94e3789da0afa067c0df019e38da79ecec7018e3cf2af1c0c9018603447124e1f81c2036c70f43db80e60f6aad8c61d0b953c6e84281569c5756c471580e11e35525ea4b83bc85170d9c158828aa8eb51d42c755e1868a0cf415e55df8036003405b4ef3887e3bcaaeec1cb03c23a2aae8c1732ba122360b6888cabb70dc417455d9813e0d42aebc3f323715316a6281eb03de372aaead50302a9574e02383c0aba305dc11d55cf8abe156c4f655cd8bda19e2160c2c12439572e30e8666a4d317a49348678ab93178c2f382bcab7b56f41de55c78bca0f02ae2c3230ea5525e0269496ab87388c06d8e98ab8309d445d54778af251daadfc65f15cd56f61b48105008e0542710ce2125df038c97755bb86d2545c15f82bd02e6540aadcc57108c556be0b995aeab6f245413488e4ab6b09d413688d8ab6716dc2e28678844717b411154038b5e500aad8c0c901a239a2085c10b01112eeead8827904d62eeaad8cac704da2bc2ad7c175040d56b62f583baab5700f416155a385f20e22accc43f16e14d36034934ca96300fca8a42ad855a52c2ab9c5750b19282650483031415525e1b380470096525a710ce211de603547344e2181b6038471044cd8b761332524c06b00da2922a90d5212ae555ee2538ca0a9d70da489694eb06a155ceab9826b04d22acaab9cb3304e22b12ab4c5bb0b5e1bda8b7c17302f217242db916ea24b51c41ac9124aa6f075c9a055318abe15742ad8cbeaa4309d41368279155953e603f84a707e928661368275143152fe00994be8e8319841af8740911b05a4446450b8a161f02a72d2431d12054216ec35105ba0972a5cc5f10df12cae5959599186d2cae3778b2aa4bb00bc92e478f81061e3c8e054b58ade055aa42c32106460a4a9d4c5ed033d062e0c59536a6d30b9c193535d804204ba977c0dd01b23892974c00b2a41484601f808899c70bfc8414c978afe02ecad144998e1a2bb2110ccb504424d746714221996a088464b827d044232d464b8c8709321a0490892e921ee4bba974ccb50442484487b92e8992f325c0b38aa6a6bb09f464c52aba5561e32974cc7d02ce2a228ddd35d0e61459e2c294f88adb0daca7242218ada0882891c56f06d602bca42411b86ea046a595c6ed185508861108b2a97df0d5415042218442448c13e836b06e2065461a8ce306aa559c37787b90f76440c88287c10e7614dc2b2864d0e9252e48958beea24752d411047b5809208e22b6d0f70ad91c5e0b892e903491a4e1ac873e844332d43498195044114f6023921c84433114ab98c0b05060dd464c835d0dde448c39e91bb0a6e14f49a887b510ce1ea414f856504421c5c63e512390aa440c9a98c868e2f43dc5b546dd898e155a36dd08521dd1b6630c86dc8d2755a465a93690e2e06546058c990dde0be41bf81ad0d2618c431a820522ce3b8437c86db0db214cc09582f68d2706b4643857f032a302c377835d06fe265c4cd957b066a54c432691bb10aa216c42e910322ba1eac3b28779053e4ea40959123017256ac33e86930e86560c3808c7d05ee0a3c33355ab835a05ec10580772b2e1b445b58487044a0392a98c1ad2af60cd4643857f0dde0d741bf86cb0da619f434995ab096231f42b294ad0f822dac42d836b291e1eaca9855abab561c043858c910b0a04ac89182c527e156ae397935d0e8555ee643857f0dde0d741bf957b0c9a46ec42a885b22061d943a48747275219f4380812b227b44f412f557b8afe1b2c369867d090e1d24433886910d644143b287670e7a4ea429d91230172120a9b4c195181655ec7e747178e2e2f141bb8c9926d218d410291671ce54da60ca8c0b0dde0d749b48bc48e2f2f141bb8195178a0e04ad586310c6a1c5a806c6fb20191c5e6058c990dde55ec8b390831d4a1be436d81fd0a661c5c17755ab98163264377835d26d3321c05d868d0afe4dcc43391050e761cf4326853b0da6121c9b455a981f6446aad3c66f2949569620c92d2ab471a34ac155a18016006c0864c15982a191c9065569996a484464c8c97190e1a0424c90f718fa4bbe25d865921ba436489d92eea42355a465ac365242115b625d8cb51fe911a60c6823c876f15b423583b708d13f263188fc8ab3f08e4323959d8bda19c2acdc01b002a03021dbc3b7097956663798cda8db71b6c37c5573ab3255cc6055599861a0bfc6225597835a0dfc8a2512986e244a2acac4030115132e26586deab1f563c06d80e11c51564e1c185bf0b8a1a54aa955919e7e0324764558f9e160354764558d8dea158c07d9392ab1715f42bf8cceab1319f43a1554186aa559a08fc3792761046e2be9540800b047c002811aa7534ea4648558786ba4f52ac2c17302ea0822ac1c423091e120a66ac18b016608f25f7ccd517de1a045ee4cd58d063352ac0c1132ac555fe1b18390aacf0dc4ab3557d8f72440c9ca557b861a0c4c53a55798cfa097aabbc37906420e3aabac60f0b9555ce1818bfaaadf0e048915567861a0e22ab1c3750e2a0b5c9aa51698bd245a2ab0c23b008a54fe2f3819caa6305ec14f55278bce08f2a8fc36f071154762d786f8a5a3013496855018bc61be2a71c00d002a0222986c0452619) (q (ReplayFast.packedGroup 6 0x46fa18dc20303ea36e42908de903fe372c0e48349069a0bb46b6881b05921e743d88dcb0e6a0d0c1a4838d1b160e1c18d8c47052a1bbca5c8e048a43080c0fa8db907960f7c0ff82430a42092c1248e03035234d2290cdb91b9635b4164834d06920bb41ef834f105606a412f8520905736e46e58d6d05920d341a482ed069e0974290cdcb06860d241c68d8b070e2eba1e5c1ff03ea080c0e48349069a590c34e83cb1b9636e42908d6d105637a408b84071c0e0bbc5d883da90570f2c10181c92c861a740ff8dcb03ea36e42908d6d238e01849a0885323ee430412282c72c6e13ec93a8e028a431cdc02e931f059243042fb81a32c7a380a1e5c3cb07bb153c1a48160879707240fa81ff202220a48ab83cb0bee17fc1ee963e87970724b21869d0e6a0f2c4159313058e58dcb2586190a421c92b25d1c703921a748609313058e069c122871f0e6e13ec1e69650ac6f0b1cb2191c703fe58dc6e982431b8e58e638a91f6ac6f0724b21869d238e0d0c2a59205048637c48fb84fb28c60552415c3cb03ea590c8e3882b1b6a0f3427d96392c9658dab1cc34f0686153c1a4854b04be54140ab563783ea07fcb1c482b83ea07fc6d881172c6d0f761a6834903ea07fc08b82ef07461cdc39a81732c8a172c6d985f11b7e47bc6a2851d28c50f2eb2783dd2c9e07240fa81ff2c861a7439b83cb00c220acb26824b2ca3591c6f6564d80c259240e4834306920694163838d2c9a0e1c519813f1a96147ca31482b869e1cd41a4824504be069430982c70a3e1c921e5c1f503fe5924b2780010392404441587a51052455c39b834f069236d402d8d2b2ca2091412f86132c8a36cca24842f2c9a0e1c1e5827f01b2087492c8d10aca359342a783492ca1594e06c8d10aca30364a828d10ac9f07d40ff82432c9258dc030872b1be159366c380611af959266e380611b61590e41381ff03ea080c0e48349069a40446e58db92c8637a403096490e022094165920505de35b43cf87d923ee13eca318d511b960d0c1a4838d1b160e1c09f8a58ac93080c0fa81c903fe209c8088db92c8637a430480611c0e59240d3879f0fb247dc27d964d2c97184cb25564d9b720d3c1a4825f1c06213c69a80630182026468d80d91b15592e39a871aac93080c70381f51b721cdc122824b1c06591e309869eac8b1cdc39a8173074217cc2e556438406590c08b8e06ac87080c0fa81ff0746372c39b873506920d340b9870105de2ec42e585f10e523812b1ec2450d3d2ec66dc82cb069e0d2430a825f1c06092c2038bb0a0231cdc2aa854f0a9605cc80883a32a6e17cc36c9632aa6f1cdca9b8db11b8a17fc97f902f1b9e1a848fc553787461cdc2aa87350a9e152c0b995370db2172c30a963d2c831cac6f1563da5fe58ee3958e14ac5f382c97f8ddcaa6f17b42f894470bfe1cb46df54478f964ce63968e0ca02300fc39b962f2c7658fc99c8245288e40446d99637205e184c1e550118f9640446f58dd7205e1ad46f9958b1bcd404639a95370f3e1f648fb84fb20221cac4108de2a0231f2c2e9902f242e1cac35090112c7a001aa23d63f0e6e371c6e285d3205e485c35086b1227637246ea8dcd0e9e1e9c3385339ac7e511c6e29339205d58fe2fe85ff1b69511e39b87cb2c7e184c34b86a1205e3774a238de4ac7f1f2c3958de3000e37c42e992172c7b37f4ac58e1cac771cdc39a8173074217cc2e586132c6558e66d896378e563702b19d6331ba64994b1ac7271ba158ce39692650e563862b17c34f0692097cb178dc71bda4bfc3968dd724ca37bab17c5fd2c5e373c3e5872d1c16384cb1992651bbd58ce2e992171bf2562c70b562f8bfa1aac97f86270b9a173c2e8962f1b6637749568de52b163762b17c6ab2c5e0184956824b21821e7c3ec91f709f6104c93283bf179e37ec2598532ac633734a028dc8ac5f49946df4f7b84963deab16d62d1a6234aca0a8d36ac5b471c34e91171b7a283c6da4d279afa445c693562b9bd2376c1f28d00ac53174c2e88de0ac4f18240e5814d18e65142b12c0672c4707e404652a9a5525142b10c1d700c21c12b0fc22723815876009842cac3701640eb82490e095866033803f2651585e2cd92c8ac2b127c32c9162ac27182c30b820aac23017c28283ceac1f0f8421a85d723f600048e5560d8c1e18f2382c5ff0e0957ce1b8855f2be5582e2ad9482ac130d7c32d9162ac0f0c0ca8f56058b060df40b05603805e175c98a41878bbe061ab00c41928690c6e09c831aabff07d4a64478f844e07843c7530d85664c3292fc02f03e217f492f902eabfb019496f55fb858e214a3d1c061049643043d1827eabf303747e751f78c1247da9ffc43f00664ffc4234cbd8532425a5c9cb930cc232f2a3ac57928e9061e0c383b4abef015c86f829920f5459e1be9166abeb0a0cac055f386b2520ca3b8813103a44143b4952d0e520e22af8c84d2a591ce63768565097e15d49e5881110261fd488284db0e7a1ce419984310eed57be1c491a90b2157b630783d4a77f4df437a93beabd71c2c287428b86ee51da144c2890a960a2aac5c6c728bd218e0eb8862a86f15e4ac5537386ee4dcaa0dc035286d132e2f1941a85230a442655559805a015a08ac061022902560358094a57f00e495f538baaa64e2a3f9c57d0fe5458e2af9162855b) (ReplayFast.packedGroup 6 0x430488b85ff26260b1c1b9817105f21c9cb3b8399005e512494a91ef18ce1b9406e875b084a025c4368744812f1e2404b814502221d72b3cd629039217fc313826f08d959de39a8de3226e377ab39c735280d51068fb809589f602526b4c053039243046b494412cb703846fc54419ad2352cb2282d10e6a184c06a965b288259bc39396712ce6116ca5c8d20ace71cd4a5c8e0cace317cc39b82b303123834690845f0cf151066a581c905a217fc02993131ad2591430994412cb6209c8e39638acb703846fe54c180d64642a20d6450c26185439a8df10e4e37bca03c2b3297135a60e480532182352c88b964508da091406a94410c2a184ca038d311be2345c9318099298235a2a03d6450392352c2ff80532182501c41380d52882184c8e3931323ee4cdc3878d22a8834cdc68f54078392014c8609645009a352c16882012cde510430994071c155106b37805321825914a2086152cb55106b22861f2882382ab37c6b12865596eb22846d048a187c34d86a10d821aeca198e10ac6736e439b834f0692097469a869f203a503630a8de8a1e71cdc1a783490c2a06a412e869e9a970b44100819f123634024d9d337280e08fa48dc0dd1b1521462f980d51a3643cc0708df48c5b020c0a18d8a871f1cd438d871d09f60b1c81542d185a2067c10742d19a96246c0cf834306920d34168862b0c1a18b4177885110560e3c42b49638e16387242bc85714b60c0c535485182e6179caba89b325b22144b2d8df090a30fa4415804d069e0d0c1a68dff250e13b4a0692b7057e08fc41f42d182e6179caba8d4b12360b4439b87352c8a172c4288dd712c60f7c1f78de70c6e1b246f949638e6a59446da8349069a0bbc6f882cb12c6038420b8de690a30d241a69633005e0f94b3782ef10a20d341a482ef039259c4b3986352ceb1c344b156739056370ab38c2cb12571c2c815485183920d3c1a48dc10c12214431a81bf04be38541258f7b0d0224aa428c63712c60c244288e1d04961af470a566f8e6a5942815d02b23ed58ce39a96332ca2378ab19cdb30c12072494e879f0fb201543858de5079a20ac1f486c91bb1352eb19891b05a2067c0b98d010bce55d467e966f2c8a352c67d566f99ee182403081c9069e0d241a6862b0c1a182c1778d0904be341490282cb04961e7c5db92510fb213ec34083ce9a9755d439b87350b96352c68496518a3e1c6a6a5ccf70e6e0d241a6870105960bbcb3789632ca218d46a5566f99fa0f7c1f08cff0c6e59b63648d0aaaeb1cdc39a83a32ae959ae0a08c66acd31cdc2aa854f0a96378c6eb83a30db1599e39a86f6accb1cb46fd56638be61cd48fc56618e5a341ab2fc6131a0959763958d08acb713b43948deeacb31c9c6e8965789da55a248dc91b1b8a5914b198dcb0c56592e4158dd49237067c107819f19f2592c6e383e51b6207241a7834902e6179c48d862b0c5a182c12f8dcf04963decb2ac681179d246e6d881c90e6e0d3c39a83490b96595412f8dcf04963dec48d86810c6a24aab2ac1bf0d7a3752b28c34f069219f4125825f0e1a244ab25c7370e6a05cc1d196331b96179caba5633833e188410756318bfe014c413882f0d3a471c3b88853079a044c63356119c6e4b62990c43f23954c6e3948e0523f313b437b4d758e6e47e26a5c6951a09319e1f89320989f0e8c39b873502e6172c2f88c4f0f2e595a627c7350f2e381a1e5c3eb07e2375a168c34d06920bb40cf81c90a9e154c107831b079617dc315862d0c16183c29182d110563872168c2d1069e0d2412f834d05da352c6ba8c671366313c98d8d62989f0b2c4128c4f24a21a0c6b84d75869e0d2412f8db51bda0b2cb084c67869e0d2412f8d751ac636f4166850524a21a0c6334d75a40a0b2c3cf87d91aea35c4b08c24b24a31c2c5d94d7585961414b088c6724a21a049438d549a970d3c1a4825f069a0bb46d88d651b8e373c16985052ca126ce4158df30a4337941f28d0a879705cc1a6834905da067c10785e706361cdc39a96450b96083c2a785530746148c1a6834905da14841e589b31a9634246f883e51bc5352e4b582cb05a635924d9ccf71b6a0f946d9452187460d341a482ed03920f7c31a85211056370c2a785530746148c70e82cb12d71c2c4b5482b86860d241c687508a4336c46b28dc7104a374a1e5c54f0aa60e8c291834d06920bb44b189b30e2a374c6e082c91ae90c6e39a954a833f07240fa81ff07960c6c290963307be00fc1a1834d022e352c2f992d924ca13bc15f819f105659546e3482b822e352c27792652c7e0d341a482ed07be0d3c1a183e70e3e13ecb2596311b921934415564b8e5a36fc6ab92511ae5352eb1f834d06920bb46a583e31ace36cc6e287350e5a1c7438f8de10b5e13ec37b925109e235226a5d63f069a0d2417687351b8e36d46b4871f09f649446a5872d0e3a37bc2d7963d89e21bdab19c31b079607fcb1e96332cb2592c3958dc6ac970f8cb2556599be20f8c6f15635ac6a374cb2bc72d1c3158d63959634acab1cb46f7565184962ecab27cdfd2c9b1cac6e4564b9bc6590e3958dc4ac7b0f2c03483430a960f7cb1bd2d302a949d66ea872b1c39404628e833a8a4314841e54bb197620f9c1f68dd69763379c1f18dd890570f5c11f431b8796148418d47b18be21bda290c03f07be))))) (q (q (q (ReplayFast.packedGroup 6 0x155436c8d0919fe025c1a4834d0f4233c417b82d31a0a33dc1a7834904be075c98b55b1812e4d32aa2d2f307e20f7c984c5f10bda16bc2e98399058a4c24027807300ea01a46788cf71a06341c67685ff21e63414322824f280e525678b8d08a80f05c436b82d30b5a4fee3e881aaa5e7025c98d92f31a020f7c9a6531b82e6179caba52f387de0f7c04b834f069237d478b8e070f4235b497991551b720b4c8798e0304be075498bc24b15854bce78b8349069a38de93382f6857345549fd8f22833f1b046f94097812e0ae4540819e812f067c04b81f303ee05cc2a185f11c6d4a6e028813b18cd38de48d80dd1b221cb46bf4a8181ba361a53dca8114f6198451045438e6e1cd41d195b0833f0ae404b81f303ee067c39b873502e6340467c8cfd0746187494d85ca884b20d4a4a86628573150c0cf8e3719f6109404b81f71a0217f40f98cf903921cd4979872d1a0e342ca5c86f7057220ac2678cef0d42449a979c09703ee067c2a18d0103e633e494dc5f12cc1497e30b873708ea1a7c12d8cec9c6f025c0fb819f0a8634040f98cf92c8a186cb2e478b8f164b62212c09703ee067c2a18d01078607cc1a1834d07be0f8c8f28cfb19fe109496c478b89de38da2a1c3c3012e07cc0fb819f06860d342a1878b07be0fa4b1592d91bea109627684ef057e10926b9c3430692359e2d08d3f871a1d4a68ac6c11c111e2e04b81f70a861cdc39a878b0bee18143008e071c061c740d6869e8f17025c0fb81f30a86372c02a81c90f1617c42f98e051bb61ca40178d3e8f17025c0fb81f30a86372c02a81c90f16376c0178d151c0a1ca469fce0728a613eca0887db0ee6020c28f813b1ad93456017809703ee07cc6e581c90e6e1cd4a5c86f703120ae42678d510282020c3b791572c060ebc700842f0cf11e2e04b81f703e6372c39a96450c364c6c7034543812e150cb22861b0f161cb439596631c311e2e04b85432c8a186c0f996591ba5150e1f585fd012e07cc0e485430f1637146e88d15031e062469f9317205d34fe017882922ae512421780d50192344c90e8d2c8f17150c04b81f30f1634fc6b3813b1ae61cac70c917d8a3e514a6b3c3eb00aa497c350882b1c3534fe02a809703921cd42f88d15057234fc633876f22ae1bdc26784a29a7f050409d8d3f230e1cac6ac4d158e6a52e23c5c5431bc21e2c0a0813b1a92359c278917c8f17150c6f083eb0bfa01540e48d150f16504268ac7db0fb21dcc417808301aa1f2c0158d151bba352415c845a8f1713ec04b83eb0f16359cb2087350c360bac392478b89f61cd441192f31bc5150e04b81f30a861cb46e245438392025c0f9929b07d6015401784a3289247bc2689407104e20bc3b88c6707d617f402a91c723f650442bd84fb28a61cb46738dd30a860374411878b0289514e39a92f2a80f17f4817872d262f1a84b25529b87d617f439a87c5238e5044393872d09f64bcc6e9525380924c5a8bad6731b7e3c5c3938dc09e2f1cd441f4d4b8e4e36fa04bc097033e1b9667b80dd1af90b4639a8f1683230f8c8f740978322209c34e819f05a2025c6a581c92ce6341c3938d090dca0b1c173925319e11b9639a9461226e33f49738d048323067c16880971a9617fc0e487370aaa153c2a58173032233ec1d085f30dca59cc68385d10e4e189c6848d0b0db2479467f85a12b8a1092372c7370d421ad43588cff28a6340a0c8c19f05a2025c6a585ff0322341c39a87271a12342c37283e319fa20fe30c851b0e351b960e48735205e4bfc3508d050ea20c8489b4191ace60b4204bc2d12ce6352c04b869d104e06441f581c90dca59bc06a85ff0e6e58a431386a1107e1c9c69091751c1920fe6a580970d3a209c0e4819107d617fc31386a100a60b4437282f52cde1e7c06a87d923ee13ec41f929b0e3e184c18f962f08b6347a94dc737000e348c8bac2352a8920fe39b8695071e3852372c2d11a96025c3cf869d104e06441f596730fb247dc27d80d52cde352c0e486e52c8a0f0c6a582d10402072418f81892ce21c7c2e887270c3e485c003929b1bf91b9621286e5242e1744690845b1c191b966fb845b1a31128e2e983f12529064604b869d104e352c2ff82d103920d0c2a581732ce606441d085f30dca128c2129337056205623a2c727000d1b962e785d11bde383406a83f904b23482251c4a307e61ad431344a38e6e15542a7854b1bce37ec36c91e683230b44b3980970d3a209c3cd91571a960724b14819109460fcc1f88dd8894717fc31384a30d6a3762251c5ff0c4e1a84029802f2892128c6f382f52cde37e48ba8df683230b44b3980970d3a209c3cd91571a961cdc0c883df07fe375c06a966f005e512468b8deb085e17b411a8678832358a40c883f1252a133c29a85a101ba365a0c8cdd71bc21c9c6f28de30b4251841908752812f014c6a582d10392025c1ef83f307e20facb398745032220fc6eb90c10dc935a688b90c1048d20fe1d085ff00a64c4c163873502e6430441f90f3226e26ce6f787271be120fe39b85550a9e152c7098ded0db21e263938e148e8b445c8608247084a375c372d0f31bbd1096088883e848f37e46f381a91a650446026834f068626ca04bc2d10e6a501c04b80dd1b21025e1688d4b1ad2014cb3c882f0ee203544149157104e58a423682470392) (ReplayFast.packedGroup 6 0x1cd437b84cf262a128c01b910b19dd1b962fe8191107e025c39a854f06921b942f8932f19ce189c350945f0dee133c6f28dd51ab600dc98a87cf0ee635542808d0a9aab0154b354ce7812e4cbc2f885fd032213f441f873503da374c6e28d47006e1bdc26793150f8a471c673918728a6359427d805f0799339e2fe83c3107e025c1a4834d2c9236c41e681dd09f633e438f969d05d91b9641f8dd103da339a0c8c4fd1e2220fcb3981911c0a38642fe96291a8a36fc372882703ae339e31386a128be386a372cd451b7e01842fe8735238e0f3427d871b0c265054709419189fa06443428d0901ba3652342c0970a9e0d2428041919e2220fc04b86851a8a06446dc86e51aa242042d7910b071e075468046e599ce376a0c8c1911a8a025c88586e49a8b1cd430d940a832359ccb1486a1107e025c6a286c11ac6075ca0a838f1bbe16bc0c890811aa9358e2fe91571052075c3134d45ace620fca71969523ee13ec38f82c724f2075c42946859e2220fc39b873528be538cb3085fd2d2e1c6c38e84fb0a3e0b1c1728d4500c21a148fb86970fb609149fd4d459b6635146b191ef00be4602b4bd45f0c36370c309861b2ce620fc788945f29c6598434282c70e3e13ecb4a91f68d0b59cca2f927900c220fc34291212d2b5a543e95279ad2a1e6a342c0612ce658a42fe945f107e06ac342927910525a568ab96948d0b1a1470b5279a4f21064b3e8e16acc3376c6a88ce7a3de1f1434e91c72cc217dc30d86131b72380c03091f7106213ec673871eacc31cd438d871d09f60b948fb8db8a9c73c4441f809721020ac42d7832905ca442ca718d012cc236e2a71cd0b1b8607741c75279ad32189a673c2c70d1a06aa633cb0b16061bd456b48cd807e1c4615894e3021913f646684fd1e2259cc20c871125e63402388d69b09fa2334b5084b50c0a3c4441f809719e242042e6871119ce20a44139157238e4a5441184cf24a603746af4711812e42042e68701078620fc2a785530e22148c6b688230fa6455c93c92948e2359cc7028097210216bc15893310e2236e43e283290d3a0b1c0ea885294fb065456e48cd89fa5a6c788969f2ce6181441f809707ba5a7446685d314fa133c3938d0719ce209c8e38c6699cf1a8441f81ef0c4d319e302941109f614b42d08e1a94fb233435083dd012e5a74b39883f0a96154c633908109f229f49794c678ba620fc04b85af0bda4cc43938d071c1a36fc94a881f2865233678883dd012e5a74b398605073620fc2a585531c0a34042ed86d70e221f144668a7d09f242042d785ed266238046dc81710eb6191470186c12d2129f6581807d14f9233626784d924a63542388c5db107e47bc94a8d51099e494a27ec4fd1e2235cc704458b812e153c1a494c50a035a740b044fdad425a6c78884fd0e565a5c2e9883f0d8253146e79415083258646d844fd8ba61a843028487073620fc04b902f1052209c4179157238e1dc4411872b19ce3594b4e8cf900aa00bca08938f18ce128ca24850109fa158421187771022162c3888dd50d8e1b042d08dcd1b9e233432292a48b1705a42c556a19e225a7eb2e8ddaad37517cb4d569d807e106492d569b9e225a5c70456999a1607746e156978e025a44b399274ad2b386c6f281911ab542060249080ad27106404756919c125a363938e1a9e23105c788566183aa0e3a371c6e30f894a760ec929c9e235984b4680970c7e025c2f3933b107e1cdc1a78735069205cc3648f111182172c308825f2ce2370a788c6c91e221844b47c1d51b855a36b3080970bce4cecb42c0dd1b1d59f63468683194d59c61258ac6acc35984b36c097007e106ca58808d00ca59c2b30c0972cda169241fc3df2cc259f4b428721107e5a2cb408520ad175a2c1f483e51bb15a2e67f83e119f53c4604b8f10907f59841ef96850e4220fcb3e8cfd1bae0fbc6f39689ad0237cab42d67d07be025c1a7854f06925a14b2286110c1618fca37825f2a095a1e1f480dd1b115a16b3e883f06860d24b4196852d0e0e44b40c5a12d015a1e6f986c90ea15a1604b967d2d065a1425985a4ad0b5984b3e96832d02148299dc60b26752a065408cfcad07025c2aa854b08ca50fc23156818d921d3aa37c0970aaa152ca3792cf08ca1b14235546f869e0d0ca37567dacfa598441f962b1a0237a41f48df5266e035468d567d907e59841e583df0e424794b3e96810b42342ab40c3eb0b4237ca1e5c3cb19fa0f8c67d567da1ee59f2b3fc6c7072159f604b83df0686152c0aa94e5021214d28f2d1e519fe0fac6f355b1976256c2b3dc6ad049611cc5ef5679812e044496753f58a964fd2b30c3492cc2018c2a7967780ca0592b38c3490a9e0592b30c03f07be025c046463b8d8a18eab2ccde92b63376c1f08df4aa8b0b241c38ae299e30d0c2a58154907f0f7c41f95b12a8921461258ace907f33c498d883f1bb64c6c428483f99e20fcc04b883f259e5914b30872b0e4e5964b3981111bf559862a783a302e6152c39b85550be61b6404b92cf022237f241fc7352cba20fc6f1565d8e561c9c6e296731bc1592e3938e12ac8319143518664aa8b05cc6788cfb0be6153c1d1854b0e6e155436c8d09263634041ef92d909da4bce3938d0699e34bcc1f881732a8a150c1ef83ed2b6233dc39a87370746172c30a854f0a96)) (q (ReplayFast.packedGroup 6 0x2bfc46291cb083e1f143e4803f106e066c10e92b31c0647cc11f9633262236e21d7c2bf03225a0c41f87370e6a0ebc6fb85ed0ce21a842388df50bfa140689384cf09b211be37b8dfa875f0afc0c89683107e025c1d7846f0a021b946ab84d91606232c3748e011182283a374c0970e6e1cd40b9943f0bda346c2e586290ce11b9604b8437161e136470686e524ee3812280c5fd0a021ad49454501857e0ebc23785fd107e355c26c86b5224d11be39a87b0875f0afc07c81912d0620fc04b854b0aa613e42f89673075e11bc293852515fe2c1c2458b0088df20fc04b846f0a021c2c582852b164e122c58c45018e162c42237c83f012e11bca1f850101b6348a280c7352316514c38d8db90c264ab4701446f9c02462c00343af899e1cdc2fe91270d421aa43388e111b9a382c3a7872b0a4a47c400342bf83225a0c41f809708de133c37482bf006610dc57f88c5075e149c29587c522ae2c44589869d10521c2c38888210a0217f494584951619208639b873502e6179c2e5860d0c5219c40034711907e356438885019c0e514c38f95fb1b710afe3748097057e4cbc23784cf03225a0c41f873519d234fc280864d086a2bfc1d685270a56455c58888290e1635647048e070e9e20843664d598bfa1abc8174501812e4cbc6748d3f099e20fc28090810bda380490b8829104e455c8e39315075a000424791208a03025c9978d5719d23564a1f85009ab337343968e009aaf025c706943f1a4134fe2e985db1c0933a63888a0f012e153c1a4841d26464b7c573c06302c91c462f3883f012e1cdc39a8173086a2bfc46285270a56172c588860d0c521c2c3a78e1c8dd3025c15f932f08de01240c8834d0dd237d485292212a7d1ba615f819108de5a0c2678ae71bee17f404b932f1bf6176c024883f0d62189c414882722ae1a7494a8ce919fd11be04b82bf265e0644b4183c3107e11bc6fd87110dd2346469f841f1a9134fe04b932f1bf6355c69f8df69aaf179c6aac73708e219c2374c097265e06446fd85db2d0620fc39b834f0e6a0d240b9943f1bee1ba42f390a51a92355446b85cb0c22182c6db825f1bf2092c5684d558e6e1cd46ff882b0c52172c37688ca9a932c0c45ec6ed16151ba61e1839b1bea107c2fe86b1160622f45858aff0c4e1ba432990fa8e2311bc38882be9a7f10fc693cb170dda2c3a388c049012e1c440c8968315ce025c9978049107e153c1a48d271bea4c8c0b04d279b9217f4a2388270d3a33a6044806300ce34cc0668d2699cf00cc9904ae7812e4cbc6fd87370bda19c48408dc908e21cb46fa44718d8637fa237c097057e0644b41873708de10d421b84710bce283c460943f0ce22b663618d249183179c41f80970e6e1cd40b988c10b9618443058dbb255a382a460c41d1181283e04b88cd287e038468148cd81c233aa238c437086a025c99784710a02025c997943f1b9a4ce470045019a2634843968d1a88e3025c9978191078620fc84082b10bda38342388c6688df0afc0c89683078620fc04b8aff161e11bc8528471919a107a237c1912d06025c58b86ed057e025c0c89683162e158c41f932f0e6e33a42808e050bfa11bc706943f0bda19c469086a1251511be2e985fd0d5e189c414882722ae471c935960f000211c423783cd10e712fc987911a8dcb384c2398b0c8a03374404b88c50e6e1cd41a4834d02e6179c2e586110c1a0bbc6df8e1905962b9a15fc1912d06025c6a787a50a020afc5878097162e59cc8ef45018322353c3d29683107e025c2a58553099e13e42f886e52ce635442808d468f4b025c21a84371aa650fc68646e595fe149c588918b0e163562280c7370bfa1404686928b0d421abc3388d528a03174c41f8097287e354c21a91ed0f950afe0c896831a9e140439a86f70322353c04b8343069a0afc0ce803f008a33bc06b8d0c8a03025c1a1854b069a154c2f685f12946354c6ab84f9086a2c3c58b86f515b113f60f78d0284ff0b1c27d9462832313f413f81910dca14023b6c4790eed1b960c88d728c5b0d0c1a48d3e8a031cb46ea44fd89fa3c4470387350a9e0d2428085af0e36162e28f81608a0313f47888e070322372c6ed827f012e1cdc39a81730a020124316861b22fa172c8ff8d6d2d26340409d858b10e518b66e5883f012e0d241a68db90c5a340420c969d1ada0bb42c58f448c5b018401781d9071e184c701884f1a6a1b943b6862c8dcb1a748e3881b10a647dc6b682c709f65302280cdcb1bb61b8404b87370e6a0d0c2a5834d0aa605cc15f84f91aa2067414d84d9002200fc56d85cb1a02186c0ec8db884ff0644788858b0a023c440c88e050be21cd427e8e070dee1b9470094b9012e4cbc6ed883f099e354401b85d7262a1f243d287c5238e0d0c1a68e090b42517c3a986c10d420e1470193ff141e346c69a9335043a09fc122824b2a9a36e2372d58b1c11140628085d30b9e3774ac58de48a03064427e883f012e153c1a486e51052209c4179157238e1dc46738dd119d237840f68d490a02341a6a4c5fd005e4a5494d9411271e472c25f857b0fff108c2b087fe99cf064427e883f012e05cc2f8932f19ce35546f18dc51a92358c20c8cfb005701540158d658282020a6b1d1c70d3a1cdc39a88c10b96186c3098db31bbe20c434693409aab025c99785f1107e) (q (ReplayFast.packedGroup 6 0x20fc04b93d70dc6009ca2547a5821605cc6ee85ed2cba59a236cc3a3107e1cdc2aa854f0a9605cc3d2962f25fe17b42a186d92a6e3854b39964a8f4b209c34e83a30e6e15542a7854b02e61e9470585ed0a861b646de8e1524c61e846b847a5907e025c35587a507fe2c22410c3ff18cd1e96413869d0f4a207e1ff92668f4b025c1a783430692097c3d286c7047e36eca33824b08da340a3d2c83f012e370c125846d158e100c68543c98216379c98d8df50792042c6f3931b1bea0e8c39b85550a9e152c0b985f10db259ccb2746e38e6e57321e4cdfb057f1c9c0c8cf171bf9042e0858191057e0f246fa86e31bf607bc0f681d719fe37246db879923cd1b8e0f781ed19fe0e4c6e443c98322042cb4185e71aaa179c08583c9057e064439b834f0e6a0d242a5855302e61e946fc86e30b9618446db825f049607540e98cff1b9211bc1c990a51a6637ec6a784f908fa50f2371c09700224bec08581911bee1e946fc86450c020f242eb82bf073620fc1a783430a96154c11f881f1b9242949868d4f09f237ec26c91ef13da21c4371481f812e00641a7834903d6074c67f8db708de098c9fe47a58216064438986bd1bfd1c4e39b920682170afc0c89683012e1cdc39a817302161c4c2f3860b23fe172c00892fb0f4a1a541a783430d7a08fc0688d3d1eae5a3ca648d0a8f4b1cdc35b86708e571cdc1a783490d2a1a6c30b825c8e27042c15f80970e56034469a8f571b7207543898d008e57042c15f872b01a211d40f781ed19da34b43cc83931a761c9c69c472b857e025c7ab872b03de1c4c67b472b83ae0afa389c063242111d669a81d71a55042e04b810b08ea382ca1f80db1a3d11d608584750ca703846824475879210d4326871302160644b4186cd0d4220fc39b873502e6179c38884750ca51c4e085819107920afcb41883f0e6e1cd40b985a71c1610d43898e030bce1acc4e58c9f0b9618446de81d5083a3412389c3c902160644b4185a71c1610d41e1883f0c421abc65b8c9f08ea107c329cd3708df018c04b9210821706441e4968308e6042c237872b0b4e38043548cb703225a0c1e483c3021611cc237883f0e56169c70086a9194e107c21b8d1d0e26019caff45a78e6e5672237c1912d060f241e1810b08e60afc41f80970e6e1cd42a5855302e611bca1f85ed0cf21ba42d393bb135a26f420f843703da344c840839309f21e9469084d913a9169e1e48097287e1ba415f85bd0b4e10dc0f681ef03ae344c6758d110726186c69087271a45169e1e48473012e50fc0c896830dd2174c15f83c3107e327420f86532396455c2d346e981b6346a329c5ed012e50fc01b80331a1a1ba484081ed1a25169e2398601107e025c3e991fb009e4842237c1912d060f2408586cc878f10dc4de410b88e6180441f80970e6e1cd40b985e70ca6172c8ff89bd086a10dc3d886a108de207c0e1824502160f1c27d870b28a6001a085c435012e00440ce883f0e6a1f4c3ea9157107a1a3c2d3810b1c1a4cbc37b926f0f49042e21a89df107e025c8f786ed0f4a4a544ea810b1a05207e1a783491b76097c12589208f631ab44ed46538bce11cc39b86110ca619c43958713869e0d2412f87128e5710d43528cb68e2736ec356824b17bd194e30885e7107e1cdc1a78735069205cc35086290e2210d421b846f1b76097c1258bca88df025ca1f8ad887930644b41873708de376c2f383c91bba19c43618de4879311bc6ed81911bb21cdc1e486a10d4a481c6ef43c9832237641e48ddf08e60f246ef8601107e025c32988410fb247ec02780550e250f261e4809708de376c2f387350e6e182c7ab8db323fe0afc0ea8713a42233ea329c46f1bb6179c0c89683107e025c39b873502e61c4432985f70c1618446ef8db30c8a4a62329c7370e6a172c8ff89df13b6194c6f286bd1bbe1804347824504964ff46d94711996e32744de86290b950f262378ddb0322376441f8d2f08ea0f2438887d48793016c39a91fb079217dc30284fb0e36378a388c737107a522c6ef860b0d2a1af46f2446f857e025c0f681ef03ae371467d8db300ce4a5c23742bf83220afc372cdd90c9f038c6c1447180b611d4890446facba378a1d7d1c70d3a58e442942bf83225a0c1cd883f012e1cdc39a8173057e00dc1d785d708de179c238843515fe2c5c46288c32396172c3e285f70c1618343148b150d4a193c70a87030eb511c623785e7075e175c15f803703225a0c41f809702e611c4b3384cf262a59cc3e287cf1b92471c3b986e519fe00fc20e925b235a35ac4118dfc8dcb01546b2447181f21cdc39a854b0aa613e46fd8d4909b2349c59288cb0cb2172c3148b2288df0ebc15f803701f20644b41883f012e152c2a9846f0be213e423885fd0a0237ec26c8b25161e19648934501a4d6207c6ac44719bea381421a84d9161d11be1d785d7057e00dc0c89683073620fc04b87370e6a05cc23784711bea10d458b88c51186472c58a864f0b961f1435285f70d3a380c3ad91f30c2636e4703871310a511c623783af03225a0c04b8471086a1abc58a44718bfa0ebc15f8191107e1cd4358850088df0ebc2eb82bf006e064441f87350d4211c42fe8627224e20a426784d922ae49ac23744718d420ebc2eb864d057e00dc0c89683078620fc04b8737069e1cd41a18df5086a) (ReplayFast.packedGroup 6 0x5994b318026815b066c0139645012e4b4415980ad0c3604448f49679004d04460139645015a18440cd8097259e04446fa40ad8336009cb228097259e0d3c2a783490222067c6fa860b0822097c390863f28de02b4a61419f833e066c04b8027259e04446fe92d105661c9c6fd419f812e009c96882b3004e5914309860d0c32066c04b92cf107e04446f38dfb1b6e37d46fc85d12829066e0cf80270826066c0cfc0e1033d0ae606b8d1a833f067c04b8d03287e036c675419f890e009cb2285f3012e05cc32680e105720f2468086af075e067c67e43af9a020d3c1a485430c2a33dc3668d0504be075c428419f804e20fcb2280e105720f2468086af0b9e17dc1e1843119ee067c0eb86130c4e34241d7882688630ae407083c91a021abc04b8027259e19341a78343047e121cb2285f307421cdc39a91f30c361b346828d0908e62c74a62930d25e50f26013841303350ae604b802701c259142fb804d107e153c1a4931b0c161844359819f082a0234a589676833f33f46828cf70c8a11cc125929f1061066693a8e08832f157c145410b82d657ca013c10b01c2009a085c027090e5a0c085883f0e6e1cd40b981970bce4c6c6eb8cfd03320ae46f58435079237b4388846f033d0f2639b87350c16172c4e586bd1be50ae6085931b004e121cb4185a70d8637ca0ccc10b032e4c6c01384872d061a8435985a71bd5065e085819719fa009c0858dd71bd200fc04b81991b6a218c8cd8d30833f11dc69841998216025c0138dd71bd206646f58435090e5a0c1a183490572371c0f6819f1b0d0ae608587988333042c6eb8027090e5a0c41f8097287e169c68b86a12052455c41480c31a6206647ab8ded25fe07b43cc8dc6833336d4b1f83c8832f009c2439683012e05cc0cc82b9032e340c67d943f0bda169c2188ceb0a861a842fc83c919ed10c61d18027090e5a0c04b87370e6a05cca1f85ed0b4e150c2e586a10bee185468f8dbd0793075c94542b98332009c04b8e01287e1ba20ccc19703310aa60d4816283bb153c1a48162833f0e341c38af2833306641d187370e6a05cc6808d050c2a172c2f88d070e4e52520ccc027032e33ec21a8d010d4a19f432684872d06025c1a7834908761b345ea8b150332097ca62806f252e59cc9798d08832f025c01f819683332c5433e834f0692098c1548bd5049a11d20cbc0690111009e08583c9004e06640cf8de9032e34020cfd31b2cda33f20ccc0270792042c0cc8de902165a220ccc3c9004e067c98d81991c0620fc04b834f0692207c6dc825f04960ffc563419fa636075440f8db88333009c98d83c90e6e185468a8694804f0f240858199004e375c6ef8d750d823792013c1990792009c39b819f032e341430a86950d82342a0cfc10b0d0a33f2013c1990792042c0138ded033e517c6f9402783320f2401385cf107e025c15c96730862384c0ee86a128be385a0eec4c11b7a0774a19882922ae0ffc45e960289834554172878888631cdc30a869f0d2a0914350881f03de20fc8ba80530e090ae60cc83c907fe13f41ff8621107e025c1a4834d1b9e07c4218877f05720bb46b88ae5059a313a218c6192c75066e01f80970a9e0d24a8a96770119065e04b819683330f2404b86d9032e0f2436c85f9004e1a8c2e7883f033233ec0f78627104e1a740cd881f1b65066e125846c83330f2436c80270b9e20fc04b93ff08620664675930d1a0e13048ab882925fe066c3938d451a11130641f809723de33bc84083ff2611066641f85cf27fe193404b81ef25fe20a48ab9603099e066498680dd1b2220fc8f78d41107e025c1588820833320fc04b834f068608fc0cc8d2123de34341588e88886310c441f8621298a4bfc413883b1052455c1e486d90bf2009c3518645012e0d3c1a49603098110c641f8621298a4bfc413883b07921b642fc80270d46191404b834f069210c4260c43b0d1e0ffc371443b848a092c1548cf68863025c41f83c9004e1a8c97f882922ae00bca2486d901ba032421d8431104e0e642fc86450b9e042c3d284c10fd618748aa807527da45923f5c67d069e0d2412f936a8f4b0d3c1a48b010dc719f4346926704be2b1a260c4b5098215fc24086e30ece2cb440b858e898320ec463868f16361d6c122824b0af2163c26082a9102633943ba46e38afe12043f58767220a205c9be858f14f91b66013867d0b9e042c41f8dd727fe345c36c92ff104e2a0401385cf107e025cb00806300ce58b236cc10b03da075c0f78dc71b6a1e6467e40278216009c6eb8deb0db237a43718cfd0f4a07b40eb8dc71b6a1e663cc8393136521063938dee8f4b025ca1f8d1700661b646f487a51bda20fc97f882922ae512421785a70d8e37ca3d2c0970dc633f4a1f8d170d76169c0618d31296212bc3a78df28dc7025ca1f80d51a2d1b6604b943f1a2e1b1436c80d519f91b6604b942a804f025c98d80271c0250fc68d80d5032e3402013c3a30e6e1cd40b980270c2a172c34a85ed0d82384227ed26721e5009e0b980270336150c2f69267080613f20cdc09703ae07bc67b819788064d32013c7a50db2025c0138e0b287e088c68f80d51a09009e41f92ff105220bc8ab8771004e20fc04b86e30336065c2d785f11c1a47bc6a982b107fe1dfc6e69309253635ba371c3430a9601240228158804f)))) (q (q (ReplayFast.packedGroup 6 0xd7445283130dde0d9458187ab0eca0a84399872f05061c2c4b889f106f2149c4da8625276223424fcc5b50b8e275637c94a10ded270e3a7877f196a266a47fc09725a91dfe3bf816711491dfe47f877e924f0e941d0866f13a923fe47f89ff124e266c1ac8b0300460064008801f0dde0c3487b89c30aca1f049c98861066a529a47fc8ff124f170c2de85b50b8e27e458a8b1929e229f446883650b7a006400888a5011201f467981cb04d639844938b0f254529f62da801114fa2c540ce88d100322c444524b19962a09c44684b1594fa27e44ab89ff0b7a16d42e383210e3a1be48a089709623022403e8e5e93f329f44ab8365071a0de44fc82ff12e129f6a508f7f12e2279c4ff85bd0b6a171c37b8a7c961f084c08c4b0d8e9e0e42583c0f923492c0e4528b0301f62c1c4f34b0380322c0c0088089114a255c3bf950902ce266a583c0f90b6a171c1d083a70ade13e458381950df12c0e45280f90b6a171c1d083a7160604f43bf819501f6279c2b786f909f12c0e58188d1114a03e41d083a7161a2c3a4f1c37113c52c3e45285b50b8e255c3bf813f02ce52844cd89ff13ce1bdc19186ed1d412c0e45280f907420e9c5818b0d852a03ec4f3856f09f216d42e386f8960f229407c816702aa0d944cd4b03914a01f407c89570efe059ca4994a1133615141be816113ce27fc2da85c70a5e1bdc37693ed0a3e25c43868ede94fb1c74376913e93f30a542da85c713fe1be43778fca93c70d54abe95668eaf1d5c1104951a02e0754741494ba8e64c7249fc3592a65201e9d6897689ab0a1c18e837905d904461d18fe902220f8c7ff41aba23a16f42e381ab09aa1c6c70e86ed0e1627e2344d2411a1513560d586890a520d0c04b834d099e008c00883a11bca13646ad810d057a13542de85c70dda27fc45688070e021c7418e89a506e205aca3b48078686025c1a682bd1b5e0e8c1d385231c3a1c34b4889770e46107418f8dc31a16073c46b468995b21bb44dd41ab874237942ed809706860d340d58a7d12960af4344880707be2b62403c4fb0742379404b8daf00720e8c6f985bd074e066c3e287cf238e1d840c281c923ee370c6a293310a451a262de85c713c60e5e38d896283570e841d384f9021206ac1cb852715b224fa1cbc5bd0b8e1c6c4b189508357025c6d7816f074237942ed83a31be6170c2de8397004600642e382991baa2c0c1ef852703361c6c3e287cd1c3a1a748e386050dae208c4038d77025e0b8c1638dc300c206ac41882450d121a7c70b4b0395b21bbc4dd4ad9874637cc1d080190022022c2904a7d812e36bc0118011052a0a740868d5a941f0e941d38e1b0aad275e24b89da93ab15c405a846a9397204c882937c936712842c749ada3461622490c0dd01b2389a477cedd018e3d22465c8cb1396198448148cb8cb2196c47748c78d4218da461c37b23c5230621783b4917b1764b0f482188e619144104871844e5142428c2272c4d20863008820908708ac21f88ee8b3f4c6426e41878072061a1d7c38302c5009e2b583af0d2a167c2de85b50046006400885c707421e2c2958529069a0d0c01386f70e361d446ca8155021a0af4191831d254646444b58d7d05a6357a3d8c4730f61167e2b5859f136e0e941d385831086155a34acd970d290ebe2b583af107d207e2b493ee8b3319148a945018e16001a1d7c5990b3e16d41d185c70742009c6c18d971b0e35ec6c483af1b1e11cc4d6852b13aa1bdc3768d90875f00e435e86b91b160ebc2808d8c8b33167c1d0881f0b3212cc4d489ad295a23ac1b58695069e009c6cb86c704751a562b5883e8b33207c2cf85c30b7a26dc4288599135a1a548db4851903e167c4db8843935a170c2de8842903f170c2de84af096a207c4e589bd0ad620fc421c6950d02363a40fc4af0b8616d425a8671103e0e84330865912060dac2b5883f069e009c11d483f874a0e9c2c18556903f40146c685988b3f20fc2cf83a31b0e0f8c1f081111b15167e3c5881e8b330e941d385990b3e155a40fc81f0dd120fe1d08d830f163f72088c3df0b7a16d41d181111fbe20fc7f4411190860f7c1f288511fea39cc2da85bd0c7a18dca0081c9040a080c0fe86bf200a3f3c7d88fbd2012175c088485190860f941ef85bd0b6a18f431b919d03921b243618fef1cd23fb4102820303fa175c7e180571f6a044601c806128320442421c3df0b7a16d41d08fdd1fa620fe36486369043018412588432181207e1d183a11fba0f847f447eb8b7a16d431b47a587e25022374c6e91b121e2c7fa4799870605823c7c5bd0b8e1c6a3c5c59d0b2e44723c4c49713791dfe0ca8956887310e47eb47118aee15d44eb449f8e2226f424f89da8e23122c24a89ca8dd316842ca859b1b2e4472371d1ff01811b6626c83b485c317643c7411985c20462357c5af0b7219d2352c06725bd185602886148d0b1a748e391d32625186e2ea86268c2b00b409d81e50105169e14a86f889830d949ab447586be196c2af873e88df0d94a43443b886e50a2218c5d719cd0f262ec8110875f078c6c542b38baa078c90b419f8c8e4834338419b80724c52088c22703be4702056d333012f025c01392d106860d34056811108161e2a088c19f033604446fa419f815a025c01392d106860d3420892872c210446056819b1b92) (q (ReplayFast.packedGroup 6 0xe84adc81ab0efe0f7c08885bd074600642e385850e360df44fc8cb519621b0c20f94c903f2072419094cd12d6401c7f392ad1fe5170e24d81ab0efe16143d882a113ae27cc3c7870b1fe512962e184a5136e09dc47544a58b8619d43f584a5138519d624d801925a649ca252c7b10542124425289da8b87126c33a85c28ec71d8c39f4675874a0e84adc83650ae21ec4150801902aa4b4c25383a30742270c3618a7c8b871ec4150849b074a0e8447589bb0abe0d7cadc864d0e7e217c3f387b10542157c2bc888f02d2163224dc7b10542207c4d4881f0b7a16d433a863d0742126c2e19093074642c433a881f0b7a171c371820506423b0438e83e52cea001a371c3650d21170e2e185b50cf119d62e185b5118a1b8c33a48c58936207c08883a3074242c4869909321960f8c371942c8937231440f87b1054216f42da88d10c7a23c448485790b1220444099103220a4d443e088e30936237a478c7b10542207c2da85bd0c7a234447889d10af216244088813220644149a887c112ca126c4a148f18b6a207c2de863d0cc21ec415088d10af216244089103275a25dc465c321279d231637188c4903f23c440f87b10e9e170c2da86751195240e3d8874e91e323c448149bd8bae4ffa481c011003e02dc71048f1883a1b8a458c5791161207e3d8878905411b8e08885c30b6a19e4366459988460f1e1bb868d01760c120d5c54f0a9616f41e38599082e5a044de910f035516661e383430692170c2da86e311e210bc1e3854b0746006400883a5074211ac591859907be207a2ccc42f012e04441d085991bbe36746ed86a3044e240c25888ea8b33025c08883a30b322f7c6f68d9f0d4617e447345998bae025c7018da50d4e40e4113859897bf00642fe85d7012e1ac44738bdf258a07240f7960119e92f7e04b802f006e33d4ad28d429647025c08883a3074237ac7058da71bba380435581e30c0200e42ef83e3258923c6478854b229126f61a183490d920e42478c011003e02da40fc08b13fd1b8eb3f8672878f152c3d882a102220e8c1d283a1078e118c326881f1bf2379c3718d3308fa277c47885790abe0d7c421d4430b111b8e40f83c70746379c0888df90c020e846ec809700ae170c2da854b074a118c33986a1085e0d0c2de85c7003e1b8c9ab86c31bea56c4473481f8f620a8424b854b07420e941e384630c9a1ec415089df11e215e42af835f0e7e217c3f3858d02d218921e3c11107461ec415085c30b6a00441d0801f0cf202dc40f8deb1c1637746fb8d1d08e60f1a40fc011003e02dc04b83a1103e125c02b8dd91086346241fc097044e015a40fc9df137a198447847b18222170c2da83a3107e1d342ce85970b422c8c339881f118a44746f58e0b0f6237da591c363107e165c2ce874d0b8616d4905911d16070d3c581483f8ad620fa58ec3e707e63a9a4c3d68b1bce33f41f78dd6907f261c41f4b15abba015a0dfd1352791044608882a10ad62c5488e81bf13f206aa0dfc111054215ac1a18157012e0d3c0df8011003e1b0435c823b103e02da58ac1110b060a82507c563097e03ec9df49b5870205820d5c1ab141d261e1a48343072126060f081cb03c63a324b0d3072231224e04b823882232c7408889610aba224c4c0496182222c7433e8b15111a15e4aed82e90b1e26044b08811136a55bc8ae80b92b06261a58ec5c30b7a1a7c0df837d0222008c008801f06ca32d465886b9163202dca6b92bb0a8a152c2b78163021a09541534b1986fa16d401180110b8e27c4109823b06a252cca42819c91272c54088867d0af20dc43a4886d0fce51ec449855d0b112c56088878989421e224d4c4a1094e26a2588d63d057529f684d90b907ca3b22501d07120c20f8c834496186e20dd44b049b58cfa2044409910322ba1d243a1833706e226044ca89870846503c23f473ba70a1f02260c37505d1044639d842f037e1a842e185bd07460e941d089b50ae20444adc84650d72426c85c90d114fa17f42e988e700ae50fc0e492c5005e3b240fa869f20a20914b104111837e1cec2e185bd0d8212c434f811109822232088c1bf0d8216f42e1869f098206fc360867d1406157c1748371022225f2501c1111375239e2e9803903c64b1239dc3a50742121cadc81bf0c9a19bc35c8cb50e7622942af88e70e7d1cee0df86b9196a2154881867d0af21d241b8873a91cf0d641af88e6886f10dc21a8ef491974364462c8cb1406242432e89d0916322c446291ab11ad2c3e7e98ef31fd925ae386896a9607025c11d4a7d87460e8484d90b907c643424ffc3cb2c5527c604b834f068608ea4f3c8ad1126225ca56887693af12ac4eb4111874204447ee49c387460e844e18ebf07c6271e1f58ea893870e8c1d090870f4a42ba4dac3a507421afc35b95b89337042427c4971a3520e224abd36d102523462af855d13a1229624b89de8eff15c488e473b892e261a312c497112d0a864ff82a113ce1bb42b18b030c4a215442d91030fee446c26f89f10a7e4fb49a889708c4b1dfc4cd88a506fa27fc15089e70dda158c4fc85bd003200442e387c112ae3dfc88089710e3a2344044870d00fa3b7a150c9c313fe22941d283a12942255c377831306ba0a8442d87c10e7614dc2b2864d2702271cadc897109624fb429942a193fe1dfc4cd94a112ae) (ReplayFast.packedGroup 6 0x1c74a8885af0ce9013e03980751be63c8c0278e090a3649d2027c07300ea37cc30e804f06920d348cc83db05e101d6008807302ea045c6ea80971b5e1cdc1a7873506860d3403a8e090c22172c2f185e50bc2572470d85211c2208ec14c8227168901d66ea80971b5e045c68581e5005a0fac2ea80751aee18543b791890332061203ac07305d649d2039c2c71baa025c6d781171a1607940168349069a370c17782ed0efa37cc429879b23123e6470d81990a3e06148c585d51c11013e6ea80971b5e045c68581e5005a0d241a6804f058e01d41068dc305da04b40398df310a61e6c8c48f991c36462c0cc93bd1c1108362a7834900da01c40b2407586920d34177807105e1013e6ea80971b5e045c68581e50e6e1cd42a78553009e01d40388df31aee083470e8523059a14145758c4b036e14841f591ff0bca3822106c7351dc9013e0278e1d041a0b446f9420d809e38746e18dd5012e36bc08b8d0b03ca1cdc304820d0f3e4d0498f82451aee01ac69e824f2c8e385a106cdc30c12013c70e8dd5012e36bc08b8d0b03ca00b439a87cd041a386c7cc878d0d3a4d0498f8d7700d6147c69e8725049e184c70b420daa224a0418d84cf1bca128c704404f9b86013c6ea80971b5e045c68581e5005a1cdc902879b0f3e46243ec8f991c361c4403580731a7a37cc312884f1b4616f470b8dff041a1afc90347119baa025c6d781171a1607940168dc3009e48143cd91891f32386c3cf87711aee18543128df300de1a560648d3c8c4b4a0429041179baa025c6d7834f0a9e0d241a6855303be045c031806700d2019469e825d1b8637cc6bb82ed04920b243128e1d0a4614145d941179baa045c3888695012e36bc0ef83430a960d342a986e91c360af43b692a103fa4b7c57084f923b91db639a8349069a0bbc176860d2ca11ba604b873506860d343744711812e36bc39a82950532540470d4695822e025c1a18735069a1a54374c5e31622540234ac31b1c3a37543948e1a822f37540cc81168ceb48cc27882ba8333025c6d7829505320a5c70d92eb1ab5045e7048199022e37cc2fe80971b5e17546ea81df0cea49946f2803907c606143ca91890f9a20a40cd91cb0c4e1f2c267842f0d424a4470846759c1237543968e1a8c4b025c39a8ac32a9653f22e3c03d237d16f61a4834d0e020bbc8e145938392025c6d781e10396342c3528dc28483379470880971b5e0d3c2aa83430a963494120846b0456566228ac56b0a2a0582253c4970b250e9e1a5834105750e8e74b8e9b07ce3a62150c2a114160c3450342a186260c5c56a4111822239ac0ea8fb6822307bc0eb8e60804f129c2c8401f8e1600662be84bf0ab6162440891030ff61d1c3a18507066e1db2008c11105420044013878b0d29004608882a10ad6007c2de85c7074e160c88e89a5002214ac29489f9131e1c6c8f5899480230444150801f0032004404583a312f90e9e08882a10ad6006400881670b060dc488e88ad0686055407c83a70116223c1d1c3a30b422b621d3c111054214ac294889b113e0e8637685630fe504464fc801f022219d44d2855f2906204c88287c11272161c3a983a129e6263a1d0c3a1074e15bc4cd41118cea57cc37481112c1627b2088c81122060444403827504da09e44848625125d1ba633a95f3115a0c5c452859129420dc40888811103a440c3b493ad071209d4136827906aa237c48689332b2e22da33ac01f11191896acb88d68b870d54185838887470e8c1d08986804f04441d180270dd2361c6c7847313bd16d60f2925c893f1bb43f943958b0615ac2d140238a8a530a00fc01f0f620a8424f816921ee1ec41508023114e044444b84bb0e9e0e5224fc023003e1ec415090f7093e0e9625d874f1fe9070e1bd9144835715e44d940238f620a840118579038606ac00f836306f20e341908f7f05f2249c468858f102620548828787074a4fb43d8801f06c614bc2b7815501f216d43e09215115916d690a8880874b235c3e088b68387006400881ab003e0d8c1bc838d064202247bf957f0f620a849f689270e22234429980230b12204440a91030eca070c3638b1902d2170a0e1c0110b6a067417c801f06c616f41d180190742107c02b86210d861ccc58c8675038657720d5c7b10542007c49388d1035622b44bb81690cbd06ae3d882a1004615e400f892711a206ac0b48887056326b49d641ab8f620a8400f892711a215e4011858f1026441440891030f82007c3d882a1022216f49d6896712664dcc489837d04264404a6f4023803e1ec415090f70f11007e3d882a10c4a06acae78365074a121c2de80230022007c29a8419082e12c405b94d713ce15e495d85450b1203e408688150f0e0df40b094c3021e55c491282f9056222c49988147130207bc0ea90128eff1d3c65a41ab835615bc1b2801f29ad19d645b86ef11ad18964818cb4835732d41d287b1035612c43a741ab8ade06ac88e87b10b0a14ca252d1a32795126e2af873a874b126c25288770cea1ec415083a5074224242af85792b7219342c6865f1026238c88287c1239a237c37086ed050e0c7491088f4894b126c25287b105420e941d085790cea1894456855f06be56e432688428ceb1ec40b482a08b87225c9b9887a894b126c1d283a1094a15c423244a5894a09dc2e1849b074a))) (q (ReplayFast.packedGroup 6 0x72c08b807505a604b66ca80e31bf901d60e58d7100ea35ba08bcac31562092c08b4073809e01ccb40812d0c7e1a8435e86c32496025c17582f11b32075467a42f18396078467b42eb812e0d3c1a1823b0692097c1759687158e2c041788ab4825b0044b408073012e1cdc1a7873506860d240e48205025a1a8435e86c30c5618c412f823b0b960bacb4389ab11d22464178c68d022d0bae67f8cf71a0a2084681412d840a5a04039834f06921c4c12f812d2d0e33fc67b967b1a0904b61a7834904be04b416dd65b1a0906660cc868d0d022faa0cccbdb0d063342096d67d2caa2f2a08bc0971b52089c7054073ad02361c6f380731b6a025c6cf834f06860d2431f86bd0d86072c12f8ded047637ac03ac24b044e2ab2039c20501be33f202fc2e707b9013e03a8e09009e045c02f8593039201cc04b8daf0a96154c0e58dc30c22066492b84f90a61045e02f81c900ea382404b8daf1ee218440e58dc280bf017c03a8e0900e637cc02781170c1a35146e18609025a0baa08bc05f00ea38240398df3009e153c2a98e1d0c0a045c0cc85231b8604b416d882d1a160fa46ff92b701aa3492096c0731be6018402f80751c12013c04b8daf040a342c290802d07d217949438dff07ae356c6928225025a1e3434e81a721820914a178e16825b025c6d78735283605fc2d38e1a822f387402f80751c1201cc6f9804f025a35dc08b81fb040a370c6858521249e4c2c6ad4117809e01cc6f980751c12017c08b8e1d025a0d241a6870d15d60bdc30882eb9ee20b6a096c0751c1201cc6f9804f0e46370c38688530f36462402f80751c1201cc6f9804f025a0b6e9258520825b025c0968dae822f01d470484fb022e258a096d2dd2616386ca0d8d5a822f1cd4306871a80bf017c27d81171b86514c4b1411780ea382402f81171c2e182c27d8735072d045e08b867d03420d3c1a4825f2ce1045e008867d034201d470480731be61cdc1a787350692097c1258f7b12321a047e48bce80bf01d470480731be6013c08b812d1c2e180402f87db0fa206649738dc2859f1a3458041998a9e154c167405fa3ee0f346e1805f0e4635da096c011022e01d470480731be6013c04b8daf0e6e1cd42a785530c1604b445f8b0b24ae172c70d85cd0bca37940cc87d323ee370c167c7231a8a148a0ccc03922ae46240cd86f5030904b6305873703f608146e18d0b0c1201848fb87db0fa2069c12280e10d2e1afc6ff411780ea38240398df3009e2c140fd82051b86342c304806123ee1f6c3e881a72182385c070826f1bfe1afc657407580e637cc04b8daf0baa1884027834f0e6a0d0c03a81171a8a370c0968d0b059e0f8c1f38de51bfe4994a028e1b1c2208ec358822705b644dc16388530f3646240cc81811ab61bbc37984ef17290b6e04b8daf1c22089c1a783430476370c1a48e1704be1b2c1258b3c859f013c08b8d451b8601d404b8daf0baa01cc6f9838f0c26505470b412d809e045c6a28dc300ea01cc6f985fd012e36bc2a78349005a0fac1c785af0c26385c096941109f61c7c1738160825b025c6d787370fa61f648c4882f1032186c10e86a10d4619cc708411780ea01cc6f985fd012e36bc70e81171a1600b41f5812d1aee208c3e987d9231220bc40c82770c3504b60398df3022e342c1f58e1d00ea04b46e182cf058e24aa167c0731be60fac04b8daf005a17f42ea82cf12561c3c16d94112392470216dc21d0c425a441f580971b5e00b42fe85d5073605bc387870728221f4c3ec9189254a20bc0c286550c360a5470886a122d10b3e3868c5085871c345ab412d80e637cc02782e300220fac2fe80971b5e188439a812d0c365a4435586b11c2e0b6c708412d87d6025c6d780d51a4a00b42fe8829104e46248e388192822087411384fb01c23844a5f93c308b237fa08bce1d00ea013c08b812d048307e4048412d80e637cc6e1806100ca01d42fe80971b5e175439b834f068604b417a8e17058637941758dff21de349411c824128520b3c35d842f0f1a1abca0942c38c420bc2096c0731be618841f182f11bc9045e70e80731be6025c6d7834f0686153c1a4834d0aa635dc2918505022e370c17b882505a60f8c1f38de51bfe501411d8e11044e2d6a08bc0731be6013c0fc8067160a023c1f180411bc901d604b81e31b5d01ce04b8daf022e01d470481d100e501d608b85931ab6072403a8e1d012e36bc1a183490a960d342a9860f24ae386c161829d1ee2379427c84d924aa1c3471b8bf6822f004403a8e1d009e1cdc39a8349069a045c0968e090c1e49542f292871ee235dc20285cb1ab608146e182f71a160b4c099888285e34994b48412d8a9e0d2409681608333025c6d780350e6a0614a0d82952462386a096c11700ea387428e92dd2d19045e08b812d0f4235da096c54f069253da08bc1171a1603846ff4117825a045c0cc8e0885d7025c6d7854f06921ad421d8d25041b47f40b1419980d2025c6d781c521de385c8dc8d24825b37940968e0907e2342c03490ef1a4a03646cb412d9bca045c68583ef1bfe100434a41178c1e379402780971b5e0d0c2a5834d0aa601a410292df24ae356c1618e1b09f2515a03ac54f06921df40b04073a4ce370a027c04f1baa01cc18d8e1d0e521ba470d40739baa025c39a8343069a382439692751c36) (q (ReplayFast.packedGroup 6 0xd0c11d82f705850b6e93382411a8a0e5c06e804f01ae0b6c27d85a10a650b6e02780d704820b6c6a2809728be35ec6ca8d870d4217ec30d927128210e5e1f583cb1be20afc42042f187960afc97942db812e078c0f78cf4857f1cd42f791f885732ec4b2c419fa3ca37d468083e91bd1045e0f181cb1b71035e06b854f0692045c0328ae6822f045c06b80410115035e08b82a900e6013c04b82bf05e2035c0cf8057204636946d38cf51b3e0fcc5bc85cf03de485c55a86cd104e082c8e3847105b634a20cfc097033e47940f185d5156a082c15c8829104e46248e38819000200b467f8cfd1dae448492f8d048573078c15c8df71bce1ac418dc5fd0c350ae60f186b50566186c3848d451be1035e17882a90e6e17ac12c86730cf21ae406b8df50572340206bc01101ae1a8404b873523ca078c4748ab516e6199c10585f70362186c59a88290d1a46249958d1e81af025c06b42f1812e0bc412c831b01af015c67a80d71a1d0c6e11288cd1a310bc617580e105ed0b6e39b861704b61a7a15fc11700e6013c15f82db05e20bde04b8cf5044e340a178c04f00e6045c15f82db01c20bae41f8df685b70f0c04b819f05d6015c67f81e3005a0b6c40c42eb833e025c15482bf01c233d40f186b505d606a43668abd24ce082a175c19f012e0aa40708cf503c6499c6768097069e0d24105825d286233da03ac09705d601d46d342eb844e089468e42db8f1a1a741758db702ea150c2f782da85d7014c6b442bf8552025c39b87350bd6096433986790d72572c105819f057e33fc06a8d18857f0d3c1a4825f05d6075c15f42eb812e33dc6cc8dbd2bae344215fc097057e0bac67a80d51a1d0bae11288cc857f2ad455683f3049634120cfc19f1be90aa604b834f068608e412c8b02833f03846804191869e0d240d4825f0c3a216208bc073022e37d40718d8a822f045c02780970e6e064402b8dd90072177c0f1819f1bf217e435582a9057e4bfc4738829085e455c8c48679033606142f484cf195637ea15fc09700ae078c0cf8df9055237645d883f119fe01a415f932b21de346215fc09700ae177c01c87370e6a1e543e682bf1bf617a437b8679099e2302154c09700ae078c6ec8039069e0d0c10e82391032462441492ff17620fc467f803b041b01a4045419f9bb2025c02b87370d72083467f83f1033e087433b8c152aba10bc1228dfb20721f1434e846d0551067e1f886b9012e015c01c8737228e2064217878d033e19c434e82450bd211b416dcdfb05531c9c16d420d8552025c1a785550686152c1754191822e013c04b834f0aaa0d0c2a5864f0322083435c82a905d71194a0f42a9a1de018c395420d841a038c6c7420d812e0d3c2aa83430a9e0d242a5820d05d607240eb8d990552119411c816128060b8caa842eb8bf21ad404b928b1a1e0aa601d854f0692383c0b1420d8bf20fb435a87370a9e0d240f1843b11ce186c21788292312514410e86790bd208342e98039231206148ab819b0de63482123c2471a0906460278073022e193c1f686b50e6e0644070824723aa3412123c09719ea078c01c85d30e6e17e497f88e7105210bc8ab9189033651440c2821d0cf217a43798d068323025c105819101c233da0c8c3ed0d6a0d3c1a481d716121ae412f8ac70496194a08bc6e50a9615542318073012e045c12385f503220aa417580571bf604b415f8bb085d7004415486b1012e1cdc39a843507da327c09689a70d9a36ac2e586130e4e36b2154c011012e0d3c1a1823b0e6e1cd46d28df5044e10d43598b71170623b41f086cd281a172a0c8c0110a9615542318097069e0d0c11d87370e6a17dc2e581911b4a37d4113843511d906460ba85fb0bfe06446db8435134d091e03981170a9615542318097069e0d0c11d82a9048e17ec2ff819105b610d45b882271b5a35146cc42db9bfa35146db419187da06445d842a9812e0d3c1a1823b00e6153c1a48da51bea089c21a86b316e22e0c1f086cd055237a2123c5d70a9615542318097069e0d0c11d86b105b60f8c1f68bb107e2015c41f8cff0072078c40c80690f1a1e4434e8837048e10fc68c9259007634cc047814d03f236da123c83f156e4acc0fc8247029a36da16dc6b10bae025c0968057086a2dc413880970c4e4b14414803722ae350c1d682b5099e1bea096c6b10bae00e411393f8822f025c6fb8da71c021ad401c85df03c60fb408b812d205e20a48ab918903360614267945a825b17ec2ff80071a8a36ea08bc0111c02025c39b87350bea383408b85f70bfe172c0ba8dba822f025c6d385df007240bc41491572312066c379818480e7153c1a480730e46058203ac2291a1d01ce0278737069e0d24039811700ea10040ee41178c1e06a435e91bc80eb0d3c1a48f1700ea081412f834d0692495417b8117025a36dc0718d7c825b0bac16d812c85d749546af80e31ad50b6e0b782db0c0e01740e482d326261f441258911121e55d438185cd0c6216b433f8bb6822f0d341a482f7012e36a402b8d991b5a358412586ad05a6243c5db86312ae901d678b834d0692495417b860f012e0d3c1a183fb284a495c31e94df0476173403a8da91b32369c6d68d611b3a36ac12586030c8a01741cc940680eb152c2aa8463069a0d2417b80751b6e37046dd8db3044e10d43868b5880eb) (ReplayFast.packedGroup 6 0x92110d1770b7210b20eec5ff0c35035e3a7822080e701a41d9405f925209f448a404f809e017c03980d703ba35cc15c901105720d241a682ed05a20b8c15f82f11bfa0fb46f142f185e20fb4b2642f1857e590a171c2b906920d3417682d12c690b6e27791948573025c1a6834323ca188415c92650e6a0d24104838d105a1d4c17696350e3a1c7c2d7852523ad0b3e2af85790ec5035e06b81dd859e07749fa803b1c1d035e027805f00e60d0c1a482db1ace188493382b90082035a16dc07324ce479402785a100be18b2167c0730c42017c04b8211298a0d0c1a4838d15e2283418b81671afd0b2e2b193be855300b40288082853703ac01e8efa83d707ac14d8b470cb22d4214dc6610cb630720f5cc1f16a6197461c407380e6017c02780970e6e0d3c2aa87350686152c15482cb2a025a0441586c304760b6c0f582cf05c60a6c943846305e2015c6e482991bf50bc6178839707de371414c8de0872f2c2c55a86ef044e3832178c0971b3a369c1f7843515fd0b8e04b834f068608ec56b8aaf05d60fbc1f482e3044e36741fd8d9e85c737741fd8dea85b70044ad78fc8859f07ac04b8cf919ea0bdca108d0683d7025c0f58cf903be33d20f5c09703c207ac6cd42cb812e0d0c1a682ca855301cc02f809706860d3415482cb8dd20af2154c011009e017c03982a906920d0c1c687370aaa1cd42a583dd00ca5a043a887530d860b3c23182cb05c6172c31882da85c7152c1a180650c560b6e96f8154859f004403287370e6a1794020882d07824a8431585250eda4d742e542cb812e0d3c1a1823b1276250446e894509120baa154c34906860e3404b834f0aaa1cd42a582952a020a6c94396810ea21b0c11d84631e364b4c14dc0970552366c6d5829b1a850aa68f08299053a351a120c5e10321067e03381fd25bd0646361867280e7017c0278cf10322025c0398209007a035e033808a80e7064404b8da51b96077c2a7834901ae376c039824115ae0a5c0cf8d508483064404b83430a9e0d241a682bb033f57f40b040d7812e36946e581df06860d340cf95e701ad067e04b8da505320a5c70284f71aa101ce039834306920ea46b382b880e7064404b8da51b96077c1a18349069a067c03982971aa257f46b692671b160e346dc82ed2a89067e034809706860d3496f82ba80e7025c6d28dcb03be1cd41a4834d24ce01cc6dc8dcb06920d3470382ef15a5064604b8da51b96077c1a1834d1a0208440168241057a381414c8f9915ae1e3434e819101ae499c4ff40d7812e36941548aaf044e089406b41919a02025c6d28dcb03be1cdc6dc8053240a43047038e030322184c6f4819f26821b049004241812e08446808da51b96077c16782cb1bea09049338db9032216f470342cf812e36941088dcb03be0d0c1a482db1b160e341c38af085970d241a682cb24ce064417742cb812e08446e59155032236e470382cb059d0b6e15f89fe859f025c1088da51b96077c1a783490342517c3608e0304be4c5a120c3ef057e376a0c8c73506920d34039c77d0c320bb438e405f80e6017c0c88de9123634041208063012e369404890ef011607240fc8d1b001601046dc82251bb6182403092a88323017c039891b1a020644120cd35019a362a0c8c19105c5035e68d82591c01017e06b8073009e025c120805f00ee082c16d82cf0d821d3c3d384b8859f091c1a7834904be2b1c1cb82cf1b790b6e03b83eb07e2517c36086c715020d3c1a4825f048e3c5c17882db1b810bc6178839784965a12178c097069e0d0c11d8aad01ba35ec1138d8c80bf017c027807301ae090427e82f1069e0d2412f8247012e0d0c67b820b1a0a1aac1258acf0d8e08ec17b8aac85e301a41a1854b2c6d0b8e03492e48587115c90e405f809e035c2028241048e0d3c1a482c305c60bc412f805f1a1237046ca8e150796092c2d086ab167605b43d1438f89de0552178c6c128bd0b8e6f8805f80be1c7c2a783490b150b0e02780d705861014120963f048e025c1a7834905e20b8c1c78d9f0baa0e5ca2f86c10d8e097c6f68deb0c8a092c46d870d0e061c5a1cbc0971b3e089c1128deb1a2e1b1cab5438f8e02035c027854f0aa60e5c1c744058686562c58143cb8a9e154c1cbd45f0b421b1c29980750a460194877438f87c6013c06b824105c6091c311872728be16843608753070a1e8c70982bf1bbd0b8e6da83e305b736cc15f8d4a8587090412380d7009e153c1a482c305b60e3c1718d7d02c201948779652871f153c1a48d8702c2019487780d91a2d0b8e3868241048e24aa16dccf719fa1c2c386902a8587091c04b82c319ee33d46848cfd0baa0e3ca0a965e8587091c04b82c305c60b6c2ea85d30b9e3674a028da685c7025c39a854f069236640b0806505ce43bc89b8d11237236f216dc0970aaa153c2a5855305b645c41c794150c2636a216dc7350a9e0d2416d816100ca0b9c87791371a2e46e46f642db8a9e0d241c794150c2605840b1806521de022c68f800b25564c9a161c0970e6e0d3c2aa83430a9e0d242a58dc11b5a37c403085d502c20bd40328e1521de022c360913b04720104aa784b8848f025c0f181d71b3109066a2824124ce0b6c68482f11a8a342404b8cf50a9e0d240b0816305c64a9c68286ab237233ac161824704b233ea161c097069e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25ca15ec711032216dc2e486f9048e0d0c1c882bb0e9e1a8427886ef071a0af42af835f0e4a013c2aa854b02e615e431c86730e12369a339c6ef06be1c9402785550a9619cc384c66112821ace25894b68ce71bbc0ba873f1b7621540e59103034a4d4419089308c7305d40bb864d0d721cfc12f88551216440c2939547129913c602783df0b8a05d40b98dab1b7e08941138d211c1a56cc120842f08be38146f082eb8bfe239a15ec5b70b921be42df817312a61db46d5817d119e0c8438e896d0e1a386215dc71106860e4412381910b6e1c442e2874d009e19cc1ef82bd0f420aec3d38a010d660baa15ec5b70b921be470682770ef90aee2db85c90df205cc32d877d044e36aa123c1910b6e172438886f90b8a2414384804f1c360f7c123874d0ce6240470686590d6623b43d38dfa848f05cc0c885b70b921c4437c87091b5605d46df81cb115e241470d804f11ba23ec3a7855f0af218d43e0958510aa0c84881935111c10646880871106860e3415d831d048e1c442e485bf0e3a16dc31c817502e606446e181cb1b5d06462e285b702ea05dc0b986bd0322097c15e8da91b3236b4125870d121d0af60ba81cb1b8236ec386822711c1091e18e824685770af415d8710857b0c8cac242bb822e3dfc1a1817902e6091c15e82bb09e245ba123c2f929421ec208bc17502e6091c08b8da48f63235446488af11720d7ca5e47a18f42280432e89cc8f43198432d89c88f2708a41138efc8e53089c81e47258e521bbc392478f83ae39f23aac75512a11e2e1f692c48f1305dc0bc836306a11df64ac86ef14011db64a986ef13f51d560f081cb1d211cae1a181548e27160c00b801d221a05841c180c08e0f0dac05b46d58b8a16dc87b836b0ce257422eec27504fa2402177c37105db4df40e6d1130b8505fe2b0842321d9053e0b380898bba02240bc817505de4fb436a40898112053c37085dd02e60de4af081cc8113053c2ee817f02e60a5404487130e5605d4007802102f2149c0868707067a0bbc28f82ec8e5717740bc81750e551c4e77582991ddd0226044800f002e022a044c0890bba56ba383c00f003a4ad405b42979e2a03447da414f829e16dc2e489d4829f17740bf800f02ee005c0bc8173003a3bdc7e58d911f5a1c4c2a9838106a2053c7a88297039b073446e45dd811207240bf85b70b920b1c18f83210e0e177437c93ed070205cc7d6800f003a05dc6c8817906a2053c7a88035016e1d54ada95b68eab05d47dc81731f5a10bc2e285bf0b6e05dc00b825f22ca3f94429879b22ae462445e900108be116433986b71fb23fc48da8ffa8bbb022418f83210e1217740e640ff81d21e4c8ad80fe8bbb0c842ee47078b6e172437c8ef70e0e1c2646e86ef12091c1e2db85c90df23bdc0e685dd8dde09d44d044f590fa1bbc45441cd84ea24d2044c17f09ea0734457808904f223920e6c8af039a1c1c4578175002e05cca648f9e89eb09c427a93cf2b8107360ba81731dd63bb40e68eee89eb09c4ae080898b6e05d40078177002e17240bc817306f20d9418e8351011235ec6be8cf30df2073c6c881a5916a1bbc46a417f834a05fc05380a509ea0cf4134946b123913d60d2817f0bba13d42a587108bbb02948a484f584ea07761348914834b0dfc0bf817502ee05cc3aa825f2b261aec06d942682ff1c24457817f063e0c8446e88e527da278c47b417f8702069446c817509ea3ecc0b98fa10e1222bc2db8179058e0bbc176817f0f1a462434e882910a63f043be81dd04de24020eec3df0d4218d40ee8fc482ff00c40bf91c1052a17749198fca834b05cc27a8fa102ea3ecc38488af0b8a16dc0bc82c7048a0dfc91582ef034a1e6c8c481831f8e1db433941a590a606947e085ff01aa1df47e284091cc51db60ba81772b0a1adc12f472b87021b5417744f58e5621d417c80a50b6e17240bc81730ec60c4c46e836105760af427a81568ec721d418b88e48e571cac0b98755845208947d5472b8e5603540b982251cbd1cae2e285b7001e005c04580890ce60be431a95848e53256c37989e88e4b1bb44a3471386f21c461b2912c8e1309c405281c902ea003c0bb801702e63ea4135827b11b224041c0825f01121afc710470782ea05cc7d081cb1f651236246938c8dd3578c70f8e3301aa3b9a372c4ab092e2a521d9c2632aa60fea1a7c097069e2c0c11c86b907651a8e1c1922c890b15ec24983c509091a5e25d87551fe91a561c1862a8cff02949bb4679a6fa45449e5464f86ca15ac213864f02a919d605787b502a1199e0b19529079519562ba85ca8ca7006c00a85528c9f58142fd948c8c77052ca7783888c5b160c3e1462b8b0648b400881608c4b0dc4a3b4623805a073c02994392625184e0ea90c08c0301b499e45fb8132010c00845eb82c60cf40ab419b806a455c8c4944d03350aa609982a88bd301bc8bc40cf819e3cf22e5c55b0b1916f61ac9367222624fa2d6c5e10c75169e324809d08590046008910688df004423745938022459a2c5c0112ba9154e00895ba8a870044a8b4521802253aa27ec0112a05119600894c688c70044a6e440580224d821fdc01129e90f76008928287970044a4343b380224e2a1cbc01127750d36008945c85e300449f942e38022199a168c01122d50afe0089208857300442e540258022) (ReplayFast.packedGroup 6 0xa6c7f9841b0786072c0bf827f1f9a0814048438f81c23fcc1c7842581aa3be21c7c02d022a072c95b8fdb0bbe0e3c3c687c5117a470481c8007043a10bc1d6438f8c12018434e90c1034e401c122942e822b3ff4212838f1ce2038406a81151fe50e3e7fe85d5084a505430481cb1b260a6c7f9838f26561e243c687950d621a748e387cd000e445c41891f7280a15ec7ed942928ca10f4219848d097e1eca212cffd0c12072c1ef83eb07ce0f8c7388ff31fb60e3c020808b2656018c3c68f1f0d3a05321c7cffd1df204541ef83eb07c639c47ed803b08ae022c842932d0ade0dac1c741159df2175430480610396364c2128e71005a12b434e884508da3c7c1228099018201ac7bb8685022a020a256c02d0baa1e3441391c104ee189a212c5d50c12072c20a878d0f8a209c31386a10d62001ca028fdb00725144a328185043a133c3798e7b2015105634e9311222e3c7a14dc6090396407478f84151ffa175490b829b104e4c4477c44158396407478f8063084a3be401d93110f1a1f1495f8fdb082a096495c8007040a176445e82271f9a00d40c08f53053213dc805442583964ab4803860900c205ec052843b044a3f6c20a8425095a1e3434e81a7048a508c11e8b790d7a403a256c0310c1622f4872800720161adc88744258c120a6c7fe860b039610ec7ed85e5118d0a6e35a878884ff09fc7a993250f1a1e548e387cd23ee519427d84cf0a6109fe304806105361e6c3e9931304fe47da10fd2e3237e05fe7f3924b1eee177c0e58d931f9a206c81682c90f3640ac8ab918909fe140ca32903910e2087c247817e875b1b1433b41978e5a3f32001c4350c8a1aa42fc83ed0ba60e6423981972c1e49ac81c83ad0fa6000c01b8faf084a3d4c997900a832f11cc32287c50f9220ec41b87f10d1e198c0cb84ac8fa310743e5c0e11ce11ed62af86ef109a1f023d8c3bf0782114c22384e50aad1e9e0068009025d1e9601f91928f13078c97a4763847a4b44233473f8afa57aa388c579276d1b6601b86d88e13173cb2046b387da1e92352c2fd2be91a2604b926c8ca7025c86b461380a6184a2eec00d0ca5067e20e819e8b8b07e4352447187ce11c22d3c09725f9162e22885a6838b100c0e241158396045227ac2ff26bd127ea94911e85bb0dfc16e4391a97e4f0a1a7d5ad292d0a5e1b4858a846f5284ade419183222bec13a8abc832309f413b8ab282f3084cad3408992e2163202fc19100be022411b836b001e00840bc829710f205a4491874d196905e60bc891502ce21e20bcc5b70b9222842b581790df20d3c4d089350dde0e421a7c5b70b921be40b384f5072105e6450800f004205e406e83830b064454027834f0d110e461c1800f004244b41a78e1a852f4d5c1bd834f0e1108de36a80888323017c0448237048a17142df8175002e0074060869f032108de1368237052e05d40b9826b134222ec1b590f72ba225fc361856504160ddc3a989a1001e005c24f808a852f091413686b2846f0d8cae886d501c60df40ba871107221ae43638df9049636da02fc0890ec608dc02f419183223d24124905a846f0d8cae8864d02ee05cc11c80a5016a08dc14b892d121624741ae85650e7e21743f293c5123d0a5e14b83790b8a16dc2ee8670852f17142db86710c9a0a5c496890b123a243c1ae85650e7e21548818cb50e9a4eb449142378b8a16dc1b195d102ee05cc11c80b50ce23dfc11b829786fa177211bc90f0b7e172438e870d06fa3654388405f81121e9c3b18089046e0a5c1b6805f02e619340ba800f002e19bc136892d123a0d642b2873f04f22184459876907120be410395850c6a022a14bc64d00be19bc14b836b0bb90a5e0bc8177123a0a5c1b5835080bf09b402f4297809e0dc4136892d06b2159413c873f1166218431a87692b46561211bc763011217142db89150f6208dc4d080b512fe19c414b85dda25a05d46be8d9704961ae42ee4297801e005c444891504d622ec3c4808b0aca00741b680c1052d127e2b5852b02aa14a44c580f9093e264214bc1750f6a265c25a82970492092c79086b91e391ed625082e9049609340c886c71e4d1ec6044817702e608e41b580888f4f0dacae847a186d608e23c4c17502e6082c31a86c50d8625e403f849d1d911d8e04485c50b7e16dc0ba81770b9205e40b9836b2ba208e405a86710706097c1ee86b91b2d053ea8787ba8113022403a88e502ce21d2044c763011201d447288750f12053c470478980ea0b1c193878911b20b1c2e285bf02ea172438e870d1f76092c34f90068f130b1c2df800f02ee005c2e4801d0e3a1c341c18d950a4102262df85c901121c74a8388e08ec701d43b1477d80ba430480392631ff11db617d828317dd1c261bd87888d672454137899c8ce7037476f42b5856a0c9a31cd3af0f7117760bb81791b1e0d422aac5630dda57c2278d1512ae50bb611482271dd50af617683352b190aee141958c848f44149ee4241a20615e43a441a58bba267413b88e4832309341258f2880eb0df403a411789ca117203ac5b7001e172400e87110a960d0c2aa81910df2091c15d83910e9e013c35084f10e4a045c03a86b3016d045e0c88711057a256c2db85c90df2091c1a1839105761d3c35084f10e4a013c1c682f90b8a090408b81a50a4e0c8445489f52bea)) (q (ReplayFast.packedGroup 6 0x7640398fdb1b2a206c9a08f77048a076c3ed877300563d4c02480eb267e402c2ed9295099e043415582b7071e01ac0ad41db82fe3eec0ec9341048a206c8fb883103b6001ca1194ce83b715ec0398fdb005e364c2eb9603239612fc3ff419f83b605fe0398fdb02fe07f4738819f03bf0f941f782ed1fcd067e0cf8f5302fe07dc7d781fd1ce207ec7e6817501aa3be40f0876f2312077c0e541e1819218540f341df80e63f6c0bf81f71f5e07f473880d51df200bc0fd8fcd03920f24a288007043a11641d6419f80e63f6c0bf81fd1ce207ec7e681f71f5e07240f287950ee2032478f802b1fce10040e5402b87ca00aa0bfc29b1f5e08940ef819f1ce201cc7ed817f1ea600dc06481e11e3e10047f383e500aa0b842da92ed000e3f3480586c509950a6e0cf8e7101aa032477c8f1f008a01b432941e583ca4c92112c19f0395077e0cf8e7102fe3d4c0a081331f9a1c8c7bb419f833e3be40ef80c31e3d077e0cf8ef900e63f6c2d38faf0bbe18440bf8f531eae401c06d8ff3083616b4003843f108e20e43e692570db2402a0cfc067033e106ca1a419f8076019c7f9819f259a3f9a0cfc067083a588c2d38faf02fe3d4c3088fcd033e107492b900a833f01cc7ed83e103be4bb20bfc17f033e39c20bfc27f0b4a1b24807407380e605fc9438ffc8407080c0f8417f82fe08942098e70844b089414d8ffc844b05fc205827e83e304547d741e79eee17ec78f417f80e613dc805872d00e605fc7d784ef25b105fe7e6817f00e613dc80585d10096079c0f881151f7607e4738802d09de1d7c9d3842f000e22f435882270f22462441b88290cca16ac31341f183ce076c0fc82251ce1079e0f38e71022a3eec0f8822587d610320f8c17f00e613dc80584ef1a91079e03985c503b704547dd417f80e607240bf8fcd03b63ebc0f481d11ce217147dd41db8be642020bfc1c903e2079c0ed8e711f5e1e947dd40ada4ce3eea046c1c9011d01ce0398faf02fe104c0568f1f00c6013404682251ffa05fc932900b00e63ebc0ff819682b703040ad95d8839709fc738417f9ce201cc7d780e101aa3fcc99b8ef880e702b478f82251ffa3d4c01a81e300e60aa4003817f1052462499588191df20874023845f243905fe73881151f763ff40f181cb1fce05fc06a86ab1df2401c04c8600839704547dd8ffd03c618740e584090c3a096c323869e855339c408a8fbb1ffa078c01a817b0d6222f43ca91890ee220a40bf8fe70c3a072c30d82a90bf23ddc8038f57282e4a9a0e5c3df058905fe1f5831a80e704547dd8ffd03c601040bf9189105201cc00386b107fa3f9c2fe81cb0c363f341ef81f92a290ff603692f080e704547dd81e30baa50147f992171fce1874039417f83c64cac40c88bd1df20874003845f24b102b61128ffd015a3ebc2ea81e302fe032473883fd081e3f9c7f9847124e2485a204d0070bf21aac30d417f815a3ebc1128ffd1ea600d420481151f76030c77c817f081b499c7f3417f808204547dd81e304b2001c45e878d238e11c47f983d72c4a17bc0bf40ad8be601341128ffd019239c420681f500ce02b447f8fe70c2e016c803847d2c320f7c89080c30faa3be441e943f2916001a206c0c91ce217cc1128ffd1f76445c3cf87d908223f9c2388ff3081e0f5c206441187fa10447e6822503963ff2208c1ff269910260648e70844b089478f84091fe64adc206c0c31df1102611280d11e3d08961128063081908961128faf0812080c206ce7105370a6c13f4409844a3ebc02684110d1246347f392fb086610347f992b72a2a102477c44338c163dc2206cfbb200e10341c19144881b092c2398bcb07d2023c7384225822a3eec1128ff3256e103477c80d51ce207f40209514881303547384225822a3eec95087ca843f03a407e417f82fe3f320e5d26502ff1cb4805411583963f6c0bf8e71022a3f9c02083fd0419072e0e582251fe5072e2198f1f02fe39c408a8fe70396087c80381a907be102421d8ffd1df217fc35a91fc843f10cc78f817f1ce204547f381cb0c061ab421e843b1df200ec8fe8ffd0812087a21ec1151fce05fc738806907be0fb48c18ffc844b10cc78f803902fe39c408a8fe7039610040e28ffd044a20643c6869d0efa090e1218f76844b08741138225000e3be422c9258886704547f3817f1ce201a40618ef900760344aca8ff287ef071480342ed9fe610041c7417f82fe0bb47fe417f87ee3f6c2ef8053022a3f9c2ff83f1025a05fc17a80e1000e091480394451fe50fde02981151fce072c1768ffd0bfe10cc8609117200e3c7c0d483f704fd10ce016879b0d3a4624256932b117a0f7c77c8259000d0e3e0648f1e85db04547f380c91e3e100413fc0e11fe505fe0e585ff07e211b434e84ac822b04540bf827f1ce20fa41f28ff31fb60a6e95b842484ff05fc1ef81150c1201840e5827f1fb600e42ef83e11fe6492c7e6829b0f36462499388bd28a23e6477c8007043a402c36284590d5e443a14dc1a7029a4c7c1228f1f1eee018c51a91be84ff04542f2817f07be01041e084cf039646fc9259265250e3ddc7e6900b1ea600d4074813501f905fe08a860900c2072c0bd838f1ce20a6c7f9841b02fe3f6ca0292b7000e08f477c82ed03061e3434e90c1034e401c13786bf16f105fe08a838f1ce2) (q (ReplayFast.packedGroup 6 0x3f9c03483df01ed000e0158ffd00e63f6c00083f11ce20fb47f983e31fce071480383df00d2000c3cd8835201e562c003884721de3be2001c02b1ffa01cc7ed800107e239c41f68ff307c63f9c0018faf007e071403483df006614747bb877d26523eea019c02b1ffa01cc7ed800107e239c41f18fe707be10aa001c00107be01cc7ed802b1ffa0f8c7f383f11ce201a48778ef900563ff40398fdb00020f8c7f383df022a3eec30e80c3058a3c7a000c0011ce209fc0018fbb00ce000473880731fb600bc02a80c91e3e01b40158ffd1052455ca24842f231205d46ca8033086221c477c8faf01320114060838307f602dc128836b06a203c4076919f02c100ce24380011ce201cc7ed802f00aa00ac7fe882922ae51242518827238e014c6c9800700b61aec019405b800e121c0018fbb000239c40398fdb005e01540648f1f00563ff441491572892128c41391c700a6364c02d8033a00e17e40198561271e504423d8479097e0354876405b8c2e096c91a405580063eec033802b1ffa01cc7ed92ff200e185c02d80070c8e0154350808d04b61a62046c001071e39c202ac06700563ff40398fdb000239c402985d300a9016e033802b1ffa01cc7ed80011ce2014c2e986b100ab189c2fe8fe707fe09fa001c0011ce203847f98053000600ce1ff8fe680070004738802b1ffa17fc0398fdb00ce000c41396310d3a471c7bb91172822025478f4003822a3ebc0008e7100563ff40708ff32cde001c06a80c91df23c7c022823508b24872000c05300aa000400380031f7604547d7817300563ff42ff806700e63f6c35a928b011e218c77c8fe71e3e026422d823500d249642308296800300ac7fe80031f7617fc033805300e63f6c2e986b10c4e586c41488271e3e455c03184311df24c4404c8fe708063fcc9358001255e1c12001c05300563ff400185fd00b5000e029802b1ffa000c35a80548007000c033805300e63f6c0158ffd0ba6189c9628827085e471c0198ff3086a4a2c0038ef9080e3f9c2388f1f23fa496411a8fae80671064029400380563ff40398fdb006600dc01c8ef91ea63ebc0fa932f287e402c0038003032d019e04680671ce1023601581ef1ff9019e0158ffd02fe019c003808d1f7607240158ffd1b2a50fc2f6803f04463be40ce8233045e07b47e682890232030ca5d82571e3d023601581d71ff9019e0e4802b1ffa01cc7ed81ef03ae078c0f68e711f763ebc7e680031df2030c4de8f1f1eae401a001c0531b2a08c40da90070006016e2038fe68007014c001805588323fca001c02b1ffa01cc0018fda80a7016c0158ffd00a639c40398fdb00aa455c25184cf201e168429a405b80a6072a02ac8290fa601cc7ed80531ce200ac7fe85d303de4bfc06490071e3e06a47f380550bfa485c1e68ff309f6056c299405380e63f6c0158ffd0ba6014c7dd80ad1fce17f4046812d00ce1f4c414921725fe3fcc8038f57201e3c7c2d0805b079a066e27d853280cf01cc7ed80531f76019c09692df1ea600dc046802b1ffa174c8ab9189262a47bc267900b033e3f341c98a0d03363eba0cfc06700563ff43eb8faf007e17c4ab488fe825b014c7dd80ad1fce02340158ffd0bfa01cc7ed81f51f5e04b400381f91f9a1cb4805900f033e20a4159958b1fe5067e8ab918920725194a28842f099e0874934408d80563ff4046817f83c63eba046c0531f76019c01f808c81ef078c046803f1f5d02b602980ac81070a3407b405380563ff40eb8053000e00ac7fe80731fb6174c0418fe7282a401c0478ff30d7612f40adc5a1201d023e0158ffd0bfe01cc7ed85d3242e1ad4413928b082a3be2041c08f01063c7a047c0731fb600ac7fe85d310c601647f982f507ed020e0158ffd00e63f6c2e981a9200e0bd402e824280a704547d7803f00563ff42ff80731fb6174c0298627104e1a740418fe7269a07fc7e68643237e3dda041c0731fb600ac7fe85ff0ba6014c313882922ae10c477c8415104d014e01586b11ff900ae0bf8fbb03e2014c041802b1ce201cc7ed85e7007e4b1c7f3841d033e3d4c0ad8393011e18f480580630c1647bc78f927f200d056e0158e7126463ddc20e8053010605fc0ad8fba833f00ac73893231eee1074029808302fe3eec852815b9f9a0bcc16481d315c9014e0298083805639c40bf82031f75014e1ef819f1f5e179c029960d1fcd014e0bf8fbb00a63f340158e71033e3ebc01f85e707be01cc7ed83e11fe64ceca8a90071e3e11f40e9817f005639c47dd8fcd26463ddc16482f315d1014e015924b1ce100ae0bf8fbb00e63f6c0158fcd00a60f947f381151f5e179ca1d405380563f340bf8fbb00a6067c7d785e70402184c803860b239e18f435f87d11fe5014e0bf8fbb03e21e6c8ab802b1f9a01cc7ed90a504023d4c8f7900b261a1092015c17f1f76014c0398fdb005e364c0ec819f1f5e056c015879b0f3e455c3b887d90106050409d8f531eee03ac92a933f1fce402c8fb88310bb615ec8e5929508461584268896082b701cc0ef8fda805705fc7dd81d900a601cc7ed802f00561f143e791c70ee6020c09d838f1eee4954a208fe6805700ac7f3815b24aa3dda0adc02b1fce05fc7dd81d900a601cc7ed802f05924c7c2d481a30c06472c12290072846001c21a82ec8057067c7d7817f1f76) (ReplayFast.packedGroup 6 0x1dda0fac2e1022607d42ba828d09f6090c144810f12be0e040ae89a30abe05a41cc839f07360e749428d811b0a0fe42f442eb8abe13c43e042e3873e0e7404483372509090e0878257021e090c1b2804302ae0df400e4243821e044c2ba92d707360e7405c82e3034a05a44e9849704861642171c10f002a01bc036806305c6043426a896885c70e641cd82eb026e0b8a175c399073613bc75342e389de3f42170c1f502d207d41cd839f0aea14248a688150b1a16442af82e084cb1c2c13242e1892e27720fac28d031a07d44f242ab80b64af20fac18d13fa0634a50895503ea212438582aa83eb15f41cf839b03e90b461b2837d039507d63fd81f4856f05fca31428d899e13ec0c6852e84a306341cc839b1b0a09446c0425786fa00748d2425187f214b2121c7e9090108d640987f5046d06360da818c839b08d419b828c831b0634445818d048625ec0e688010fbe095c15b41cd839a06344c9857d073e0e6c284810f0226160c12842ab86264f62132c3130e5d09464da895e846b0e7c1cd839d0afa08d211bc399073e09420e6c1b5031a090c4bd82370399095e0c6824312f608de2498984839b06344c2818d0b0208dc2bf93ed12be073438681610a3e000211bc18d111614944c693ed12be15fc0c6839b073a073491680b909021fb40c682430ad6268c2b18236839b0e6c1ce836d0706245c386868d26c506360c68257039a09942928289039a270487b827511f1063616890f70ad60aac483837106ae0a344fb852513d622ac18b82e101f20632170d0f7120e0d5ca49895d01f6063603f818c85a307344e742ab84860a244d8852505550b2e1ea91790b5e00241df42c9885e12e20e9c36b22da02a40aa80af03a50ae61cc839f26fa1bd48ed42b787320e6c03f83f4855726e412b89ae839b07341558525056e059c44c42b782ce095c45542ab839a059c155423787320e7c1cd87dd0fee137407c80fb027a524c1fa893c839b08dc29282ab05120dc4a5089f7129e15940e687c0825b0b1c0964237885e0e141218399073614c415b88ab062e4fb44ba870d000251847e88fc1046e0c9a15bc2430a620dc4217856506b2095c44c831707121eec88293c92a5a1f0447986e112920d3c1cc839b27da3f44a30808f12d10ace98784dc85570a2444e42a981f618ea14dc56b06d645b4007815485130dc414642438512090a14bc0f901f6524c4ae412d8e3e04b2121c24306e214a44fb828d873e0e6c146428984860e7c1cd85290a560dc414489e1051b1c2c9ca857d29fd0a2612b8243836a0e7c1cd89a3130a15fc294852b1326263438582430ac61bb42838333229e1cf213fc317224909964df90f704ea23ca12bc399073e1bb42b191db28e108d63ba82348487158c12142518dda158c26d424387320e7c1ce86ed26b6201211ac7fd03e908ce03e830f029508c6270853909c508be1698622844b056c0b2422383ba28ca10fc287063e53b49d280248407084c19f828d047644ac0228024840315bc02d84f883ff55ec66341f9888e13cc8ca41f783ba14ec1e341f58e16141a0f8d37d0596217c29f87e70b9507be181830905fe291a076c359295254b2061c0c301d907b62c181e782fe05820f2c55f26de4eb20f0c2950dde1bec7e541df86f248ac9f181ad06961c04ac4825e83bb0ddc24b868d05d106ae2ae81aa83b7065460941d9804a043405494b483af092402c81a2801f003c2fd41d3801e1a520e7c00f0c55072e0078666836b003c3274011801e00420d2c00f08dd067e0078592833b003caba4197801e0a5a0c9c00f09f905fe007846482ef003c2314173801e10120adc00f07f5046600783ca822b003c1cb4075801e0d3202fc00f05e1017600782e280b7003c1684055801e0ae2012c00f0049008602e928e803b15140b0400f801e09c402f4017806a087a007c05500ea161c00781770042017c10e81a5023209a448a838313060ecc24b8075001e05dc00b801d0ea6016c29088a11b2d016e4d085b70b9205cc37c815b21be1ca435d90f080ab01d402a8119132d015603a811500aa1b540d240558b0615ac02a84b509661c4c02d804f0a3205d69448530822b045403a805f043a05d40078177002e05cc00e817f27da14a4027808b040e0c9c29083832b6a07720bfc11500ea15ac2c185a300be08740d28175001e05dc00b802102e605fc31086350d7a022c298820729420be41938381076656d448a899106ee00ca0bfc5bf022a01d42b585830b46017c10e85c90e36069435085b702ea003c0bb8017004205cc00e95850416022c20983df0a56444437b80b7085e1c4c097831f0702043439294c307661ae40c98197206e015c80f9033202e175c01b817e832f089c00390a320ae438c30388e6832705d40b98f6d1eb23d6c1758f60831b059c31d417f8bfe1e2a0adc6ef126904b63878000823309d402f4115822a01d445d4115822a09d4457407580ea045610e805e81ef099407b9053039e3b2a07bc1e903a23a3a076c4371de1030e5878437087102b62af84a6812b12acb04408f8e1a0002046c70b000101cea38885500cf440c9dc405b8ad6003c00e81550e0e3e9a02ac00f002e008400e84b327c1014e0c6948e80671c2c8dd93948057064c2a14003841e00fc1044001800600ac7fe80731fb600041f88e7107c6)))) (q (q (ReplayFast.packedGroup 6 0x302419b857f036a52b463d84b305d21bbc9c08c4303da02c47d3803d1c410cde0da8c93036a1a8c2c1838302c20a6c13b8b68815b02ac0da8bc3036a02b41348b6885d306d4184831318863024085c369072502b60da90f718f60acc64240ab815602b4550810b1922337c3ab82e904ea2e5a174c167199e0654617830b057a33641c1835906d6084c0bc9123198215942478423286e0dc40a791290b86193433e87bb22560ecc3f09105014a02a400a84c5088254b41d486e10401042e1e680ad81560cdc2af810b14e605b41ac827d154609b451e8a910aee125c0568811103a440c3b482e9073709d451442e9870605b41318a5106e20ba41c4874704f219f417c82fb0e0228441d88a6282170cdc0858337015605a46428497073a0f245b480ad1022440c1cd8c93042615dc884832f22c6585432694a518f50e6e0b483c916d202b440991050abe098c1cd434f8d161d0c302847e84c7084c1b5838329222e6c129807504c60ecc05f80bd069e542a1e4c55f02d202b440991050736157c2bb816906be02b440991050e7a1b844089103295a31ec24b83c904e22bda1e4c55f07920c7c9a88c42879342442ee815b0146087c2a98c4307fa06ba1cecc8502d20eb45e1439b8f82302219bc0ab192a0e7464a8aa5066e2fb41e5838306e2059c13a8b99042605e4661855d0356576c40e867d0ed2451413185c300da02f461982530a420d3e2a58196866f059c1e440ab81560fec66f837d19620cdca1b837d19622e5c1fc8c2f069e0e6c632434f8dde0d3a1cdc32107350fee05583cd97d20f3487b8cc1199e0ace1598c96879b09a45cb41dd8aee2a42055c3cd015615e42af840307f61cec5284119817e0462055c1dd079a02ac1fbc37d19620cde1fc852f06ca15bc907912302aa07640ad93d3118502ae1b281690abe0fdc24b84a1170e32cc2bc865f06be452c40482f518b602ac0bf833719910fde1b281690abe16444088813220644143e083f907ee2d342bb935306be52b417a8bf9183230a4202d14b1012483c055817f05190ff633e84c083bb0f340ee8a3d07fa100e24b8a9087fb157c1fd8a510f822154881937315210fee2bc94a115324f2c408910326a23dfc53141dd82d2077424b84a107f615e42af858d102644141fb43fb8abe52841fd8b8721ee0e5e7bf839687f715e41af826905ea2f8a0eec57902d2157c2c78813220a07741fcd4a10a5d0e5e32f8c5483bb0e5c0ee855f07ef1f0461043f586ba58521e6caa502d20df41e58cb10b22204440a91030f0e4eb463483210a5e2ca42b78b0724310f2e24b8cd28793334c1d6c49703ed0e7e1668c68873b09f4670439b84e22c9a1ccc37b16190e5e3e08baa872715ac213815500860de21c7c369084e15aca49810506f2534c1c8910c86f30e040f6809924590d3e9a8870d09e90d363db9346869704541014337a41e0a32199d367226a4eb218dc31701110bd69b391510b950bc6245868d2bb50b8e24a9608859b1c7c04742b9843205fa144c37d0b0a0bc496142518b0a017c0b2414f829e170a121c3552c0d08de05580b1004908d637780ec83eb0bec07641cd8b0a130c2b7815f02c617ac02f8349260506360e6818d03ea094411a855f0af216149f68885046e222c1be92c305a254a405c8899051221fc0bb889109421624408915d05c6225211bc3750af20e7c1cd839d02da4a14a3b82431b0a0b3428e8d5c846b09442af8579073e0e7411a8169250a157c2c688170fbe0ccc07c823707320e6c6c08d8509de0fe4a7c89ae846b05a415c855f0af208d215cc2b90216263215cc251057205aca50893727da07944af42b98abe09442bc83990736163440b87df2be6149ca7c897a852f255c2c642518af2094211ac2350b1909462af839f073a22740b492850b1a204c88287c1129e528412841f5839a27dc0c688ab02d20a5c0c6857907320e6c2c2837d06660b44961816101f227ac00781f52296360417a8d84852f06342bc89a3115605ac14b89cf0aba0ae214bc579052e27ac0b583990736149c4dc89dd0922164440b87df29f10a5e2b8816b052e08da15cc317048508de1cc839f0ab6167c2e5418d839a06344f7831b046e228a159c76710d64dca11bc18d07320e744fe816713320d9415988fd0b0a4b0c1be82d102c227942b182b902aa4aec2b880a5046e271215cc563031a0e641ce80f9001e0cdc8a587f9138a1f9433080a708890ace0c68167133227f40c6858525860df4168816113ca048c87b82b3031a27141ce82b912aa55540ad89d9124a123c1e3431b831a27bc18d818d27da228c184896e863706342c2831b01f20d2c4cc837d13fa0b44451816113ca043c19b878502890d2e1b88385063603e40c6839927da27f41ac83890f761fd419b89e5021213bc1938fbe866f0e641cf856309b90c6e0c6831b13ca27f42b182b9032a2552199c58507320e6c961837d257602640b0819f008e14747e8431b8b0a063418d82d113310c6e1c2818d0ea6228c1c2856f295e4fb4a49832685eb0fe43af42f1801e0582176c4c9024604048d042e387360e742bb848085c3043c12b42b3831a157c2b289c4846f198422287e30fee08da146c38302b60572144c563057107d61cc839f073a156c15941cd83ea063445181cd0abe22aa121c39f073a163417188110666) (ReplayFast.packedGroup 6 0x2abc9e48ae08b5b41341248f388b570d5c1ac8b84842b0dac10a42d786ea0b5a1d8c565076115de2d585ac85e70dac17942e38aee0b8a0f6c38103d904b627d812c88fb05ac23e45ed8716023a2eec0632991176e1098e4c8ba30c8c37d42ad8f8e084c1bd8363055914562c08514876727c4a5940fd87060eca01ac03501f917262af85c88113157c1ac80888b930d6418d41ab8ba20e2c2e481ab04ea2df20d5c4970355174e24b8a828ba312840d545c988ca06aa2e2cc4727922d522dbc70d28e9073618b95ee835707342db93ed0355170602f81608b6f05b42db45bf8df6420c37786ed149d16de1c58169146616d61348a1e8b5b16b45e38277166516b6137826916d907de3418c88835716d40fb85ad10da09a43f381ab177916d61b8827504da2cdc598870d0aba51d22d6cb65075a2cca2d5c27d04da09d459e45a981aa398a2d3cc030cc22d0a2d2d2450111083e104820f007e022a1a5c2130695167e3909489047508be303822e8b273b247c981331ed1154e04383b98772107a1c5c1cd0716484a1e7c609079d150e39390de8a5b4eb452f44ffab2203840688e3888df31cc45e434b83720d2c1a8438ba7da0e2a092c1bb02490e2e1c581cd087e098c23687c703160ca21a5c28f03760d2a1c5c38b039a0d8c27f959b25d216141be950509ee11bc1c682ad855a08e2281c5e12a4d13fe96181cc89fb032479d44f9898e113227bc37d27da0ca41c644f58b661902279cf2b01923a621c5c1cd06c60e2c34842f3a41e088a072c5910ef60392092c71905e5020e092808289e3032478c443d982e1f0465f438b839a0c8c1c585850879138600d800d2b36094211fd561047d13762d7927c847b4d1411e44d180fa134226dc55f0aba2a32268c9810f1e39d2265c23f0bda08e2264c55f0aba2f5a262c5472939130613e826d04f22b3a256d3ad18c511c61b8808883ef0c7c0fb8470857f4b6411e40b3816633543b14049847e08f402482be894f0dac0aa44a584da09f452044958c96028421641ef894a07bc24a44a583de0c5c1868a44892b29641898bf2892348fc60786ed180d12361848ae2842f0dac1a8821704261a7a245c22321e911f61b885c288f71bb426f44798956125c2508cb688e34eb45d744639d7e1acc4e39086886f0dc41bb95e887a702a41e94225870608920f8c0fb03e10f4e057805e8317084c0c541b787a606dc30f4425898e1b7a208c01b09924d220c5c36b03150c7e9d68c3e85e34eb462f422381520c7a0ecc0692b29073611193ed0b0a43dc1b584c30ade52849079123039a072c9fb815503b200441a4806f0aae148c21685c10b721c72111c22327da43dc21b8411084a555423695f32a62197c62c8c5f05e22ee222fc497086712845414425a7da10dc2c38327084a1d4ca578a56884b0c9c2bc858706b21d4ca5782f5149d104611193ed086e161c2088295064e1d4c7e7830b05f629a2208c2950ea6117a111d0f7086e161c2088463044510469f690f7086e161ca509123064e11b423284250a4e10cc18984b71f85088e9f690f7086e11c49f690f70b0e13ec2af87530a6a0f7c208955508da11941118ff507fe102c20b84191fd23f747ff8e730bfa504403e92388823161c3a98327082111c6a98865f188d11be1a39529057d088e1118a6e88db16141c1816302c2048c0ad4465892e128463b44638d4212ac34b445f8dde4032222c2fb0dea03b221fc5870e9d10de2c2836b086e0e0c109816302c202f433a805e887b0584091843f258510de21b858506fa058409192c3087e10f4371443f86fa54a41b580c12a0a002c0ec92ba887b16141be8161024654a4aaa82bf2a0a452495d854b054d10ee1598a9488732a341598a9685770bf415d443782da05a4219d0f714da10cc51941cda246073221aca6d08670acc537443180de0092212cc0317420acc60244118df615e42088c3d18822fcc62384a10cf110462bc8425275a300c2088c06884b48fc67142d78e1a0b5c9d6441d802a0024086441b8de61cca1d3c4970b210c7e0578024842b0c7c0c48287293e0e9c9d29543042a040401244158e1a310a209c37f27990ac62bc82b08823128425242d985b221a2201c33d2a090e6e1d58440800b4934002438f8abe163c8a893c8857b1c3492840eba44e4f12047c08f01d63254055827504da2e640e98bec81d706d4055408f811e02ac056839b01d643dc54340eb81d652b454840eb945203ac0e98a3c81d70acc548408f815603ac201808f015a09d41b8858302ce05cc3e186a3169a02e405e8b8706160af42e18b8f0f7a14ac155877916ee029403f849301c903ae201808f015a02ac075838302ce0d641c78393068209d413c8b4d170e2ae4185857f035a55e489440eb8706160c3e18161025e0e440758fa6881f15fc894440d8e6a465a204c18921f9100e055808f03a715ac0e9408f8156023c056418d831a1c5a1fec18d0cad0fee0c692a487f306343ad43cd831a1d72047c08f04ea09b459c408f82ce09b404743cb8e1a316a047c36b07261c7c0478bb287930dac1c940ad815602b40da8a7287631964a9140c381862c3a1cec3830cde0d9c1099491260a2e6c4f880b300ea542c1d94337a65a1d7c7d342e98b423f72056c0ab0ad6160c0da80ad070618b43518161017a321414d819716d2)) (q (ReplayFast.packedGroup 6 0x1b3431087310e661c343768a60887701cc21d81d304da28ea252ca970566122652181d30c01110e2b293c90f82286a21dc371272a219c88294712792289a1d9c70d14c50e6e1cd84a515150e6e08f839b088610ea1cdc39b07662a2c51694ad15290ece13e83b18636287a1cdcaab04fa29e21b1c277143d0ab62b0842309120e6a08fca89023e0ec41be8aa90aca134c1b1838d0a7228fc1098a930846123c1018a6526a6219c3f091050f82294c156867f0765134e5548a890b4a28aa1d8c11f15122aa41d885a5145629d4532875329b61c341368279147e284c131818b064e11b473b43b18b4a28ac10185aa838716142e0411f89a61d5c5448aa715262aa41378a3f08460d8c13d8a1325f2047c52981c32b0e029442e87e50761174e52f8715152117163858a288b5b1c2c51e421986820864a6b45ab8a7228fa2d2d4ad15251636a8d93b48a730acc54944d3a4362a9a221c1d30885132e1c98a5a894b09f453644a384fa282a232ca5f060629ba221c26f094a28ca18dc31b14d910f69cb80248877074c21d8a40872f09e450a43338abe1a4a190c57906ea1c540e0853928ed052e0b4814a85c31c2c2fc414b8296161c190414b82d206fc088814b0abe330ca9882e1066632020e0d35502260702199c9e32942307a170c14b0abe0444a9881bf198615641b291a52292483c0218cb9025a1c2c62c8001075a2f5c90182e70519052e0a58111037e05ac17095f31985052e0b4814b022206fc1cb95731022204c8819105087a3204199954716c6098c5de443d837e3dfc0ff4397872e31ea0a5c169037e044422195731022440c9aa8813220a15e40a58c03183e2fd41b293950e16551c407832f00022e9433e82f50406480c21e82e508c9052e0df8111088655cc408910326aa052c1758c58829704440df84432ae620543c382eb062632040a588cb00fa2c5a221c57919860a5c60c43fd82261c5488c43f78dea56a2101c38106d6084c10143a58b0e14ba0a2c0f9020e040c0a2810f04490d3e1b382131126445215cc2b9293d0d2eacb8ae085c31c2c312420384061034336811500ea54f2101c21307020dac89589f101520d2c1a8825d017e080a088c1110b0e12840b483a4822304442c38753037e12842c381690d423fd4299852f07fe102c20c841707be133c7f48fdd1ce63ffc2fe807d225e128a088c1690221070638a93b2822306fc0478111094215742bc858d1022440c9aa88150f0e0d940e0920305f2052c03e807f05c24be47bf8ab1071e2bba170c4a10aba15e42c6881122064d5440a8765102644143f0915d05c20d3c46581fe869f12842bc855d0bde2c7c55f88d30e16108c1a780a70e5e1cc422186e707f90b861c782e111960bac5a042e185d617ba0a5c2e1029507061be84a10aba15e42c6881122064d541fb838f03823dfc8808b3104d62ac21fbc55d0af21634408910326aa0fdc2d68b3e87ef15740e641c18aba15e42c6881122060e3caa382eb165d04460df858707ee06fc04781ff06fa32c417c855d0af2023c2c688150f0e204488188cb0222551c568807d05c24862088c8cb1efe0df465882f9094215742bc808f0b1a20543b281cd0e161ce417580010e622ea40e082e70c42448c96b8ac123360442170c14901f20b82232c2610ade534a145c8112206551a11ed3d5065e4e520ffc71f01190736385828a837f06fc0d581cd14da0e2c13a8a22839b11940df838b02d6161c2d583712be6073411e81ff0a4e54c2256c6392c0d11e60b581cc88cb05a41c581ab037e2d8c232859110264414640833386be4f749b38c03294231e2190c479074906ae0df81ab0ba605a40d581bf0be64fb424b85f083e3091c40941ab83564fb42c2838b037e0b440b48a8d14462974542835f066506ae2c281ab06f606fc2bc85f327da0b442c781611962204408782f9220607c49a88a5c83e315e42c788150f0e204c88281bf0356052403e95bf25f20ac421e8c5903e22fd20dfc4a1037d0c6e2568a6e83e705b450f41bfa7da0e2c0f9855d06360c840df44ada95a29e2190c55d295a181218dc2b114390bc632e8c9a83e71284178827505e215740d5838b063605ac0f9835905622d7a18dc55d04ea0dc42bc956f017a05ac13c83170b92169455f82ed043d0bc60b484a127da06ac1c5858506360e2c2ae85790b1e204c88283210aba15e42c788150f0e204c3f0881122060e3c2c2838305a232c42368161095a0be4178810f0846051405380f9268e203495d822709a601146bc8776863715742bc858f1026441418d83218562171218dc55d0af2163c40a87871022440c1c182d11962058417c810f028a052403e831b25f24d44558431b8aba15e42c7881122060c6c07d82b116810c6e2bc84ad0bf62d2a10dc495043610b20efc32103bd08f62bc8371063507ce1b881cc83871f1c1b18213055a132c89c823d065219c40f98647038518161588a688c0309d4517425f971a19645c541b1837606c4194421b8436097a187c09706950a86150830f0dfd10fe1bd843f22bd17ee2ae82968a5b4d2c3e041bf944a2a5c0df852c8bf315e44d687428be7161416895308be3197c62945ad977209c44658ad0835716140d592c125d20df427083650716072ca8294c329a64aec04f854b021a0a9c658424d8b5a09341258f268bdf) (q (ReplayFast.packedGroup 6 0x12ac2bc823d063a0b8c1cbc1ab011d0b8e11d823d074a164211ec23b04a217b417184ab047a295c522855f06ea1292171c5ed04762aac533855f06ea1c54a3a90f7247508f62f684ab21ee15e4205858f1022440c9aa8a6907ea297211dc23b047a18f2139c25104fa295211dc23d05c61b942bc823d063a08ec1458273155606ac1878575011d0c3e1b2840484e715e411e831d0b0e1d3c31583652aee09ca11ed0f704770a2c205923b047a576c33e823b2b2e18f211ec40b0af248ec2c78813220a204488181bf011e0944187850b14aa08f4525430f8b0e1d3c0df808f2476102c2bc8609196a190215ec275143508ee13e83968377084c1bf840d00ea084c1bf840d228a06ec187811504750a2e14580ab0c2e17cc0a580ab052a11e42e08365241e15c48a4823703560a2c15e93eb01720294072807d11960a5c56844798c2a02ac1b8828b08f2185e24b829717c111e6055835508f217ca30ac0ab05160a5c5e445f3851617cc51e81ab051617cc51985ed143117ce27d828b0c2a02aa1d6cbc70d022efa145c6170be6052c26d90f7011e0eb414595730abe09a45c64617815609b41d68297191517ce05583ad0be606ac30b808e8be70eb453795f3152d17061be857106ca452c8d288090b810a5e2af8579052d05ae0b58c268aeb15d42f98a27012a2a72321c16914f119060a58a6d07ea29e231ec27d04ea28b231cc49708f10b8e1288a57143629541718a4c8c57157c0f84273945e09cc50b46098aea1822312c4b10a65188e9218e8902a5187e8bc833b00de057230ec54502ad11fe2a0847e8c370c4c19b461785d62a5a30aca3d05d6290a304c73b1555138e2b184e285b31c5416c441b8626106a1cdc563073507062be81c08c0b158c9d1402782d2009a0d5c365035516962be93de87ef158c1fb445f88be047a26dc3650b49102e26d811e87bb02ac5d64111885e04420fcc45303f10c4620587b082fb05f4188901a85270a4c1ee45fd8cba32fa178c66105e111c62bc84708bf709442fcc27d16a117ce4e586548be3278c04744e38dea4df48ec84e28bdf197c5f941f183e2163a1a6c661069a4f2217fcb630cb22dba16bc22720e50a0e17f828305ad091eaa3824710cd17261348b6684874d5487c824288eb4fb404742d985b24d521d2c8111026440c88283a526aa11d453445c5909a57922d5c06b2aad151e2a3939e8abb0e0c87f815c8ab700fcad543a5a6aa28720c7c18f29d1094612884fb07490bb627d81fe841f499c1074251852a02ac04781bf07060bb4848815b0146094224ac19302a10d8624b8a96863b29dc50f809514f107362af855b199902ae0e68495015628c40a581cd146205a487b83650356023c5978321173e09c44658ac0815702ac0df814b146e28f425094a114761ce452140ab8b0e0d84055831d0e16528451d85ab14710c761b08177063a05a415e436186c2169224ac1cd092a2e84519855d011e1c2ca508bc1177e16ae24b80188abb05a41c58b33179215e41af82f529422f02114c22901c90b862dd951c839b0b840e6838b011e15d42ae90f72a8e292c26d886d09424e0a2aed0f70295073617081cd02d209a450d41cd892a0b842ae83650356023c2d581cd14ad16ae24a82e10aba0d940d5808f0b5607362af81cc8b83488c20e952e8abb157452344d38956134a2dfd2e91c1d0ade15b85b5aa924b5a2d5c5ab184d15762d58c0483ef1a340fb44158e161052170c49505c110d62bc81bf14da023c2ae84a1135a551a219c30927550b8617084330869162687b8a1e886b10d487b85b488670b841d2838b02d216ac645857916ca0d7ca5082f519050e96a5083a485c30d842df81ab011e170426d84330d1a125c170443389b615e4aa3886d0fce10cc2c445c1a942023c1bb90f70ae2524c07c85c104d2125c51385c50031170654783a1152d06ae2d281aa8b7f0d842c3814b29421694297431d86fa0c7452493ea8b5705a41d645a58ae24694144815688eb11d45334539a6aa29620b5c16b0b91142e60f811114ad0af638f82bd0001132632682ce88cb0e1418b846483bb15d40ee449584da13240b68275165e17b4388886d0fce12542c844c984da142c2f6816d0991142e0b682750a1513261b8870b2be651dc264855b29362f9a285d5f3167d134e24b8c2486674dd419944cb8ea639da252c71528e9125624b8ba689131bbc397884910961fec882850a87f71a1c34583fa88f703e495e433f867e46ca221ce9d1f8e04f47ae43fd87fa200c08d43fd8afa0ff221dc71f29b20002198c3310ed50cde385935f2a8d047e08f81b5066d0ece2be870b2232453c9b343b18e160eca1cdc4bf08f50cde08f833714da0ec453782b303a628ca19bc39b023e0cdc1368275146e074c511433788760cdca5083710886215488193950a4a023a221c5650f82110c52681d3056628c221dc26d09110cde252856b0876023c9f68495096a132c25a83370ad6160c50c87c30d4602f40cb86fb03de0c9c2df86c709a6137e13a8a2689a71bb4832907f075629ea24ac43b011e15ac294849509970dac0e9815501f2132c51d82b3151d132e2b286ed28e2215442d91030fee08c426f83ab0a7e4d4426544958ad610ec0478529009e4fb42c18a1907061f0c35180bd0a2a065c216849503de110c324885b0eca) (ReplayFast.packedGroup 6 0x19eca6a423b8702311c0e08a788473006402f8c992942139c53c8c0f04720e043528c468473160c91693f7039d017e00c8c990b0615ac7d3822502aa0de4607833d245e311c0b0809900be29e43528c94846b1cd439b805483ff006459586fb03fd08c62d48eee81d703ac64b42298cde33520a5c01902962ed2112c56b292502de04e80b683ff39bc06a8ef683ef00645b5955f193107ce00c94e083e30064a4041e58032556a0efc4f301a2038471741dd83ba2c943778ada83bb1bb43798ae0839b006424c41bf8aca08d20dcc01929cd06ae00c826d1815066e00c8c98832b00640ca41799726196c32c8b7e82db44340b0833d29a505ae2b585831f4e100c0aa414b8032052a0b4c01904d22d72088c0190221057687b84b8829731741598c5682234a4c00c90f70221051600c8756822331f41598c8681af006406b40e580325362055c0cf0001029e1348b6e804f006497b401f990e0066013816d003e009c05580e502d2157c0538251022206ac0478a4d0e16125c1588019047a2912088c36524060be40d5808f0e161ed2053c43f0abe044422f80a704c6080c1588a44820701c446140a784a2286c5258a4d014e0d32072c02702d209445238a6f092e15e424d801e8157007c081802702d2157c05581ab03ba05140728a38828b02ac0d58247011d04462af81bf03ba117c39d41038206009c0a281690222009a0a2d0f7029610d2081c02702d228ca072c4970e75007e081802702d2190c1b281ab011e03945219203152e0d8400f8a9f0ade528490782d1234a295c2a78107051a056c087828314d2080c187821905b9044613481f28207009c0b4864306ca0394521858707310396013816901ca43dc1348a2e81cb009c0b48438812b07dc1d64089867a0582041c2651092212c88187a9278e1d1a015c21306ce0d3c0158238804f02240f282510516052c0418179248a0dc42bc80270c7205aa044c08903ca052c145808302f2009c1288095011e06ac5a18c05181e491c2af82cf0a4e30040cd80b92ade17ba04ac08903ca052c14584fb012a0c3c0ff409584a2009c0418c05092e161c3a98111028902262bc81e502960a2c0418179004e094404a808f0356022204ac58709f614ba044cc07181e491c17a40838112020c01382750bf5020e04483710106009c0f282510bda0c8404a827d17f90256891828b03ca052c2b6810302b6028c02d82130706009c12881b909a6099c2c8867d04822042044c579004e094404485ed011e06ac04a8c0c8113020c01381e504a2052c145808909a6164440a878703e102260f283210af2009c1288c0d17e6022404acb43012a303a044c08303ca09440138c0d0956164440891030516052c0518587016a15b48918c0f020605fc60282252212153419784c9076d020e044802704a209d4041838b0bf1020e2bc808906e2020c40891030e9219f413a81e504f2204c882802704a2023c19080e516a252645a440e5804e0794128814b05160dac10980b506660d2c5ff408983ca0944013828b070615e40a5857101062044881808906ca06ac87b91a509a6452c404808f014a488c190815d0172039403e81cd04ee2ff40ef8ade839b2d040ef8aae8113094401385790b0e30342558c0f2c122d0c1c5852e8107009c12885cb0b2212ac616402783ca020c185857906e2022404181e508fa1efc3f38027039a278c0478527074e32a20e6c1e5010611f418583550f7e1f9c2388591092e0732051c0bd014507c61b28571234a1b8c404920f01f20be4725828c810707c4139808283e30a2c0f881e502960c3c04141f18106161c0d5852e833701fc24b8228828b161c0cd411183ca51b40a54083852e0a2c0f2814b03e205e45b7899f046215e42b885870ea60c4c1c18c8b092e16444088815220645743c393ad188e044464a956f0b0a02e405f814504e2149c0418afd009e08dc0d6918f02b210841a09579090504460f284970b2220543b287871022440c18986a10296044427d870b04ca203c39886e70de219f4343868b0c420fec1fc88291066198c11d824308f60c4ca9c82330c4d090e22c86d08477052c2c3862521b108c60f882310af208ec408910303ca052c12881ef064e161c29a831f0962125c7e14231851607940a581f102f21a842bc82510222161c6478b6f01f6172c1ad8813102a1ea43fa87870eca08cc57e81ad0ea6124437d905d04620c4c20d95390bfe239c151423b8b96164424b8c8283e307c464d84ab0b222044881870b2266322a0f8c5ed193609dc5b741e584a2079452b81f12be6291a0f8c1e504a207c424b8a4c83e3079412881f1148a0dd452b855f0b6d07c612881e514ae0a2c11d81f1149605e450d835f0af20bd411ec30f149d07c611d828b04a2079452b857909420e3c50d8243040629120f2c1e52be6079411e8a6906aa12b20f2c23d03e2125c17181e514bd07c60f882e394f208f4139c2ed072d090e1ba823b051617b40bc8715081651d211ec23d048657cc300424384e6023c0d58243092e29ba121c24303e3157c2bc81f084e70bac121c23d14f20e5c1b083650e1609442c888150eca1b8c465800105f2539450b82e5238a1cc211ec28b040608ee11d823d04e60b8c12185ed0c790b8e13e8a66847b0b8c3728aab0abe08f42bc831d0476163c1d2839685c7))))) (q (q (q (ReplayFast.packedGroup 6 0x48c13886ed0535048e376830e81e3065417c80f12ad24a8c09184d10d92038c58a4123839a0ac42e2829a81e319cc0e6807d0eaa3a0c39181e31d99033e00892c309b6008c95d921d008e0df42c281610dc602ac28e8cb506ca534c04d81b505a214d428f804905f2152c091801927da0c8c2e8863508f2107c10586c70bea4ba40d88293084a0a04067958d06ce0de4a56823c819f0d2c20280fb0e1a3dca055c37d002216140b082d12586136c929950d25750126008858505a2136c0da82e508060e94a568282804700441be858502c2048ca9484db036a0d941e98151196a388402486c70975007601e803b257500460da80ab0022040c1be80ab011e008c06794bf298615cc08781b5024e03c400e8438824f0df4055808f0046033ca5f94c30ae6043c0da82770e2a1a949aa823d10d252848a69119050503c60088023011e06d4346826906361a941fe8379294203c2067c1b5015600440818023019e05a421c410388b209a423440cf819e023c089837d02c215cc00881b50e2a1a949aa8869229a446407894a104d20de2078c26905c9033e047811306fa05842b980ab036a007638a86a526aa0f7443494a1229a44641d3401180460df41b280110f4e02bc30e81608023023c87b80190156008c1be81b506ca007400885b50876039438f814b0226037472d401186ca0df4011801d0156004400782d480230d941be8023003a02a405581b5258215148d282b7196a10ec072871f0022033a055c02306fa0d940558213003a02bc05480f1051a088c0ad81028157008c1be8365015600760ab801d0a8a54a2055c127008632d40da80ab0a5d049e01191a504ae15c41c840ab80460df41b2920f03960a34055812e804706d41b2802325ae049c08cc1190a5d049e047802325ae0df40b08545229202640da80c100da135409380b51196050400c826b07ba099c21f85650dde1f049a7826482830a3c13982b3059d049e0da808f00464b5c1be81610a8a452404c80c100da135412b857301f20504234837908be049c187414184d20f7422c843f06b61c2c18986ef0105049e377861a813706d43bf402386fa0d940938023258215142a79149234a010c0bf809b06a20b7c1c64071888601c4736813f1c8901c60a081431e9d008e09381b5034a14ba00ec15102ae464400e401186fa52fc01181b50dc61d3c3648625297e1e9c0088545232201c4a3181b506ca023ca6b814b002215148a4854f05f2043c1be83652ac60a041a8822d04160ca4a50830c8157518c0da80e50a8a4524007871f015606d42d586c101ad0c360cf81b50a5d00461be92c10022058216ac0a906fa008e01191a481e30df41b282d525820584078801106a2152c8d242d586fa0d942a2854f22fe4692143c47108fe0d3417c82d500320c341b08287274a05da23fc38f069b11c418b8313069e065409c813f03724fb41cb85a50ffa1fd41cd819a823f30e452a834d036a303418b8359023e30c41b893b910de059ca53447da29a21a49aa411f869a047c9f684cf08fa0d340da86fb03de0c9c376908288fb0d340da875088f70dac0e9916d02aa0f4c054841d0182443208fc5251859006600c811e8877006421d41db8032076a23cc019165511c600c94da837b00640de42a580320a9216ac01905a911a600c8a2a88bf006459d4459803228fa21fc01917e110e600c8bb4886b00645fd441b8032315a206c0191899102e00c8c44880b00646354403803232ea1fac01915350ede00c8c60875b006464643a780322f921d2c01919b50e6600c8cac872f0064648438f803229d21c5c01918f90dfe00c8c7086f300645a743678032306a1b0c01914a50d7e00c8c2a869f0064605434d803230d21a5c019186d0cce00c8aa086430064532431f80322aa218ec01914fd0c6e00c8b5c861f00645ce42f580322e22176c01917010bae00c8b6a85cb00645c842e38032284a16ec01915b90b3e00c8acc8563006455d42ad80322bb2151c01915f10a6e00c8b2c852f0064590428f80322c4a145c01919ad0a0e00c8cca84ef006462e427380322c6a133c01917a5094600c8be8848f00645ee424380322f12120c019198908f600c8c2283db006465241cf8032304a03ac0191799014e029959700ea0dac0e741bb817a07b203ac0532b2e0dfca3f81bb00ea08d41478216847739cc11cc1331ea906ee336846880a7176c04c836b047608e402981ba8477232c0e98144847319b40dd41cf8426567c89540a78af61d2c434886b229a1d9c23f850680bf006464c856b0b06017c0058009032e073c7d38155015e011c058803b067a2dbc18d81610472149437d80a6847300646458c81091e326464a82390a5631d48bc83c500fe3ad211cc57b1902108c6078c8f01f615846a6849110e5073e00c8c990ad6017c0058009032e160c025803d020e010c9758427067a058408780a7191e325425f8a79181e14c42488239039e107a11ccc8b192a15ec1e185090ff6212413241cf8c42106c42487fb0b49029e00c8c9927da14a428e832703de124463a906527ce41da02fc019191632642b5805f0472325423685290a4a2f2463a8c8f039e0cf40ab80a526e6219c3f082ad190202d405341cf8a52013c91681cf0142145211cc01900be32642c1856b0472323c25f823b245a05840e7829b2446) (ReplayFast.packedGroup 6 0x59405e80bf01b615a42599479032e07ba06dc011050d01060bc81ed02ca02fc1ef8091011643bc0208467041e036c361825081b7280c06d8f0307ce3bfa107d183041d077e78280db20f1035607080d51e0105e60f68165017e0f7c14581df045a460c0bc41df817a0e0c7108047038600440ef428b83da0f7c0b280bf02f2460c116804f0706160c0b092871f4e1174079823682f30f7c1c181790c3e1614808816083db07b425980110ea507b60b280bf07be07b496990ef230907b6afc8ea482f30e8c0bc81ed20d1077e07284ca82cb00441c18165245a0a1a0b2c38302ca0c9c91680ad02fd059614583df07060c1c2c184b302ca077c3d391be860f0a2c187419f833e0c6418a830714b1067e0cf8a08845b08b49f38e9507d2417a040c08100e90bee19082fb06c10c3e3a9847101ca39da175c37913c60baa186c557014205920a8c41f02a201d20f3c3810162079a17cc30f00310b561d58074856f143c29f850c8567130c891856f0b0a080c1c0812b2ade148c2ab84e1014210c20f6c3f307d241aa0edc4e50989020e189870b0afa020a0e5c375066501d6008807514d6072c047853103b6528416a86a51801076e03a837f0b06072c0478a6b02160e04600816118ea073e08780d2839701d41bf81cb0a4a31ba0e5c07518ea31b42bf8a6b26fe4fb416a4075839609b413a8b35039601d40e7834d070a15ac510862d0d4602f40cb8b4505de2dd42928330839f072c13a8b7a8397072c03a90f71942074c5e882b31951072e87b81cb00ea0e140e98bba839701d40e481cb039e042c16a41cf8392072c00c830106b20d34a5085bd056d072e00c835903960d340e782d50602559460841cf83960874136832883970d342f8829500ea072c2b5847a8397149403a41258e16023a03ac35b06e20e140ca81cb063a076c1aa85c30f72440c4f181cf073216140f6830d26e615fc095956f00ea1d1c09282c50e024fc20e7c2f9070a0df40e7832d064e0d541ad89e32a820e643dc9103070204ac0f6857f081e4dcc097867d00ea1c040d6913c86fb0d340ca4377a7da14c21b2c16700310d6e0b3831c869b059c00c90f704ea2882199c3090e1a10cc9e8884b0a6e1eba198cb61168a278c5bb432997462b5c0298b44864715f43858317025d0b5616a801118750b561b88c5105aa10341ac838510ae44941c48c490f72440c9ca852518950b560b38a5a859f14941de42b7aaca328a00dc01b06d205dcaef849483a307440c1822b0f2220dc3844251a0de419c1f0907a837311641ae83130022090c0e681672a82278c89287b90f7609441d3915d220a161426187c1048e14ec29b9565025e10e4380956f025602e4293852300ea0f0c2498480820715ac7d3815521de018c91740f1856e047a056c1952942040c1c180ad02ce03c41fa858500e60cca056c40b013e0e3c0dc9493020a11b40564103832a5284081801902ce102c0dc82cf015b53440564103832a43dc16a8102863709d4234430f871e09d487b8468861b07b41bf9565081905fe0bf831e85cb0d3c13a837885c30acc00f42df803e02ec12141f3881609d418d41e583e6079216ac167004d0a2e2c283ae82ff0044202819b0602059c0ca834b06aa0a2c2bf819b0e1a04ba0bec0a12511028e0a2834f071e0b549f6839705be0eb410181f702fa14cc0d680a3096218d4043820b1c42116ca8c4087810a021c02d817f087905f616a8203069e0bac04f862305460cb43a9817c85bf283c0cd42d5869e0b541c7840b0d4a0e5a16ac46d001600240f182ab224602c40fb41e383c60e3a168c423091e110204fc5710ade05141c7809f059f0e2c0fb93ed03c6007c13182b30485027e1c7856f075a15c42a5854503360e5ca688a0f08160d3c1b481f70702527caaa816302c2027c0bf42bf826e391215dc2e125190ade37786f319b908ce07d8232856310fc0cd831f02ce0ac41a5830b06aa09d413c830f05360a9cacb42b1833606540b3831e854f19f4207828a8527180c328428f8bbe0612144c13d026e3d32140ce4902623972133c6fb1f86095c83b4265a1de4b8212bc167092109062cd8518845b418483483e51d3107fe180830b0869078e1a7819b075a0aec20541cd86e20ddc12141cb863a073c185837e8093116402483a6835706ac1ee41b5871609b413340f1832a059c078801883633e5c76881331edd0696203842a833f0c5c24641938a4a14a41e0417987d2544a0a8c15108c61acc58e41699eea39b40998f4e82a3118c0a883ef07c23ada0a8ceab07d242220a5c14b002231fa0a5c14b0482074c13a8b82829709b45ea40ab81564e520a0c8030e7d04be1b8858c81a70c4c06941278e160f2a091d5ad057d033e18480ce81e354a40bb40d38afa1c2c24440cf8e1a0dd4376843327420cc442440ab90061692011c179172900762d7952480230df4008858505a254a49618365004654ec00e819f013248940a84049809210fa04dcfed01a63c22024c43905760f72011c3650022136c961802329a6152c00c858505a20df4a9493ed036a1b8c65a809b009202ac06782891c421b1c07884790df607fc490879306360c3c15d837881e3064c04f82a6819f0df4008858502c2008c37180ab0a3e32d4024836509b64b0ca69809b0ab20064168952927da06d406784f701e2)) (q (ReplayFast.packedGroup 6 0x3340b380a30716007c121842306e60c1206ac17f01aa01f2042c4b5015e1aec2588019032a02cc0b381050202027c1b4815701b6009c0c490fd13e251cc1118347010a584c10b40db84c60a34236839081ab19f41a7823d02ce0c041ac840e816706540b3809f292501f6205843502ce065202ec1970c7a0d8a015c07f1ce5000e001800d00ba00ac03e80db04f209c40598b6f02162d0c9f6808f04661e141fb40b381e600aa03ec02b01aa038401580d503be0064259800304f209c450f866f073a02cc0dd402b83ca0354015800280bb0354001805d01aa074c06d827104f20034001838116ce287c03e85250a56187c047809106ca2d9206dc0db15fa036c13a8abf01ca03ce0e980d481cb0a6c06dc0d501b60b8c070ca0b04ea074c50240db800611d406d82a30b06000c1c0810b15aa073c0b040db86b2003419140d581aa000a006c003001a035615283c92a410036001800d00bb0794015c2030289003600180e301b2037431681bb001a00ac00c81df096608dc71292cb230900ae0158003070206ec9f680e301b2037408583930682017406a809101b60cb415085a11d49036e0488e25008e039206ac4b50a560cb415082668057074c0c84003800600ac05784b501b502be01582a503ca035407980ae81ab43dc00c84bb02ce098c05140af81aa0a9405f80d5037a0654057919b0462398c0f2802b0006038400c807d05e60ab416e829701f618140bf40e189620512057c1e5037a00241b580af2a7608c206ac2a503ca084c2ae402b81c20a940f282130aba038415281e5042600ac192825301a900ae01585dd0495035601585dd01c20794152832501e60374071838302b633fca85402b81c206f40f282a50056466c06a92ef01e500ae10981bd0016002401592110f410386070827b033e53240ee419f86560384031827b011e067c11f427b8a52000a070c0030a520cac07041df873209e413d8a7681c30384047819f03bd0e662518a148497067c070839b1f8508fe38f870b1e5a034483c41df8e3e1c2c83c41dd833e0cac047871f0e16077a079c1950649038607080e3033e398a001c091033e000c00c807f01e60cac1cd8e6281e70cac1cf80f301b706440e980da81e7067c001801900fe024473180cd1c5e0e640b380d919f20e7c2438583047e548490e80f30a7a0e0c021856b1d2a0584a4982d50f4e0904292842103ba2d9c3a08c8e847f0e7c2c18091033e000c00c807f1cc60e640668e2f0132074c9ed94c301823a1c19e834700de167c74b8e9505023a6c35f86c5047e3a7ca50824a873f12dc001c00321ee07921cdc0dd01c63a62001c32b000606440cf8091016a08c41ccc0dd01b2388a015c0d500560c92001c32b0732548404884b3033e000c06a4117822e571a1ccc0910966067c19580b501a909ae71580cd01c638ca125c24b04d60b545de827915910d6e84c90b705123b1a04ec09d06b50e5e7f580751fa50dfe75d825d1d890df607084fc83bb077413c849086f30c3c02a8fde84d709ac13682791595036e26080da86cf01041ee427d81e209f42484191832209e413d827116d90d9602a8e6686b7112c216434d8b02463a199c4af00310cc6229845702a50cbe00483c083eb106c0ca830306de0d641b386ef06ca0e240fa87bb0ab21ea41b593590ed90aa61aa82a8865304dc7ff408d811a0e7a137cecd219a0a4485e40db8652036c1378ac48653036c57d426b978209ac57a431d8afa1c2c097431987be189a03ac3f100e90c5624e8074861f124c03a4307895201d217dc3ef00e90bb61f6807480f301e403a429387d601d2148c3e900e90a2e1f3807485130f9403a428187c601d212ec3e100e9096e1f9807480bb45cc02e401b802a006a12ac2890501094618195648433084c10c4123a65a048a055c371015506ee0dd86a280bf004402f405980b20a4a10dc0a1043508d62b58fa7007a44420ffc1ff05f508b60dc83dc841f059c04a407f80fe01d2104c3a107361bb42b1832f0fee4e420f6c48500e9065e31e8a7681ab0354ae14179871609d417640db84f2036a079c0f3156e09d457940f384e209e45b140e580ea0a8419680910459036e13d826b178d02c637e9176812f08b403a405da2c24c0412e4055878a01d2020c1b9087d000e00880410006160c187817f015a0c9a001c04100061144230838302c6058424f800f0e550106001845108c2010403a858500aa18a41e880da80ab19ac04b805c8007004405880e50006010403a84b10c5a0152058c0e5061e05e41954055a4c219a48b2400381ca000c0208075070602c40cb8011061e160c2b4922d0a561c7c0b0815b0bba003c1c1816101e6010403a84b102e6055437d83430522127c22e842902a218a43178054832f000c008832a81cb02c423640db808201d406d84b1077211b206dc03b08d9000e0208075096218d4001855308d9025e11a86dc8007010403a84b102f2036c351804100ea12c40bc80db0ad251e435086350d9a023c38f8245017e02f412d82550006082404b80e503de1c2c003907d2082173cb10906c81cb0e0c29040db8d4201d431a86cd0e3e091406d80e520f241b483e800701a2173c796962104b641020bcc04100ea12c431a86d300220c9cae2858302e5059627c805c808301040b280bf002205dc19340418082) (q (ReplayFast.packedGroup 6 0x168476e403783f608142f385e10bc618c431981c900f200dc02e81df1d763a4476a88bd23ea1e3434e9341218209149148eda80f3390471e8e3b1c8a018401c88bd0f1a1a749a090c1048a48a4723405d80ba136400b82050bce178431886331cf23ae414e82270592061a02ec4d9006e07ec10285e70c6217340e48035076a1f143e7869d0ec2506c73a80612682430412292291d0100d631980170c620b22011c061079d005e0fd820501a2179c2f285e10c6218cc0e480570292005c0d188bd0f1a1a740fa81c90c6618c42f280d1040a07ec2f3805700ba005c2f1811b029217840d188bd0f1a1a7401a82891ec6136401180d6806b3aa482190870c264d040fb9094802f01742f380d100ae07ec10285e50bc2178c31985cd0392495400b90931d52410c84b8f5f1f0e089c074822f026600d484c84cf0a3614c200bd255078601742f380d100ae17842f186330b5e072403c80ff21aa03cc00b8f6681ff034492a807900ba179c10285e50292015c2f18633039222f43ca87cd0b5e173403f80c9003210bc1da82c51e2613641be407980ba179c06882050bca052402b85e10bc607247608ec51c86395445e829d09b203fa02ec1cf00ba01e2011c5e701a2015c0e482050bca052431985e1034622f43ca87cd0b9a008c1da40798bce034402b81c9040a17940a486330bc2068c45e878d0d3a01e400c41a383e6424a03cc1fb040a03442f286310c6607240fa86330c62034410285e503f6072403c82150c2606bc9148245034e068c30382c703fe0d6a02ec1fb039e08142f085e50bce03440a480570c6218cc0e4805d00fe3b0423781f4842b410c144904683ff16cc3099137035f06bc84a41f59d523ad474581f5268207de122922880bb17942f084670c6201720e7c20501a217942f0863324aa07dc2a484eb039e48dc29a41f7840a17942f086310c6616bc0fb8467058a07fc02ec0b5002201720fbc633009e07da109c51707a907de31981f6839f006427585350b3a073c7fa401789b204cc00b42018c6218cc25e41ff80fe09aa011c42f03f6081406885e70bc218c431981c90972015c011821d13e251443c6869d0ad607dc80c81f483ef16c42d795ed22ee587496441f583ea3ad474592e71d8507d614481af0c26411a011c5e7085e12e402b85e10b5e07d421784b905aa07dc113842f0972097c0118525011e015400c807f1d6907de1629177210a1ba20facec103e60b140648f3683e742c41448ec083db39a41448fde83cb1bbc29641dfa04a0a2474140d18c6218cc0ef80d1062a052a071ce6505223f42068c0d10c66077c318830f0bc217942f380e31fae07945c582271f4507962f085e5090e02d423340d18bc21794243863103be18cc18784670bce16bc17d825d01a2038c0f681e503e60f647f141f385f639b20f6cfa507b20b1471641e5844e02d45c541df8c660c1a0eec1dd04ba0a4475641dda1160bec75c41cf9f2604dc76441bf9cca0bb473541bd837e06f417d82ed1d3506fe8308e9900ea41c20dece9504b6418a0ddcea520ce0bec83d41b585f63f520d7c28905f642ca0cfca0f248e0eca0cbc2891f19049e38f81270001064686e8edd21d20a44af690c483174dec6d0833b226105ee0bd825d05223aca0bdcebd05f6423a08dc11b216a3b14144909682f3432c17d8eca82d30bb403a8ec082c739cc7ee815b85123fa20a7ced921860a24853414980ae556401c8ea88237046c84682911d5d046e17d837e814f01540534119852639a207ec16901fa04f40988e5881fb0afc7a540f5872e39a2079d0b107b63e42070c0e101e63f5412e8fe081e70bb41458fd081db01fc0a440eb81a604c404140e58dde0cda070cfdf1fa60a047f540bb9d920a2485c40af8d1a02ec08d87ef03d90216008801921ee017203ec44709d1014e1c0815b051a058c2a782b880830b841c5400d8022121c25a84b100a601f40068003015e06ac0da808504da0102057d3ed08264f941a08118801b00640ca8167001a07dc10a8381013e54d487a854f2a0901f625884b50032121c03e8167015e00441c5801f03ee108c13183c7048502be25884b5015e01f206dc64d01d502be00c8167090e02bc06ac011014502be00c816700220e2c00c8167010b007c2cc824280fb12d40bf8195010a09b411684b5010a0e140bf84b100fa07d40bc407d810a01f425a8385015e18d40bf8359032a07fc029856501aa0b9411e836b0426062c06d86c72a3e03b44f8912b0f761b8405280a90fc20b441d48383035e03f41a880f5040211e206dc3590d961934a5540d5896a065404281ff00fa06fc0bf407d896a02141c2819503fe05fc2588019083607cc03e856506d60354a47817b0dde0d6439e885b10c21eac3b4829f066a0e2206ac38500fa05fc3268371029d021600884b5032a0d3c0bf86ef0962006420582fd0716159404f81f7273a0dac9ac4053802212c425a8487010a19f400c8053036a0734070816704da06541ee824706aa0392029c01901aa059c02940d5832a0a1c33e80d50696066c1aa82a681ab014c1ac80d480a707dc029800281ab09d413c840f04e6014c17a40858cfa12c425a801902fe021406a835d01b609dc205816701cb0c2c20740db890e12d425880850032035406d82fd064e54aa070c01f05be4de206dc0190cfa) (ReplayFast.packedGroup 6 0x103c095812f0cfa1c0489e401f810607c40a280c9035a01040278053009215bc1438381003e15fc187808709861614095956f0aae0c3405c80bf0842086c02d81e702b2066c1a0833f0dde104c380872f0cfa4e6c4244087808214ca041c041009e05140248203039a020c12182df003e1a341878087011e1c2c05340878afe15bc26185850566155c380842126c9020e0a2820300a609b40dc82b08083012402080590a4e023a029c0492942014c172405984ea0be40b38049294205144f182eb00a7080c0d5404180b20124a50834f01921d4c0cd86ef0082021c7708053057655b40474041828a00340648287009201041c0956f011e039412181ad25b5010604c80bd0142090c8d7804080b30124a5082f900fe0d3c0cd80cd0dde014c04780d30266020a029c527009300440a280110035009e294852b004e0044047870b0afa160c0248a79041203e4029885522061fec3a385a506da53da029d37d044a291a024c583011e0064055810f02c20e0c87b8a18804f004400c8a7121ee137a00dc01b004e0d2c00d802706c20d3c0b3837106be0d3c1439124804f009c9f6852e804f006c0bf80270092014c00d817f004e01241ae805904a20a0a02cc56308890126024816700b20c6a029c3b705de0c82024c26d0091009e0f1801b81920da400d838f075a066c04f80b30ac6055c0828101014a009c87b818904c602a41c58243043e014c04781c3003e036ca3e4053881653441d640278036066c056838f01660404082836900a6009a00dc1950192059c00c90f7063e19ec00d821f0159034637680cf819e04c40e540cd86aa0d740cd40c98022000a05dc1dd034502d62b5858302d9016687b801902ce035201cc6bf097100de31f80170c6d00d685490c505123b72012c06925a5005e00b80d10bce17942f085e30c6218cc0128057006a00e40fe92670236068c01b829920320164353811f2bc244043a8405d83da3f4a02cc1af1d8500e62f380d1004a015c00b85e50bc2178c31886330b5e072402e90732126435482580391f321e3434e80b507b20b1479b913b00b102d600b80d1004a178402e90730bc643542f380570392179484980391f321e3434e904b0c6242c40309341218202d202cc0591d8641d494e924921b501762f380d1004a015c00b85e50bc2178c31886330b5e173410383d92276017412285bf049901760e4822700ba1e3434e80bb207e4d0483440bb8392089c02e8791106e1e3441d869d01764d0484390b521660a6402c86a7108e4acc799811f1e0e10bc4a582c08177413c823904d0532522c3538f27023e063c707405d80ba060465e9060816b091491490d2806b034401285e50c6600d40fe926700f302ec84d4035804a005c06886310c66072401a405d8072514416b8f99044e435201bd06120d20a2474c40358bce015c2f285e30b9a426c82895f7007206143c6869d0bc6437c2f090d90bce015c0b785af0b9a406486e86030c8a01641fc8f3f0dae0b1487090b92bf613d2016c05d1dc100962f286310c66009401b802d00f212f405a9267271200d205ace931e52031c7de4079805a00dc01281fd1e5203347de40378c6218cc25e85a10c6218cc00b85e50bc2178c03c8093006d01e631980b50b5e0b140128079013b41241448e9280f318c431984bd0bc2179425c856900f216bc16285b100da03042c181c7035a013ca34803501b20374714809d0482127a05ac633004a18c42f2802d208a07f425e8eb301ba0ba203cc0a1013211aa02ed0ab0512431a01ace7302b60ba2012c1a10c6218cc00b85e70bca17842f185af004a00d40d0820707b2072480c8093006e3c8479a8f471e4a3d2479782270d4e0e1c3d140378972018c70790ef25a6063c2a8853104fa4fb40f79082806b18cc31884bd006a52343a84035802e179c10386330b7e18cc00b86310ea20dec1c690190f5900960d08025006a16bc31980170bce081c1ec8631097200b489d8249017206842f385e504c200dc59e80b50a0500de35390c52152214481d4035817218c431980350979009606680b90b5e18cc0d080170bce081c1ec8631097a17942f08025006b00d489d8260806b087405c948d0aed00967eb8fe32c4e3eaa00bc5e1040a005c01280c9019a39b2012c017019a005c01b802503f608142f381c900ba397c730887118e600d202ec0c9002d00d62d785b3029a075c30382c70f2e000200bc017004a100410286310c6600d49c385a1097900d600b8025080200d42d08f20806f005c01284010bca00dc00b8025080208142f28e31019a399201bc0dd09e100960128017005b168431880d6804b009410285e51d66423c2f085e5004a429c01285e70bca408431885e5002e009401b81c9005a22f43c6869d2682184c1229229215100de0fd945f2089009631980250512005c01a85a101ba3fa2012c205004a005c01a85a11d7900d61008016804b005c3188633004a017425e820503f6005c2d08e92804b1f143c68037002e08142f385e10c6218cc2d885cd039200d403c803928a221c40c29327076a0bdc14a8e27099e1074ad08043013a14c429a856b004a1654a7d4079840a035c2d08e8480bb072431885e7040a018434e9341218209149148e810072005c10285e10c6218cc2e681c924523b4c43887950f9a00d41da84cf0a6a)))) (q (q (ReplayFast.packedGroup 6 0x3acc12d90a081bf059c64440cb84ba38fa062c0e5136902f674b85051d4502ee0b38c82816f057c0b0838325d1021e0438f87032e3952043c08705220bec7c240b59ebe390c1448f62810f021c72840b181ea096c0da40ab9cca044407f80d71cd2022417695ed1cd5011e07492bd094e155c02380b6813739ac1458e668133026c0a7809905223b4204dd0d121720a4c76440998516053a044c0e304ba0bec7334071808e02aa003c07100a2001c02580bb01620a446fb80990256022404d40998096001c04c40b180e2001c02590b101be3f8a044c0472362571c0ed845c80e3001c02580bb00a24a1c68180711db204ac0a28047022d01c6003804b01760144943801923621e04088808f01fa01c43d382e70a010146025800700a23ae4760828b1d950146028825b052242ea028d0cb052642c2025c0070096014405a808900320cc4018c0b9023e00c2044c0bd0172047c09e80b10063400c2778457088e00c404440bd9fc60a4c7fb40b19ed60a4c7b24051800e02f495b92870289012e05f8ed88063012c0779110800f001c0188051017e3b6403a80bf21cd0146018800702d205e2018c60f20b20b140a4402981660332003c0b100620314028926701ce047482981d524ce414c80892491f2a001c16980210f361e748c4924d019613ec097851102224ac422e92d91ed63c3481891d1005217342d7818522ee0a5420e40cb814e432c2f480cb1e81047607380f7abda460c00481112b8d039e018909d0c1e02c40aa8031213a183c1628f3100a2032c84940b18062039c84e90590161039e1658193001245dc2d78111077503167008ddd0bca0672058c17d003101460188ead1d961794307805128b20efa028c60f0bca340caf69183058a002471a83c10342111c2278ec1018a389a018c0511d5a039c28e8031200603f400c403181ce044496c8e7f0baa147472c851b000e14440978d030c421174713926700623a3c07b80210f3646240c282950e4e3b5494080b081cf068c27681a71da901460ca807f04b6006405381ab09f6044428d851d25b2001c7c880572ab2499c02885d503d2412c16980210f361e748c4924d030a4ac408e82951ece039c16d41ab8032029c0d184ed21aa069e9248744834745e41ea85af065d029e05c811f088e029c044851122f20f5400a84cc832b096c84980bf214d02d605a909d1d5a0a4c84540b5816a01d41408eb882fb3e247eb81371d5905d6224822082ab035c01b4151a15a43241448ee2822b406408a414fa17e096c75e41158d4e00d205ec0bf029d029e07480a6816b42ec1448eca8157012c0a240a7823e139404440a18c1e00da032c065217e423c03a8ebc80cb019414082931d6502262ab80778686029a032ced10512428201dc0770b26096c0d840138026404401d8013237e019481380bf0346054201dc03b00ca004c05f80892686010c808815101424dc2044c1ad00cb004c05e80bf009e1b0c044806502221464ad68151237e002c80a406580261b0c04480bf0156054403285c721de0512055c531025602f402780b481134044009c0130031018e0a2817d0555004e02780bf017a04ac03186c30156004c03780e08027018c36180ab017e013c05e812b01b61ae4044801302a204542988f23020e528403f8155027206f4196820b08b643d49d441559caa39441768e56822b018c36180ab017e013c05e812b0d720224009815102224b2432490150b1610440059110802702449698013002a40542ab928902ea144c2638195036e0454842408981120552055d00304b20512031c0ab025602f405f804f00c6068c0d340638cee06bc03192d3035506be095815e835b19dc0d5c0bd094d069e0a895ad016b409c272800b016902ae92480bf034e023c165842b2bda1c2c05541a7809e02f40d38013202a4b220d3c12b017a013c8bb85b90d5e1044245406f8292058403785e90706135c96441a389ba00da0c1c5d9030608ac3c687910d3a20dc9a08683256500ee01e803b02890016002879c830f17940c340b5a02a155a00dc0b50035009e013801a83430d3400d419b8792006a0cac2350035064e167801a8207040c00d418fa782006a085c10b0035061e0c9801a8303089400d416b82d6006a0bfc2e9003505be1c9801a82db0e5400d415b8d46006a0acd6170035055e213801a829b48b400d4149a21a006a0a2cfa7003504ce917801a8263490400d412f8b02006a095c5970035047e2ca801a8223149400d40ff8a56006a079c529003503a62b3801a81cb160c00d40db8e9a006a06bc4b300350356257801a819b168c00d40bf8b42006a05ec59d003502e62cd801a816715ac00d40ad8ad2006a055c0ab015a3b1c1768ece815b01d417d90ce8157427c758825b2131029e00d854b02aa055c0278333003616841a48d97009e106468581371aee003c91640a3a732006a050d16d0035027e0e9801a81333b6486c82912185021e12e8e528037004400d40838016002401d82aa803f08441058327035a06cc90f401b803e006c1938083050e54ac0b380a302220d9a00dc0d72942006a041c01105f101e672e8e7302723a9202dd1a70a31016631f80172285014e0bd807880930c4c0f24041863a023a00fc01101920be414381450702014c04181f1035a007c0b3827500b20d5417a808f0afe) (q (ReplayFast.packedGroup 6 0x39403e400f84ca022a005c0f3003900265138a1d023228ba002c143027204fc043800f1c82032c05a40038006052470780e5016d000e00180b9001216bc002803107ae054a002c003000a00340424005801216bc2dd8003001a002c00b8005005e028402c90190c7e18440b18151006a072409b8eb300f23af4749941d055e14140b882d300423a1401680230f36177c36b83fa800b000c00b80090b5e16ec00586210076019403c8619055e00147714009800602e4006804f006e00ac03284b907aa45dc0888159002a00242259110807701d409b817e805f0ca4768402b8006047c0278031002e01f400c40178016095411d40038006188404c8017005e3b241768eb30c42026401585310a363b8c8bb9281000900be03a825b21364924870872728aa437a015c11107a9005e00186210132186400b807504b6426c87096570a85005e31080990c323b2477182ed1d66595c002c7271dc1000e00580051da2000c0028ed1002e3b2401b802b1d7a0b140028ed1006e00bc35b8edd1d9200ec71c402f800a3b4400b8ec9006e00ac75e802f035213fa017c0051da21b3c01b402b878601540bd81110f01005e0028ed1006e3b24027801702f63af401780550a2604bc22e958e802f02b401f40039d921844305860f0c1a000c7498edd1d7a047416984730a0a008a002c04f0016005c8688005250e3da42c9801901ee42e401590e1005e1844001924f20a100be07b880b00aa04bc08881650176148a015c04f003203dc85c85e5235a183402c8055025e04440b2851308ba571c96c90d91e1608a402b822b22b228bc51386ed21bd0016005805324ce57b4924905109f64384169802b00060014010402b80a6492487095ed0222499c8289183213600bc00580810276164c01081bb083a1e6c852829523120a3c02b4017802e00ac04e8052805700ac03b8084807f084c066403b88ee01aa015c00b250e095411c401785f6038c00b8019200600ea00bc2fb01c6026400580171e464c2c82a803b0bd24dec6d08f4321d6064423b824f0ba6062c2d640178132013c09781110a36144422e92d921d61134787903524ce014482a85d9045608ba005c1171f26003403780d500163e5c00b80a11f1d005e0058f97022e3e4c03780d5085e00346bb802b1cba011414481c9002e3e2c08f92b71016115480c83111dd218440258f9d009a3e040c18f7c8057002c7cb806f022e3e4c04882051f060354006811f20323de40498f9d070e1e6404a400b822e3e4c03780d51aee047c0058f8f050201f47c5400b822e3e4c03780d5085e35dc01581c500d2499c0ec842b1f3a43bc7c0800b007e05647748f7d02ea07447cd406f822e3e4c7bc806f0832037472e406f822e00e47c94045822e3e4c006863e805739741ff80751f1600ac053801904aa3de2015c3ff006201d47c5401d803a00443a8401f8a3a01ba00ec04f007a04bc059816d0056011400e801f00c900760b684b921ee00f401b80a1003a0454025407d88ae055c0a2836900fa07e2023d2bd08ba011a011c85324f6008a02ac06b00aa023a06bc70b0766082409a93a0819f15fc03540bd81f2060205dd5d30a8d024606a8090800700440e48002813b028403bc30f00d501ce385819880d701ac006816c80d701dc03580db013a02f405f80bb00e65344602810b187d02ee0358077013a036c05e80bf017652840b38c04817f1bbc1ae80ea817b29bc00c90f704ea289204ec07701b602745488a6f02222a3c376947110b61d949f684652756297a04ec07700d6036c047811102ce320c37693ed019e30fa03bc06b01b62a5c0b38c8a80d701ac03b809d01de334a04ec0e500ee049c1c0952900d60d6404e832313c600640bb8a4c813b023c03bc11100d60dc404e826d00ed0276006812f01e611b43cc803d00e2404402e407794722f8413f8bd880d7036c6458a6f00d652840c08c8301f21bb410481cb011e4fb461f406b81b629bc645800d180a01ac3778c8501a6186c072810f0f322efa035cc8b180a1bbc189811101e6320c37d856301f63fc40f282ed09c500ae008800d02ba00aa02dc06500b23b8a015c0bf001a00ac02280c9039202140b3807f023e2db406f8269178e1e648088065001a2db402c8037203205442fb8611003a3b747598703013a001c34382690e1a175c0c64045816600c403880a3094e054c1618132805702fc006802b010900e600684b8803f4044037400d801a035c00c807f00b6003401e8011019202cc06b80bf00d605ac25381530302086490e8045003e00e420980e680d7003401e801100d6041408380430a624fb419381ef1c460364731406b80b6003401e8077002202cc07280d700d601bc3cc81610036566c1a3838121ea088c0368103064e04340f781111c9e023c38f80bc82070324006803d08121b14a65406b816601ac00780632479016e006803d002202cc072815b029217ac0a6816b0702010c05f805b0a620424073c32703de3a9202dc07701660f4c02d403d820600f42e38e0f0291026e08d95c704de026c149828b1d89026e75d825b2169022604d80e680bb022402e411da19243841488ee282331c342aa4117890e05b207ec0b301b6063a07ac35302dd03be4f1812d184e042c62f409b81360a4412d8fe0816303d405881be81cf3f7c08c8fea81c7) (ReplayFast.packedGroup 5 0xae87b802b180e491c06b402b81ca05cc0c0810b086e03e41d08c40804b0394a50802d17e500169f6800d0222001437d80f3001e002407e8c4717e6310452c849103de0c9c07d84e30ac641dc1768048800b03949f6800d01e6013c088800f0012032405980fd06d206046238c4114b2055c08281010dda007c01e809b056a45ec9f49569012e04e40028087029a081c09481c6801f003c9f6802502ce009c007808f00aa00aa016c3812a5203140a68121046e018a015c02f0055009601880ff006a008e03f800d01fe0444047804f01d200dc016803b004617a4012800d1c5500ee00684a7028a421436d805d10ca02c201bc0e509ca13bc0234035806204440478019006a43dc4f182bc806b5284018c00f0062009c1bb4031801e4fb401840338146055c021810c8063023c00780f5064500be08780c4805b023c298802d034a02aa016c00d00470de4035400f870a003c07f8111294201540f783270046059c03f8fc11cc6020c106402387620dc4011400f8012003c00c90f704ea2872007c0e5001a02cc066800902ce0c5c0168c6306e200bc079807f05522ffc0c080f90c760d5c5af90f70246004c0078c58805f1c7c046402d862e059c1ac804102ce0024079807f06e20d6418b8385224a18ec07c8181064e07845fb401d81ca0072014c0db005100ae0a093b880130394004801d81b6003401440178112005c02e4009858e00740048167059a00740048167058e003408880f30e1a000428d84f50056005c01e805c801f03240068315018639a47e186db001e081403480e0805702248eb80e080130074181836f0e1a008c08882c700320c0c87b82750011008e00c8027011e14c42be827527a243dca508a2f0dde286a010c0f906a6028a00ec0e5058e0074013870d0042023c02a853910d2453415b810f0f3228cc057806a8043007453c8019022229c40108867220a513c2c44021a6a601aa00ec30901920724350870d003a0084011808f022600ac07f8c8f13124d541ba857d01a621a443593d1180e56040e0803305b21e1c8a686eb06d2060419c82850a8217fc15b815701f20c6403080a5028e20a4063807b0eb20f32015c023011e044c386805508fa0ada011c70d003a0c2408880f3004612440c0810508da2f042e480e506d2055c006816d019243dc0c4801328fa5412011c0cf2701008616380010e3e13d4088915901e601fc072800d0222147c0b08149068a0cf403b8ff11cd212442ad8e0e803b133c18482c7001a5344047801d0002544401086ed1f963fc4079946100fe3f94737828b24963fea010c00d00bd007600680d100bd005e0388186802b))) (q (ReplayFast.packedGroup 4 0x55a00fc00b011e001400b801b021e007400c80d30041006637d8007200a095c8784017802e002c298401781aa001c0b640058166032404f819b001614c4003871f002e05b400f84170032008c00280270001008e477900880330dac0ab80a92b36030403694cb0065004e03387828007000c076400f801e004c0118018800b0014039402d800a016a014c0050109009e002820e804b00140784023800a0bc2010c00503d5007e0728130803b001433b4019800a2db200bc0050d35004e002814a801f197417f400d81ca0032001c10f000500362f4833b02bd002e002800a8013035429840078ea200160028007001203fc0114009800e003c00e80090032311c6208013011e039400680b301e6013c002801f007a005a00cc00f001a017c003800f003a00149f6808f0e160004009810b018a301c173831303c1004e06b80210411001e007801d001229640138377004e013c00e800f001229640158018800b0394006802901ca0014047800f0012003405980cd00be009400c802d01fe5284009803d000e00bc0cd80c5021e034c2d3402f817e2fca016c02d188202fc10480bd17e500b60cd810b018a043c0cf80bf180d009600780050012009452c8027009e14c4015c0e500590096006800f000a023c004805f017e00ac07f804f0049) (q (ReplayFast.packedGroup 2 0x10540164003800e00040b383170222023c0098002800300140008007001605b429880d50045000600f80050df6002400b801b00420c4c00c800f02ce3f2c9b4800b024a0002007c00f1901006601080250de617f45ca4009800a001c00c800b02da002400e401f800a005c005801f0047006c1b4810b0722) (ReplayFast.packedGroup 1 0xa400880030002001c01c816c8007000c000c0ff0001000e000807f009e001c001803d001605b400680150056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36443 : (runProg 6 (evenMask 217) (s36443,get4 s36443 0) p36443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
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
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h60 h63 h64 h76 h78 h79 h80 h88 h103 h108 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s36443 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,(R Z7480 u80 80),(R u1 Z3 1)⟩,⟨Z1030,(R Z4714 u126 126),Z1030,Z1030⟩,⟨Z1850,Z5598,Z1850,Z1850⟩,⟨(R u49 Z2587 49),Z6656,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z161,(R Z4072 u76 76),Z7725,Z161⟩,⟨Z1254,(R (R Z5019 u76 76) u126 126),Z1254,Z1254⟩,⟨Z1999,(R Z5723 u126 126),Z1999,Z1999⟩,⟨(R u63 Z2795 63),Z6802,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u78 Z491 78),Z4354,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1419,(R Z5374 u103 103),Z1419,Z1419⟩,⟨Z2206,Z6008,Z2206,Z2206⟩,⟨Z2999,Z6984,Z2999,Z2999⟩⟩,⟨⟨Z905,Z4520,Z905,Z905⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5476,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2409 109),(R Z6309 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3427,(R Z7331 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,(R Z7530 u64 64),(R u65 Z31 65)⟩,⟨Z1102,(R Z4956 u76 76),Z1102,Z1102⟩,⟨Z1871,(R Z5626 u103 103),Z1871,Z1871⟩,⟨Z2628,(R Z6716 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),(R Z4102 u76 76),(R Z7758 u64 64),(R u65 Z233 65)⟩,⟨Z1330,(R Z5042 u76 76),Z1330,Z1330⟩,⟨(R u8 Z2045 8),(R Z5759 u126 126),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2840,Z6836,Z2840,Z2840⟩⟩,⟨⟨(R u79 Z550 79),(R Z4392 u103 103),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1444,Z5398,Z1444,Z1444⟩,⟨Z2235,Z6092,Z2235,Z2235⟩,⟨(R Z3049 u124 124),(R (R Z7081 u64 64) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z936,(R Z4546 u126 126),Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5510,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u108 Z2478 108),Z6369,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3506,(R Z7400 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,Z7586,(R u65 Z65 65)⟩,⟨Z1146,(R Z4975 u76 76),Z1146,Z1146⟩,⟨Z1946,Z5656,Z1946,Z1946⟩,⟨(R Z2680 u124 124),Z6755,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4276,Z7789,(R (R Z349 u72 72) u103 103)⟩,⟨Z1357,Z5327,Z1357,Z1357⟩,⟨(R u45 Z2089 45),Z5802,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2874,Z6858,Z2874,Z2874⟩⟩,⟨⟨Z579,Z4434,Z579,Z579⟩,⟨(R u93 Z1486 93),Z5431,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),(R Z6176 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3183 u61 61),Z7158,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z984,Z4599,Z984,Z984⟩,⟨Z1762,Z5535,Z1762,Z1762⟩,⟨(R u113 Z2515 113),Z6444,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,(R Z7435 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,Z7689,(R u1 Z104 1)⟩,⟨(R Z1197 u88 88),(R Z4995 u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1970,Z5688,Z1970,Z1970⟩,⟨Z2754,(R Z6780 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4322,(R Z7817 u64 64),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1391,(R Z5350 u126 126),Z1391,Z1391⟩,⟨(R Z2160 u44 44),(R Z5858 u126 126),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2946,(R Z6882 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4472,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 Z1527 93),Z5454,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),Z6240,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3328,Z7254,Z3328,Z3328⟩⟩,⟨⟨(R u24 Z1001 24),Z4651,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1819,(R (R Z5564 u103 103) u126 126),Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z6560,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3672,(R Z7455 u80 80),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R (R Z7485 u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R Z1037 u88 88),(R Z4940 u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1854,Z5602,Z1854,Z1854⟩,⟨(R u49 Z2591 49),(R Z6672 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4078 u76 76),Z7735,(R (R Z188 u72 72) u76 76)⟩,⟨(R u93 Z1286 93),(R Z5024 u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2031,(R Z5728 u103 103),Z2031,Z2031⟩,⟨Z2803,Z6809,Z2803,Z2803⟩⟩,⟨⟨(R u78 Z504 78),(R Z4364 u126 126),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u60 Z1423 60),Z5378,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2211 u44 44),Z6024,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7011,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z920,Z4525,Z920,Z920⟩,⟨(R Z1629 u64 64),(R Z5483 u103 103),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6320 u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3437,Z7357,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,Z7541,(R u1 Z36 1)⟩,⟨(R u24 Z1111 24),(R Z4960 u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z1905 109),Z5632,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2660,(R Z6730 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4114 u76 76) u126 126),(R Z7765 u64 64),(R u78 Z281 78)⟩,⟨Z1337,(R (R Z5049 u76 76) u126 126),Z1337,Z1337⟩,⟨(R u8 Z2049 8),(R (R Z5766 u103 103) u126 126),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2846,Z6840,Z2846,Z2846⟩⟩,⟨⟨(R u79 Z556 79),Z4406,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5406 u126 126),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u108 Z2273 108),Z6116,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u60 Z3056 60),(R Z7106 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z960,Z4556,Z960,Z960⟩,⟨Z1712,Z5514,Z1712,Z1712⟩,⟨(R u49 Z2494 49),Z6388,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3564,(R Z7405 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R Z7604 u64 64),(R u65 Z69 65)⟩,⟨(R u24 Z1154 24),(R Z4981 u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1953,Z5665,Z1953,Z1953⟩,⟨(R u113 Z2713 113),(R Z6763 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4286,(R Z7796 u64 64),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1368,Z5331,Z1368,Z1368⟩,⟨(R u109 Z2122 109),(R Z5817 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2883,(R Z6862 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R Z590 u44 44),Z4443,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u93 Z1492 93),(R Z5435 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z6196,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7169 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z989,Z4606,Z989,Z989⟩,⟨Z1787,(R Z5540 u126 126),Z1787,Z1787⟩,⟨(R u113 Z2519 113),Z6504,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3635,(R Z7440 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,Z7697,(R u65 Z118 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z5000 u76 76) u126 126),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1974,(R Z5696 u126 126),Z1974,Z1974⟩,⟨Z2764,(R Z6785 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z408 1),Z4330,(R Z7839 u64 64),(R u1 Z408 1)⟩,⟨Z1404,(R Z5355 u103 103),Z1404,Z1404⟩,⟨Z2171,Z5942,Z2171,Z2171⟩,⟨Z2952,(R Z6931 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u8 Z795 8),Z4487,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5458,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2357 109),Z6260,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3339,(R Z7271 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z1005,(R Z4666 u126 126),Z1005,Z1005⟩,⟨Z1825,Z5572,Z1825,Z1825⟩,⟨(R u113 Z2553 113),Z6580,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3680,(R (R Z7460 u64 64) u80 80),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,Z7493,(R u65 Z23 65)⟩,⟨(R Z1041 u88 88),(R Z4946 u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u108 Z1858 108),(R Z5609 u103 103),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2605 113),(R Z6688 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4087 u76 76),Z7742,(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 Z1299 93),(R (R Z5030 u76 76) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2035,Z5738,Z2035,Z2035⟩,⟨Z2817,Z6815,Z2817,Z2817⟩⟩,⟨⟨Z515,Z4375,Z515,Z515⟩,⟨(R u60 Z1428 60),Z5384,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u108 Z2217 108),Z6052,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3011 63),Z7029,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z924,Z4530,Z924,Z924⟩,⟨(R (R Z1656 u80 80) u88 88),Z5489,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z6340 u80 80),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3491,Z7372,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,Z7552,(R u1 Z41 1)⟩,⟨Z1138,(R Z4966 u76 76),Z1138,Z1138⟩,⟨Z1930,Z5639,Z1930,Z1930⟩,⟨Z2667,Z6738,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z291 78),Z4256,Z7771,(R u78 Z291 78)⟩,⟨Z1347,Z5315,Z1347,Z1347⟩,⟨Z2068,(R Z5784 u126 126),Z2068,Z2068⟩,⟨(R u24 Z2853 24),Z6846,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z566,Z4422,Z566,Z566⟩,⟨(R u29 Z1469 29),Z5419,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6136,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7132,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z969,Z4567,Z969,Z969⟩,⟨Z1735,Z5522,Z1735,Z1735⟩,⟨(R u113 Z2507 113),Z6408,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3585,(R (R Z7410 u64 64) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R Z7611 u64 64),(R u1 Z90 1)⟩,⟨Z1186,(R Z4985 u76 76),Z1186,Z1186⟩,⟨Z1960,(R Z5670 u126 126),Z1960,Z1960⟩,⟨Z2737,Z6769,Z2737,Z2737⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4296,(R Z7807 u64 64),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1377,(R Z5338 u126 126),Z1377,Z1377⟩,⟨Z2144,(R Z5824 u103 103),Z2144,Z2144⟩,⟨(R Z2891 u88 88),(R Z6873 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4448,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5439,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2322 109),Z6212,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7199 u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z993,(R Z4616 u126 126),Z993,Z993⟩,⟨Z1799,(R Z5549 u126 126),Z1799,Z1799⟩,⟨(R u49 Z2524 49),Z6524,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3642,(R Z7444 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3946,Z7706,(R u65 Z128 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z5005 u76 76),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1982,Z5712,Z1982,Z1982⟩,⟨(R Z2781 u126 126),(R Z6791 u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4340 u103 103),(R Z7847 u64 64),(R u65 Z446 65)⟩,⟨Z1409,Z5363,Z1409,Z1409⟩,⟨(R u108 Z2178 108),Z5968,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u60 Z2961 60),(R Z6936 u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4496,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5464,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6280,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3357,Z7285,Z3357,Z3357⟩⟩,⟨⟨Z1009,Z4676,Z1009,Z1009⟩,⟨Z1834,(R Z5579 u126 126),Z1834,Z1834⟩,⟨(R u113 Z2557 113),Z6596,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3691,(R Z7465 u80 80),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,Z7514,(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),(R Z4952 u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1862 108),Z5619,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2615 113),Z6704,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4095 u76 76),Z7746,(R u65 Z221 65)⟩,⟨Z1322,(R Z5036 u76 76),Z1322,Z1322⟩,⟨(R u8 Z2040 8),(R Z5745 u126 126),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R Z2836 u103 103),Z6831,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z534 u15 15),Z4382,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u60 Z1433 60),(R Z5391 u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u108 Z2222 108),Z6072,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3045,(R Z7072 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z931,Z4535,Z931,Z931⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5497 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2469,Z6352,Z2469,Z2469⟩,⟨Z3498,Z7390,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,Z7559,(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),(R (R Z4971 u76 76) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1940,(R Z5648 u126 126),Z1940,Z1940⟩,⟨(R Z2676 u124 124),(R Z6747 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z300,Z4266,(R Z7775 u64 64),Z300⟩,⟨Z1353,Z5321,Z1353,Z1353⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5794 u103 103) u126 126),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2868,Z6851,Z2868,Z2868⟩⟩,⟨⟨Z571,Z4428,Z571,Z571⟩,⟨(R u29 Z1477 29),Z5425,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z6160,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7148,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z979,(R Z4583 u126 126),Z979,Z979⟩,⟨Z1751,(R Z5530 u126 126),Z1751,Z1751⟩,⟨(R u113 Z2511 113),Z6428,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3614,(R Z7420 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,Z7625,(R u1 Z100 1)⟩,⟨Z1192,(R Z4991 u76 76),Z1192,Z1192⟩,⟨Z1966,(R Z5678 u126 126),Z1966,Z1966⟩,⟨Z2748,Z6774,Z2748,Z2748⟩⟩,⟨⟨(R u24 (R u8 Z367 8) 24),Z4314,(R Z7811 u64 64),(R u24 (R u8 Z367 8) 24)⟩,⟨Z1384,Z5343,Z1384,Z1384⟩,⟨Z2156,Z5838,Z2156,Z2156⟩,⟨(R u113 Z2921 113),(R Z6877 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4454,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1504 29),Z5445,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,Z6228,Z2329,Z2329⟩,⟨Z3317,Z7212,Z3317,Z3317⟩⟩,⟨⟨Z997,(R Z4631 u103 103),Z997,Z997⟩,⟨(R Z1814 u103 103),(R Z5559 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2529 49),Z6540,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3649,(R Z7450 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z150,(R Z4066 u76 76),Z7710,Z150⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z5010 u76 76) u126 126),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1989,Z5718,Z1989,Z1989⟩,⟨(R Z2785 u126 126),Z6797,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z459,Z4347,Z459,Z459⟩,⟨Z1413,Z5368,Z1413,Z1413⟩,⟨Z2187,Z5988,Z2187,Z2187⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6944 u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4514,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z5469,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6293 u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3395,(R (R Z7306 u64 64) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z1023,(R Z4688 u126 126),Z1023,Z1023⟩,⟨(R u108 Z1846 108),Z5592,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2576 49),Z6616,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3712,(R Z7475 u80 80),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R Z7481 u80 80),(R u1 Z6 1)⟩,⟨Z1031,(R Z4716 u126 126),Z1031,Z1031⟩,⟨Z1851,Z5599,Z1851,Z1851⟩,⟨(R u49 Z2588 49),Z6660,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z165,(R Z4074 u76 76),(R Z7731 u64 64),Z165⟩,⟨(R u29 Z1255 29),(R (R Z5021 u76 76) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2001,(R Z5725 u103 103),Z2001,Z2001⟩,⟨(R u63 Z2796 63),Z6803,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u78 Z492 78),Z4356,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u60 Z1420 60),Z5375,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2207,Z6012,Z2207,Z2207⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6986,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z906,(R Z4522 u103 103),Z906,Z906⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5477,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6312 u80 80),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3432,(R Z7352 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,Z7531,(R u65 Z32 65)⟩,⟨(R u24 Z1106 24),(R Z4957 u76 76),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u45 Z1873 45),(R Z5627 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 Z2645 60),Z6720,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4103 u76 76),Z7760,(R Z244 u77 77)⟩,⟨Z1333,(R Z5043 u76 76),Z1333,Z1333⟩,⟨(R u8 Z2046 8),(R Z5761 u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2841,Z6837,Z2841,Z2841⟩⟩,⟨⟨(R u79 Z551 79),Z4402,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1450,Z5399,Z1450,Z1450⟩,⟨Z2241,Z6096,Z2241,Z2241⟩,⟨(R (R Z3050 u124 124) u127 127),Z7087,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z957,(R Z4547 u126 126),Z957,Z957⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5511,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2485 u80 80),Z6372,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3545,(R Z7401 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,Z7589,(R u65 Z66 65)⟩,⟨(R Z1147 u88 88),(R (R Z4977 u76 76) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1948,Z5657,Z1948,Z1948⟩,⟨Z2681,Z6756,Z2681,Z2681⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4277,(R Z7790 u64 64),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1358,Z5328,Z1358,Z1358⟩,⟨(R u109 Z2110 109),(R Z5805 u126 126),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2877,Z6859,Z2877,Z2877⟩⟩,⟨⟨Z582,Z4436,Z582,Z582⟩,⟨(R u93 Z1488 93),Z5432,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6180,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7162 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z985,Z4602,Z985,Z985⟩,⟨Z1765,Z5536,Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R Z6448 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,(R Z7436 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,Z7691,(R u65 Z115 65)⟩,⟨(R Z1198 u88 88),(R Z4996 u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1971,(R Z5691 u126 126),Z1971,Z1971⟩,⟨Z2755,(R Z6782 u80 80),Z2755,Z2755⟩⟩,⟨⟨(R u24 (R u8 Z373 8) 24),Z4324,Z7834,(R u24 (R u8 Z373 8) 24)⟩,⟨Z1394,Z5352,Z1394,Z1394⟩,⟨(R Z2162 u44 44),(R Z5864 u126 126),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z2947 60),(R Z6883 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4476,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 Z1528 93),Z5455,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2335 45),Z6244,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3331,Z7257,Z3331,Z3331⟩⟩,⟨⟨(R u24 Z1002 24),Z4652,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1821,Z5566,Z1821,Z1821⟩,⟨(R u113 Z2550 113),Z6564,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3674,(R Z7456 u80 80),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R Z7486 u80 80),(R u65 Z20 65)⟩,⟨(R Z1038 u88 88),(R Z4941 u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u108 Z1855 108),Z5603,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2602 113),Z6676,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4079 u76 76),Z7736,(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1287 93),(R Z5025 u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2032,(R (R Z5730 u103 103) u126 126),Z2032,Z2032⟩,⟨(R u63 Z2804 63),Z6810,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z505,Z4370,Z505,Z505⟩,⟨Z1425,(R Z5380 u126 126),Z1425,Z1425⟩,⟨(R Z2212 u44 44),(R Z6028 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7015 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z921,Z4526,Z921,Z921⟩,⟨Z1639,(R Z5484 u103 103),Z1639,Z1639⟩,⟨(R Z2457 u44 44),(R Z6328 u80 80),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3439,(R Z7361 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,Z7542,(R u1 Z37 1)⟩,⟨Z1114,(R Z4961 u76 76),Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z5633,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2661,(R Z6733 u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4115 u76 76) u126 126),(R Z7767 u64 64),(R u78 Z282 78)⟩,⟨Z1341,(R (R Z5052 u76 76) u126 126),Z1341,Z1341⟩,⟨(R u8 Z2050 8),(R Z5772 u126 126),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u24 Z2847 24),Z6842,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u79 Z557 79),Z4408,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5408,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u108 Z2279 108),Z6120,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u60 Z3061 60),Z7120,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z962,(R Z4558 u103 103),Z962,Z962⟩,⟨Z1723,Z5515,Z1723,Z1723⟩,⟨(R u49 Z2495 49),Z6392,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3566,(R Z7406 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,Z7607,(R u65 Z70 65)⟩,⟨(R u24 Z1155 24),(R Z4982 u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1954,Z5666,Z1954,Z1954⟩,⟨(R u113 Z2719 113),(R Z6764 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4288,Z7803,(R u8 Z360 8)⟩,⟨Z1369,Z5333,Z1369,Z1369⟩,⟨(R u109 Z2128 109),(R Z5818 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2888 u88 88),Z6869,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z591 u44 44),Z4444,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1493 93),Z5436,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z6200,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7183,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u24 Z990 24),Z4608,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1788,(R Z5543 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2521 113),Z6512,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3637,(R Z7441 u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,Z7699,(R u65 Z125 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R Z5002 u76 76),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1975,(R Z5700 u126 126),Z1975,Z1975⟩,⟨Z2772,(R Z6787 u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z434 65),Z4332,(R Z7842 u64 64),(R u65 Z434 65)⟩,⟨Z1406,Z5357,Z1406,Z1406⟩,⟨(R u108 Z2175 108),Z5956,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u60 Z2957 60),(R Z6932 u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z796,Z4492,Z796,Z796⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5459,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6264,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3341,Z7278,Z3341,Z3341⟩⟩,⟨⟨(R u24 Z1006 24),(R Z4667 u126 126),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1828,Z5573,Z1828,Z1828⟩,⟨(R u113 Z2554 113),Z6584,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3682,(R Z7462 u80 80),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,Z7495,(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),(R Z4947 u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1859 108),Z5612,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2612 113),Z6692,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4088 u76 76),Z7743,(R (R Z193 u72 72) u76 76)⟩,⟨Z1304,(R (R Z5031 u76 76) u103 103),Z1304,Z1304⟩,⟨(R u8 Z2037 8),Z5739,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2820,(R Z6817 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z522,Z4376,Z522,Z522⟩,⟨(R u60 Z1429 60),Z5385,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u108 Z2218 108),Z6060,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3012 63),Z7045,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z926,Z4531,Z926,Z926⟩,⟨(R (R Z1657 u80 80) u88 88),Z5490,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z6341 u80 80),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3493,(R Z7376 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,Z7554,(R u1 Z42 1)⟩,⟨Z1139,(R Z4968 u76 76),Z1139,Z1139⟩,⟨Z1931,(R Z5641 u126 126),Z1931,Z1931⟩,⟨Z2670,Z6740,Z2670,Z2670⟩⟩,⟨⟨Z292,Z4258,Z7772,Z292⟩,⟨Z1348,Z5316,Z1348,Z1348⟩,⟨Z2070,(R Z5790 u103 103),Z2070,Z2070⟩,⟨(R u24 Z2856 24),(R Z6847 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z567,Z4424,Z567,Z567⟩,⟨(R u29 Z1471 29),Z5420,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6140,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7137,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z970,Z4568,Z970,Z970⟩,⟨Z1736,Z5526,Z1736,Z1736⟩,⟨(R u113 Z2508 113),Z6412,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3594,(R Z7412 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,Z7618,(R u1 Z91 1)⟩,⟨Z1187,(R Z4986 u76 76),Z1187,Z1187⟩,⟨Z1961,(R Z5672 u103 103),Z1961,Z1961⟩,⟨Z2742,Z6770,Z2742,Z2742⟩⟩,⟨⟨(R u8 Z364 8),(R Z4305 u126 126),Z7808,(R u8 Z364 8)⟩,⟨Z1380,Z5340,Z1380,Z1380⟩,⟨Z2145,(R (R Z5826 u103 103) u126 126),Z2145,Z2145⟩,⟨(R Z2892 u88 88),Z6874,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4450,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1500,(R Z5441 u126 126),Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z6216,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z7200 u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u24 Z994 24),(R Z4623 u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1811,Z5554,Z1811,Z1811⟩,⟨(R u49 Z2525 49),Z6528,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3644,(R Z7445 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4060 u76 76),Z7707,(R u65 Z129 65)⟩,⟨(R u24 Z1214 24),(R Z5006 u76 76),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1983,Z5713,Z1983,Z1983⟩,⟨(R Z2782 u126 126),(R (R Z6792 u64 64) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4343,(R Z7848 u64 64),(R u65 Z447 65)⟩,⟨Z1410,Z5364,Z1410,Z1410⟩,⟨Z2180,(R Z5972 u80 80),Z2180,Z2180⟩,⟨(R u60 Z2962 60),(R Z6938 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4506 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5465 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z6284,Z2382,Z2382⟩,⟨Z3359,Z7290,Z3359,Z3359⟩⟩,⟨⟨Z1017,Z4680,Z1017,Z1017⟩,⟨Z1837,Z5587,Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R Z6600 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3707,(R Z7466 u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R Z7521 u64 64),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),(R Z4953 u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1863,Z5620,Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R Z6708 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4096 u76 76),(R Z7747 u64 64),(R u65 Z226 65)⟩,⟨Z1323,(R Z5037 u76 76),Z1323,Z1323⟩,⟨Z2041,(R Z5748 u126 126),Z2041,Z2041⟩,⟨(R (R Z2837 u103 103) u127 127),Z6833,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z535 u15 15),Z4384,(R Z535 u15 15),(R Z535 u15 15)⟩,⟨Z1434,(R Z5392 u103 103),Z1434,Z1434⟩,⟨(R u108 Z2223 108),Z6080,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7074 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z932,Z4536,Z932,Z932⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5499,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 Z2472 108),Z6360,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3500,(R Z7391 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R Z7563 u64 64),(R u65 Z62 65)⟩,⟨(R Z1143 u88 88),(R Z4972 u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1941,Z5653,Z1941,Z1941⟩,⟨Z2677,Z6750,Z2677,Z2677⟩⟩,⟨⟨(R u8 Z310 8),Z4270,Z7782,(R u8 Z310 8)⟩,⟨Z1354,Z5322,Z1354,Z1354⟩,⟨(R (R Z2080 u72 72) u103 103),Z5797,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2869,Z6853,Z2869,Z2869⟩⟩,⟨⟨Z573,Z4430,Z573,Z573⟩,⟨(R (R u29 Z1483 29) u61 61),Z5426,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2299 45),Z6164,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7149,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z980,(R Z4584 u126 126),Z980,Z980⟩,⟨Z1759,Z5532,Z1759,Z1759⟩,⟨(R u113 Z2512 113),Z6432,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3615,(R Z7421 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R Z7629 u64 64),(R u1 Z101 1)⟩,⟨Z1193,(R Z4992 u76 76),Z1193,Z1193⟩,⟨Z1967,(R Z5681 u103 103),Z1967,Z1967⟩,⟨Z2749,Z6777,Z2749,Z2749⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4315,Z7813,(R u24 (R u8 Z369 8) 24)⟩,⟨Z1385,Z5345,Z1385,Z1385⟩,⟨(R Z2157 u44 44),(R Z5845 u126 126),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2928 113),Z6878,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z767 79),(R Z4462 u126 126),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u29 Z1505 29),Z5448,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),(R Z6232 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3318,Z7224,Z3318,Z3318⟩⟩,⟨⟨Z998,(R Z4636 u103 103),Z998,Z998⟩,⟨Z1815,(R Z5560 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2530 49),Z6548,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3651,(R Z7451 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z4068 u76 76),(R Z7711 u64 64),(R u8 Z152 8)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R Z5012 u76 76),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1994,Z5719,Z1994,Z1994⟩,⟨(R Z2786 u126 126),Z6798,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z475,Z4350,Z475,Z475⟩,⟨Z1414,Z5369,Z1414,Z1414⟩,⟨Z2189,Z5992,Z2189,Z2189⟩,⟨(R (R Z2995 u124 124) u126 126),Z6951,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z883,Z4515,Z883,Z883⟩,⟨(R u93 Z1581 93),(R Z5471 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2393 45),(R Z6296 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3399,Z7312,Z3399,Z3399⟩⟩,⟨⟨Z1024,(R Z4702 u126 126),Z1024,Z1024⟩,⟨Z1847,Z5593,Z1847,Z1847⟩,⟨(R u49 Z2577 49),Z6620,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3716,(R Z7476 u80 80),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R (R Z7482 u64 64) u80 80),(R u1 Z9 1)⟩,⟨Z1035,(R Z4937 u76 76),Z1035,Z1035⟩,⟨(R u108 Z1852 108),(R Z5600 u103 103),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2589 49),Z6664,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z177,(R Z4075 u76 76),(R Z7732 u64 64),Z177⟩,⟨(R u29 Z1266 29),(R Z5022 u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2002,(R Z5726 u103 103),Z2002,Z2002⟩,⟨Z2797,(R Z6805 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R u78 Z502 78),(R Z4362 u126 126),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1421,Z5376,Z1421,Z1421⟩,⟨Z2209,Z6016,Z2209,Z2209⟩,⟨(R u60 Z3002 60),Z6990,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z907,(R Z4523 u103 103),Z907,Z907⟩,⟨Z1606,(R Z5479 u126 126),Z1606,Z1606⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6313 u80 80),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3433,Z7353,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,Z7536,(R u65 Z34 65)⟩,⟨(R u24 Z1107 24),(R (R Z4958 u76 76) u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z1879 45),(R Z5628 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u60 Z2648 60),Z6723,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z247,(R Z4104 u76 76),Z7761,Z247⟩,⟨Z1335,(R (R Z5045 u76 76) u126 126),Z1335,Z1335⟩,⟨Z2047,(R Z5763 u103 103),Z2047,Z2047⟩,⟨Z2843,(R Z6838 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z554,Z4403,Z554,Z554⟩,⟨(R Z1460 u76 76),(R Z5401 u126 126),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u108 Z2269 108),(R Z6100 u64 64),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3051 u127 127),(R Z7094 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z958,(R Z4548 u126 126),Z958,Z958⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5512,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),Z6380,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3547,(R Z7402 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R Z7596 u64 64),(R u65 Z67 65)⟩,⟨Z1148,(R Z4979 u76 76),Z1148,Z1148⟩,⟨Z1949,Z5658,Z1949,Z1949⟩,⟨(R u49 Z2682 49),Z6759,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z357 8),Z4280,(R Z7793 u64 64),(R u8 Z357 8)⟩,⟨Z1359,Z5329,Z1359,Z1359⟩,⟨(R u109 Z2116 109),Z5807,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2878,Z6860,Z2878,Z2878⟩⟩,⟨⟨(R Z588 u44 44),(R Z4438 u103 103),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1489 93),Z5433,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z6184,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7165,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z986,Z4603,Z986,Z986⟩,⟨Z1770,Z5537,Z1770,Z1770⟩,⟨(R u113 Z2517 113),Z6496,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3632,(R Z7438 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,Z7694,(R u65 Z116 65)⟩,⟨(R Z1199 u88 88),(R Z4997 u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1972,Z5693,Z1972,Z1972⟩,⟨Z2757,(R Z6783 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u8 Z375 8),Z4326,Z7835,(R u8 Z375 8)⟩,⟨Z1395,Z5353,Z1395,Z1395⟩,⟨(R u108 Z2164 108),Z5902,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u60 Z2949 60),(R Z6886 u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4480,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5456 u103 103),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2337 45),Z6252,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3333,Z7260,Z3333,Z3333⟩⟩,⟨⟨Z1003,Z4655,Z1003,Z1003⟩,⟨Z1822,Z5567,Z1822,Z1822⟩,⟨(R u113 Z2551 113),(R Z6568 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3675,(R Z7458 u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R (R Z7487 u64 64) u80 80),(R u65 Z21 65)⟩,⟨Z1039,(R Z4942 u76 76),Z1039,Z1039⟩,⟨Z1856,Z5604,Z1856,Z1856⟩,⟨(R u113 Z2603 113),Z6680,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4080 u76 76),Z7738,(R Z190 u72 72)⟩,⟨(R u93 Z1292 93),(R (R Z5027 u76 76) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2033,Z5733,Z2033,Z2033⟩,⟨(R u63 Z2807 63),Z6812,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z509 u76 76),Z4372,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u60 Z1426 60),(R Z5382 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2213 u44 44),Z6036,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7022,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z922,Z4527,Z922,Z922⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5486 u103 103) u126 126),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6332 u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3488,Z7362,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3797,Z7543,(R u1 Z38 1)⟩,⟨Z1127,(R Z4962 u76 76),Z1127,Z1127⟩,⟨(R Z1920 u103 103),Z5634,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2664,Z6734,Z2664,Z2664⟩⟩,⟨⟨Z283,(R (R Z4116 u76 76) u126 126),(R Z7768 u64 64),Z283⟩,⟨Z1344,Z5313,Z1344,Z1344⟩,⟨Z2051,Z5774,Z2051,Z2051⟩,⟨(R u24 Z2850 24),Z6843,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z558,(R Z4414 u126 126),Z558,Z558⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5410 u126 126),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6128,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u60 Z3067 60),Z7126,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z967,(R Z4560 u103 103),Z967,Z967⟩,⟨Z1733,Z5516,Z1733,Z1733⟩,⟨(R u49 Z2505 49),Z6396,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3572,(R Z7408 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,Z7608,(R u65 Z71 65)⟩,⟨(R u24 Z1158 24),(R (R Z4983 u76 76) u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1956,Z5667,Z1956,Z1956⟩,⟨Z2734,Z6766,Z2734,Z2734⟩⟩,⟨⟨(R u24 (R u8 Z361 8) 24),Z4293,Z7805,(R u24 (R u8 Z361 8) 24)⟩,⟨Z1370,Z5335,Z1370,Z1370⟩,⟨Z2133,(R (R Z5821 u103 103) u126 126),Z2133,Z2133⟩,⟨(R Z2889 u88 88),Z6871,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4446,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1495 93),Z5437,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),Z6201,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3310,(R Z7187 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z991,(R Z4614 u126 126),Z991,Z991⟩,⟨Z1789,Z5546,Z1789,Z1789⟩,⟨Z2522,Z6516,Z2522,Z2522⟩,⟨Z3639,(R Z7442 u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z7703,(R u65 Z126 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z5003 u76 76),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1976,(R Z5709 u103 103),Z1976,Z1976⟩,⟨Z2773,(R Z6788 u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z440 65),Z4334,Z7844,(R u65 Z440 65)⟩,⟨Z1407,Z5358,Z1407,Z1407⟩,⟨(R u108 Z2176 108),Z5960,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u60 Z2958 60),(R Z6933 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u8 Z797 8),Z4494,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1553,Z5460,Z1553,Z1553⟩,⟨(R u109 Z2360 109),Z6272,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3351,Z7280,Z3351,Z3351⟩⟩,⟨⟨(R u24 Z1007 24),(R Z4668 u126 126),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1830,(R Z5575 u126 126),Z1830,Z1830⟩,⟨(R u113 Z2555 113),Z6588,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3683,(R Z7463 u80 80),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,Z7496,(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),(R Z4948 u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,Z5613,Z1860,Z1860⟩,⟨(R u113 Z2613 113),Z6696,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z194,(R (R Z4091 u76 76) u103 103),Z7744,Z194⟩,⟨Z1307,(R (R Z5032 u76 76) u103 103),Z1307,Z1307⟩,⟨Z2038,(R Z5741 u126 126),Z2038,Z2038⟩,⟨(R (R Z2834 u103 103) u127 127),Z6829,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z528,Z4378,Z528,Z528⟩,⟨(R u60 Z1431 60),Z5386,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u108 Z2219 108),Z6064,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3018 63),(R Z7069 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z927,Z4532,Z927,Z927⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5492 u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u108 Z2466 108),(R Z6344 u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3495,Z7383,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3811,(R Z7556 u64 64),(R u1 Z43 1)⟩,⟨Z1140,(R Z4969 u76 76),Z1140,Z1140⟩,⟨Z1936,Z5643,Z1936,Z1936⟩,⟨Z2673,Z6743,Z2673,Z2673⟩⟩,⟨⟨(R u78 Z293 78),Z4262,Z7773,(R u78 Z293 78)⟩,⟨Z1349,Z5317,Z1349,Z1349⟩,⟨Z2073,(R Z5791 u103 103),Z2073,Z2073⟩,⟨(R u24 Z2859 24),Z6848,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z568,Z4426,Z568,Z568⟩,⟨(R u29 Z1473 29),Z5421,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6148,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7144 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z971,Z4572,Z971,Z971⟩,⟨Z1737,Z5527,Z1737,Z1737⟩,⟨(R u113 Z2509 113),Z6416,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3596,(R Z7415 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R Z7622 u64 64),(R u1 Z92 1)⟩,⟨Z1190,(R Z4987 u76 76),Z1190,Z1190⟩,⟨Z1962,Z5674,Z1962,Z1962⟩,⟨Z2743,Z6771,Z2743,Z2743⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4306 u126 126),Z7809,(R u24 (R u8 Z365 8) 24)⟩,⟨Z1382,Z5341,Z1382,Z1382⟩,⟨Z2153,(R Z5828 u103 103),Z2153,Z2153⟩,⟨Z2893,Z6875,Z2893,Z2893⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4451,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1501 29),Z5443,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z6220,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7201 u64 64) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u24 Z995 24),(R Z4624 u103 103),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1812 u103 103),Z5555,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2526 49),(R Z6532 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3645,(R Z7447 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4062 u76 76),Z7708,(R u65 Z130 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5007 u76 76),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1984,(R Z5715 u126 126),Z1984,Z1984⟩,⟨Z2783,Z6793,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z452 65),Z4344,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1411,Z5366,Z1411,Z1411⟩,⟨Z2181,Z5976,Z2181,Z2181⟩,⟨Z2965,(R Z6941 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4507 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5466,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2383 45),Z6288,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3366,(R Z7302 u80 80),Z3366,Z3366⟩⟩,⟨⟨Z1018,(R Z4686 u126 126),Z1018,Z1018⟩,⟨(R Z1840 u44 44),Z5589,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2574,Z6608,Z2574,Z2574⟩,⟨Z3708,(R (R Z7467 u64 64) u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,Z7523,(R u65 Z29 65)⟩,⟨Z1095,(R Z4954 u76 76),Z1095,Z1095⟩,⟨(R u108 Z1864 108),Z5621,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2617 113),(R Z6712 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4099 u76 76),Z7754,(R u65 Z227 65)⟩,⟨Z1327,(R Z5038 u76 76),Z1327,Z1327⟩,⟨(R u8 Z2043 8),(R Z5753 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6834,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z536,Z4386,Z536,Z536⟩,⟨Z1440,(R Z5393 u103 103),Z1440,Z1440⟩,⟨(R u108 Z2224 108),Z6084,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7078 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z933,Z4538,Z933,Z933⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5501 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 Z2473 108),Z6364,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3503,(R Z7394 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R Z7565 u64 64),(R u65 Z63 65)⟩,⟨(R Z1144 u88 88),(R Z4973 u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1942,Z5654,Z1942,Z1942⟩,⟨(R Z2678 u124 124),Z6751,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4273,Z7784,(R u79 Z340 79)⟩,⟨Z1355,Z5323,Z1355,Z1355⟩,⟨(R (R Z2081 u72 72) u103 103),Z5798,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2871,(R Z6855 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z576,Z4431,Z576,Z576⟩,⟨(R u93 Z1484 93),Z5427,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2301 45),(R Z6168 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7150,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z981,(R Z4592 u103 103),Z981,Z981⟩,⟨Z1760,Z5533,Z1760,Z1760⟩,⟨(R u113 Z2513 113),Z6436,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3617,(R (R Z7422 u64 64) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R Z7631 u64 64),(R u1 Z102 1)⟩,⟨(R Z1195 u88 88),(R Z4993 u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1968,(R Z5682 u103 103),Z1968,Z1968⟩,⟨Z2750,(R Z6778 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u24 (R u8 Z370 8) 24),Z4318,(R Z7814 u64 64),(R u24 (R u8 Z370 8) 24)⟩,⟨Z1388,Z5347,Z1388,Z1388⟩,⟨(R Z2158 u44 44),(R Z5848 u126 126),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2933 113),(R Z6880 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4463 u126 126),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1507 29),Z5449,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),(R Z6233 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3319,Z7243,Z3319,Z3319⟩⟩,⟨⟨Z999,(R (R Z4643 u103 103) u126 126),Z999,Z999⟩,⟨(R Z1817 u103 103),(R Z5561 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),Z6552,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3654,(R (R Z7452 u64 64) u80 80),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4070 u76 76),Z7721,(R u8 Z158 8)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z5014 u76 76),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1996,Z5720,Z1996,Z1996⟩,⟨Z2787,Z6800,Z2787,Z2787⟩⟩,⟨⟨Z483,Z4351,Z483,Z483⟩,⟨Z1416,(R Z5371 u126 126),Z1416,Z1416⟩,⟨Z2203,Z5996,Z2203,Z2203⟩,⟨(R Z2996 u124 124),Z6956,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z894,Z4516,Z894,Z894⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5473 u103 103),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6300 u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3417,(R Z7319 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z1025,(R Z4703 u126 126),Z1025,Z1025⟩,⟨Z1848,Z5594,Z1848,Z1848⟩,⟨(R u49 Z2578 49),Z6624,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3718,(R Z7477 u80 80),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7484 u80 80),(R u1 Z18 1)⟩,⟨(R Z1036 u88 88),(R Z4939 u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u108 Z1853 108),Z5601,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2590 49),Z6668,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z183,(R Z4076 u76 76),Z7733,Z183⟩,⟨(R u93 Z1281 93),(R Z5023 u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,(R Z5727 u103 103),Z2030,Z2030⟩,⟨(R u63 Z2801 63),Z6807,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4363 u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u60 Z1422 60),Z5377,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2210 u44 44),Z6020,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3003 60),Z7001,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z908,(R Z4524 u103 103),Z908,Z908⟩,⟨(R u24 Z1623 24),(R Z5482 u103 103),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2435,(R Z6316 u80 80),Z2435,Z2435⟩,⟨Z3434,Z7354,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3793,Z7540,Z35⟩,⟨(R u24 Z1108 24),(R Z4959 u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z1886 45),(R (R Z5630 u103 103) u126 126),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2651,Z6726,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z263 8),(R Z4108 u76 76),(R Z7762 u64 64),(R u8 Z263 8)⟩,⟨Z1336,(R Z5047 u76 76),Z1336,Z1336⟩,⟨(R u8 Z2048 8),(R Z5764 u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u24 Z2844 24),Z6839,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u79 Z555 79),Z4404,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5403,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u108 Z2270 108),(R Z6112 u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u60 Z3054 60),Z7099,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z959,Z4554,Z959,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5513 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2491 49),Z6384,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3563,(R Z7403 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,Z7597,(R u65 Z68 65)⟩,⟨(R u24 Z1149 24),(R Z4980 u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1951,(R Z5661 u126 126),Z1951,Z1951⟩,⟨(R u113 Z2708 113),Z6760,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z358 8),(R Z4281 u103 103),(R Z7795 u64 64),(R u8 Z358 8)⟩,⟨Z1360,Z5330,Z1360,Z1360⟩,⟨(R u109 Z2121 109),(R Z5809 u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2880,Z6861,Z2880,Z2880⟩⟩,⟨⟨(R Z589 u44 44),Z4442,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 Z1490 93),Z5434,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z6192,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7166 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z988,Z4604,Z988,Z988⟩,⟨Z1786,Z5538,Z1786,Z1786⟩,⟨(R u113 Z2518 113),Z6500,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3633,(R Z7439 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R Z7696 u64 64),(R u65 Z117 65)⟩,⟨Z1200,(R Z4998 u76 76),Z1200,Z1200⟩,⟨Z1973,Z5694,Z1973,Z1973⟩,⟨Z2763,(R Z6784 u80 80),Z2763,Z2763⟩⟩,⟨⟨Z406,Z4328,(R Z7836 u64 64),Z406⟩,⟨Z1396,Z5354,Z1396,Z1396⟩,⟨(R u108 Z2166 108),Z5910,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u60 Z2950 60),Z6893,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u8 Z794 8),(R Z4484 u103 103),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u93 Z1531 93),Z5457,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),Z6256,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3335,Z7267,Z3335,Z3335⟩⟩,⟨⟨Z1004,Z4656,Z1004,Z1004⟩,⟨Z1824,(R Z5570 u126 126),Z1824,Z1824⟩,⟨(R u113 Z2552 113),Z6572,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3677,(R Z7459 u80 80),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R (R Z7488 u64 64) u80 80),(R u65 Z22 65)⟩,⟨(R Z1040 u88 88),(R Z4945 u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1857,(R Z5606 u126 126),Z1857,Z1857⟩,⟨(R u113 Z2604 113),Z6684,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4084 u76 76),(R Z7740 u64 64),(R Z191 u76 76)⟩,⟨(R u93 Z1293 93),(R (R Z5029 u76 76) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2034 8),(R Z5736 u126 126),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2810,Z6813,Z2810,Z2810⟩⟩,⟨⟨Z512,Z4374,Z512,Z512⟩,⟨Z1427,Z5383,Z1427,Z1427⟩,⟨(R Z2214 u44 44),Z6048,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u60 Z3009 60),(R Z7026 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z923,Z4528,Z923,Z923⟩,⟨(R Z1654 u88 88),Z5488,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2459 u64 64),(R Z6336 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3489,(R Z7369 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,Z7544,(R u1 Z39 1)⟩,⟨Z1128,(R (R Z4964 u76 76) u126 126),Z1128,Z1128⟩,⟨Z1924,Z5638,Z1924,Z1924⟩,⟨Z2666,Z6737,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z290 78),Z4254,Z7770,(R u78 Z290 78)⟩,⟨Z1345,Z5314,Z1345,Z1345⟩,⟨Z2067,Z5775,Z2067,Z2067⟩,⟨Z2852,Z6845,Z2852,Z2852⟩⟩,⟨⟨(R Z562 u76 76),(R Z4416 u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1468 29),Z5418,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6132,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7127 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z968,Z4563,Z968,Z968⟩,⟨Z1734,Z5521,Z1734,Z1734⟩,⟨(R u113 Z2506 113),(R Z6400 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,(R Z7409 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7609,Z88⟩,⟨Z1167,(R Z4984 u76 76),Z1167,Z1167⟩,⟨Z1957,Z5668,Z1957,Z1957⟩,⟨Z2736,Z6768,Z2736,Z2736⟩⟩,⟨⟨(R u8 Z362 8),Z4294,Z7806,(R u8 Z362 8)⟩,⟨Z1374,Z5336,Z1374,Z1374⟩,⟨Z2136,(R Z5823 u103 103),Z2136,Z2136⟩,⟨(R Z2890 u88 88),Z6872,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u78 Z714 78),Z4447,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1497 93),Z5438,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),Z6204,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z7197 u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z992,(R Z4615 u126 126),Z992,Z992⟩,⟨Z1791,Z5547,Z1791,Z1791⟩,⟨(R u49 Z2523 49),Z6520,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3641,(R (R Z7443 u64 64) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R Z7704 u64 64),(R u65 Z127 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R Z5004 u76 76) u103 103),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1978,Z5710,Z1978,Z1978⟩,⟨Z2776,(R Z6790 u80 80),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z441 65),Z4336,Z7846,(R u65 Z441 65)⟩,⟨Z1408,(R Z5361 u126 126),Z1408,Z1408⟩,⟨(R u108 Z2177 108),Z5964,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u60 Z2959 60),(R Z6935 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4495,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5462 u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6276,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3352,(R Z7282 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u24 Z1008 24),Z4675,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1831,Z5577,Z1831,Z1831⟩,⟨(R u113 Z2556 113),Z6592,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3684,(R Z7464 u80 80),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,Z7498,(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),(R (R Z4950 u76 76) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1861 108),Z5618,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2614 113),(R Z6700 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z218,(R (R Z4092 u76 76) u103 103),Z7745,Z218⟩,⟨Z1321,(R (R (R Z5034 u76 76) u103 103) u126 126),Z1321,Z1321⟩,⟨(R u8 Z2039 8),Z5743,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2835 u127 127),Z6830,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z533 u15 15),Z4379,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u60 Z1432 60),(R Z5388 u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u108 Z2220 108),Z6068,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3041,(R Z7071 u80 80),Z3041,Z3041⟩⟩,⟨⟨Z930,Z4534,Z930,Z930⟩,⟨Z1659,Z5494,Z1659,Z1659⟩,⟨(R u108 Z2467 108),(R (R Z6348 u64 64) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3496,(R Z7387 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,Z7558,(R u1 Z44 1)⟩,⟨Z1141,(R Z4970 u76 76),Z1141,Z1141⟩,⟨Z1937,(R Z5645 u126 126),Z1937,Z1937⟩,⟨(R Z2675 u124 124),Z6746,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z296 u72 72),Z4264,Z7774,(R Z296 u72 72)⟩,⟨Z1350,Z5318,Z1350,Z1350⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5792 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2867,Z6850,Z2867,Z2867⟩⟩,⟨⟨Z570,Z4427,Z570,Z570⟩,⟨(R u29 Z1475 29),Z5422,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2297 45),Z6156,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7147,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z972,Z4576,Z972,Z972⟩,⟨Z1749,Z5528,Z1749,Z1749⟩,⟨(R u113 Z2510 113),Z6420,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3613,(R Z7417 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,Z7624,(R u1 Z99 1)⟩,⟨Z1191,(R (R Z4989 u76 76) u126 126),Z1191,Z1191⟩,⟨Z1963,Z5675,Z1963,Z1963⟩,⟨Z2744,Z6773,Z2744,Z2744⟩⟩,⟨⟨(R u8 Z366 8),(R Z4308 u126 126),Z7810,(R u8 Z366 8)⟩,⟨Z1383,Z5342,Z1383,Z1383⟩,⟨Z2154,(R (R Z5830 u103 103) u126 126),Z2154,Z2154⟩,⟨(R u49 Z2895 49),Z6876,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4452,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1502 29),Z5444,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6224,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7207,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u24 Z996 24),(R Z4628 u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1813 u103 103),(R Z5557 u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2528 49),Z6536,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3647,(R Z7448 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,(R Z4064 u76 76),Z7709,Z141⟩,⟨(R u24 (R u8 Z1217 8) 24),(R Z5008 u76 76),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1987,(R Z5717 u103 103),Z1987,Z1987⟩,⟨(R Z2784 u126 126),Z6795,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z455 u77 77),Z4346,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1412,Z5367,Z1412,Z1412⟩,⟨Z2182,Z5980,Z2182,Z2182⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6943 u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4508 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5467,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2384 45),(R Z6292 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3368,(R Z7305 u80 80),Z3368,Z3368⟩⟩,⟨⟨Z1019,(R Z4687 u126 126),Z1019,Z1019⟩,⟨Z1845,Z5591,Z1845,Z1845⟩,⟨Z2575,Z6612,Z2575,Z2575⟩,⟨Z3710,(R Z7474 u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,Z7528,(R u65 Z30 65)⟩,⟨(R u24 Z1096 24),(R Z4955 u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1867,(R Z5623 u126 126),Z1867,Z1867⟩,⟨Z2626,Z6713,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),(R Z4100 u76 76),Z7757,(R u65 Z232 65)⟩,⟨Z1329,(R (R Z5040 u76 76) u126 126),Z1329,Z1329⟩,⟨Z2044,Z5757,Z2044,Z2044⟩,⟨(R (R Z2839 u103 103) u127 127),Z6835,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z537 u15 15),(R Z4390 u103 103),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1441,(R (R Z5395 u103 103) u126 126),Z1441,Z1441⟩,⟨(R u108 Z2225 108),Z6088,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7080 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z934,(R Z4545 u126 126),Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5509,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2475,Z6368,Z2475,Z2475⟩,⟨Z3505,(R Z7398 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,Z7580,(R u65 Z64 65)⟩,⟨(R Z1145 u88 88),(R Z4974 u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1943,(R Z5655 u103 103),Z1943,Z1943⟩,⟨(R Z2679 u124 124),Z6754,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4274,(R Z7786 u64 64),(R u79 Z343 79)⟩,⟨Z1356,(R Z5325 u126 126),Z1356,Z1356⟩,⟨(R u45 Z2084 45),(R Z5800 u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2872,Z6857,Z2872,Z2872⟩⟩,⟨⟨Z577,Z4432,Z577,Z577⟩,⟨(R u93 Z1485 93),(R Z5429 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2302 45),Z6172,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7151 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z983,Z4595,Z983,Z983⟩,⟨Z1761,(R Z5534 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2514 113),Z6440,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3618,(R Z7434 u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,Z7688,(R u1 Z103 1)⟩,⟨(R Z1196 u88 88),(R (R Z4994 u76 76) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1969,(R (R Z5685 u103 103) u126 126),Z1969,Z1969⟩,⟨Z2753,(R Z6779 u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u8 Z371 8),Z4320,(R Z7816 u64 64),(R u8 Z371 8)⟩,⟨Z1389,Z5348,Z1389,Z1389⟩,⟨(R Z2159 u44 44),(R Z5855 u126 126),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2942,Z6881,Z2942,Z2942⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4471,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u29 Z1509 29),(R Z5452 u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),(R Z6236 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3320,Z7249,Z3320,Z3320⟩⟩,⟨⟨(R u24 Z1000 24),(R (R Z4644 u103 103) u126 126),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1818,(R Z5562 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z6556,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3656,(R Z7453 u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4071 u76 76),Z7724,(R u8 Z159 8)⟩,⟨(R u24 Z1223 24),(R Z5016 u76 76),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z1998,Z5721,Z1998,Z1998⟩,⟨(R u63 Z2789 63),Z6801,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z484 u14 14),Z4352,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u60 Z1417 60),Z5373,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2204,Z6000,Z2204,Z2204⟩,⟨(R (R Z2998 u124 124) u126 126),Z6983,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z904,Z4518,Z904,Z904⟩,⟨(R u93 Z1590 93),Z5474,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6308 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3422,Z7323,Z3422,Z3422⟩⟩,⟨⟨Z1029,(R Z4704 u126 126),Z1029,Z1029⟩,⟨(R u108 Z1849 108),(R Z5596 u126 126),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2579 49),(R Z6628 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3719,(R (R Z7478 u64 64) u80 80),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36443 ok36443)
