import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s30458 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 8560081975002093977638) (lf 57349)) (node (lf 88859811084653856798556166) (lf 1144000075715018768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153027620231119024) (lf 85221278220296) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892455) (lf 891787497707929608) (lf 1892455) (lf 1892455))) (node (node (lf 40133852209157) (lf 3391869) (lf 8707800052675719594040) (lf 40133852209157)) (node (lf 61026049777679) (lf 8264925054926368129048) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249747592) (lf 1071941932995690510) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449747505) (lf 7305577264003856629774) (lf 7449747505) (lf 7449747505))) (node (node (lf 82208726765350394861289480) (lf 878307490923020316) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 6936804533563976614036) (lf 12080021544) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364932) (lf 1130534359360454692) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248985321) (lf 130851816718356) (lf 17248985321) (lf 17248985321))) (node (node (lf 31338296188951) (lf 864790088797028387) (lf 31338296188951) (lf 31338296188951)) (node (lf 94905178124558540946620442) (lf 963870381587218472) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 794719) (lf 936857584546742342) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 1071957873766367264) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3375445) (lf 1153030367398641702) (lf 1335435)) (node (lf 26940786663433) (lf 109955994943504) (lf 26940786663433) (lf 26940786663433)) (node (lf 15369576645) (lf 10402988040) (lf 15369576645) (lf 15369576645)) (node (lf 16040911015) (lf 91268592222216) (lf 16040911015) (lf 16040911015))) (node (node (lf 900803497552822404) (lf 89620666875920) (lf 9002902928456405270596) (lf 900803497552822404)) (node (lf 8781505959783715651750) (lf 8265096191712208519192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062963874826322060) (lf 747682760361295894) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 9224480056519836713138) (lf 91268994875406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496389) (lf 12080930868) (lf 15944596496389) (lf 15944596496389)) (node (lf 101717107859607) (lf 138550143057966) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1130531060959739942) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 7305658333195195957270) (lf 2072701) (lf 2072701))) (node (node (lf 101165338640520) (lf 954868685058244672) (lf 101165338640520) (lf 101165338640520)) (node (lf 9224227824150015983770) (lf 7896026214343152943150) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345490641) (lf 16846028880) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408153) (lf 16375513120) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 7674674293757002055728) (lf 9463472261)) (node (lf 89464347826477860678582280) (lf 1135007169977434128) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1035945575462789314) (lf 882790748511567884) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040943787) (lf 107761266884616) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537246853) (lf 123156241842192) (lf 135253218738246) (lf 10537246853)) (node (lf 12953460911) (lf 810733698323644444) (lf 12953460911) (lf 12953460911)) (node (lf 6510223433) (lf 138000520839200) (lf 6510223433) (lf 6510223433)) (node (lf 16443547861) (lf 8781695092272004923406) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136316053) (lf 14362001443) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813337) (lf 109964048269376) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810635) (lf 11812429872) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 747687700647411744) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8117414155484147122316) (lf 1008922875703066708) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2072765) (lf 9298059832039456702516) (lf 2072765) (lf 2072765)) (node (lf 1925351) (lf 16510050422) (lf 1925351) (lf 1925351)) (node (lf 3227943) (lf 6789194542823244169252) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 129754184122416) (lf 2617368583)) (node (lf 12685025421) (lf 10200875032) (lf 12685025421) (lf 12685025421)) (node (lf 12101424440460528091144) (lf 747682759824424974) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1040495) (lf 792710503452639244) (lf 1040495) (lf 1040495))) (node (node (lf 18143082831885) (lf 954852741401444376) (lf 17181769832) (lf 18143082831885)) (node (lf 93089501971846011145191444) (lf 7822284264148849655836) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 17181138976) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 9076536755975767752724) (lf 16577880247) (lf 16577880247))) (node (node (lf 100615582834823) (lf 107214463729704) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719513) (lf 139652339056726) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321693) (lf 1130531062167699512) (lf 6510321693) (lf 6510321693)) (node (lf 141304224555201) (lf 1062940778772611104) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1368227) (lf 83565568262160) (lf 1368227) (lf 1368227)) (node (lf 35738222010401) (lf 7822320312737077985344) (lf 35738222010401) (lf 35738222010401)) (node (lf 7315693637) (lf 639585916024897544) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 8560181053094384680996) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 7305739406784581795878) (lf 286739)) (node (lf 127005875364007) (lf 12214255632) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 747682759421771784) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 140746615422984) (lf 7047274535) (lf 7047274535))) (node (node (lf 40134926082057) (lf 3506557) (lf 130854232637496) (lf 40134926082057)) (node (lf 91277957943850287122137102) (lf 7084369463003828371480) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925323) (lf 1130485979774369812) (lf 1925323) (lf 1925323)) (node (lf 7047094321) (lf 792711602964267022) (lf 7047094321) (lf 7047094321))) (node (node (lf 1543675923) (lf 963877533110681628) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 14227767336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 792724804284579878) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753999134952) (lf 9076843000750429503508) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 31337759285257) (lf 954870335466537012) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548443) (lf 1008911876090232872) (lf 1548443) (lf 1548443)) (node (lf 1040479) (lf 16845946950) (lf 1040479) (lf 1040479)) (node (lf 3195149) (lf 1062957271447273504) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 129753513033766) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 864786790262095888) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 1130531058946473992) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 6789194527430081380360) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885804043) (lf 1597456) (lf 130855037943876) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 10469310492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436432455) (lf 10066550806) (lf 5436432455) (lf 5436432455)) (node (lf 68727329300565) (lf 101164599672846) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 29139004465157) (lf 12215148598) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968418967) (lf 116560312827956) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108003719927611542) (lf 1107976778201088038) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020088513050675216444) (lf 96767089967126) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269907) (lf 1008911880586788928) (lf 1269907) (lf 1269907)) (node (lf 8389140541) (lf 9371900848231422787630) (lf 8389140541) (lf 8389140541)) (node (lf 140752589668572) (lf 1130534362313244752) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440925) (lf 140753058463776) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 8781478938181588418608) (lf 10000375941)) (node (lf 1433771) (lf 1135012667535654928) (lf 1433771) (lf 1433771)) (node (lf 1035945575395639430) (lf 10403020812) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389501029) (lf 114358336749576) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 139648916504592) (lf 127557308317776) (lf 1171471)) (node (lf 12282405043) (lf 1008892084880736284) (lf 12282405043) (lf 12282405043)) (node (lf 6510223377) (lf 114359611818016) (lf 6510223377) (lf 6510223377)) (node (lf 9298262528114529304756) (lf 6789077440436839301140) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7822230220957885309074) (lf 15033172035) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953542185) (lf 138551351017536) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827019) (lf 1130533260654116912) (lf 1827019) (lf 1827019)) (node (lf 141304358887647) (lf 11006148640) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 35736342732817) (lf 1144030864524427348) (lf 35736342732817) (lf 35736342732817)) (node (lf 4362592303) (lf 9372080995515052818484) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 1130533264412213352) (lf 1990891) (lf 1990891)) (node (lf 3424553) (lf 9002803831672416895012) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 8707908134668730171440) (lf 9597689991)) (node (lf 15906152589) (lf 105563317338136) (lf 15906152589) (lf 15906152589)) (node (lf 128106595147973) (lf 828747553117241358) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203773485231) (lf 90169349013516) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 26939175854089) (lf 1144003925751349272) (lf 17181802604) (lf 26939175854089)) (node (lf 101716973740181) (lf 9371810766343270563868) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 792723704772952100) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 8560036929110215540756) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145159) (lf 117660831105064) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526453) (lf 810743593928343592) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 891820488761327684) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 828759092217905184) (lf 3187075) (lf 3187075))) (node (node (lf 10773348921001831055364) (lf 864774695634010128) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 11806208975238779568160) (lf 9371846814931498893376) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6778560549) (lf 8559928836122088685576) (lf 6778560549) (lf 6778560549)) (node (lf 3211577) (lf 127554355527716) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 8707691956389057855526) (lf 1204357)) (node (lf 1035923583015338118) (lf 14362001424) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630403) (lf 828747552714588168) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 90169080578056) (lf 7986798631) (lf 7986798631))) (node (node (lf 79791760605869319544422404) (lf 3408255) (lf 8707908139066776682552) (lf 79791760605869319544422404)) (node (lf 131403519221927) (lf 9371765728147973521432) (lf 131403519221927) (lf 131403519221927)) (node (lf 13624713357) (lf 10403086356) (lf 13624713357) (lf 13624713357)) (node (lf 1657385142991847472) (lf 9529720846) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 12013723795) (lf 1135014318951071772) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 17046683688) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672326) (lf 882796796832153638) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140753999036600) (lf 10066591766) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 10330428900450345582600) (lf 1144013269854748707) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564827) (lf 1008916274136809512) (lf 1564827) (lf 1564827)) (node (lf 139653010940118) (lf 1071965573368102982) (lf 139653010940118) (lf 139653010940118)) (node (lf 3244303) (lf 1071965570347876384) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3473751) (lf 17181229094) (lf 2483101701)) (node (lf 31338833158153) (lf 819754091852234768) (lf 31338833158153) (lf 31338833158153)) (node (lf 6912925767) (lf 140754333794312) (lf 6912925767) (lf 6912925767)) (node (lf 15638257865) (lf 9076590792574226530312) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155085) (lf 107214061027344) (lf 9003074065242245660740) (lf 1155085)) (node (lf 3288719401) (lf 105563585773596) (lf 3288719401) (lf 3288719401)) (node (lf 7449698375) (lf 1130531059885998102) (lf 7449698375) (lf 7449698375)) (node (lf 13724904574675183108148) (lf 8781541969884674048014) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516071190675) (lf 12886237248) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 139650057355316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 828759098861748272) (lf 761939) (lf 761939)) (node (lf 9445872513900345131228) (lf 8560172038198548529174) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85835946946058649289785356) (lf 1144019869408149568) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559221) (lf 7379517383576880857140) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 15570526312) (lf 843843) (lf 843843)) (node (lf 3178789) (lf 6494001601647080685604) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 1153029268558086192) (lf 13221666949)) (node (lf 15772016811) (lf 1144030862041055248) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 1071941932861472780) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980484325) (lf 130851011411976) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961448974183116652550) (lf 10939990040) (lf 17181573200) (lf 9961448974183116652550)) (node (lf 16308953267) (lf 8264952078723155656732) (lf 16308953267) (lf 16308953267)) (node (lf 5436416017) (lf 127553751547936) (lf 5436416017) (lf 5436416017)) (node (lf 69826975162423) (lf 9932374036) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1237015) (lf 16913031292) (lf 1237015) (lf 1237015)) (node (lf 11511056563710617616424) (lf 138551887888456) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2056403) (lf 140749300785200) (lf 2056403) (lf 2056403)) (node (lf 9445881521099197104318) (lf 1098968476816801824) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 53328528744465) (lf 1144031966183538774) (lf 53328528744465) (lf 53328528744465)) (node (lf 8523341871) (lf 9298023804341949300790) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 1130534364192292972) (lf 1990819) (lf 1990819)) (node (lf 3326251) (lf 101166076067876) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 107764488110136) (lf 10134610055)) (node (lf 1062952877965000844) (lf 123155503644696) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 128106595147913) (lf 891797947900542990) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407344877742) (lf 107761535320076) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44533509398543) (lf 107212853018652) (lf 17181868148) (lf 44533509398543)) (node (lf 134702859493557) (lf 7896161312436369653788) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544308438262509879364) (lf 882795697320525860) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204310192311) (lf 7305739396888977145876) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7896026202252887867526) (lf 139648916504616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516157) (lf 1144009971319816232) (lf 516157) (lf 516157)) (node (lf 1810645) (lf 13154607172) (lf 1810645) (lf 1810645)) (node (lf 3326211) (lf 1071953475719790624) (lf 3326211) (lf 3326211))) (node (node (lf 15369412773) (lf 10469212176) (lf 15369412773) (lf 15369412773)) (node (lf 106115691389105) (lf 9371909865326282195008) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241445) (lf 81372987424776) (lf 15638241445) (lf 15638241445)) (node (lf 3391803) (lf 135250937036836) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 8707745999584586399782) (lf 1204359)) (node (lf 31338833174565) (lf 95660598951952) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940559313576148996) (lf 891797947497889800) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 6494001586253917896712) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187370117) (lf 3539327) (lf 1153052358839484472) (lf 110511187370117)) (node (lf 131404458746023) (lf 9298023787849274884120) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906513037) (lf 1130538756333289492) (lf 15906513037) (lf 15906513037)) (node (lf 16577896691) (lf 90169483231246) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 1597480) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 109962840309806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 936839992360697894) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072827) (lf 6493992586751244533782) (lf 2072827) (lf 2072827))) (node (node (lf 101715094446217) (lf 1008913531129298998) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056371) (lf 1144030862041055272) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348640) (lf 140750777180230) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3277077) (lf 140751447654432) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 1153052357631524902) (lf 4630618117)) (node (lf 57728186064937) (lf 1135006070465789968) (lf 57728186064937) (lf 57728186064937)) (node (lf 127008023060679) (lf 85221546655756) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742795) (lf 101164197019656) (lf 7315742795) (lf 7315742795))) (node (node (lf 1206980094170578948) (lf 109964249595920) (lf 127556637229126) (lf 1206980094170578948)) (node (lf 35737416572945) (lf 123155772080156) (lf 35737416572945) (lf 35737416572945)) (node (lf 12322920481182422974478) (lf 90170355646496) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16443662517) (lf 129751902421006) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339658901) (lf 13423370312) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 117659958689846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 614427) (lf 891809493645049904) (lf 614427) (lf 614427)) (node (lf 9335178535360133824700) (lf 127553416003606) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 846763051944411276) (lf 1135017070347386952) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548469) (lf 8265006135112823734324) (lf 1548469) (lf 1548469)) (node (lf 1925349) (lf 15973179502) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 91270471270436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 8560226095687728234544) (lf 1543577607)) (node (lf 15906201765) (lf 7084252369413516525592) (lf 15906201765) (lf 15906201765)) (node (lf 57729796874309) (lf 698140415144149006) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 8707908112678497615880) (lf 1957999) (lf 1957999))) (node (node (lf 11678113930) (lf 810737553325326360) (lf 129757942218856) (lf 11678113930)) (node (lf 31339638464533) (lf 7379517370382741323804) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 138004682096672) (lf 5839167571) (lf 5839167571)) (node (lf 13798732086116386390070) (lf 6493992585651732906004) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10256632912558071889926) (lf 17047249022) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11511056563710483300376) (lf 138552693194836) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9224371956932425629850) (lf 936849887965347896) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067201) (lf 891803990382395424) (lf 17249067201) (lf 17249067201))) (node (node (lf 319523) (lf 1144037463741677664) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 9371846809433940754486) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 140753998405750) (lf 7852597349) (lf 7852597349)) (node (lf 3522863) (lf 7305793448880598712356) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 9076689898154307928120) (lf 13355901063)) (node (lf 26941189316623) (lf 900803493189976088) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035209) (lf 10403037198) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976913) (lf 127552744914956) (lf 7449976913) (lf 7449976913))) (node (node (lf 26940249612301) (lf 819740898585133084) (lf 26940249612301) (lf 26940249612301)) (node (lf 103915996881045) (lf 9298167905236374257692) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509764628) (lf 16845668388) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577896633) (lf 108861583835156) (lf 16577896633) (lf 16577896633))) (node (node (lf 18143619768341) (lf 954870335063883822) (lf 18143619768341) (lf 18143619768341)) (node (lf 516139) (lf 1008905279020367912) (lf 516139) (lf 516139)) (node (lf 1810589) (lf 1130533261996294212) (lf 1810589) (lf 1810589)) (node (lf 3482023) (lf 891813885987192864) (lf 3482023) (lf 3482023))) (node (node (lf 30239321546759) (lf 819740897712504848) (lf 30239321546759) (lf 30239321546759)) (node (lf 869299194305118384) (lf 9371954905720602493000) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547845) (lf 738665108095631368) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 1153049058962374692) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 9002803832771928522790) (lf 155653)) (node (lf 88859811120682653817520134) (lf 327696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620096901296) (lf 137997836353544) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449944167) (lf 936823494652723208) (lf 7449944167) (lf 7449944167))) (node (node (lf 22541666230281) (lf 3416479) (lf 8781587028970692018232) (lf 22541666230281)) (node (lf 91277957943850287122169894) (lf 7084360455804573614104) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044949476249731208) (lf 1130534357884059662) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315726417) (lf 82472901722126) (lf 7315726417) (lf 7315726417))) (node (node (lf 82209907429036952849072140) (lf 900827138327379996) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9002857885867424759972) (lf 12214255656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 990909030104334484) (lf 1130537657895387172) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17248985273) (lf 135249863294996) (lf 17248985273) (lf 17248985273))) (node (node (lf 31337759301641) (lf 864790095440904244) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 1008906378532012072) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 1130517868967493702) (lf 8523620447) (lf 8523620447)) (node (lf 3260681) (lf 1098979471933243424) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3391829) (lf 114360350015526) (lf 1597579)) (node (lf 57727649128487) (lf 116553870016528) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490495621) (lf 9127813128) (lf 13490495621) (lf 13490495621)) (node (lf 16577781959) (lf 8560036922513145774088) (lf 16577781959) (lf 16577781959))) (node (node (lf 109961364447366) (lf 107212852920336) (lf 114362363281476) (lf 109961364447366)) (node (lf 8781442908838841073806) (lf 9298113859841822457880) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062970472298791052) (lf 792718756635082774) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 2007157) (lf 8560036925811680657422) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 12080144436) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 139649654702126) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 1130533259983028262) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366109) (lf 91269531746326) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 101165338624136) (lf 954868679756505152) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548349) (lf 7822284274044454305838) (lf 1548349) (lf 1548349)) (node (lf 141302345474257) (lf 1044949473161969744) (lf 141302345474257) (lf 141302345474257)) (node (lf 3424537) (lf 16509747232) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 101166881374256) (lf 10000343173)) (node (lf 89464347826477860678565896) (lf 900825483422728208) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 963880284776317062) (lf 891797947766325260) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9224444023324234301610) (lf 8707745983091911983112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537246853) (lf 123151745310736) (lf 17181491270) (lf 10537246853)) (node (lf 12886352046) (lf 819740897712603164) (lf 12886352046) (lf 12886352046)) (node (lf 663625) (lf 101165472088096) (lf 663625) (lf 663625)) (node (lf 16443547829) (lf 1153049057485979662) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136348821) (lf 14362632278) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558569) (lf 116561118134336) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056413) (lf 16845766704) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 792723697592205344) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 18143888220177) (lf 1008922877850550356) (lf 18143888220177) (lf 18143888220177)) (node (lf 16980091037) (lf 9371846808334429126708) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 16846340214) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 96768029491236) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 130853695766576) (lf 2617434119)) (node (lf 15906349233) (lf 95667712540696) (lf 15906349233) (lf 15906349233)) (node (lf 99135754491495030974873608) (lf 1130494775464869902) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 8523735087) (lf 828739301008474124) (lf 8523735087) (lf 8523735087))) (node (node (lf 26939175854093) (lf 1008895936929988632) (lf 130857722298476) (lf 26939175854093)) (node (lf 93091568025198314593337380) (lf 7896071240443822080028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 17181925408) (lf 14430134419) (lf 14430134419)) (node (lf 17114783975) (lf 6494001592850987663380) (lf 17114783975) (lf 17114783975))) (node (node (lf 118207768879239) (lf 105564055535656) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526455) (lf 138553498501216) (lf 12953526455) (lf 12953526455)) (node (lf 8389369941) (lf 1130533261190987832) (lf 8389369941) (lf 8389369941)) (node (lf 17248821441) (lf 1071947978161569824) (lf 17248821441) (lf 17248821441))) (node (node (lf 1400995) (lf 783709901133381648) (lf 1400995) (lf 1400995)) (node (lf 35737953509409) (lf 7896107289032050409536) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315693605) (lf 6124958618387998687240) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 9002902910864219226148) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 7674674288259443916838) (lf 77978150488493595035746308)) (node (lf 127005338427527) (lf 12885426192) (lf 127005338427527) (lf 127005338427527)) (node (lf 614467) (lf 1130494775062216712) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 6125057697579801018376) (lf 7449927751) (lf 7449927751))) (node (node (lf 79790579942186610048679940) (lf 3539325) (lf 134152767569976) (lf 79790579942186610048679940)) (node (lf 97318524510375) (lf 7379517368183718068248) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663115) (lf 747682760227078164) (lf 1663115) (lf 1663115)) (node (lf 1657385143260479568) (lf 828740400520101902) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10134659219) (lf 1008895937198424092) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 14362001448) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653250196) (lf 1130500274633703462) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153056760913526968) (lf 1153055654958497812) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 31338296188937) (lf 963877534721294388) (lf 31338296188937) (lf 31338296188937)) (node (lf 2056381) (lf 1144019866924613672) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 1044943975603830854) (lf 15101321431) (lf 15101321431)) (node (lf 3244301) (lf 140750642249760) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3359063) (lf 130853024677926) (lf 1089541)) (node (lf 31339370061861) (lf 900815587817930768) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630279) (lf 1130533257969762312) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 7231916385199915925512) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 2684641296) (lf 135253084520516) (lf 9597722763)) (node (lf 1450033) (lf 95667980976156) (lf 1450033) (lf 1450033)) (node (lf 7449747527) (lf 10403102742) (lf 7449747527) (lf 7449747527)) (node (lf 68727329169461) (lf 1153022669206519822) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 12214362166) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 117659824472116) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553853078) (lf 1130538757541249062) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020088513050138345532) (lf 9076590800270807924758) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269899) (lf 1008911876090257472) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 9371909855430677545006) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668560) (lf 1098992668690514000) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473693) (lf 1099008059235991584) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 9076626843361478115376) (lf 11074117765)) (node (lf 1400971) (lf 1144019866924613648) (lf 1400971) (lf 1400971)) (node (lf 1646665) (lf 16845471756) (lf 1646665) (lf 1646665)) (node (lf 16980484331) (lf 8560226073697495678984) (lf 16980484331) (lf 16980484331))) (node (node (lf 25839664226311) (lf 139646432993296) (lf 129756331606096) (lf 25839664226311)) (node (lf 12148170899) (lf 1144000075715117084) (lf 12148170899) (lf 12148170899)) (node (lf 663569) (lf 262171) (lf 663569) (lf 663569)) (node (lf 2023543) (lf 82473304375316) (lf 2023543) (lf 2023543))) (node (node (lf 7822230218758660702340) (lf 15033983072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953542169) (lf 139650862661696) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056415) (lf 1071953478740197424) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106334) (lf 1044925280483049504) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 53328528777233) (lf 1144030862041055299) (lf 53328528777233) (lf 53328528777233)) (node (lf 8523358271) (lf 7379562420672666271798) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 1071984265065775208) (lf 1925315) (lf 1925315)) (node (lf 3457321) (lf 9076590807967389319204) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 9003056039848619868208) (lf 10134560903)) (node (lf 846773498378748044) (lf 109961363914776) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 110514274869385) (lf 1130504671069667342) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773452463) (lf 91268860657676) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44531361898505) (lf 10940022812) (lf 135255903092846) (lf 44531361898505)) (node (lf 99517816152213) (lf 8265042150715703230492) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135158341) (lf 1130500274499485732) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 9002758786880050085908) (lf 16577781943) (lf 16577781943))) (node (node (lf 819738705199775878) (lf 123156241842216) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416622745) (lf 819750793317302312) (lf 12416622745) (lf 12416622745)) (node (lf 1843421) (lf 1130512371275055172) (lf 1843421) (lf 1843421)) (node (lf 3227907) (lf 936845484885409824) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414891845003001860) (lf 954846689523597328) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11806208975238779502624) (lf 7896161332227578953792) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15906709733) (lf 1152999579059339272) (lf 15906709733) (lf 15906709733)) (node (lf 3277113) (lf 129753378816036) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 1153022670817132582) (lf 1335429)) (node (lf 1035927981061849222) (lf 15033171984) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663171) (lf 1130504670667014152) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 8560027915313891016712) (lf 6912794663) (lf 6912794663))) (node (node (lf 79791760605869320014209030) (lf 3441023) (lf 8781695115361749106744) (lf 79791760605869320014209030)) (node (lf 105015240155279) (lf 7379562404179991855128) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832771269) (lf 16845537300) (lf 14832771269) (lf 14832771269)) (node (lf 1657384043480219696) (lf 1044913185855111182) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 14161207443) (lf 1144021518205829148) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 98967723868206) (lf 65424767508519) (lf 65424767508519)) (node (lf 12617996332616565440534) (lf 1130511269750145062) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140753864818872) (lf 1044917583901622294) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 84122774184073) (lf 864791194952532022) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056383) (lf 1135017065582231592) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 1130534361642156102) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 13959299104) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 8707908129171172032550) (lf 4630585349)) (node (lf 57728185999397) (lf 864790088797028368) (lf 57728185999397) (lf 57728185999397)) (node (lf 5839052807) (lf 698136016963354636) (lf 5839052807) (lf 5839052807)) (node (lf 15638241481) (lf 1153018270757289992) (lf 15638241481) (lf 15638241481))) (node (node (lf 15944059559947) (lf 105564055535632) (lf 114362497499206) (lf 15944059559947)) (node (lf 35737416622097) (lf 109961632350236) (lf 35737416622097) (lf 35737416622097)) (node (lf 7449698319) (lf 1071941933532561430) (lf 7449698319) (lf 7449698319)) (node (lf 13724936101521842143284) (lf 114358739402766) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 117108257235091) (lf 12885450816) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925142) (lf 105565330604086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 1130504673351368752) (lf 761931) (lf 761931)) (node (lf 9445872513900345131196) (lf 8707745990788493377558) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663781805736280084) (lf 1144019866924638272) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581245) (lf 8264961099116549947444) (lf 1581245) (lf 1581245)) (node (lf 942147) (lf 16846225512) (lf 942147) (lf 942147)) (node (lf 3195173) (lf 6789149506826970382372) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 108863462883376) (lf 13221798021)) (node (lf 11879669925) (lf 1144052852273938448) (lf 11879669925) (lf 11879669925)) (node (lf 57729796874311) (lf 1107970729880502284) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980484325) (lf 134149546344456) (lf 16980484325) (lf 16980484325))) (node (node (lf 95667109314694) (lf 10201096216) (lf 8707908152260916215888) (lf 95667109314694)) (node (lf 16308920467) (lf 9297969746852769595420) (lf 16308920467) (lf 16308920467)) (node (lf 6510223377) (lf 138004279394336) (lf 6510223377) (lf 6510223377)) (node (lf 69826975031351) (lf 1062930883167911956) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238247673875) (lf 17046683683) (lf 30238247673875) (lf 30238247673875)) (node (lf 11511056563710617616408) (lf 139651399532616) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1728667) (lf 140754334122032) (lf 1728667) (lf 1728667)) (node (lf 9408965512754617893054) (lf 140748494503968) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 53330676293657) (lf 1135030262339436640) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575607) (lf 7896107283534492270646) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 1130537662727225452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 8560118002699601379364) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3277175) (lf 1153029269094957112) (lf 11208351879)) (node (lf 1062952877562298508) (lf 138548666662936) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 128107132035269) (lf 1130512367651176462) (lf 128107132035269) (lf 128107132035269)) (node (lf 139654017663150) (lf 108861046964236) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 18143082815497) (lf 783715955829489692) (lf 17181884534) (lf 18143082815497)) (node (lf 101716973625493) (lf 8265096193911231774748) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200348022960848916) (lf 891802896575283236) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9372058511608756486326) (lf 101165002326036) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870386017198214) (lf 139651063988264) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 499755) (lf 819754091852234792) (lf 499755) (lf 499755)) (node (lf 16980353237) (lf 16845930564) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 1098975073886666784) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682161262724) (lf 85764591550480) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197744825) (lf 9371954901322555981888) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 675614713043927048) (lf 16443613413) (lf 16443613413)) (node (lf 3522875) (lf 17181212708) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3408207) (lf 108862791794726) (lf 1335431)) (node (lf 22542605918217) (lf 98959536488464) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 1130512367248523272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 6789149491433807593480) (lf 15638257831) (lf 15638257831))) (node (node (lf 83572078723204) (lf 116561319460899) (lf 1153055657374416952) (lf 83572078723204)) (node (lf 131403384938639) (lf 9371810764144247308312) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906414733) (lf 82471626735638) (lf 15906414733) (lf 15906414733)) (node (lf 16443662515) (lf 8560027918612425900046) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496403) (lf 11678277678) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855654) (lf 116559910174766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 11141341222) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 7305649325995941199894) (lf 2089211) (lf 2089211))) (node (node (lf 84122707067016) (lf 1135007169977540662) (lf 84122707067016) (lf 84122707067016)) (node (lf 1400987) (lf 1144037459110920232) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600452128) (lf 140754334302278) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326229) (lf 15570108448) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 1153056755678101542) (lf 2483200005)) (node (lf 57727649128457) (lf 1144013269854748688) (lf 57727649128457) (lf 57727649128457)) (node (lf 118210990497927) (lf 747682759690207244) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742763) (lf 8560117987306438590472) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537246859) (lf 116553870237712) (lf 129755660517446) (lf 10537246859)) (node (lf 4362477609) (lf 138548935098396) (lf 4362477609) (lf 4362477609)) (node (lf 12322920488879407054862) (lf 91269867290656) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16980549861) (lf 130851414065166) (lf 16980549861) (lf 16980549861))) (node (node (lf 117108525703317) (lf 14228414548) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 123157516910646) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 1130512369932877872) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 129752439291926) (lf 2089087) (lf 2089087))) (node (node (lf 990878240020267148) (lf 1144024269602144328) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058205) (lf 9298023803242437673012) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 16846274670) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 8560036937906308562980) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 8707800048277673082928) (lf 2617319431)) (node (lf 12685025445) (lf 8264843990133075312664) (lf 12685025445) (lf 12685025445)) (node (lf 44535120437257) (lf 1130485979371716622) (lf 44535120437257) (lf 44535120437257)) (node (lf 909419) (lf 8781695088973470040072) (lf 909419) (lf 909419))) (node (node (lf 11678113926) (lf 819744752580083736) (lf 130857453863016) (lf 11678113926)) (node (lf 64325255864357) (lf 8264961085922410414108) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 135250333057056) (lf 14430150867) (lf 14430150867)) (node (lf 13798700558169410289718) (lf 7305649324896429572116) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 84023517546404981246148614) (lf 107214061027368) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719541) (lf 139652204838996) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 12349300792) (lf 1810525) (lf 1810525)) (node (lf 141304358772929) (lf 936839987327189024) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 352291) (lf 1144052854756982908) (lf 352291) (lf 352291)) (node (lf 17114325175) (lf 9298113876334496874550) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 140754334695542) (lf 7047258181) (lf 7047258181)) (node (lf 3391797) (lf 107763145932836) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 1153030368606601272) (lf 13356032135)) (node (lf 61026184060967) (lf 1008889885857480728) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044949476249747652) (lf 16845488142) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976881) (lf 129751768203276) (lf 7449976881) (lf 7449976881))) (node (node (lf 26940249612297) (lf 878301993364799516) (lf 26940249612297) (lf 26940249612297)) (node (lf 134702859460773) (lf 9371954881531346681884) (lf 134702859460773) (lf 134702859460773)) (node (lf 117112149942421) (lf 1044925283906158628) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249001705) (lf 114359142055956) (lf 17249001705) (lf 17249001705))) (node (node (lf 13745439023113) (lf 1008913530592428078) (lf 13745439023113) (lf 13745439023113)) (node (lf 516123) (lf 1135006070465789992) (lf 516123) (lf 516123)) (node (lf 16980353181) (lf 1071964473856475204) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 936849882931986464) (lf 3514795) (lf 3514795))) (node (node (lf 56628540153895) (lf 864776894657298448) (lf 56628540153895) (lf 56628540153895)) (node (lf 9445602264933595545776) (lf 9372081013107238862932) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443547813) (lf 747672307484590088) (lf 16443547813) (lf 16443547813)) (node (lf 3440961) (lf 6789194543922755797030) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548871) (lf 3178821) (lf 9076590809066900946982) (lf 548871)) (node (lf 88859811120685952352403462) (lf 11677319184) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1597507) (lf 738675560167014408) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 9127067656) (lf 7986815079) (lf 7986815079))) (node (node (lf 40133852274697) (lf 3441021) (lf 127555697705016) (lf 40133852274697)) (node (lf 91277957880799342247591950) (lf 8264952076524132401176) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1663051) (lf 1130538755930636302) (lf 1663051) (lf 1663051)) (node (lf 7315726385) (lf 738668406630514702) (lf 7315726385) (lf 7315726385))) (node (node (lf 82209907429036952849072136) (lf 954852741669879836) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9002857885867424759956) (lf 12885426216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364884) (lf 140748495478820) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443580601) (lf 17181081620) (lf 16443580601) (lf 16443580601))) (node (node (lf 18143619751945) (lf 954862087988478004) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548467) (lf 900825483422728232) (lf 1548467) (lf 1548467)) (node (lf 778327) (lf 13288128539) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 140749836845088) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3424597) (lf 8560226090190170095654) (lf 1335443)) (node (lf 31338833174537) (lf 138546786926608) (lf 31338833174537) (lf 31338833174537)) (node (lf 15369674949) (lf 16845438984) (lf 15369674949) (lf 15369674949)) (node (lf 16577781927) (lf 8707610875103090622472) (lf 16577781927) (lf 16577781927))) (node (node (lf 109961364447364) (lf 1335312) (lf 127556503011396) (lf 109961364447364)) (node (lf 8781505959783715651726) (lf 9371954879332323426328) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062970471896088716) (lf 891797948437413910) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727329415253) (lf 6789194530728616263694) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46731190542357) (lf 13087703092) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669463) (lf 100067638165556) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917328870719638) (lf 1071947981182058534) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020088513050675347548) (lf 1153012774138593302) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 237595) (lf 954870336271843392) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 8265006131814288850990) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942032) (lf 1130531063778312272) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375389) (lf 2097184) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 8560118009296671146032) (lf 11074084997)) (node (lf 1400875) (lf 954868679756480528) (lf 1400875) (lf 1400875)) (node (lf 1035937878814244998) (lf 1130512367516958732) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 108860778528776) (lf 1941613) (lf 1941613))) (node (node (lf 1155205) (lf 123158389325840) (lf 9003056051943247773766) (lf 1155205)) (node (lf 1466419) (lf 900805692213231644) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 108862053597216) (lf 5436416017) (lf 5436416017)) (node (lf 16443416757) (lf 1153052356020912142) (lf 16443416757) (lf 16443416757))) (node (node (lf 6641530511650192507012) (lf 14362001475) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 117660629778496) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 1044931880975925296) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 828752495148040224) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 35736342732825) (lf 1135023665269669972) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564735) (lf 9371900851529957670964) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 2097307) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 8560081973902582349860) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3178869) (lf 135251742343216) (lf 4764917767)) (node (lf 15906250893) (lf 98966247473176) (lf 15906250893) (lf 15906250893)) (node (lf 12101532530700077006856) (lf 792718756098211854) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 909359) (lf 936825693675978764) (lf 909359) (lf 909359))) (node (node (lf 44531361898509) (lf 1008913529116033048) (lf 134156257230956) (lf 44531361898509)) (node (lf 93091568025198314593337364) (lf 8265006121918684200988) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 747687708499165220) (lf 16309182611) (lf 16309182611)) (node (lf 17114783959) (lf 7305658332095684329492) (lf 17114783959) (lf 17114783959))) (node (node (lf 118209782161559) (lf 107215269134376) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 139653010145376) (lf 12416639129) (lf 12416639129)) (node (lf 6241820701) (lf 1071957876786708536) (lf 6241820701) (lf 6241820701)) (node (lf 1157564759124213952) (lf 1098969576328445984) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1466531) (lf 810731499300257808) (lf 1466531) (lf 1466531)) (node (lf 96716463925156082222497824) (lf 8265042170506912530496) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852564549) (lf 6493893499862860808200) (lf 7852564549) (lf 7852564549)) (node (lf 3506487) (lf 9076689887159191650340) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 101166210285606) (lf 1106053)) (node (lf 819750800901554310) (lf 13422362640) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 680003) (lf 792718755695558664) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 6493992579054663139336) (lf 7449927719) (lf 7449927719))) (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 135252279214136) (lf 79791760533807327459983364)) (node (lf 105015240155303) (lf 8264961083723387158552) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027415749) (lf 792718756500865044) (lf 14027415749) (lf 14027415749)) (node (lf 1657385143260479536) (lf 891790796242812942) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 12013707411) (lf 1008913529384468508) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 15033172008) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 828753601303609382) (lf 1761367) (lf 1761367)) (node (lf 140753999134904) (lf 828744798566613014) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 10330428900450345598996) (lf 1008905283517022260) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564851) (lf 954873077803057192) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 1130531063107223622) (lf 17114603743) (lf 17114603743)) (node (lf 3293453) (lf 13288128544) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3408215) (lf 134151559610406) (lf 872488965)) (node (lf 26940786647049) (lf 954858784151683088) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839069255) (lf 1130534357481406472) (lf 5839069255) (lf 5839069255)) (node (lf 7047028777) (lf 96766150443016) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624270987) (lf 13086556176) (lf 17181474884) (lf 13624270987)) (node (lf 35737416622121) (lf 98966515908636) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436399631) (lf 16845553686) (lf 5436399631) (lf 5436399631)) (node (lf 13724936101522781798484) (lf 107761669537806) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 83417800140907063963435012) (lf 13087719478) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135801968320663) (lf 123157382692916) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 140748629696550) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 101165136543766) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286173) (lf 1008913531800387648) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 9371954891426951331886) (lf 8389107765) (lf 8389107765)) (node (lf 140752589652176) (lf 1107999867945271376) (lf 140752589652176) (lf 140752589652176)) (node (lf 3490077) (lf 140753326932000) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3260771) (lf 1153022671488221232) (lf 13221601413)) (node (lf 1925291) (lf 1144024264971190288) (lf 1925291) (lf 1925291)) (node (lf 44535120453701) (lf 1044920335097200652) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980484331) (lf 127552476479496) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140973575) (lf 139651063988240) (lf 130855843250256) (lf 1140973575)) (node (lf 16308936883) (lf 6715425576528734748700) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 1269792) (lf 6510223433) (lf 6510223433)) (node (lf 69826975260759) (lf 738671705165398036) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7822230220957683957892) (lf 16912769148) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638497305) (lf 117661166649416) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826971) (lf 1130534360165761072) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106302) (lf 1062939679260966944) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 53330676293661) (lf 1008923977362178134) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228309039) (lf 7822284278442500816950) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 1130534363923857512) (lf 1925283) (lf 1925283)) (node (lf 3162411) (lf 1153018272636338212) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208302727) (lf 3162487) (lf 1153049059767681072) (lf 11208302727)) (node (lf 1062952877965000868) (lf 116558433779736) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 128107132035271) (lf 882790748645785614) (lf 128107132035271) (lf 128107132035271)) (node (lf 139654017663206) (lf 7305739392490930634764) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 26940249612303) (lf 10469531676) (lf 17181818990) (lf 26940249612303)) (node (lf 134702322573477) (lf 9298059818845317169180) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158293) (lf 828752501791981604) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 9076545763175022510100) (lf 16577650871) (lf 16577650871))) (node (node (lf 963853893275631750) (lf 123158389325864) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953526425) (lf 900815587817930792) (lf 12953526425) (lf 12953526425)) (node (lf 16980386013) (lf 936856485035114564) (lf 16980386013) (lf 16980386013)) (node (lf 3293443) (lf 11811553312) (lf 3293443) (lf 3293443))) (node (node (lf 10773348927598900822020) (lf 1134990677302771728) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11806208975238511067168) (lf 9298113881832055013440) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16443580645) (lf 666607513789169672) (lf 16443580645) (lf 16443580645)) (node (lf 3326265) (lf 130852890460196) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 7305793449980110340134) (lf 1597573)) (node (lf 8486322024707295297670) (lf 16912449552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 882790748243132424) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 8707601867903835865096) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760605869320014209028) (lf 3473791) (lf 8781713129760258621496) (lf 79791760605869320014209028)) (node (lf 131404458762415) (lf 7822284261949826400280) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906513093) (lf 1044920335634071572) (lf 15906513093) (lf 15906513093)) (node (lf 7986913395) (lf 1071934784021987342) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161436819) (lf 1335336) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508503) (lf 100067235512366) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672278) (lf 891803996086911014) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1024123) (lf 1098960780235374614) (lf 1024123) (lf 1024123))) (node (node (lf 101715094462613) (lf 954863182198366262) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466539) (lf 1144024264971190312) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 1107994370387132486) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490065) (lf 1044949469739221024) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 8781695105466144456742) (lf 1409392645)) (node (lf 57727112224777) (lf 900818886352863248) (lf 57727112224777) (lf 57727112224777)) (node (lf 6912794631) (lf 1130484879725854732) (lf 6912794631) (lf 6912794631)) (node (lf 128108541542600) (lf 7231952413996934955016) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 15944059559941) (lf 105557613084688) (lf 8560226107782356140102) (lf 15944059559941)) (node (lf 4362477615) (lf 116558702215196) (lf 4362477615) (lf 4362477615)) (node (lf 7449665551) (lf 1130534358420930582) (lf 7449665551) (lf 7449665551)) (node (lf 16980549875) (lf 1153035863346249742) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516339626131) (lf 13087801408) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 109963377180726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 882802294390292528) (lf 778315) (lf 778315)) (node (lf 9445872513900345000124) (lf 108861718052886) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736280076) (lf 1144021520621748288) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559197) (lf 7822284277342989189172) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 15838961772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 7231871364596804927524) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1153030368069730352) (lf 1105927)) (node (lf 11879669901) (lf 85772107743256) (lf 11879669901) (lf 11879669901)) (node (lf 44535120453641) (lf 140747891376140) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941733) (lf 135249057988616) (lf 1941733) (lf 1941733))) (node (node (lf 9597698182) (lf 13087473688) (lf 8781695128555888640080) (lf 9597698182)) (node (lf 1482805) (lf 9371756723147742019612) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 138004547862560) (lf 15101206729) (lf 15101206729)) (node (lf 65427854778423) (lf 1098959680723746836) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 47832447000599) (lf 17046986878) (lf 47832447000599) (lf 47832447000599)) (node (lf 11511025036863824265240) (lf 117661971955796) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056395) (lf 891813891691561016) (lf 2056395) (lf 2056395)) (node (lf 17249067261) (lf 792724797103849504) (lf 17249067261) (lf 17249067261))) (node (node (lf 53330676293649) (lf 1144037461594194016) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953575599) (lf 8265042165009354391606) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 1108016360619688046) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 8707691955289546227748) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3309943) (lf 108863999754296) (lf 13355835527)) (node (lf 1062952877964951692) (lf 139648178307096) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 114912455598217) (lf 936833944174329870) (lf 114912455598217) (lf 114912455598217)) (node (lf 139654017630382) (lf 8560181039900245147660) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 26939175837705) (lf 810737553593761820) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025317) (lf 9298113862040845713436) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879316) (lf 1130512369127571492) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249001717) (lf 9002839851673342902292) (lf 17249001717) (lf 17249001717))) (node (node (lf 963870385950048390) (lf 864786796906020910) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499739) (lf 900818886352863272) (lf 499739) (lf 499739)) (node (lf 14832803997) (lf 1044942876092203076) (lf 14832803997) (lf 14832803997)) (node (lf 3416479) (lf 1107982273275625504) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 783712100156669968) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 9372081002112122585152) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676933) (lf 6789077433839769534472) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 8707908128071660404772) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 9002902911963730853926) (lf 1597575)) (node (lf 57727112241189) (lf 100059182333968) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940565910645915652) (lf 1130517864806744072) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577847527) (lf 7231871349203642138632) (lf 16577847527) (lf 16577847527))) (node (node (lf 900803497552822404) (lf 117660831105059) (lf 108864805060676) (lf 900803497552822404)) (node (lf 131404458745999) (lf 8265042148516679974936) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970472298791108) (lf 137998775877654) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16577880275) (lf 8781388847497343172622) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465171) (lf 13087653934) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 117659421818926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 16845684774) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056435) (lf 90170020102166) (lf 2056435) (lf 2056435))) (node (node (lf 101165338640532) (lf 1144014371850010678) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056363) (lf 7822230230848925761582) (lf 2056363) (lf 2056363)) (node (lf 1585320401457250336) (lf 13959299099) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277079) (lf 15838576672) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 7231952435987167510576) (lf 4630683653)) (node (lf 57728185999369) (lf 864791188308672528) (lf 57728185999369) (lf 57728185999369)) (node (lf 127007083520135) (lf 792718755963994124) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040960235) (lf 8707691939896383438856) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246859) (lf 116561319460880) (lf 130855172161606) (lf 10537246859)) (node (lf 3288670225) (lf 139648446742556) (lf 3288670225) (lf 3288670225)) (node (lf 12322920488879407022094) (lf 137999849668640) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16980549845) (lf 135249460641806) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516071190661) (lf 14227767363) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558581) (lf 138550679928886) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 936845489918836784) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 130851950936086) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 990895282651873428) (lf 963886874261880899) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091061) (lf 9371810779537410097204) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 16375832692) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 8707610890496253411364) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 8781587024572645507120) (lf 4764803079)) (node (lf 11879620749) (lf 9297861658262689251352) (lf 11879620749) (lf 11879620749)) (node (lf 57729259970569) (lf 85221680873486) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735143) (lf 1153049057083326472) (lf 8523735143) (lf 8523735143))) (node (node (lf 95667109314694) (lf 864780748853870616) (lf 134155988795496) (lf 95667109314694)) (node (lf 64325255864341) (lf 9371765730346996776988) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 138005219033120) (lf 16309199059) (lf 16309199059)) (node (lf 17114783987) (lf 90169885884436) (lf 17114783987) (lf 17114783987))) (node (node (lf 100615582834835) (lf 98966985670696) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107974297) (lf 123159664394326) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321749) (lf 16845832248) (lf 6510321749) (lf 6510321749)) (node (lf 17249050849) (lf 11140382752) (lf 17249050849) (lf 17249050849))) (node (node (lf 417827) (lf 702645106632753168) (lf 417827) (lf 417827)) (node (lf 17114325167) (lf 9371954895824997842998) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 630578716770140168) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 8707745998485074772004) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3219847) (lf 114361557975096) (lf 1122313)) (node (lf 61026184060943) (lf 7084333434206809341976) (lf 61026184060943) (lf 61026184060943)) (node (lf 936859236700815496) (lf 1044920335231418382) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449944145) (lf 135249326424076) (lf 7449944145) (lf 7449944145))) (node (node (lf 44532435656713) (lf 864780749122306076) (lf 44532435656713) (lf 44532435656713)) (node (lf 134702859460757) (lf 9372080982320913285148) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330671253) (lf 1130531060825522212) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001657) (lf 127553281785876) (lf 17249001657) (lf 17249001657))) (node (node (lf 31337759301653) (lf 1135002774548742190) (lf 31337759301653) (lf 31337759301653)) (node (lf 1007679) (lf 1144013269854748712) (lf 1007679) (lf 1007679)) (node (lf 1826911) (lf 1130534361507938372) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 12348489760) (lf 3547567) (lf 3547567))) (node (node (lf 30239724199943) (lf 954848888546885648) (lf 30239724199943) (lf 30239724199943)) (node (lf 1153027620231151800) (lf 698134917183275016) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 792708304429383688) (lf 15369543845) (lf 15369543845)) (node (lf 3473729) (lf 7231916401692590342182) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155659) (lf 3195205) (lf 7231952430489609371686) (lf 155659)) (node (lf 100617059360903) (lf 12080021520) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 1130493675550572552) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1044909887320227848) (lf 7047274567) (lf 7047274567))) (node (node (lf 40134926016521) (lf 3473789) (lf 129754720993336) (lf 40134926016521)) (node (lf 91277957943850287122169870) (lf 9297969744653746339864) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 876619) (lf 140747891392526) (lf 876619) (lf 876619)) (node (lf 7315529777) (lf 747675606019473422) (lf 7315529777) (lf 7315529777))) (node (node (lf 82209907429036952849055752) (lf 954870333855924252) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9002839869819446395028) (lf 13422362664) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 140754334023716) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248886969) (lf 9003056024455457079316) (lf 17248886969) (lf 17248886969))) (node (node (lf 31338296188949) (lf 954862082686738484) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548459) (lf 954868679756480552) (lf 1548459) (lf 1548459)) (node (lf 8523604055) (lf 13288824902) (lf 8523604055) (lf 8523604055)) (node (lf 3178765) (lf 13153894432) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3473749) (lf 127554489745446) (lf 1597587)) (node (lf 57728185999399) (lf 139646432772112) (lf 57728185999399) (lf 57728185999399)) (node (lf 14295801989) (lf 1044920334828765192) (lf 14295801989) (lf 14295801989)) (node (lf 15503777959) (lf 1153012773199069192) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 548880) (lf 129755526299716) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 9372080980121890029592) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062970472298741900) (lf 1130512368188047382) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 68727329415221) (lf 8560081961807954444302) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 46732801155093) (lf 12214255651) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617327796375) (lf 105565196386356) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 1130534359494672422) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020088513050675347516) (lf 6789194535126662774806) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1286299) (lf 963877535526600768) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 9371846805035894243374) (lf 4362575901) (lf 4362575901)) (node (lf 123709958095056) (lf 1071971070926241872) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391773) (lf 1071984262045827104) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 8707691961886615994416) (lf 13221568645)) (node (lf 10994736874783047434250) (lf 1008911876090232848) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8486466154191170060422) (lf 936833944040112140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501035) (lf 8560181037701221892104) (lf 8389501035) (lf 8389501035))) (node (node (lf 1286285) (lf 138549404860432) (lf 1153052359779008582) (lf 1286285)) (node (lf 3691421747) (lf 954848888546983964) (lf 3691421747) (lf 3691421747)) (node (lf 794705) (lf 138001997414432) (lf 794705) (lf 794705)) (node (lf 139104664330421) (lf 675621310113693716) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822122132367603810436) (lf 15033720928) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772715033) (lf 123158187999296) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827027) (lf 1130531061630828592) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 891802890870751264) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 53328528777241) (lf 1135023667417153620) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592311) (lf 9298167918430513791028) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 2097403) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 8707655926492527198244) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 17181311024) (lf 4765048839)) (node (lf 15906349221) (lf 100065759117336) (lf 15906349221) (lf 15906349221)) (node (lf 114912455614661) (lf 1130500273023090702) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523735087) (lf 140746883858444) (lf 8523735087) (lf 8523735087))) (node (node (lf 18143082831881) (lf 1134996726496591896) (lf 135255768875116) (lf 18143082831881)) (node (lf 101716973740197) (lf 9298023790048298139676) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 1130494776941264932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783927) (lf 91269397528596) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782145171) (lf 116561319460904) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288703129) (lf 139654889193596) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369885) (lf 1130534360702631992) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 140748628738080) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 819738698689216528) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 9298059838636526469184) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 78074452492296) (lf 7852564517) (lf 7852564517)) (node (lf 3178809) (lf 114360215797796) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 8560118003799113007142) (lf 1138821)) (node (lf 1035927981531652258) (lf 14227767312) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1614019) (lf 1130500272620437512) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 6789140484234552836104) (lf 7986798663) (lf 7986798663))) (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 17181376568) (lf 79791760605864921497911300)) (node (lf 97318524477583) (lf 9297978751853001097240) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415693) (lf 936833944576983060) (lf 14027415693) (lf 14027415693)) (node (lf 1657385143260282928) (lf 936826793187606542) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 14161191059) (lf 1134992876326379548) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 16912449576) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 1130504672680280102) (lf 65426780905495) (lf 65426780905495)) (node (lf 135256306679992) (lf 891795194289324054) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10330428900450345598984) (lf 1008913530995081268) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564843) (lf 963880277192015912) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 1130533262130511942) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 1044943972181000224) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 135251071254566) (lf 1409359877)) (node (lf 57727649128485) (lf 1144009971319816208) (lf 57727649128485) (lf 57727649128485)) (node (lf 6912811079) (lf 140747891343368) (lf 6912811079) (lf 6912811079)) (node (lf 13282128667113555558440) (lf 8560081958509419560968) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7453250302387237781643) (lf 95668450738192) (lf 8707908145663846449220) (lf 7453250302387237781643)) (node (lf 26941189333009) (lf 100066027552796) (lf 26941189333009) (lf 26941189333009)) (node (lf 7449747471) (lf 1044920335768289302) (lf 7449747471) (lf 7449747471)) (node (lf 13724936101522781667380) (lf 108861181181966) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 83418980840614172431630340) (lf 12885426211) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 138550545711156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 140754334040102) (lf 778333) (lf 778333)) (node (lf 139104664527069) (lf 107762206408726) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18143888187405) (lf 1135012670153392192) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107741) (lf 7084369478396991160372) (lf 8389107741) (lf 8389107741)) (node (lf 942181) (lf 15570108443) (lf 942181) (lf 942181)) (node (lf 3522845) (lf 140753461166112) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 107763951239216) (lf 11074183301)) (node (lf 11745452171) (lf 1135023662652096528) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 1130531059214909452) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941739) (lf 129751499767816) (lf 1941739) (lf 1941739))) (node (node (lf 3154255887) (lf 734172511369134104) (lf 135253889826896) (lf 3154255887)) (node (lf 12282388627) (lf 7084360458003596869660) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 2056224) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826975162455) (lf 828743699054985236) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7822230220957885309060) (lf 16912449603) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953443865) (lf 123158724870216) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728715) (lf 1107982275759226928) (lf 1728715) (lf 1728715)) (node (lf 9445881521099733975230) (lf 1071946878649925664) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 35736342700049) (lf 1135024766928781398) (lf 35736342700049) (lf 35736342700049)) (node (lf 8523341879) (lf 8265006136212335362102) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 1108013062084804712) (lf 1990851) (lf 1990851)) (node (lf 3244331) (lf 7305739405685070168100) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355786375) (lf 3211639) (lf 7305793459875714990136) (lf 13355786375)) (node (lf 1062946280492531852) (lf 117657945423896) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 114912455614601) (lf 1130511268139532302) (lf 114912455614601) (lf 114912455614601)) (node (lf 1144045712696983726) (lf 101164465455116) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44532435656719) (lf 13087506460) (lf 135256305746036) (lf 44532435656719)) (node (lf 103916265447589) (lf 9371846795140289593372) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 1130504672546062372) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421719) (lf 8560081965106489327636) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870386017198226) (lf 138549404860456) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 864792845495992472) (lf 954858784151683112) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101304989) (lf 13153894427) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 1044931877552914464) (lf 3318163) (lf 3318163))) (node (node (lf 12148056197) (lf 1143997876691730448) (lf 12148056197) (lf 12148056197)) (node (lf 11806208974138999439392) (lf 9371900858127027437632) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15638241477) (lf 6789068426640514777096) (lf 15638241477) (lf 15638241477)) (node (lf 3359035) (lf 134151425392676) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 107763280150566) (lf 1138823)) (node (lf 26940786663461) (lf 17046683664) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 1130511267736879112) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1153011673687425032) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187370119) (lf 3506559) (lf 1153051259327840312) (lf 110511187370119)) (node (lf 131403519221903) (lf 8265006119719660945432) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027366541) (lf 1071941933398343700) (lf 14027366541) (lf 14027366541)) (node (lf 7852679219) (lf 140747018076174) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 548904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 105564793733166) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038389123694614) (lf 1130512369261789222) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1040507) (lf 140747554947094) (lf 1040507) (lf 1040507))) (node (node (lf 101715094462601) (lf 954870335600754742) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466523) (lf 1135023662652096552) (lf 1466523) (lf 1466523)) (node (lf 12986944728738600452128) (lf 1130538759688732742) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522833) (lf 1071971067906097184) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 1153049059096592422) (lf 2483134469)) (node (lf 31339370061833) (lf 954862082686615568) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217821732469624815622) (lf 698140415009931276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 7674674271766769500168) (lf 7449976939) (lf 7449976939))) (node (node (lf 1206973497100812292) (lf 107215269134352) (lf 8781587036667273412678) (lf 1206973497100812292)) (node (lf 3288719377) (lf 117658213859356) (lf 3288719377) (lf 3288719377)) (node (lf 12322920488879407054918) (lf 140747891458070) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443662549) (lf 127552879132686) (lf 16443662549) (lf 16443662549))) (node (node (lf 86321931657349) (lf 13422362691) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 116560447045686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 1130511270421233712) (lf 680011) (lf 680011)) (node (lf 9445872513899808129212) (lf 114359276273686) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663780156267462668) (lf 1008916280780783688) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 7896071253637961613364) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 16846258284) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 7305658340891777351716) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006706695) (lf 3260777) (lf 114361021104176) (lf 1006706695)) (node (lf 11476967565) (lf 702645107438092312) (lf 11476967565) (lf 11476967565)) (node (lf 57729259986953) (lf 698139315632504846) (lf 57729259986953) (lf 57729259986953)) (node (lf 2072813) (lf 17180983304) (lf 2072813) (lf 2072813))) (node (node (lf 95667109314694) (lf 89620398538776) (lf 8781713142954398154832) (lf 95667109314694)) (node (lf 64324987412501) (lf 7084369465202851627036) (lf 64324987412501) (lf 64324987412501)) (node (lf 15034097864) (lf 130852286480416) (lf 15034097864) (lf 15034097864)) (node (lf 13798732086116386390102) (lf 140747420729364) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 47832446984199) (lf 17046683715) (lf 47832446984199) (lf 47832446984199)) (node (lf 11511056563710617518104) (lf 123159530176596) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1663131) (lf 1130512370469748792) (lf 1663131) (lf 1663131)) (node (lf 17249067233) (lf 828753594659684384) (lf 17249067233) (lf 17249067233))) (node (node (lf 303139) (lf 1144037459110920259) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 9298059833138968330294) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 1130538762373087342) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 1153022670682914852) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3342711) (lf 9002902921859335503928) (lf 11208417415)) (node (lf 1433647) (lf 864774695634141208) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 1130517865209397262) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976937) (lf 114358605185036) (lf 7449976937) (lf 7449976937))) (node (node (lf 44531361882121) (lf 878300893853155356) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025301) (lf 9371900838335818137628) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308434414017740820) (lf 11007123492) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577896681) (lf 107762072190996) (lf 16577896681) (lf 16577896681))) (node (node (lf 1253401) (lf 900815593925050414) (lf 1253401) (lf 1253401)) (node (lf 1007677) (lf 954862082686615592) (lf 1007677) (lf 1007677)) (node (lf 2072797) (lf 1130531062973005892) (lf 2072797) (lf 2072797)) (node (lf 3449251) (lf 140749299908640) (lf 3449251) (lf 3449251))) (node (node (lf 30239724216359) (lf 810733698323546128) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197695665) (lf 9371909869724328706120) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676901) (lf 82472499068936) (lf 15906676901) (lf 15906676901)) (node (lf 3375425) (lf 8781695104366632828964) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3539279) (lf 9076689888258703278118) (lf 1204363)) (node (lf 31339370061863) (lf 105557411561488) (lf 31339370061863) (lf 31339370061863)) (node (lf 14295834821) (lf 9127026696) (lf 14295834821) (lf 14295834821)) (node (lf 16040911047) (lf 7674593206973476683784) (lf 16040911047) (lf 16040911047))) (node (node (lf 109960357789828) (lf 139651063988259) (lf 8560181070686570725444) (lf 109960357789828)) (node (lf 7010555477762724118670) (lf 9371846792941266337816) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990906280788394124) (lf 738675561106538518) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16309182643) (lf 6494001589552452780046) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190509587) (lf 12080021539) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015777091735) (lf 123156980039726) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068487) (lf 1044926383417786406) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 6494001593950499291158) (lf 2056427) (lf 2056427))) (node (node (lf 828746454143238280) (lf 1144021519950659638) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056347) (lf 7822239238048180518958) (lf 2056347) (lf 2056347)) (node (lf 1585320401323032608) (lf 13959913552) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3293463) (lf 15972810784) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 7305739412282139934768) (lf 4630814725)) (node (lf 89462576903014139050622984) (lf 954863182198259728) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 127008023044231) (lf 1130500272888872972) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 1153022668803866632) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155211) (lf 117660831105040) (lf 134153707094086) (lf 1155211)) (node (lf 4362477585) (lf 783712100156768284) (lf 4362477585) (lf 4362477585)) (node (lf 1712209) (lf 96767425511456) (lf 1712209) (lf 1712209)) (node (lf 16980549813) (lf 17181032462) (lf 16980549813) (lf 16980549813))) (node (node (lf 117108257235077) (lf 14228676692) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772813353) (lf 139650191573046) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810643) (lf 1130517867491098672) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529086) (lf 17181098006) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 990895282651873420) (lf 963886881576763476) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548445) (lf 7896107282434980642868) (lf 1548445) (lf 1548445)) (node (lf 1876131) (lf 16846323828) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 1153012775078117412) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543626759) (lf 3408241) (lf 127555160834096) (lf 1543626759)) (node (lf 15906250917) (lf 9371648634557661675544) (lf 15906250917) (lf 15906250917)) (node (lf 57729796874249) (lf 738675560569667598) (lf 57729796874249) (lf 57729796874249)) (node (lf 909415) (lf 639588115048153100) (lf 909415) (lf 909415))) (node (node (lf 9346855575561) (lf 864774695835664408) (lf 135255500439656) (lf 9346855575561)) (node (lf 64324987297813) (lf 7379562406379015110684) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 17180131355) (lf 14295916691) (lf 14295916691)) (node (lf 16577880279) (lf 9002749779680795328532) (lf 16577880279) (lf 16577880279))) (node (node (lf 118207768879251) (lf 98960543219752) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639157) (lf 138552827412566) (lf 12416639157) (lf 12416639157)) (node (lf 8389402717) (lf 1044936279022436408) (lf 8389402717) (lf 8389402717)) (node (lf 17249050817) (lf 1044926379994693664) (lf 17249050817) (lf 17249050817))) (node (node (lf 1351843) (lf 10200743952) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 9372080996614564446262) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 8559919828922833928200) (lf 7852630117) (lf 7852630117)) (node (lf 3522869) (lf 108862657576996) (lf 3522869) (lf 3522869)))) (node (node (node (lf 40133852209159) (lf 3375485) (lf 8560226100085774745656) (lf 40133852209159)) (node (lf 25841409253391) (lf 7379481339386699038744) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044945627757707400) (lf 1130531059349127182) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449944113) (lf 17181016076) (lf 7449944113) (lf 7449944113))) (node (node (lf 44533509398537) (lf 864776894858919964) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322458773) (lf 11677319208) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1071946881670430756) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577798329) (lf 129752305074196) (lf 16577798329) (lf 16577798329))) (node (node (lf 18143619768329) (lf 1144021519413788718) (lf 18143619768329) (lf 18143619768329)) (node (lf 417835) (lf 900819985864507432) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 1130537660042870852) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 1044936275599491104) (lf 3178761) (lf 3178761))) (node (node (lf 56628540203047) (lf 1134992876326060048) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620231151792) (lf 698136016694919176) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9003074085041038983332) (lf 828737101985218568) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506497) (lf 96768163708966) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p30458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c1014441882211023cec85b0f390c2e03a8444860f0c2c1c28306a48b15a491dc58b0b4d45ee03d917a90df04ec2ba85049097135491d46d78b6a1b5c425887d10dd490e7be817383123b420b7c173003205ba8dec6e72379490692092431e9608c47bf5243846a08f47a252419c0e37fc1198df8a47f3b447be817d1e2148f60858144a47715a42d35239803e02f4891523789aa15ac25352358c0e18ba27dc4fb0ab148ce46881cf126148c61ec832ea45f042c0b65081a0fe420c33b9080a23343348648677219541761438717223107a60eb803703d1416e82d905d0cee4162916c7630b5547761ea91dca44b035c12580ab04e516b639b92248b5716b429e85aaa45722643f9c38110061fca914c31d244f224c3f1c8790fc5489653881c31571488e911922503aa29a2912ca71244707440e78b46837f069c0df522187aa19ba90fd21f039e072452a521f94d2070c55844038e6e100a26ec4dd0d41487605580d4a4370ba40a252198e8e19b290bc1e3049600a290ac3130405484e1ea83f8a423006c2e9520f8812019c21b520d8f6e219e42d8866a4170b241d0520987120e6c135520783c218842e952058cea1dfa3d9c08f0f6621f43c052038cea214a900c249053d47fe2788885104b21e4412510f8e2a443a8fec047085122060eb917303d91dd64408775107a166220cc4070831203e43d880ea3f747ec8fe8f5f042e3d2a8fec22f04463d028fdcf431ede08747aa51f986262dfa8fbc1d703d11c9e38a8726813b01ac04e4ec9830a05fc0c58ec8a3eb0a7c33847258e2a1c928f9ccd1192a06140bc8c2700d632ba8f8c4070bb6116420c51ef85b2177401d81ea8fcf0764031831104021ef61aa87bd10f61f9a8f6c6c70e6947ae0858146a3c347842cc51e98ae2107c24f51e78e36163c378874ea3630f248d851e58752157c2bf81d523c7166c8f0c3eb23bf210c42287fea3af16348eb51dd84920b0415251db8aba16528ecc7190ae61af439c51d78e361d6c1eb87508e6f07440e58a548807100c52d81c9152d100e0e181cf15c9053e2bb873682930524008814e8803077c02285fb05ea07ca052c40307061002051c0a5001a028a8eac01f003203528e4c0792391474e38d86dd0e9e151c35051d18b361d0c8e7d109107545461609150a39b06448e5c83f0f4721e43d151c9882214843118448a38f0f743a951c58be218d28e1c5dd03d147060f091c2a37f0784313821081b703cc02b91bf00aa036c74851bfa37e03cc02d805723823d728e1c321042547061478e90a37f03d40798f6ca37b0f6c3a651bb83c2186c10851b98ae2128a8dbc6c50e1d46d61648330a36701440a551b187520faa3f4d1a70fd11d4e38d87528fd7216c3f5420d83c208328d7c40f03be014c014486989b615623b7c76f10d146b66418c810ab146ae8d38854a35320e440551a790fa1eca8d2c46d234718648ce47bb821a0e823b9c7730f751e6e3b9879a815f06ac05751a1851a0a2c1d0519f815a0352221c411088546762088444a333187c31382a0a22f10448cc469b85da17ec34d86c8903b445c40e519b8c7a19b28ccc6270889465e3128212842b078410a5195821605aa8c9c4d50b4d46461df81bca31f04cc09f8028837b15d40de518d8ae2140a8c5c6232313104422451879066166a8c2c4110c4e11228c1c1e10c4e08528c0c56b09aa127a8bfc3b307f91e2e438878aa2eb069c8ba4819911e20623ccc85b0f311f7e2b5849e8efb1df43ef517d8e321cda403c87d100d45ee3138212a2f320ec415c88f105545de3d3883c8ef31de440e4833a21a20f2417c84510651dde3bb882e8fcb20cc42287e4a2d7069c8b55175876a06fa8b9c80b10721ee28b8c577094945be1d99146a1fb15e487e516b8af645aa3a6c71b0e9945b60d580d4a2d70f0c0df516990ba1a3a8b3c7dd10f222128b2c61d0cd9458e12482a0a2c3170c2e4866ca2bf16dc2dc866ca2bb1eb4444515b816219148a351598cc2454c446c69110bb2234447885ca2af020c6fe48618ef221828aad10910fd454e38b85890cc21cf28a8c3b307f144161b39104a29f0ce48a6c3950551452e06181bea293078c0f283a0a28f092413851018e2e198488051458f7a21ec4025143891615628a0c7190782195c39c51218e2a448289fc069013e003c06a513d80e2035289dd12b07d11f363fc87a791061e9a3cad12b07cd1dee3bd87948ed31da43e682468fb7220c3ed5139882610542ac513789b213d289ac2bf07d544ce08c86a30a0944c6164912f84920ee41d0512d834a159c0d9512ba21a1fe2894c3bb02720fba893c1c9141944961618270a24706fc0dd83bb029544862b38728a23f17e4214511d8f6219d643d87bc8ce719cc2e0867481b3036400b80daa23722641f388018efa20023ecc77d0fb121263b488490b6944668898742a22f218c44a511582c20682889c8950faf218c3eb47d3911e1f4a888c4db0a09443e347872b10be44364418880a21701a406a5109911e2232883c0b104e144161d883f8a2070ee41365101879616243a183eb21ff223444787f6a1fb069c06383bf037d1eb63bd87aca1f7131c87cc5810b3506f60d3813b03790fbe0d381bc87db0fbc1b883eca1ef06942b083a7039a06ca2cfc489093916762cf852f0b3943d61a283c707d9) (ReplayFast.packedGroup 6 0x1fa41ac531b808a09ba98cc61b0be24c5e1098211226207ca98ac5fd03e54c4e1d983f9071e09c2915d22b0e7d4c460238475013d4c3e036809aa61b01bc238809ea50b01bc942530b808e11dc04f4b8186760cd41888b80a61304e4983c3bb260b15e41f752f180d24872253c60904520802250c4a10a82129a971c67524b2498c00f92f0a4b3184c033867524b20802891c29b22453c769718f1ca60704240be8158a6030d841fc52ff8b321f3c41e52fd85920c0297dc62504214be616884dca5db09442e952d98df616aa96bc7070b553a6e74c92ed25b23a6c2388fde9d373a6474d92d69d3b45843794e9b80de3f9c97c8e9b0cfa4bdc74e527580c649d297cc06f1fce12bc8c4861f1fd94bde30f9188a5eb176c31752f38ad61272978c30d02e14bbe2ec862ea5db12b47f352eb8bca106a974cb4d02aa2cd2973c38306714b961da83eea5c7143c7f852e1859e045a8e1d1c31fa63ecc1118fc0a5bf140c2a7849ea5bb15242d352db80da452a96cce9925a24b5e7f384ad1fbd4b56036809ea5a713fc88f52d180de110a967c06f10f94b3630d8634a597122c05752c999e633d42ac514f87b2453a963c5eb0c694b16035816c80c3018413c860904013fde34486811fed4aa638986990e214a761ec8330a517185431a875722bd4a1e8af928ea4bf1d8c05252518c2a466a90dc7570b5506ee2b781baa3db151c28251c3a3863f1410f8fbaa387089c11c8fb0a2970a44891c6210421223e2ed92349107189c223487d8c32111a43dc5610b311e1622b878490f3069c89148738c124aa2438c05b2515218e020809a90b701a404d485180ae4a72427c05b24bd213620792509023019c4084437881210da422c067250d210e086921a9073075c8e14173831605ca41bc71923d906ce0d281b2900715e48a5472d8e2a1cb20f6c1d703d907ae0eb81ea836b06940da41b7834a06da0d8c1a503611076203841c840b0764102420183b2080239fc7170e7d1d1638b87448e831c5c3a0473d8e2e1cf2394c7150e511cae38a872a8e871c5c3a147af90061eba3cbc8030f2d1fd642288428ed71fd43b547718fea1dc23f6c7f50fd91db641c876c8f3f20e43cf478d90721e3240bc863102d1f2e43187ca8f27218c3c9481590f220523eec8790fb91f2643c87c88f9f220c3e7438191060e0229dc88f0a751f8644787e0906b216c439424790e2091a3c4c87d0f111d9e43d87668b6b21442da47f1909e16d23e8c84d0b6914ee41a853a8f9f20dc29d43818fe20e02123c7cf048d1dae3e8824680171dac00547678ece002a3b6c76d00151dc63b8800aa587187c220526380ce498a185c4110615137638e84dc8bc7178c0f4414f8e32053a8f7c23323dd45461ea9150a38301dc8e052c18c36471208bc1a9022d1a8638e86a08e971c6c3a5474f8e361d3a3a8c71b0ea108460f08210841f078410741b9834e06e20ddc1a7037507060d381c083e7077c0f946438e3e190a39ac7190e691cce38c87328e631c6439844478822111a273c41509cd1ce638c8738a2430ebc890519780ee465a94ac6232529498603b9260a3cf0f6c8f3518380f6460a8a0c57722814afe1ca838f06614af626d8522a5771af43b252038d321bca101c60903b2480c101427580da0784147821084df09bc1c38274a57301bc8c452b78c464672224c41108914ad630f919ca2630f6489852b38c4219b2958c06d24d11f1e3fa87c6a4eb089c93a52af8a7e148a956c48b09454aae2c791c6a3a3160c8e852a9844e0254901d2030c5d4a9e04d800f01ad465e0f0832d232d0c8e0f083230c4a083a91cc579247149a60f09268a54b20f4411c88310454a8e3e683e4a54301ec8c244fd821e156227dc4fd09f5106e203841aa4eb07643049274a53f037c047517b83c245ea8fec1d923f945ee190917aa53b182492f529b89e6208c441883d0b294a662ec9234a4d3189493452198c7a486294bd2050115146628f8518a52b104403c8521088d4a4e2b88504a5231864222c41100de1112947c6150c690d5e1f18356a51b179427786b0a517089418987bd01291e3e43d878e8fdf223c3f78380a4bf0764110925ea513031c0a352878622498a942c4110c3211c4222528383c245ea405c6db10161f1a940c6ed0669142e0c980a08a0f141c29f850aa4ff0ecc135527d8dda14a23c8c8710f220342214c40f085149ee2dc8670a4f3153c2a48522a4ef0e1c14f52758622080a04ac1d90129056e084815aa4e717142e38028a4b309dc06b481188120c5c21b926324b2204228cc5190ab149c60b281a0a4df18f4936c66d24d71b742e9521588d218d2405c7f510ed084e0f082128edf1dbc405486d90f621b2224c6ed0891025630892148127024c0008094a4d30c8c10952678c7a19c2932c1d90c220c5c101526383b2184c10152618c36470292fc2790401497614b80d8a4b72164317425584c209541d0525990721f1292bc549093947f613d82008a57104423591fc8a5314a42a3852aa4ab01ec88b525389b6149a928c6990bf2174a88fc40f223d491e18b9246886f183c28784368f0b48d402e885901220cde41c8784866b0cd41c68336a3df075c8f7524783b2491a927c2770ce51f0606887c110e21e42926c011001a05aa925c00d02d949262e885c3051e01cc10852478c12)) (q (ReplayFast.packedGroup 6 0x9ac2fb81ab035246bc2a283970aa61bfc37b850124b607cc18294690cda068437286e702e9496e30a81df002a49b260acc2101b735c42288d8681230e6c0d483890356024406d86ef08964ad460a8c1988ba35c260acc19089e3052377d1af04d5024604880db9a8219fc6dc4091a8b2350461080db18924dac37781ab035246bc6b885db005a077c11d862b1b0e104430f92b500524864a27804f1b82356c64886050312496c04846ef8c7a17dc0ef854d0722361c208861f0ba6462433686ef0e9d4dae06d81ab035246bc6b88c211a82312407a823b005a513206dcc491842350467b823b26d619fc02d80571b72346c06d8c78a8e303a407a8c32a8df187490c546d8e9e19b20f4c22f03d1513ea2c85f703be18f41cb8553289e11fc30f85d324321c0c350523d80a248f2a35d46b0c421874694546b9baa189469254698352069c0278146a8cf18f49035465843a33a2a27c40f082211fa939c1a9035649ca36ec6dd289e1a82a31c4b518c9517ea2f8d38a8c311e431a545f9a7a12b46324b7386262dca440c8810831517605380e3016d516e6c384551b3d49363838d0481b706ac06d415b8642493202cc05902f6056aa2cc389073609c2a2bd45704fa09e469254578aae15342a2855318c209ec8d65455835603728fac39b072247d2a29d205011d5146a28822f04463392a28ccfb042e347aa27c7010e9d513602e86070bb6496c04748378ae60ef441b544b8c4e01ec9ae543783aa50daa24c5612729511e8b58049284151160e681d313b9510e2c18717034a15843e75441881e104c24e543f8106041a5f8c57f0b062fc2a1ec779106141761e8866720b91e5e3cb8846a877153c2a48526a873282ca1bc1cb156150d647e81cb116550ce26b84a0a86315d43ae86bd285f0f0c39a53ff8af64ffaa10c57b284150b609c8306a84b15eca1242a78dca163c3a742a3854e0e3c151413b8276140aa15c58d0eae50a61ee8750a84f15bc894542582725082a11c75d0b5550861e183eea83f43fc3a0541d8c4a083aa0dc75f07f94eee3ad83b70ada4eec39a541986da1d8c1fe540386da500aa0bc3b722f95056155925ea8271d8c2d454118a7e149a9f5c073041922169f588848fb30a1c3ec84baa75704649d5540f821e1a74273540d86d20ff2a05c6e70e9d50261da939ca80f15a49be5405879e4f02a01c3b507f950063e98286a7ff0f0c8be53fd8b1a1d5c2d453fb878606f29fcc6fd0a514fde2638594a7eb046427953f38eba4e1a9f8c3cb0cc24fbe2c49168a7db16343a953eb904a13d2918c20724614fa63b687f0a7cf0f2c3a053e38b1a1d5c9f0c56b0b51449e89390fd1565449e89393e0a78316249e053e1a1fa2acc9f193e1169d4c061e99300a7c743f45598b41141a070c53593e324bf0db492f53e3941a4f8c5a98b4105822c64331876301b219cc9f2c0cf1d894f8e87e8ab316820ecc1eb93e3169e1d6c1fe8a0d03860db453553e3a1fa2acc9f0c1cb141920be1d686ab0e5114564178514a7bf067402093dd80d6027a414c34910514f6e88493c0a7b30b2418253d78a92128a9eac5f508511e563ca872890530aec1f3477d8efa20a29e9c78101194f46895872aa79f153c25151678d56459a9e6c1410a09217642e868aa2cf0eb48b38728a797188410753c9a2121d0a9e3c58d0b4d137e26f8116a78b086c80053c38f5e20a29e0c6610e854efe13593bd8bee07ca9ddc3d70b1a0ff437c874ea7730f5c3ac83b3276f0db41fe53b5a2d615ec132917ca7670ebc2b393b18c8a1caa9d7c13906094e0e1d982c127054eb626d8524a7571a8c182431b83ee0c6a9d4c56d26f94e9e96e84a2a74b050418253a386da02929d0c3d70eb20ffa8b4d1690e853a7630e8e9ca73f0f4c1b183f8a73b0f4c1b183fca737188c2205399903a12da9cbc6670e854e5609181b2a2cf459c17253938e86207425d5391872a09b29c7c4db0a014e3605881b6a7174554890538982860fba9c3c6bf0e694e1635e8734a7070f541ff53818da61d029bfc76326f54df62c585a8a6f715a42d453798c36083a3ecc7d9103d20be4178896a6ef188c22247a18f4e1e828bac56f22e94dd62b781bea6e701e4221537187a60d841fe536f832648ba967c471259d1fa69a282db0fd142c62f685ef21614db63098200a6d700c407a87b303d1036e14d80dc8123024406d8092a6d316343a7536780ea4ad2975c4ef25d5211642283110f79448e0399122a6cb1824317536386222c0a9b0c0a701a14d7e1fa83a0a42b17bc90a53558bfa4d529a7c04f269d4d762fe8053262d4d6e02785fb05fe07ca9acc82d0a2107a62ee81e88c07180c317529f805a015c94f535785ea07ca9aac0530851496e19b925aa6a70a0425353518bb61062969c05125a547f630691fca69f17c49a6c2f303e54d2e306884ea68b0b6c9a2534980f2468a9a3c5e908314cee30c933aa67f183401680df267d4d162f381ea8c871224321534385920cca3f4c7e906a94d06306805b01d64cfe140808f267b4814100533b88da0c2a99cc6190c694cde03b9318a66b11b431a533384a60e82998c3bb03714cbe01e82d903d54cb62fd81f2a64300fc227932103d54cae29e8526a6530ee48a3532782be045a992c06b2647065c0505321a34e215491a531f8a8e169a98ec2d923de) (ReplayFast.packedGroup 6 0x65c04b806900da01bc64f8cb31942449a659d48728be097c65c4ca18642065c04b806900da01bc64f800d033215142a9949728f633cc9ea84010a09327e2a685530a4a0e441cb895b064b1bfc19c832528aa361c4fa8dd5062e143c59c49f5896a31e2192cc5919663292190c9f506420c94034806d00de01ac6508ca318b232941118cb6864b0c844fa81a901220104050927304d2327c655816d02d60c94a574c9f945a470464f8ca3045e32ba190c25f19ee0c844fa806900da01bc0358c591942329410e8cb7995e256c659c4b519650c864fa8cb7230a52c4a46832128c952362a68553195e0874a468ca0a96306a42a6855302d632bc10e8ca124d24a0c2965185835205b4657821d19424b6c6599185194a52cc106828f296152ce96d8cb3194a52cc13a94b0a967329465981ab0412034ca58c4b518b132de0d486ff296205b43838cb6a96315342a994af28a2148aa57c54d0aa611c429154ad8a061b22a55d21f13bd51662a685450b4d51462f5933893eb27d400680410122010c2a6854528b2010c66681a7243e5142a34c1a70b5a277aa2cc3f70b52069c66685ad28a332440bc89dea89b51eca265335a956346a4fac9f5013533160d481ab28b1322e0d481ab0b96173401449f58a9a322c42d94ad00de01b44fa839b07221514679895b0552169c68d8265198a311c63a8da71992038499a4cc580de33141cd839100da0aa403781a70b5a5144256948aa8a331c46c8933585022812679d33528a251a42568cf31a2951a663e821d18c14cd62a685570a8a154c7f39335259151966d8821d1a35517e65d821d19a1514668c821d1b45322e4fa94ad013605442a6855300d201b40378a2d12b61bfc2968e9b1916085c68c949118c1322e69e949118c928b6a288d4528ca34224fad4ad0bee10040f9825f05e609a4a1c809100da27d451689df290e322c0bc8c8ca3e718743384a2d8a8a154c23b850527a927d6134809100d201bc1c8839b00da0a7ca1c82f30802069c2a285530a12517c8f9895b28ae27d451689e3292a51a28f9d45f012201b4a1c89df1917521c8f981790446322aa2fc09100d201bca2f54ad8146026c23c806d1a3652ac12f8db104463502a55ccf7043a36c2679cd8b043a33ca9abc5fb26ad52a613b86750401529e94f80a701a303443bf511da23a47daa52c1a90356078403d80288f6717a401f87b323ed037614780dca42b06a40d59214a947087448a548985e61412068c78f01a103760d5807301b9291e0d39489034e291aa50cd3d1b4e47f468c549f8ace0ebc395549d9aa20884696549b9a96088469254999a8a115c69c5497892a01bca3d5495a922522aa49c1c511a146fe03d91bea92312bca47c4ad1b2152369348526a917155c2a685450aa631d48d684ab18e152264f881cd1425521e65f8cd1044632eaa42d4851a1208ec68f5485844208a46a2548383ee2f62a40c2371a19256e00d801d0c2a256a5b5c32f043e0c445b5547f8c3e499a5b4c63d0c420e441cb85eb16d2481c3708332a8fb1b942915439a8720244a3e8c3d01e60384606806918c951f607d80f901da2ff40348c32a873024465f8c3901c603d462e80691801291ea1c8a46a8f735c46d8844f1b0d51662de85bf00511bbe67f84b518bd02461cd83890122077c135409181221bbc1c4839b28f51bbe37780911a8206a40d580290b7a246404d88a9057224d493983890722441498081f304265142377c6ef012251641cd83890bd611e431a927328f70114135546989d20494a348c8ea8f319fc6284cd78c364b1a662ccc50956335aa3bc043033951d663e82791a3d51ce672827918bd51c60d481ab081e011c014546d8eaa1cd299ac4ad18bd4a5e2568c6ca42b077c0228028992f087c608409181221bbe2ab85450dde127a62bc6b50e691bbe0d581a907360e243774b718d6a1a825b4c1e112b52afe37f852692b717ac1cb85530c7a174c38286ff0d4122de047920523f9213e02d929723f90d5e30c9214812302441ab8db08f0708dc6af4357984235041ab9471073622dc1c882a5035606a41c4826b235e31042ab854d0a8a154c3c186010c36186430b945728aa1d4c110884f16e219848d647838f0635041ab9471073622dc1c882a5035606a41c4826b235e31040ef94590bd6069c2a28553266a0844a2b895b005207bc027850328aa088402d8abf16d2023c5b7877f025619d464b934b18ad256ea2b895b044251566928d15096a31826ded1df21f51e0e0d581a907120e6c13591af28b217ac225933901b50d5e1c4839b04d622dc1c8835708964b04150945486af4cec0d581a907120e6c13591af188222dc6a08391199a5154150861b04260c34a3b946d0aa615142808d710c3651d43c187eb0f02201c6de9473269e51a46ad8177046e0d5aa3bc61b042606a42a68391072e154c38286f726b60ccc29181a302d931060168033188151d607d808f011a08dc0bf8cab2382356aa39d2eb192151b602e8d86a89f08b411b8ceca89b449c666484f80ae213c3e28337234a036c047536b86be0c12936c0150ba522de04888b71b61496e30a866c916f185461094590c7a15341c8925b28da154c30a8389073609aca2c85f703be18f41cb87010d42174c3368d4103561d6406a9471115a0aec45b525b8c2a516431e83890736))) (q (q (ReplayFast.packedGroup 6 0x214622f8d8108ba12546b4484d81220154a1c808d10a2115c5b48c49005a023c3c0877f066e1e244078859111e3194426867f1901213603b8c5918ca1964344884c911f50e405380b6909b01546da801b086e223c42684951ae121360fa946b011a36d46b68da71b5a18f442692991b55223e046888e96d32da40168c4896d331e422b809100aa50e4046808f0efe19d46a0808d00c2346a428cc7d189a0244a1c878300aa029c016808d16d2023a3c1c4571b611836a1c808d1405034630691fd04020a0463240938722024403a839b00f60a7c03c8055287202346da80d128fe12540498d4b1a6a34246328d45187a117499f4093811a1e0c0498c810cfe31f2049c0930efe19d44ad88512696372a4adcd1f0cfe34923c1cdb5092a0c8660c8db081a30244a1c832101a236c422f8d9e81a301d403d8055011a03446268c7d28ea529a068c08d00aa01ec03c80750d1231d46238d190126029c13c80d08127024c94f8c9e86430e440488075073601ec14f8079011a36d46848c651a8a30f46518d3d005a117c9a0929f1a961dfc31e861f0cea491c6a7866f0e8e3542179d1870e55037668c827918e902366da80dd06423314a42895b04d2024403d8321198a256c2fb8269012200343c181f305e65214039807700aa50e4046823b192a31346578c7d005e05ec0538d8b095a368c24a80b701b61e249e9408d86423314a42895b04d2024403985f7001a1e0c0f982f300ee0154a1c949918ca323461e8ca3014e00bc0bd808d16d31e043c480b692b7256c6a2823519d1256e11d822d19f51e0e3c1823d047634c23c1c7831a890c862f58b6903be09a4048801d12b6185c9378321184230446348d4b046e3592634c32116d209a46108c110122301403d8c8f00e612d46344c8f9a7208dc6aa4c6998d208dc6324c118dfe256e608832116d209a4610809100ee01e40388c0512b6526c64784b51a72088468a4c8f98ca08846304c2f86be0dac0b74c1198220c84610861b180a1c1ca4e4c1196d209a4048800d0bd607cc1908c2118221c1c4ad835f293a0e6c1c88073054a083a608c5eb16d209a4048800d03e600741908c2103be0e6c1c883970aa60ccc6028073041e0a9431e85d30d721a82602cc0529023422602c221044a34c25b4c32116d230346028321045630bc6084b6996d233a4926944e96d308c41168d310e0e354206ecdb51966331406e825f064232443838c8e889332e410d8cba81bb03746dc861b22960a4400e807716d2083a06ec25f0c3603746628cd10dfe33b403d8449250533b62ab854d0a8a154c6824cd199ae03742ab854d0a8a154c6688c5f19da317c23684af1fcd33462a6861b19ae0374662855304623344208807b250611b48c494a50a4e05940ad8c69095e3562668ccc50462037466887071b32331406e823119a21c1c25a8c869a0b33441188c5f19db12d49644cd198d212d46aa4cc586423082617c707185d32ce6da825f064232cc6104bfd97fa03846004cb39b6208d467b4325864a309c6048227182132466488c05181208646084c8f9a0a086c6964a2d991e28b4613476f8ede4a3264fcc3902fe30da523ccc3047a3342192c325148d32466488231044a3392648cd0d043633b2619c0e701e630ca647cc8f1a3e086c67d4c8f845208d46724a479abe08a46864a2d981208746024325847a089468f4321999a0c84893832519ae07840369471222e51ea377c16503390c9668d8a2d193e0aac10c83248643327c516825f0642346c10c8cf68643327c666854d0a8a0c84208846f294a169c021809928d2061c6484321945a4b6c0368c9f04be33341908cb31ab615342a28a470dde11e42d3432186423334516825f193e4b6c03681e107120e441fe8cc51ab61bbc23c8763191d356e0d5828f01a51bbe377823318fa362c25a8dca8ddf155c2a685450aa61bbc9644cc5872233341c4832107fa069c66280990ec616b2662c32100da49cc8a88210991f06a40d588a90052010c04c9469030e52546474cb380da07840d481a70356487c6ea80990051327e1908d5a945b3334190839b072228b4034806d053e327c6988c691a1a03b413c8a04993f28b41908397072232cc036832f00d233341c483f9193e3314a1c80ef01da126469e4cc594160d0c5044c9f98c2087c6324a2d81220104662927304d233341c8832107120fe40d481ab230a00a40f08c9f145949a6a459491096a369a8c2cccd07220c841c483f9115237560d38dd4996733340d481ab00d602440208269230a28b40f0947100521044659849908f546160358091008233149398ccd07220c841c483f9193f327c31a4cf3926a23bc0e6894a993f06a42a68545035611e42d38cf3128e252c01443259a82097c67b43218a9a154c1908197193e0c940f0926928e2149c6509185110651328c2c1e10352069c0d5809924e600a41098361199a22a46eac935039223ba679c1a7286e291a650c61b157f0d9410943258642065c2a68553064a328455f92ce996f1be42934cb3813e449c023947a864b327c8b68c9f0642065c1cd854d07223284659809924e6322c19286ff0e0e0db43a782c30cda0aa2192cc8b24e615342a9852507360e441cb829f0ce20c92659c5eb07360e4404f804101224a3c154836d0585328664f933504be09a40484c9f8642) (ReplayFast.packedGroup 6 0x32ce3348642995f20041f54437877610da655c54f093932960a085069947050c6474c9f8492440a64ac4210bfd323e20f8506991b0d3c1f64c818ba631d4104833098fb0e541394c7984de09cc12482c298eb1b8437585d298e30eec1f74c6d8e2e4742634c4792599213e110884e98cb17a49904c61801e48e261bc6c5186d317e1e8939698bb071ca244c5983aa511262ac3bb275d314e1e093b498a30eac9ca4c4d80b64d4a3b5c1db0ed51da60ed8768848f076c1234c11879e30423c4c3bd0f111e061d78780989300fc9a34c4780ce4db2621c5eb216120be2b1882e988300f49754c3d80d64dba21bc57527110186111806080cb019421b4803834e200a0dec3b5037930ee20894a4987315eca17488380f6220a61bc2c902864daa619c3af0ace1e9c88681b32756448260cc563024a0ebc0d94c118b0e4e025b4c58d07b61d3a50cc5830b3127d6362850492ef1b9c19948b18afe21ea447c34307d921462cc884da39e1d02408c3cb0cc60ad48b447b38a7a151c36293cc8f131afc399478387724e4418147818ace06d20a7c657029d05c6371926a821701ac085819302e11dce036862526b91b7636e8773047608a474f47739d4e088475146dd9bc637941118de88c1b01d48b640dd8c3e19b2068cc331872037c62e4093883e120a02ac055184221340468db5035206ac049844b01a2024424c826909361e2430681e1005245b406e88ac8c1b0344048921d01a202444268db504d2024c225849b0f1206ac24c808d073606a41c8829f01ba1834a3988af116200a2306c08d0126112c6da80d101221264134849b0f1220443c784710f6635d206ec7810f1e1dca068c093089602346da854d0aa601bc034806b0a4a280ca1c80d104d2126c4088e9a81273504306809128720e44036839b00d20a7c502809300de36d4a3a8a0d28f6125406e84531b0d024e3068091011a36d436e878300de024a3c1c09100d20e44036839b053e515c3c1460d909a36d42a68553093209a424d885124e601bc036806900d6149474d881128f618543064811811a1e3c4084851909a214404f478f8bd21e3a428cdb50c9e1264037806d00d2214242cc175033921468fa860c909b00340208090902327d46b447b38d1235b23c7c03f10a11e266748d35007e216206ec0dd1a791e0ea1c8a188c1b18342ab854d0a8a154c6d38d91095a46b2306c39b07220a8430647819ada03c463647739fce03c462f40db807e17a48fb40939a72352c034946280ab36d402a809301b61254a2d460d81b25254a4584b51b01034624c9438812701542258db528a2024a02acd41109a36d4049808d073606a41c881ab0c1a1dcc3c08411294a11b499d829f28fe515c4bb802900aa1264a2b9439011e1dfc33a878f0f06034461d936118c11e0e2ab854d0a8a154c62893612359183630687818f02361a306c78922da104442694a50c1a016c02b8c608c1b0e44208884d294a0e6c14f8d41035606a43c4802903be322c30680931b6a126c30c808d0ce21e0a3c4c60d012636d424d8411109a52946a0808d07360e4402a8075053e1e2413487828f13186493347838f121e0c3408d6d294200cca29478399fe1ecc6bd47818f0200b462487830f011dce0188033092a1dcc62047819b6a223c24c8781111e10ac6a0808d102249a44adc073243920461cd839105420364215948b292a204468c4781911e35046da8093011a18f430a849904d2256c6da849b0932185431e805d011a19c413b878105361e243d989f5a52e35b23c4c0ff0f111e066da849b0932017404689f501fe34643c0936d228a4d1a4fac05d011e1ecc3bf8d110cea4db24adc05d1fce03fc047877f0cea12b43388c5f04ee0a6c9b68ce4916f0074908488f9b6a024c426888f0122006c2f58615003a18f42e983970aa622dc35086b903e6482245bc01b0bd6185400e926e911f02346a0888f13ea36e2447c05d2872023c3bf8675012201cc6dc91fd1a351b7600d801d0bd618f430a85d30cda15341c883970aa61b7242cc08d1b6a09a467485e910a310648b991f6909b003406280909023016c0fa80e9011e1dfc33a91fd291e5282253c5e9265d0c8619089e5024a27da190c12b024e2772049cdb50126129c24d8320894f129c6d8478981d231d23b9c26919e1129e04984a70ee61e0e0188db504d233da3b9c08d1b6a1a2424c878304d220343b98fe68f074d443c044a79b6a129c0468db50932126c69e82691a6a47c4674880d0ee71dcc41c47818932126c6b644a7806209a4674409381221e0403987890126256c6844093811a02443c080730f1236d404987831022129c01694791879129e048805528720234047877f0cea129c3328db89023024402a94391a8a313468f8dcb005a22da3c4c0931b6a1e243c1c78310a2362a3c4c7811b6a18f4048807100e6024c02a9439011a20443c48c431a2a3294016808f0efe19d4253924704ee47cc6ca4789811a50e4048805501261e0403980711b6a18f4408884d0f12187490c8c54909b0234016808f0efe19d44078cab1b6a18f421b884d094e09dc8f98dc0909b19646da946b1a52486469648119b16313468f8caf005a184c408808f1b9e1dfca5491f28f13313461b8c3b18a6115c4084781812621346c58c71011a310c6da8851253e1e043c4802d111d)) (q (ReplayFast.packedGroup 6 0x2a341a18a7a9593020c0438a9c936f2d944db8f6d06be33c43a489b706760fb43fc87a70ffa09241dc82d516c61c9c6af864515b6296c5758ac909a202143168d0895b70f7438d824907721e040588273199a34624dbcb6519e21c6c1ee89b7059244c457d854d0dce471c1488330936f33c43a482d51a824cd43fc8b630e4e26dc52d8aeb15b602140518dfe936f2d8c1d4910d0f4e26dc92651f1810637fa4dbc3a705aa1c9c8f889b6a66b0fb41f583a715b7296c1a28adaa6670d3c6ff532f87521ca2994c0a31c114c8606c8d1b1d2d4bb62c38c5ea5d719cc7d741b1816206c2966c1f7047d4b26164913107b21c7c64052b98d8a050418352ab857e440294fc61d0de531f61dc8c7d06011d263a492998d7e45023a4c74916c54a5e0588272a51b0e3c13952898aca06d23a4c36b0e9149ee29f8524a4df16249cb526b83ee2cea934c6cb0e1948e666888989bc74a0c2944d9f82c610ec2944cbf8a7e153c2524b9b83ca336a3a4c2bf24121d2257dccc1197d1d261dc8de30e92367c15f872105aa1c9c5fc84d10eca09241dc8afb0ace499c5ee8b9b0c5a021c91c526799c2338c89852398752223c1a187f90ffa342488693b08e934c243a44d9f82724c123a4c2bf0e9133268ae87808e931c6c16a87271bc61d246a09131169e134426b8cc88e930ee41d483eb0ff21d241648d9e8e930ea41f587f91bc648e43a4924da21a1e9c2b387810e5602c43229328a4730ea41f587f9221a1e9c3fe82d50e4e378c12483b9136e04640a0912d15e62bac56d8ac90ac618b4268808706861cac3228d08936f0ea46ca83b923a20c1418381e5059a097412f89b70cd619a465149b787720ea46ca830503ca47441248cb324721b8c0b88635136e26644b6862d1efd48e68e384d7243314f49eb4cbf997e44c2892d10d0f4e0ee42b38c330f021cac1ca80b12249484615f920987524402126c71f049a0e828fac3b903e21b0c181477b8ef604128f8c11922594616034809e9bc747c415f82c91a3e0ee41d483eb0ff244346198ab9027231548c28de2a24b191489251f181b2346c15f8b3b05862c341a18ea49b9f373c89651d183e21b0c18351ad8346461e9ee819ca30b156c1f75145816246e289ac1a9059644ba74fc567075e3a7c0d9511783de04f418350b19d4a4fac7fd4ea383ee3d5a74fd15d22413a1606c8d1b1d15378e35187289bab1a543b74dcf8f9a0faa6e5c7f907d9008e01180d49a3f0f2458f47278e4e0b0c68f474995b61d245644d1f857e347a6dcc2c907b60cc40fa8d1b163e0f248d886650fee1f4c1444dad8b6e49ea6d5c0492511369e05887809b4701dc1084c958caa3252471cfaf1f5219dc7d6472796ca2cb447187269b3f30cc55c4d45872a0e1c1cd8d449b3303541544d91872a0e1c1814d8b859a1a826bdc6331af51dbe3b78c4099d300bc0c4823d0f09328e4a585d28e930d0c7b447278e9233a46c586550c9e19141d4871b1b221b8c15f91c70a9a44c46a083eb0ff2443439587270ace158c3518ca29b17362c1d48ce9049232cc38d83dd03820afc6c886310dc6471c2a691311a820fac3fc910d0e1e365635186c50e5244842b18af29b23252c1ee871b1b22471c37a83b907ba1c6c6b68171072e077c1814d918a9a3652674c3b907ba1c6ca14874d0a9a45244a58ce90c9e19540b84ce9a852252c1dc83dd0e3615348a4874d049232cc67481709b03200489a4d758dca4aaa674c5b90b7e16f43618ce899b70b2c014474987ba1c6c32c866b0cd235d43a3874919b6191432a8d81011a2c326c0cd6d22720afc2bc8d8099b7362c38d83dd0cd219ac6c882911b2a0e5c6618cbb19b60cc41898b3a9b2b252c6b64d918e360f7415f86690cd632fc7b491311ada26664cc834312d935d66ba86551b1707c431986c3192935d6334866b1ae936061d4890d0996159c8874d7587ba1c6c67091311ada26646ba896c838309241dc81a70af2031c897827305d607026bdc6c30e1d35d61a18f849adb0ee48979149059a174a471cb2d11c62d926b4c571083e32ac2804d5f875235041f487f9221a1cac2b38ab89ab71a8c1844d598282323a6aac13500511dee3bd87fe9aa30a8469c82a49a9f3e547f3821d1eb5352e7438e85043a3a4a6a2d14925da0e826a0c3c7167534f603a847e9a7301cc1094d358f9a0fb206bc8b70ba6008c06b4d2d859a0e82694c3a1229209342e94d1f81b23a2468dc0cf163d34661dc82e72665345634e85d291c7238c5a34d1189064ae423d4d0d80da0832684c7930f96041c12180b103ce09ca471cd0911c5328e5ab8ca31571342632283a9057e0cec1f687f9221a1cac2b390fd1571341617383a099f71ac443387d08287050c0e048e3857e0ea419d83ed0ff21ff43d3910d0f26238c678c2c31ed9238e1dc871b07ba09246598cf111c633ec38186fd1572159c60c81b5036602c408c827303be0b9c0f8912f0aa615142a685050d42471c4e18cf699f709241ee83b90e36338489782e704e602c43c08ac9099650fa471c24907ba0ee41b5871b11ca296c4718567036a448405886a304e60b9c0f8912f02e2154c2a686a1238e33de33585d299e309241dc81a7018e44bc173827299db0acc8d84643849a190a674c7130e1a18cc0b84ce582321a8c6474cd190020fa2662c2c31eed) (ReplayFast.packedGroup 6 0x2eb2914c155245151b61678332a8d70ecc1ff5469899612daa32c0af165919462bb8650a8c71af4386545b8cb20aa2398c645282d194632886bb0e61515e30c85d2a8ab1af43984aa1824604ac550545387b61b9c3ac874ea89f1a8c888542f875e50ba914c3cf0da648a4608544d823a04a43b85449840e0a7a8a3c249228e09b4025c04b288b17c40f944dd85a21adc26e543f85164afa1bcc04503e50a263319098850b0a241bc8284a8731bb40b29281237e14a2a17c7a7221a44b416e91208d831b0435b8cf6a8370b7c890540b8756159409581b2a2cf159c0959166a7df0f1c1f4515b875e159c3d3910d0f02456c39553eb8c2e1bca98ac7a703652f3e02993148fbb1ea43ee82e097674fac5d98349179d4fae19f834317714fa61ea82c107f54f5e008801901354f4e36085d28e5b159c1d7872d0f014f36138826d00964cb27bfc46f0a493dd67ba8f7ea78b10542078500a70f0ef49c340498096012418046b381d637f2357c3bd06d2506a2d7c6b30b5e1aba9dac3cb278133de3348cf6a76329c40418b0ca75f00340a34eb39d6639dc06f8e4892b70a944ad82a0a75706ac1d0539780824b529cac571094a153c2844f7b8996135c7bd539390fe44829a9c3cf26a54e4621c8480a713136c9c0c41f23194dbe91c8742a6db2184346536b8da61d129b0c2c90d861ae464053538cc2132c9f7534b89b64d1e2b8841f0a014d0699f8077053d34b638e8d2ca67f0a9414f8df98c42084a6aac3bd0d7e51b2434c57110d131c67038dfb043a37e2630c4e30ab1200e21b83bb034e15e4984880318c23554638533b87b6502a99ac043028d07fe1e583ea83fb07fc0fe93e8a5d722449e0512ba2560faa964d12b22414a9e2b8849c97bb0f341e88bdca51308cc800472d8f5e1cb2935ce1b1c1608cc711524da3e237fc7ab82291efd48c63e683e88f431e840c84f818aca3e02915c3a725113f1615f82bd171138367068fc5278a38ba706ce0d045208d47d852118b124e4a057d299015d42c62b283a71f0304940d94f75843a3d5a761c06900da0a7a731c161246134ce1dc82e71a653836706821d1c3138762e285cb0cd92a361dc81ef151937ae00a8027028d357e06f8e6297e7188433741c1a7963e02057c0af03820f546af47258ac61c9257dc23704760884807420f843e38720e0c1c1015e083c1eb8b46841f07041078afb17e52bae1d7912c841f0da405783d31bd6083c6868aea9b17138436f86b91b15091e123800a9bd702bc1e98b0d1676083c15e80a51ed23d5418982271eea1bec7b7420f815e0f4c1fa8b0d1d86083c9f58d0d0c3637aa761c0af07a62cec0578b0d07ea3a9e7b381f7163d3a4e0fb8f66815f02bc6af4e858cc23eba6f2ce5d045e385a057c36922a202ba45bc2c9065d02be0e088b7015d36e60588db88e5b222c3964d3384b20e8268dcf551d120a047b84d1999aa304c11c8c2899ab303c699823d1a8d2bae0fa820f27d6186c58f82b7161a346c6f290b1047a3a9a523c06b02d50c3e6998d0b044a303a13fc30f04fd02be0e080af07720fe45a3497b9a32389a057c0af038222de1b48b46815f0b0c4bd8e85161a0ee41fe82c9077247d405783330c4a1b8437d821100da22dc1268a47180102be16481e1077201dc8dd914b042203640578aeb248207bc129825f24e60e8466a8cd30cee3362057c5c505920ee40ae8e93248207bc12e8253005249cc0574e938772064c18081ef04ba094c90a8029015f0e842aa80ae9bd7346c6f54e8592f64fac586820f0c3634347428d1b1bc208f47494deb9bd63b0c11e8eaa92f70b0c9088b0d07720ff416483310dda0cbc1dc86fb0dea25ec1828c3d064948465868f5d24d62c7a904d209046208947a052099bf608646fc51f1a3e2089c1128e06a3e33d7c11e8dfa93b33e747cf86771f3525ee1dc82c9049a0cc45d291f50dd61bd4337830303be094c63a83a113b225ec3318cd8a38f0bac1d0427f879a0c4c13f922aa2af01a49535125a026389c1188fbea0c308cc7a04db98f5a1e02575c3b9261e07bc5754d5f83822d1a662d08f1e7e060c72b4ba585921b9c1984afb974a198c3b292ea95b718ac57d4a9d875e4492546c04104d52a061eb83fc936f4f2ca0e874c91cb01b497d474980da084a393d06320be19dc83042e9889618ba0e0c3df16c64844472833b0e920b543938a81136e0afc05183ed0ffa1fec43087a303822a3404182e90eca3822174c1a707721c6c1ee912f05d24c12472c749150226dc0d38a9d15b623948988af90e36275254ec749136e0b5439380a3057e2a041f687fd0ff621843d181c123e22a320e0ca7b154a2a7438d83dd038218b42688afb8c8a1a4a540ca81057e1cec3b28cc495031d2416a872701460b0c15f8a8106762b6c6af834f15f62e426afc2bf154a1b9c6dc4a8185860afc540835f1ed12a0615f83ed0ff61e8c3fe87cb0e920b5439380a3058626dc5409157151b0ee45c89305010a04640c84a81950229ec5468a9d03ee021c316824091cb23941a7896c9a13199c68441438aea050a6add41d2306083403b85289a33385c10e8e5c9a13033c14449b7857e26da57cc2c923ea44c438e92c8936f26dc9048af919e30e9c8804b838232356a0d8c11903612bee0428dfc95d7010c1804adb95b60d3c1a28b8295b7)))) (q (q (q (ReplayFast.packedGroup 6 0x88c11c8e1a85972bec711821f1c7503c6165932681d31acc07480f11c053dd67ba8f449d130ee41824d29877234a2732c82309e12bd62af85610aba2bd26eec6891f3503ae85990c908ae3922071c0e901c63772072ce8901ca399406f8e0281cb03940758ddca4d701bc800c045013d3a267478e5f01ee3782359ce890d663daa682c04523090bbe1778d049f7715fc2cc4e139c263f4c7dd821d046a49aa7e9ce13047a089c9354fbb9c1e08a47d94e139c263eec10c823124d53eee807821b1c75384e7e98fbb044a384a62ccc592002087411a8e20a00338441148fb898b33fa4726821b204d100e2c98c59080627ec0e389e89c5f38bc7fd9001047a3862717d3211c5e089c714532184520894822526d8b86139a45bc07100e622da8f8d437141607344f84f4384323d0a66dd14919b60e828e9c27d04f23d8a895c07100d2067a7e2c3a922564cba156c2ad1f0a0acc15c8afe855b281450582ad14053e1658b82af16093a2e57f834316290c6e1e6831a9ccf164c91189df03a6282a730c34f068a28726e5c7f50b391dee3bd83ec9b2b15fc2884d5f803200340a646b78d6e4f4a6a5c57328a934561e58b64994709c402793bc9503463c0d147318a8a1cc4046420782c2081c19a4289a1fa0a221f2c3b51501035ea4b80d6842b01c40b6413780ee0852060c0c1026e06e2144c3e5051251fa5d9c90b039226a2144c3e505120f5c1d98d9507f90f965d98fc507ca3dda5e3ce611bfa037c7444bb387ca0a241eb946a94b7003c00680d49087011404d476ba27234542ac43e5855602bc1449321058609dc1ee8bb306763e143a7853d10860f9412d825f22fa1daa1f2c84326420b0c14483dd1f0a1d3c29e8bb30556296c1f283c10e690f96144932105862ecc7c283dd0e9a02bc42182ab14b61c243158659067609245e38ca30c8a2d1ca528d4107ca4db43fe4ca3815e09cc5a380b1294a35041f287f90f4e2d8c3c08ab8978f4c845d9884305560cec1d18e8b168d296e19d80af0d46053c5a394a51a820f943fc910d16c6448455c4843a6420b0c14483dd1f0a1d34335866905221d3c2a6853d0a8e2ecc1538249015e1c6c1b28ac91086096c1d082d114b61c242f88bc694b74d5c2fd926c9087053c144932105860f741538bb31f0a1d341488365159219ac334874f0a7a151c4218a5b05a2474a564c1e5004a006c0b6833894b72c3456480af14b618cc5e34843961a0a2499082c317660d9456483dd1f0a1d343358669052e0a443a7854d0a9214f42a382490e361c146a5884305a209541d082630946129423a8c7101be399a421c2c304920aac057884304c60984a4784a50bf21b22421c3a12292210a564c0a31592135c2658e02978f174c207898f0a024ec252dcd5f192a328a421cb0d015e1c146af8b4714b609cc32a85d30d920054421938094b71a8c162833b015e02c406288432702372c3d387db178e296c1724f85829e2ecc14486e726420b0c19d8277055602bc3b5cb47294a35041f287f70ff21e9c886946516c61c543b58ab89d1735041f287f90f4e4434a328b631572506c7a94d5f89ae132c6a74bb385122c3499082c307ba02bc7c2874d05220a5c334866b17660a243a7853d0a8e0a9c0578331066a07941688d5f029e4daa6afd20904ba357c8f885f10ba600540f94d5f9d16357c6ff5209a4123df29b5c06b187a1c44386930b0bda52b27c2c289161a4c8405786e717672ecc7c2532185824c82144c28916c9489e1e786d326d6489c18d4289829e0a22a5fc1a51571337e2b9850085130a2466f90fd28fd52f62f986c8a8ff2d1c0e48ab8a60b446c60842898512337c87e8d9586da16b2144ccdf16c60ecc1fe83d3078a0e3405282ab27060a2487e8b0d163e2cec0fb8d951659444e88982849b2b198c55c83af0ace4c146ca8305023251fc934873ea8ff224444a87a70fae06dc0708284a60b198c43f888722121f4c430873f050a1b2c07786910c561c42896c6c527490a269c183b307fa0f4c5868b1f16760cfc0fb82892796404a7c5c16300d2068266fccdf16c93a9e1df930499bf51947538fc528fe2d1a3b5d40b19be159ca0d872b0e521e048968f530c92191c16b80b3016a1fbc3b5880d083a2f3c7c553b18292296c76b4ea787663a9c9b8836d1f0a2cec19f8b0c9d4f4e0c1d98b0d276238249ce8d0d1d4e2ceaa5dc21d1c952bce1e7936a95430ecc9ce4a5b95e62a8452d4af382462bca751c33f1d4552e60928ed6a8e70f4ca3954b7876e4e12172c3a505c952d615f947ea9671fdca58d109276952be1d4872aa9531b7c2708522803f003c00f814aa88f5084a23814a829f0f040a754a7869634d462854a5874a0e9c5684c578782315aa50c3c107415276949854f291d526e056948ea837506c896548f8ae21294a4784a2a9330afc1f654978042006c06954958dca494aa48c6e70ea5523e20f84d6863b0d0418e46f18de2494a9e6c3c10cae4f348a0548d85a20cc29b7c3cb26dd139627286a0a4071c449018712978f2b443c08bc6a917135c7cc54878b8e1734336536b8b0e4daaa40c6bd2281513e89691210232513aa3fc3a522012bce0938af2a8f7502c8ae882ea8eb0ebca3a5479869648c4628547591222264668d42f19a146ee8dd8710a8e70d8c1fd53858ae64e125d6c6610cca) (ReplayFast.packedGroup 6 0x423c37d86f721e21bec2f8873303f6107430b86f70dfe18cc2f790ad0cba1ec433a87b70fd60d647f9803f01460b0c0bb82770fd2311c186874920611eae13b8c4686b343c48478ff320ce0b6c01f80a302ee1fa41ac830d056a1d2462390308cbb1bec2f885ef03f642b406d8ff2883b17bc37d90ad0df6395c37d86ff0c66040c84781fb0be21bdc01984511fe6538c87887e9061a53aa0fdc5f10dfe1beca3b86fb0dee17ac2f781fb215a101c32e85f10baa185c7f990f121d2075c1158219007e0b6c3239067206207b496d87490f621ee487686ed23524b3c20e90c30d4a182e30588488e7f10b4722465d8dfe1bec84741fb8df61bfc31985f103f651dc8478ff30432197402192d5206119762f786f70df642b487884ef1e0907ee37d86f70dfe17bc2f885d503f516be3199290896700fc0f641fb9fe642b4878908f007e0b6c2d7920d03d9040e39986330df6040c0fd865117cd07ee08186330df607ec3288b9283f71bec37f86330bd6040c0fd8349211d07ee2598789211e2e4c1a194ef03f512ce3288bc083f72f5c3c48bb082071ccc2f785eb0be218cc2ea86ff0dee185c37d862b02062d0425981fb16ea22041a18bb083f712cc37d86f70dfe18cc2f885eb0bde1ccc5a083a90baa1b2c3d5834903f641cc84d90971fae0f2c20386a70c8e075c4148c490fee201488488490cba1cfa3d5cb7f067a41cc3c78fd683f712cc37d86170dee1bfc31985f10bd617bc3998b410baa0aec1a4904d20e6426c84b8fd7080e1a9c32381d7189220144248a8b202607ec3d5850d17a52a2e69c9283283a3aac83d8291096a42623d5c21b0c2638fc967907a8f07197442444b38dce1bb437d86170dee1bfc31985f10bd617bc399862b02062d04365912709662f0c5ba8bbf0576507a259c6330dce1bb437d86170dee1bfc2f885eb0bde1ccc315810316821b2c5a99127169a507c25982ab056a0aec5b683bf228d12ce1e58587283e4f9c15d94751589040e2ea8a8b29de2f2c5c283070232364416a87150d9622041a38a93285a3ff456f8be1034a159c1d7878307720aac13980b1036e290c3d287ab22121e4c43081030dca454c5f4410397c6136426585850d2214ec259912702052a2e16a85d529e62b644408bd51b9e0d3ca778a8a9b9f1b2c53c8b7f0dda1b9c1648b8f172a0c0ca0f83bb038a2b125eac343068a29e2440d0731fae00fc4404ad9a9e60c1c08c94c7285a2b641e38bd5224e0ea46e74bd5958a0d0c8474ad9a9c22f54a7894ef15b153c62af90f7039a2fde3d38bd9907a43ea5e9cbd30dda1b9c5fb4bd397a61b945ec4bd5a9de2f52a70c6cb29e21bb43728bd929c212fc8ac54f385561e0aa78d4f10dce163456c87510cb253cc8938aeaa9e71eac4308691097e5382a78c5bb0de653be16491f4a83f0f2c2c3941f03fd53b62b5937ca9d7430c94a92831e7e0c4481854e98432387aa73c1190a0d38f62a785410a0138962c593ac9c2b539c70a8e3d04323892a73d4e7046208947de54e79faa086c80854e58ae214029d7c06d04211cce39985f10c661bfc37d93af014651de84794771fe54ebe39986fb0be21bfc8478ff3043240c49d794778462395a9d7c6330dfe465ca3b92d4a2e700649d747338df61bdc37f86330be217bc39985d5215a43c48b990ad0d56423c7f983df007e07ac3db87b90fd646a4624835902ee538c0518e56a9c711440c190c3252a3cfa8b9cff321e2423c01f934522e61072a6fc56929bd1cce37b85eb0df61ccc58754e18ad6495c2d254df8a02151c2d44733876e1ccaa6ec55d0afe44dc952d2a50b2d1d863b08734a9b715a488848338ace165441991209503003c0068099150148a61639228a74b0b241ae93a4a9b31d7ca0b54c98d7e5322a6bc56113e152de3af94b6a9ab0f743a654d38c321102442c82f0d562212a68c3ab0365533e1e88850a4df20041f64ba586be2e9209dc575027532ce1288cb298bb0f449374c37877630da272c3ab18b90b4e16984e487370e6c02a8645071209c2971c07125c52e060a88b8085e7157c1794e35874e38d29e4c5832792166295cce4108b2393281ec16524f9401e5998c1116953ff61b592b89c6b48c40da40f1826203c2026c5ef0099083e1079007044238d2107c237041d38ae7158ffd044a40f2883c5830afe2d8272fc583142d378603b922e978f30cc3c08395220d111e03c84468d67189c2e940e3978e038c6f080f51cbd03a635980e91bc203fc74754cd846a086c81253d3a76239049e98e4ca64f4c9c72682231c41532e2db8446a9930ef439c53c9a79220eaa63c38d07060c0aa62c5830796478aa61c59d23be0fb2a60c10f028d51960ef9464a95b15ec39c54a59c1a0bbc6a38c0f0452342a68cc3cb18d9335668c8cd4a4270ec49094aed8abe158457641438776050aa4bc085031d37f66fe8f6f04523d52717c45d2145346668c823704763582165c2cb1c5d01360268428a8d70e9c0da53b1a762429422890b8a8cb078c1365455a76239049e9c44f1c894ec622b845d21394db68218e2d04623f0a4e3c55f0aba271a0ffc3a903fd4dae322805481e3138c0784afb95f6280a993c2210476409a990c5ef085138ee2af855d17d9388e796908d062e4032701c5930b5a277c0e389f095f7072c55448518b062142165cafb0596)) (q (ReplayFast.packedGroup 6 0x9e442a88071a4635241348c3f00724d42019c03318c5042e38f839d07261c6c33686730c420a7a081c039083103ee615823b1a9100ce13c810312ca27d407d8d731aba370c019823d044e08e46128d1d1a86189496d82751b7612d463d40339aba370c2ec860725de215442988070cea203c84c8033192630940858d1d00da189497d871f0e3619b46dd84b518f60a3c8d4410b80ce49d410185af195a0c34286810a86e32e4c5ca8b910abe160c2ca883b107a442488687410e7a0dc433b872a945708f45c98b95171e2e1453c818b283d28868bc8596806700cc20c49f58206370c6df86f51b8d25960818dc30dfa371a45fcb93171a1aac5ba44b1896214ea081c10304f222e68938cce81f703ec6d94873866208948fc4103820603ec21582790e3636cc6b98dbb08fe011443984011b7e1a548af83fb03e6324c16a876e90e7176c13c871f0e36357443992b31a3921ce0338872915b1c7c38d829117e514b6615825f181d0fee027934c820703ec6d986771b6e097c8d440fb81f6040c5b583fb0be21c7c38e81df0c62174c00a94451a86152c21585510d96148c45c850f195a22fc2968369115a357245fc221046e34749308d5c917325a415e88be915b0e2c1c983f911590fee5b580fb020617c438f871d03be18c42e9838b0726370c37d86ff07f635746a188ad846e14b645682bf12c903ee08180fb16d617c4947807d04f20e741c9871b25820a8413e852d14560af418787071aa514b603e871b0cc6293415e8083061e342c54f8365290509f65ca866316d903ee08185f1251e09e40ef8cd901f62dac6a640fb8e3e1c7407d8a21117208842e9861b1a4d040e6128045288a11e468280a3013e01ac2a5842b0be24a3c13c839d0726154408192c105520dac2968b6b04f909e662d8c1717ce185c30d8bcf05aa112c9aa827913ea4d3c6e18c2510e3333c6ae8d1d031621c260bc279182e37425b5c5550a86097c5b54c638aaa150c24f8269093927d62a1855113e9316e62d8279182e374c6c64c5b982e09e46128ba188ae36222d6c5ad1c06284a19cce672446284a13ccc17008a0ce4a228bcf04f232f46c6427986722f3c0229445241e01a40368ba118b609e46bb4c5b889e36ca5d0c339179e01140f985f70aaa150c5b5c25d09490ce65b5825f067215542a18d3e96d7305c907833907260e74034806d053e1c6c3398b6b1b0631cc2578d9296d70e4c1ce829f0e3619cc5b58c77170312ac6414b6b8e3619cc25a84ad1b510ce62258339014509e61c9839d053e344c6378d3704f2088c57f43398726483c034806b00da007460b871f073a1c741cc81df16d631cc68b8ca7174236342f88b810ba60a7c69d861704f20ce46cb831716292e86907806b182e329c0368d1707260e645d0833b044e0c441978b0296d7483c0bb82d500d601b45b58ba11a3a32b418882270f792e8660b844b0a86154465e8d5d26aa1004a444b6b96d636cc5c0d20f00da01a4225839d07160e4c2f8928f0552135ca0c82c296d7483c1c980690a9601ac0368c17073a154414f929116d6185c30a852d06d609f613e8d4d096a319a13ec39307320ce413e8cb5096a316a13ec27d18c631ac5c08c8484fb31fc6878d2b1a4e143c18a827d174131fe25a8d671bae2e0610f850f17012dae1c9839d053e31fc6a38d2104f22dac1b382ac96d732c4690839307322dac6b05291a41e007438f871d03be07c42e9520f8896400260ecd891b66114c5e94c17889630749358c1698db4494636520d8aaa150c70bc25f1a7f09742514c1da28e483422f8c1d17ce187c6dd86770cfe34fc6bec25f1b6d30767a08d7d0cee19fc6bc825f1a6d305e9068c1717ce187c6169125185219f460e8be70c3e30b48928c29073a0e2c24a84971c2e09c2906d14708ba112c9358c24a35319fc6a151479b6644960ef85f1212d2efe34a8bbea1d31a2469d46b38e3e1c7420886b29a7f352424a8d3ea1371a2433e8d4ca133113c6204da58d121a1460e8495185531b65f38d470c3e37346d28c4f04d231b26d2cbe70c3e37346a3839d071602c413884950d02369284bc71f0e3a1044a2b50738316333a61ac1891925175e2eb8784805f00b40178c34a09b385c6164eab882e3aac33b8db6974f19845d34ffd8cee359a7a0c71f0e360372755cd891ae636ec30f8be69c2f19dc12f8c2a9ba736cc22b8c249ba330946c484511ae5373e8f8947f142534e62018a71168e071455c4be397c634da691c67f1b7532f66c4844f1ae531b633d8dc8989311bc8938cbc97cf1c7c38e81df081e17f42e94bd788221c7c38e81df17ae174c300861f25ea2f8e33f8d7c97c319fc6e84bd78bee17ec5eb86090d0a348a5ebc68525de374a5eac67f1b252f4e6db84951b412f2e68e8d4300c231ea5e1c4d526a91d861db8760978301b48004bbf85ba1dba5d8cc71046a08a47a0428787920ad41f58373050d2b7e3318c6c8c270ecc8ad41038206184a56cc3bd0ada4fca562c7f510f52a4e09281c715d645dc458450b80d6010c28547338e66430a28fc51f27351ef63de92629517112c0fd86129103449411282191c2d213e016884e8e67395c22890ac8def1224251416b8dda05aa32ec05b0442023a309c6170c6916be309920e86b307ec30b946083f710742d781fb0df6430a0fdc6fb0dfe) (ReplayFast.packedGroup 6 0x1b5c29d910d075218e4395440193a2172c2e284008c0717142088e531c8a127c2e584150c063954291858f0cda394434a860f0bca1014330889f0cb61b5a301c40f082251545458e4c893f103c72044358e021cca081c58f0205042e20784111ba2042c1b8849f0e65100633686611ca10dc6208840f06e23904722844d1c910dc6208840f06e2115422d909c86e3104420790a308a242ca085c411081e3052011c56b086a0334085837108023e4c2e585c50cda180c2e585c50cda10447c884af00463a32301c4ab1f3d008e00e80228a5b15aca20443589aa042c0668371120615bc20089bb0b96171421a849f0cda3a1221ac4d5021603341b889030ade10044dd85cb0b8a19b43308cd886e3069c48184d528b1042e1b88435199a042a21ac411198e113c21a8cd282173e9424f8411086a042a24fc413082a16842d18558819b103c7c380cd086a127c2278f9a893f10447c64435889617142de8634870314b457542f583ee389a0eec1db03ba0e0213ac8cd19da26d2101c2b523610336066820304ea270ca3d85ae84eb0bd449c4203881e10548c684190bc1040e208841528f9033613a856721f20dc413a84050826103c41d883d1082211c3e988190f4e443424f879310c22bac3c09121293e046405881030d461914402880d272a129444d85430a8a22f432380b30b02033435386971312259c15e8203019e1994142810504521a42101c3af034a1c544bc8769040644c43f989a5078e265a066c5e50ede2124a26865f019a10d425e45e18ae24f1217ac4d505e9175e1e583e885eb15ac17a4275897e131c17a856b0b5e51ec13a89c28b5f2314057898e8a5b4574a4f449f8f4e443457584ef2241106635181191d3d100638d858d22710dc62078f8685eb104c2079441093e191413ec0b104f33324a4f42758826103c20a85710a024a9c24f86a30c8a02c4396420f841e38aa11ed0650a1e3ca206fc12702462b1a045c0df0115080e160861282071784081410b9f363e4c2298f8c81ff3e6c7b682391ef903ee11780f70466410207bd07f0456416207ace91095a3e4a01cc56d0ec100ce029802f1876512a017c0391b4200cc5e780f50d8a00cc5e780f505ea35749ad935508ea11cc2338497092a30946d98d891b6e00bc61a823d0bad03d60198bcf01ea17f41fd85430aa214145e18ea706d21c6438d876506d634e467140f5806603d49aa84731b6600cc07a8497073a0e2c24a827105564d54239847517ce03dc296870f0c3a042a07bc03301ea125c24a935508ce11cc5f380f7047a36fc6c48c4b0bb200b4839878481ef358c07b870e81eb00cc20f8033179e0e2c1cc830502822f9c24a80f51b6603ec8db8033092a0e741c5849704e2028c155803917ce09e410187190e361b2c37480ff0e25080e0198be70c3a12541ce838b092e4134138410b8cee30b207fc23d14561d8c1b840fb9b66358c8db80f78c3a3ff207ac033179e0e2c1cc8305028212541ce849704e2028c5f382791aba0e641c986170c360cc438d8c25083203d45bf8a7904fa0d141608b8481eb186c1128d1c81430ebc89d949e811f11ac968405d8b4e1d9201cc4bf241a00e43448d42807300e4019805d08ee36ca02ec0390c0e12fc0198be7179e014c9aa920d00ba03d40478141014201a40858602811f0e2c1cc86c5060901760199355007217f42a88401040500e602e803900662f9c0478c6d01eb363469d86150d02364a047c05d007243a40198be70c3e426a02ec0390b5e00cc12f8d8f224a3aac6e44039897e483438f8033081e1c742fe8039240e2f9c30d909b01e900e60198be70072303c6d286811852185461640398b5e00e434486811b7600cc5f3860104f21c6c30a8dc91a4209a4627802d01fd00e607b805d0b5e00cc5f38bcf04f21c6c6a48d0b04d230fc01680391a8e426c07d808f0efe19d43d586728073185401c40ffa49e09d207bc5af01fe03dc6a48269187d181e019846b24d5180e2568b808b5f00cc5f386830b5e1a1c33c8d470c2a35322d7c4bf2419106630a8dba84070fec94940fb80fa0e741cf839319aa08eca5240f58956373201cc4ab1a9900ce01984bf18c500ce0198da101f600e407a8d8d040630a207ac5f1224a306c23c928f01ea364a01cc0fb1b4200cc20c8d8d00721c1c6cd4039806616bc318803300721c7c38d8b6b1a7619ec3368d928b5f09e48e28d5707260e6430b861b1b2e21cc68b4419a28e03ee07d80331b1103ee07d8f411b7503ee6d08677007103d6022865904f20e741c98bc1230a345c63982a905022c6201cc03301f635ac6c7826904be311469d803901ea36345ea8269188a00e407a8d8d0bb6097c69d827926a22024403878b10aa517463991231a2e088c9b240f584be34ec1348c450bee09e438f871d0e36077c20c8c1b01ea16bc68b861b0ba6387446686611b2516be07a871f0e36088402d865d0efe19d48fe925b1b25106669d8279073a0e4c38d847918d24a3c68b8d93054209f410f8d9b0e0e355a07dd12501f636ca13ac22101ea016c99e865c81f71c7c38d80dd1afa03ea101c46f24d503ee0ef820304ea1acc2fb925508de03ea13ac27904ea342c114852d08de449c660427584f2088c11d8c491815080e5f1827903be080c13a8be10bee1acc5eb42758bb609e43018d4c8407))) (q (q (ReplayFast.packedGroup 6 0x1a64a4640239f1213bc7d5401d9bfa007470382211ebd007611d82231bf50056011894b002a09d400e413b85720fb200ec0231296172c0c48809107621ec00a88090fee008c4a584110e7e157400e8849138e1dfc483903d0b2100760c48015003a103c20a813b06e1241e0c4890712ce265c15d888e8e7f202441d80231296172c0c4873e9207143c7c64809920e52c44ac46d7874a20a21b8c37112210626011894b03122022258c5870e2e13642ae85951076442441587410e7a14441bd84b0802b005436b47a1857e1a4a00ac7a1002922a626982bf2985005648388a9002a2562454c9031151249650c93c9107a443433d872a92070f2c2c184d31206167248ec5611432477c2eb491989a61672489c2bf23c124362c184cd0cbe317a484c58d0e95241e0c4893492074f6c41d45d7874e175a480c66121d923be1d781b6906f1d7c9d145c5819217120c4c189115120363af814e831343f4011894b106e23bc16081890ebe2032477c91d21fa008c4a58837002a008c4a584d311de25642b088f0918b0f4c46248fb86b646d247bc58318bd23c61e88ade91ab0f5416091628b8b474c68d4189876651cc0c485c507aa09246a848cd8ebe1e22462c35b268522f64bd821b046a40da209c4131ea5221e8e18887045608bc10b900e910f221c10c92888e9b0f5c3a647758eea1caa451c3b52601199e1e88667019e484244fc02f19f122762b184d9024e221244dcfb31f82088470748879ff60874822487386c245422d7c1c70b5e1392437c3c907d5203640688ee8b97160c4ac41898b9617140c4866c9013202449a449f8582127a42cc75f273920de42c88ee87f30ed41fc4189804600544a540cd83123b2a00ac2750f4243f413a88d511de033441b8951002a37aca5c893e8f4323540e888a884eb21bc40482750f4224d2437c01d1f4a1d544a847a187ae1e8213ac73b0b2633cc3ac836d04ea21660e588a8909315842ae8906906f1d54406c0cd12a11e863ac94028a131d540a740279f0204943d04015804e005420784150ae61af4284480983aa22a207dd1df07d103de07d80f68fe71afc3af8c388fa71b146524509906e051428447cda8164f0c27a47ab838a529a2f0c3b10bc11e5616483db12ed1e161d487948eff1c640d3857b22711da63e681b28bc30b241ad83048b9f0b241ad85bd87a60cba2d7d1770b3915e61e893c88827382410d8f6687cb131c952410389a6166a00ec103004600744d6855f07ca103c20a80cd120204ec4d2882f11121fd487d89ac803b0f9416a8721004617142de801d002a173c207841506da07cc209896d019a243409d89c30d921aac7c18f51045608647b98f6505820842209c36d08260f5c3ac917e8827157c1f283ad082615e42c180cd0b5e166c41e910d105e1ca448386a30bc116be26988a28af3033448944138b7a00541f282d503e60db439085cf081e105409d86c91f423df416d8f4887cb0334492930911dd09d647783e512b1040e13a83a90046104c20785af131e157c066810311ee262c2bf8599107a443439586450af2031c25245af8b5e03344774761907a443441745af8b5e1b5c2af8103081e105409d876112d2259c2bf8775105d1d861a482bb07d91b5e011894a8b5f09d4011840f082a1fe488685af0dae263c09d882f13851b5e2d787ff0fea1fe48868275020610542af932f0d4621bc2cc857f137e20bc4c545af8ffe1fd408180cd00462434484855f1f7509d608180cd004616bc48689090abe15fc3b085af019a23c41d4827506864fba2d7c36b0206009c00e81390b5e1b5c3518c55059221622d7c2d5004616ba36bc1030752157c997888911161fd4400827527de0d0c7dd896884eb0dac06686d704ea07fc3b482bb11e11da616483df034e0eec09c8301005e44c4156427587be033447782c90b8a16f400e8015034e0eec09c8301005e4c5c898872d04ea25fa396c3db17491b5e066930911f5040e3968411207a040c3b486d712b11da61d480cd0046103c20a890d027626644e193ef0ff2443441785ae8daf1b5c3b4833d068625823b4c5830abe0ea49f787618ffe1fd439fc4c70b351b5e2c1855f02060ea41ef80cd0e42008c1b586d7265e1a8c39f93ef0fee44249f386cb0eca1c3239fc34312311b5e208903d020621fc44588010dae1cb41a189732212104420a858327ce1b2c291853d225223ba396c411207a24b236bd3ef07d20f2c4cf46b38396165a32fd1cf0b29184e2a685a88047184ca1180228a5b143c7964023a7c6008a068d16d01a22ff45ff410b858245ba011c52d02161354011452d92a243f432f862b0a5a1914477949f110e2184359868b099622a2359c66112b11a5e2c585228cbf042c49c8411081e135423d40239372449c011465d8d921c4a309c4d5021624e2307c36d0135181e1178217204d08f611e90528c07162c29244eb86ce484a24fc3d5240110d625a8ea0880b087c811410b802a0074225809f0215100625a8e988217112c2e285bd0822103c085863527610dc635e837082171044207810b28aa10d47264371881e105466f410b88221cfc24f810b0822391472985e50bc2180c4e689bf09d610042c0842f0e76042c4e6855d113a0dc425f840f082251547268c1f184610143998a8b23b61d643aa8e55107620f44d389cf0d2a) (ReplayFast.packedGroup 6 0x4eec494833d126126e62e38013003600942e881750de60674a31814c936b059494049ad8eba4ea24d3c6bd222126961d581c528f1267e2c794949333004c01281e503be0c0c18086c5028d265e26a85aa931f069c38c83c322912626067891a92ff25fc4c4498b87060cba4c4c1e103be3d147ab82171ed125fe0f081df1e863d5218ec2c7063925e626b84730949041e15e810692ef0a94302829e92e715a420f91810a9e140a4b6c2c906ba0c124b4d37f0d9113162c284c5085a12f2267c4cf0b391e5e3cb810492cf15fc44244a98e2e12a425587cf11221cf24b2c3a927a20faa4b0c58d0eb60f5c3a7495f874e1da42eb49598f4e4434a2749518a0a48f4280494b879624fe0e283a50ace51e249cc64529b11f363d3910d15d644cc39442678aca04ac3e6425984b2099c1d0486da68a1a543d8886d0db524d62c68672920f0c54188900491833cac1898f1e917f0a2446048b98132025c01448b78e6a14f42a2874f229205c2456c5c106be0b242e185b70bcd227e1e08c570ca245f432683928c7b1b9c5b4408b80ea110a02bc63d0c3e0e4a016c057005a022a442c55d0b3121ee26c857f0a2521c62c592bc909347b49bd4015802a2a02422c0151a5120e600a8b9a901f005466d46b7802a1ada401c01526c11e3e00a8cf68d8300543604783802a200a3bac0151ad918be00a8d448c17005457c4171802a05c2302c01528cd179e00a8c808ba7005463a45cb802a4852257c015231d107600a9216872700542e94029802a00a2100c4090c15056e2c786e50e95036e06d8ebb095a42f206dc4ab095e3aba030c35f236901762af85830ee900c626c85631109000e030815b0062000c017838b073233e46ae85dd046608046c4923510aa469c8f78c9325a60c0c02e8b7480c3056c0308031000635cc92a802f19f2357411985dd1b1248d442a91a701b5080692a806082b70184018815b0062018492a862b183a19dc3428dbb115a350a0add25519790186018806102b624d4612802f073a0e2c22e8d73092a125c139415b8062000c017806103d2371c6ae8c2519f234740ad841d040107a6017839303d233ba1c9c02f0466089c6734351a30e028a04ec33d27dd019e9bb852480c300c40018dc700c2227c033802f07320e2c285830103d2357468e8c9323de0b643d887b70cea1fac04e831304031bd46e1409d9a3a35741c9839924c6362494a833106aa0d4451881cf199d019e44f81e91aba347465692750f7e469c8f78c9325a6036c6b94061805e33e4001803100c207a431585430e3615446ae8d1d00ba182438792951b12019c6328d73008e02740c9850519264f548f78db70f6219d4100867704ee19cc6dd4061800600c4030806f0c564adc38740618006018401841e98466087468740619aba333c119805d1a3a36246568181108900c60018dc71b661c04030803080bb01746ae40319b66371c01886fb00061c042e58399005e0e2c181889f07320e4c1988d5d1a3a07a46e145cb805e0e2c1ce939719ae09ca018c031184907a610c8b72806336cc6e380030061056e017839907160c0c6ae8dbf0462172a018c02f19f21c0420780310bde18d430d8d5d1b7e370c16d8870806300bc1cc838b0e020c0c2a187190aa214040ad803128a2374445f878f1afd056e1188d5c8063154438085430a0200bc1cc838b060635746df803103ae1c6438d82db0bce4d1445f8b7d12be2dec5bb87b11ba21a947a08db71b76191c3c14159805e0564609822b180d0566017822d046e33ba030c02f1aba33e402ec2db1b7d00ee30d87488007000c4248db28007000c01d88b900ba2e8201dc003007601767a08d228077000c02e803b097e1a145e98cbc8077000c01d8dc70e061bf449c8dc300ca01846124065805e08bc1118ce680c315442a58523005e181442a8853234e19d40328cf51a2e07a40309247188a31cc653804100d24c8a032c80f0cea0aac0328d1d179632b40cb92e28077017401d8c2524aa016e5d088b8807700ec02d8907197a22e2001c0031a85016e0cb815b264900ee03693108007371c02e889f10f60fdc37e88b70c120874317803b0006309201dc21d0c1200bc1c5805b08ae00c422e8dc31b1235cc7a08dbb223a3134100924718f609dc6568071092a4892001c54b0aa2028c0bb819703320b0c293827710721efc3e191a70f3a47dc000800300763264644831702b120e6623820100c64b44653462f843a1824317885510a6469c33a8839224e337460192470146065c64e4839843a00c441c48b79b8e017437e88491172152c2a88d1d127e374c45b8d88927f01b405181972622241c65e487b8e0624e202ecdc710f601746a14939805e17742ec8d028c0b4d9431786051a5524d6612845f1b4101762a585430e321c6c02e48b7a2f622da02ec3f700b924b62b38e34922308bc10b8d20920f152c2a892b1116f149c441487b909236cc3448da090931c1c6e34809842e08b4605477f805e342c675821b181d1cfe332866117551a663328ba68b970b6c5ba459180ee0cca20ec39307321b2c19891f8882b132487c4049802a0f6412482c9226244d40d5839b009200a445b944888230e541c38300881f185c20e863486e30dc47868dff02f63b3a1b8cec91bde05e46fa40df81be3b3476a82db1d9d09d6008924a8313)) (q (ReplayFast.packedGroup 6 0x37e3a0812711d60f7c18486cb01be0d7c09288e711b60f1ca4983df01be0d7c19d83a7002600944b88907028e1a8c17e412586121b2c3a0812711d625340e283df01be0d7c19d8013004a25c40a382fd0d460bc43818e9f12be204409243098e8223aca4988cf0e82049c4758309129920462c5881086130f7c06f835f06760e9c009802512e2051c17e86a305e21c0c4838dd91bb60f148a442fd87be037c0f281df06120e0c17e83df01be0d7c4a1497187be037c2c5801b0ad2136c3629111232a149a4b7d4110b49233e09388eb074e0f7c06f835f0dca233c4a1896f1376276a4a1c5670676078c0ef8943133a25c415d83c712ca38d41dc8645252d250e19d83b912bd233e3a0949311d51d0647583a707be1d0406f836b119e25544a689c725d51d06093858b0eae1b9440842fd8eae0a9a093c94d024e163447583df002600940f281df01be1d5c3a0874f05fa250c37c937b028e0ee4184494385fa1e161ef80df0772266217ec1270eae1634475894d0e82009400d933b02ea1c6c3c283df01be0dac2e385bf0b5606840ce82fd13a11e168a486138a8a184a3a0c3df01be0e0c4a1836b0e821e124a1c38307be037c3ab858d002600940f281df1332250c37c830926f6051a4a1c7570b1a20423a0c1c91149099e26c8266824f25544758127129a0cec1ef80df074e0f2c4a18741138e22424a1c8eb024e250c4a649c78ace07940ef910d0e521a8c1dc830292870cec1ef80df03c207940ef89430b0e293419889c7298e246c351938b18bd2936494834312291eb61dc87848e831b2c3a0858712851e160f281df060610641804127929a23ac09383df01be0dac4aa83cb0ace0e9c0f181e503be0ee418183010d460464394878511120aac3d6938d04d5272608c9314824f0f7c06f85c703c2006c01285d103ca049c379835f13320e0c0b6832e824f23aca49812692bf0f2c4af412583ca077c08c812506121b144e4412787be037c09388eb074e250c467895507d21fdc8848c111251257e1d381e503be159c4838b8312bd049e0f0835f024e0cd24c2c55f082925762af90fa91b3157c46c49118abe4cba483d2c907d123d61d39231216123a672b8f3f02f63c12470c58b0b4923663ff87f50829230646c88e111823c9a470c317120e3fea46cd04b120e3caa032c1e103be01946a38ceb043a342a032c1e103be01944888cfc91af004c0128199028923463a186790b351cd67dc82231fd115be44d8e2904363fea24cc1e303ca0ecca32936b0741061e32b83c128c905ce0b98e39030e37c20b9c173030a3bca1f8c3f102fe061476543f19be205e46fb418b831605fc796416b81be1d8c1d9939d0b8e078c2e881e503be16ac2b5899726fa4ff42d486f30a9615341d0816b28ca1264135416b8b8e16fc1f886350e21049e00d802502d9037e45289310ade037c3ab92330e6a171c00d88d10ad648ec26a919d02d643f409348d191a2248239ac8d911ba52d447440dfa1fa037a2b6c3bf07dd037e2b7856d243e037c39a88d911ce237447483ad25551cd606f856f243e16ac093937b290e006c2b48025002605142a38503280e05b4424923f0e0a12544714127804a15bc00981450ada1cd409389a111ea2612093c1271da11cd62b7873511c1037e2b7921f01bd20462e685c71021037e2b78a4d0c7a16349bd85bf0ba215b43648025002605140ef88d712ba0dbc06f4a4d8b8e16fc52689970c6929362b780130036026c0f081df243e27d2408c74f10221d2a4e2c9c5126120a61d283cb296620a24b4c5c70b7e0784009801b03be027c31a89f48adf15bc87e88ea8adf15bc3ab8955114a24542b787630eae25a44d883a705724402515c56b274d286638389f5976231c47af821b1e9526c62e385bf03c2004c00d81df1362521c26586611f2e3d8c7a784d50436027c31a8c7092d315bc3b188a5039224c22b7c915114a16ac2de81c90add16f62e385bf03c2077c7a98f67043a086c7d494611c1115be2b7836d126115be49885ab122a15b42e385bf03c2006c2e881df0ade4ff42d4937d0a8e25a470987130e224c4436486f30a06064c2de49698b8e16fc26a86348adf16ac2b685c70b7e174429e856f12d2068c4e8d4610e25273e3b1875712c625c40e492aa939b1e9c886942f28363d124e3c1e103ca4a724e2c1c911d515be00980250ad215bc0a649c3857624524a5c56927f924162b484db196e44422dec1e103ca16f247ac9c5120a252c4e4416b8b16006c01293ad02d621c2468c943119e0e941a583e90fee44240bb81e112aa48a42c392ed12524f9c48d86cb07b22b2218ec6d30639233e1e5895490230f7433847358ada2364473947b119d049e092812711e915b63ae856d03c2006c010873527fe191446893fd0b5216ac2be84bf01aa521c62982a32746255448d88111261234639a9431004a511a39ac8eb004a004c39a8145124215b49fe88d112aa048ca4386611e0126fe26a85a493770aec88049b99e3a3f7a39ac75d0ada4df42d4854d27fa26ec490871903c60794a5088eb002600941c193850e6a24ec0a6812b13720d9477949b992aa250c2e381e10ba2077c49489b90de61b4c3828ee11e12528c77649bb867624844dd89c3137e1d742b683d326fa26e24e1c9bf076e50624dfc931069224524ddc75d0c7a) (q (ReplayFast.packedGroup 6 0x12ba012c0130725008600980288037018c93240138cde019438380210026006c48a81df03c2009402a809b1c1901960328021122a00940f080130036079406f833100aa034c18484990136056206fc055004a078448a81df110e19bc38094c702d6008487e85ad12fd034e012904280cb00940f0891503be221c37d866e8043009448a80650042270c4bf802101be034a010d0fd004a008445988a103c60ecc0589465030e191492f88c70c1e09e2010c06500aa009448a802124be183c4bf402180ca008447e89af07e627143d643f380aa009448a806502d624e44bf406586d6019402a881080cb19bc48a802507e61c1c03248118cde1c1c44089830cde1c0c4528915004a07840ef8e0d1022065c45e82df0dfa0d947d88f191f960c5c4c948bd922a00940f081df1f92400c10e906a87e719bc01283f3093122963378915004a07840ef81990e0e3832440c66f0e0e05ac0ef8915004a078406991fa9023245401281e103be3b64771821d1ddd1d4610f822b1c1519be02a866e861324541848993068e2372337c02520cd183e47388a483c700940f181df24fd0bf617e841281bf257c0b5942701bd174644090131fae086c71f45cd9f5208747b345c7a0623fcc10d8e568b7f22f44bd8fbf04523fe22dec3d1128510661e8855f12850c261a1834f11b5009601288bf1299049e1d9941881af13549164025914a22fc06b85bd0b9a43f4012876501be23f41d789b1139d009687e85cd0b7a035c38d860f07ba00944b1896912c623f445f85c70b7e17440f28127229209544228263124251ec4d08571083e129465f918d083238f2012c60f07ba1c6c87e85cd0b7a035c45f802522922454093c1df19720784408870728bd009645f80df11d60ea415581df04c609841dc8921004a2454a47830912d20d242a7938107da235c093460f81ae0b0a2e6c0d7114a43f44e245bd81ae229445f90fd0b9a037c4e284cb1f3216f44b145cd92723e922e2c3dd0ea1035e1d985c501ae4524160897d1236255448a866f07ee183a06bc5d10b7e173416085c701ae1714452890b07ee2624643490b922a246c1fe866f0eb225522e2c3d507ae0f4c2e283f512aa078449489151216246a307c1e10026006c697893b0436183c618481183c2077c0d38811197232ec10c8cc28cdf17342e381e103be1cec337866312e245246b28d25043233fa4b8c9711ace086469349658abe2592563c1831c092a7e00e87071eee38241108f668ecf0f2c9e082bb22350cae316808708c9042619583270741017e084805f0ecd2a2e03d92b4950317f41fd4a7980d24c2a526c46b013d06c62a4854723d206c49c049db8e1a2a2c38949d589aa4a9a4e9c3c32959274655d882f15691bc627291770de103de07b8fe6938f2fdca0549c1874e4782187c58f061d200e1af880284b300bc12c46f1838e22c2187c1650de105660ac830e8ee700bc3b949b5805e4cda4d4c02f263123862b488e0934f0d944da499d8ae6269a4ccc3b327d1263e0e290b091f70f4c47d47958ad24e3a2f4c35f0f2912ce2f484b2873b0e3c1ce463d8eae18f21bcc5f106f1190e3278642931b00bc6734971805e34024b5c02f180d251e0178cea927700bc683427f850209fa0fec1d903f9179e1ec85e691e70eaca0d480387b2200a467c02f1a6523261e88d088c170d7c30548af97ce4d72177c02f05dd21fe19d8fd2903f50dca3f462f86d644b21cec39d0c5d1f6616886a08e630f0c8a08657018e3a9c9ad8c788a5f157c58744bb87ae1d641534277879214bc29984bb0fb2207c1b98cae81f703ec2cc4055917e015445790fd10221cc448d405580aa09dc15a896a90232044467405587660aaca32864500aa25f445f90fd12e224eca4f887f22120adc62e88c8915f251c45788bf05560ecc0f181df04d6031c479497d83c6079438d83d7074123ce479897d12e30adc46348f38556078c0ef83b304d602c4a32864504f223cc49dc2b7114122be4a3893b056a25c445749758e3252824b5c9750562258a4a3c9c30e6224ee45982bd12c51cc60f088d50e621c6ca43493187ba0e822e2c5cd0b8e0f5c910427b8b8a346c74a827b1d0d226e44d8217045a386a485c66303ee40e245fc8a5004343f44758931117e00844af89390ac20e9c4858bf70369242e0f181df0162242a498c0211261242e1e0893a917f257c0108939117e242c4d4896b19e21d544ea493997660754a1a402192be00844c7894707aa0f5c1e2857b12aa246c2c1866309a60adc49c916891cf26344a3402180421c64398c3d505821262010c95f128e257c2e685c7131a1cc41e283d70cde246c010895511d612fc47347318ebe1cc24c6c1cb11d51cc638c83b722921cc448a4971857e0adc4ba47518b1a1d424b5c2ab030d257e56c816a9287134c56f493b8cae09ca473c56115bd233e49880d3914a07544a340218036008406981e1123622944a384d31d1e3d6c1408f969023037c498478586ca50e23a0c66318ba07dc889430983c2077c17ec9f50e0e4822178c3f71ecd091e1dc8300828f0ebc0e6834307d100964758025129a24840e6947b1275049e4e687f8824b07dc0fc8246804b16fc2e886c9004a004c0a680df11d607840ef89d3131a2704355812b1dbe3bac785896b0692087477a87071e0d037e06f87410f09) (ReplayFast.packedGroup 6 0x46449b88a70f9e13cc469882d104d1266409858709f2102420584991042206445644999026161c27c84090816126441887791159126618e85630ab6204c2c387e5117a101c20684090a221b4c44483b700721a8c24c811925ca4e7447c4889921e50244cd47e58ec622f227cc8bd0ec613e23e7c8bd063a101c206840925ca0ed408c937109e6208441585110da624aa3adc6590d961d6a230c40d08161c5c2c3853a863b1184444831d1366252c4d14461863a11844ab858d26fd1d6e20684090816161425b943d0a210c2620684090611118618e89cb0eb616349f0431d917a204c23087cf0ec61034204893d11da10dc1da81bd12464e74469892b02aa0f3c18e87e50a2522b633084b6902722cc4a247cf9166161c4a24461916622f4230857d0b0e4dfc4de446188c222f41b6893d0ec61c5c3b594b7034a10342058937129e276c2b386a31159118645e893d034a1c5c459876b080e1034204840b0ec652dc9bd85ab0afa12fc4a2893711a6253c2b388bf0f9e0554409892b08c20d8c0c1908e917f1c5c2c3879a917b222449948b989120092459c58b111224cc2b594128f371034204879a915b14ec9c948a58b16494a014c0290042109c28146c78d8e4502450c56310ca248a44fc0030ab1223e3ae814e8e6b1624204840b0e69222645393e304fa255a416c8171059220603c919c90cb101c206882f0d5647fa184c30926b120b62038409010a118240ec1c511e920469fa83ee8ed713543b548058d4613c2401c6d31f451eb63d38da68ed7229c90d89570ed609f61e593c1103a1dba100c41f04021a8c6b48e3d0c8a09f48f4479b861220b4289478f905a1e0e41184f28edf1624204840b0cc251a23b5c4d5245a24ca39ad3b50cc24e62337c8df13464fec47f46678ad626fa32dc56b2325181e188901a8bcf1d6c2d444f9897e16aa27bc083069a064224cc4f70a6213e213bc0cf079213240ea858104ee478c20a8373280220ea21ac6070e6910064e88aac87e7123427e91b2872716f429986668613102c20687ce842f0ebc17942018ae23a7c8908119111236e496f412f8432025201ac5d919d1002624c86310c2e186c30a86010e0e1c04184840907e6085c3b78009201a4234779908903b21a540979071006a1a6453c84b51d5104be0ec85e51882201432d8200806b2f3c12f935505aa421c27485df0c6e33ea004c7070e021dbc31886170c361854200902b205e3b9c34a8bbf05ba405c21a825d179e097c9aa8e6b04b640a4274803527b2177c31b86b107262194435834704021e6c004812e886b40ac7dc82311c4229e421a44018e0e1c043b786170c2a086433786991fe23b742f38bbf1fb629e4200466f844a1c1c380876f0c2e19bc72a8df1177e0c4c720876b072519be38087070c62186c30a8379008a094c12d918527b20c141c9838d03ee4f74337476f8c2e186c816908b21de086411283131fde1dbc729476b8ed62f3a3b7c39306f21dae12d93d8842f0fcc38087070c2e186c30a82171ffe4034817902b205a3b9c340867b177e408c8148495202d085e38384990c2e085c832821f2119085e1f987010e0e126430a876b2086088410b8ef31c7242247e8908b0d0219ec1bc869520fa421c16a876f092a41c23b5c3f30e021c1c24c8219044a087c18983931c5a3f0c1bc82c91d110fce38384990c62185c30d83f30ed61e0c3c78225043e0c4c1c983350a1638b23c7c76b07e61c1c24c878f2086088471c478f8e0e18c430b861b0a160cd471183928f071dac1f987070932185c84686310c2e186c112821f1c62142c19a88c107251dae30b861b205e0fcc38384990c62185c30d900d0ed6142c19a8393062a3c8a3b5ce21046e3ffa34cc6991c72086c7e846998432089470843f38c6218541f991271f3d179e84482191fd90fce15586310c2e186c30a91270d3219842f38b530e0e126431886170c360fcc1c983350e5a142c904874d809e51122f3cbe91486179c25784d30d83135c7c946998ba6235434c41bf877e06fa184c6310c36186418491271eb10c26184861909321c1c1128f790c62449a184c619061218c48938e008d6f0924154460f871a4532184c707093218c430b861b0c32183c18483350726449c7bc83111e1d19be154819d14fe449c91f43098e021c1c318850b00d60c2418381ef013d0c2603586310a161c0438386170c320de4985830904323f947f18edb177e3f62184d07720f23bc47e7830920dd183e30c861b0c2e1c1c38086312012407480f860f0a1601ac7728bbf26164052307c6190c2e186c80f90091e420cd418a83928c171ffc3fa87f722120f2c2c1855f11a225922f3cbe9095e2f922e9c7590e9912be3ab8908893318c458343f38c6218ac38083f30eba1d5424c8bf9172a131c44787fd0ffe21843fa869321f619142b089d315dd12669da8661112a226443088010d22223c2638b9087e72d441e383a907d61ffc3fa83f30eae25745a743f3875244045a943938c622cd2198d3c109962232184c2df1ba9004e00988b880af004c02b42798026227a0f2c013115901260098048802b004c00a41e38026425a0f0c0130ed5077e00986b6830f004c401417180261e3a0b5c0130d810566009878281bf004c30540d3802605c2032c0130bcd018e00985d280ab004ca3840298026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xea42da81cf07d61fdc88485e08be7177c2adc6b110ce156a2f0d3b516c1174e50881cf0eae14ac31e816f1e2e4ba404293288b6b0f2c5b045b3906a156a02fd10116c10016002805e824b001409245b1800a51320fec00503f9002e002800a8b2b00143b8457b800a1fc22bac0050b69156e00287d08a7700143b644f994de43f45a280cb156e14ec508855b038613e45aa815b28f62caa2adc76314220b0458580a3083114ee0658a110ec614ec06c873f0ce64f9458e453ba3ae2584295861d23e616e406c8a11163a2d3404280cf161618d4051862d1bd114ae2b584d5278d13e626a820089e711ec3118d108933159c628427d857e09f213bc2bf0cca09da230c83d108e50bc937431b858e0c6a20cc083057a38ca205c0b1291d0e4e264839281972d740658a1116be488c5a28a6f0b02157c26982bf0b36211c40083ed069e2c2a090c3c71671032e5ae8a110242032c205840d8eb24e0a205cb5f0abe048488384d3076643f4160859b156e0ed68ad883c8243074453740cb942210245af80cb156e0ed45858b1d07ae1d649ce89b71d262ce2065cb1d14de0f5c58580cb0afa514c59c81f70eb226dc7b3411b87ae1d64a064105859230ca065c00501060ebc15b84d31282157c2cd8217107a210432487a7221a1e4c3e581b3036a314489081050232046c09080b316561a8c065876d0bc21ee459c81ed068e4b32204cb5f163a10645b04407918a378447d43e986d647421dec14f257645021bac2b50792478a18ec3af042e531433d8d18862b131c3308d188613036474b42a78d461c3a13ec60b03fd05e61d389ba82b70b041b49212800b056c24c831d0ac20694206840b000a251413e894f0e2a1182002c15b02f224cc2798499063a15842d98005081a16c4204857f116213e441d883d10561e9c2898d9521ee0c541ba930284fb12640ad831d0ac20a9c87d815b02f224cc18e883d0f4e09f487b42a789e6255c3aa8499127a0c2449183bd063a0a9c2c08884854f05e449984f312ae479c49583c709320c24491815b074e0c742b08407081a20f442387a71046200487b84f107d20464351833b060a0e3415341798a560f7c24c84bb02f22512295c95709e70c740ad856109321034205944317b112660ad831d0396229a1bdc6c50bc105e618e84c712660dec0ad831d0ac212642cb86cb1076174c40c81788933056c18e8561081a10245108d9486f7160418e42d185a22dc2184c31d02b6502c09587a9104a0c221bbc6e90dbe009213ec1191339074e3298738837b1af46a58adb0e11030e3628d58817b02f4061802082b723b40ad831d03a60dec46985830e2e229c1bb81d5126606f413e893c86ef157c1bb437b8abe160c38b840d081612642ad4377881a102c2ad41d383a6253a184c407081a157427941d391da45ac06388ec82f319641bb415b91da05e40ad895703a6251425d893283a7253c453831d0abe0c241d48715081a102c0e982bf108e20041f5837b08c3160497f4309861207544a4415b82b61d544ab415b92ae251461c93ff02b6126c8b5415b8d6a17cc203840902b6015c84e43778812102c26384b682f305e447643758f3e21d436c41d383aa24620bcc17903a6464449e894f04fb4c2445041d382f2074c0de9421023209f42bf8407081a24f42ae84f3104620f4230859484fb0c24461875f0511074e18481d3118626ac1ba827d13ad0dd618488c30eaa0a220e9c17902ee074c45a866f0aba0dd44d9857f09a6165441d88190edd0dd62ae857f080e10342698595107a1d5441188051871074e0bc837527f6074a1bac1d5114d074e2bf81d3081a102c1bd837d25fe157449e41d383a615fc203840d06ea232c45d87550aba221461c883d0d4639921bac57f081a102420582bf09a622a42ce883b108e20ac4008d950a260fac0a8831506ee0dd41d2853b0aba26544e585e9130d05e6469817911d913e6206840b0b3214ac41d837706ea14ea0e9c4c70e6905e618e817909f224cc49e85750696074c45488a68aeb10dc491455b99964bfa295c40d081603ec1bd837d25fd13e61da84f907de15d449e44f9823224f4453843703a2248c27c84610b3913e60e8883f0f4613dc48b446189a6229a1f2c55f0b310f0e3b2828882f30c244a483c3080e05e46b783c302f213a4286840907ca361427c8c1f0af6332a1f2c3c302f20dec1f285870812118429584690ab636ba2bdc55d080e1034204817f030a1e3c43d455b8aba101c206867d27921d0c0c28783112114ae2048d8488c336142358c1e82f315742c38717080e103420584610f362084279817925fd13e603794cb0a550f962ae83c30b0e1c5c203840d09f2156c230879b10420f922adc4071ade3674204855b08ce36122adc4f9078615742c3850d080e10342048d85253605e49b98ca889f30f0c2ae85870b2e20ec665846087870c241e189490933074445343e582f213ca1e1c8ed0786253c4ab85630612103420489490afe21944b38923107620ac289815102aa17a449543c3880e10342bd83c3063a15fc2ae83e510210c764a4830990260c2427c88bd12ae475c3ad8960861322f418e8407081a1c5c4098587093206942b2846110420c2427984f10da6046409586a312561784491449991da15ac24c88130b0e1f9427c88bd063a1dac203840d25ca) (ReplayFast.packedGroup 6 0x1b2246bc5bb0b8618d2469d1dd093e18848a883630dfa47046f148d1a67214a245dccbf0a4514be29788ba919b3b447d084ef1f0d232e39a88109193416c46490d30cfe435a464c67b0d0a43523ddc1a90f751976954865c918f1a6471048bf9df639240bd8f3691772c444788afe843f388410f8e388f5b09ac1fd86c384e217dc135466b805e0ecc129935e861f46fc30d8da324f904de8c186fb0c3604dc29442ad875a0eac57341f183e222fa14bc8c31d2d07c614b86c321fa27eca6b82ad04920c3c1dc87350b26362c94c8765149235d4335817121f61f440f8883d0f5a09ca361c8bb055a0c3c6c58d7502e207c436188670c663252462cac5112d221644291771831230e0678b16918311ec0238480852f0a5c45fc7351f4922f67d786430f0619dc7d44297852e22ee187859325321d92432c0cb29910a5e38d82ad061e0f7489a858f1b1635d437281710d86164c14b836b1af61c3c43284d70bde17ac32ac53f19550a5e0f8873504920ee432a82732206031415582970ee21bbc6d591d106760fb43ff88b5898e372a456c16902ce1dc2453c593098e522a156c73505860ab47b646c1898e1b02437c6230c2e1202377c4db0a4601e492944c187960f1c59f43159b02211a187d0fd0e6a130418a94d7061e28cc4fd89c7148a22b487d430fa1fa0c54a6b88b5114e22ec39a886f107a211c3d3880121ee139404e8119133a0c3c4f686ef14810c3e04e942f0bae277c504830f142d22ee87e831513e122d6453873521fa0c544f888b5107a211c3d3880121ee502c04e811906421bbc51f48b5a1fa0c5439a88b3a9ae43ea453c315140d21be39a90fa862b130487e8735062a21bc4538ab10ac21054456c83d0f4e534408c9388914f0c5487e87351562158420a883d0f4e2222437c315164d119e159886e862b132426090fd0e6a119c18a8561082a20f442387a7100243dca0584e5013a04649c48a6d0dde2cda18ac8a707820c542ae8ab50cae476218ac5810b36211c400809d155e22b418a8abc915b163c3aa933a914f229c2af8aba914f16042cd884710022aa41a4813a91430f1c4d24467898243f439a8581155a158420a883d108e1e9c886880121ee119c597814f0eaa0c5459844678ac204649c48b2919da4cbc18e8b1309de2cc47c98f870b1e1b941ee87530842119ca548170863b158418e44c1a1fa1cd443394d71142290c51989fb098216042cd883d0f4e502c52283ab290229242b889589143131c87e88670e6a281c4f894d70b02166c41e88470f4e200487b84e5013a04644ef8a090ddf0d94377488996862c9ca058ab090f7157c2b08ae690eb15842ae8ae090cf132439a85930d812196293852302c64ad2426cbef177a502c57448379abe067a41ac14906423b5a418ca51140228eca3d8a52905b0ea41d389fe904f06a463046bb808e01440cd41d387821aec0e947718ee202fc0104321864227f44f58123146d209638d824912612086138826f009e1072409c6771f2d20462648f92900b40f492a89a68fe3283c4178a068fcb14fc99547d18caa193c01247718ee200823e7c55f0aba293a2f0d3bd0bc11ea6a228bcf08fd0c1637a86fd06091e7e01791c68f37160c42684148f1f17fc1bb47838c6218cc01244e189c2149a3b8c41d25951dbe0fa945a865f0b3c197476d89c21a8205dc0bb0e611dae1a48b10813b0e9404e473182c61cc23adc2cf12e91cfe2c987651f491ce61a280fa8d5f0d9c35786bf119a20dc12f94c6863307dc18c47358b2643f46e784bb0e6a164c87e8dcf0b5a0db48a88a17140a23dc44b87f51cbe535c9fb47358b2643f46e785ad039612ec55e836d22a22aac47b88950fae0adc3c28aa9155e07dc464473182be0082371c6b5029e017a35ac05f0ebe16d20a5c019001a052a325cd4b28c6192c03145b58b6a223c02f46b189aa107c23e469d87824e12329c65101a516d65ae8a110b6a07545a245b58ca61a7402f8a1109a61ac415f85b48d63194c34e805f15c62fc42b0859b107a0f043d386572282476435f8beb28162eda34ec73100bd09e63aa865104f2315c0b886e329a9044e34e811309cd16d626985b50ac21574a408af08b6b16d488391e3074e2ada329c50900bd032e329864d0049017e06586b10812017c50882b716391ac602f8a11057e2d1234fc3ab0369017e02f8b5e8ba7135444f457b80d605d21acc04703450486386871306b2103a081c2c104920ecc085826b0bee0fec5e7850680bf017c090810301960db43b189988a770b1c8b341278ab21a7c27341218206032c02f8121142203642e986730ec61cfc762412187ae049a02fc10327c62d141d48a110242072402f4121a1fa2ada081c12107be040a090cb5d21fa2d1450881d50abe032c29d8121156e105441e88470f4e44344008aeb12220fb408c86a305ba2cac1dc896c8a7714ec50840c1877e030229dc3a911b20faa204c36d22a1040e0818b5d21fa28440e58ab6820710240818b4489d70b04275410396ba032c0818a1087f314ec2bd41038abe0db41ea83b3058226641fc8759220e2adc8ad883d020519be05881190d465272305c7a7178d10265a280cb14224ee420445e1979e12922e9c0cf1639096e129825b074110262048b5c81972d7c0658a6e89f3158ca5740cb819613e42e98a11057e)) (q (ReplayFast.packedGroup 6 0x15d2397c3cb260919a61d388ea8ca70f6ca48427987ba1d5413c413d826204f4010427984f214f4a14874f0cd2194a350c53f0c9a032c39786530d4123d60678a6291db07bc01047cd875e1f32475d40b06924a8a473d23927cd238e3398e9491b710ac25b48d98d023e9a3adc24907b21d6a42cca59152a04ac54148518c3e495415146418c8229f415f89e28c830ad415b89e88a6336f49f743cd8abe52ba1adc35b0eb21b9c42c91bd287e19041e64431886210cc1fc45158b060f3c36985150a62214228acc1102aa1452082c35f0209234e1d8939c8ce3055459943cda3e619c431088fa86330f3418c47cf87721c6c3aa86bf0f12194432687ce91970ecc9d048598eb251ca127c24f118d0c661a38318831f05540c745158da614521dbc3b710b1012606f839f0091063e0418347031d23263af9386918f0f64905404986be012245ec3a9074e2aea45bca0503a2298a456c8270041229e2c1865f0e791ace8bb86b2910b30cc55e479f8cc22c8a0e3c1c711091e3e1088a16861f0efc3c74137861e04da195c4d1065505ce2c5890481a305cc06842f985f21e7a329c7550ca5219e20f89d49093060456342ad874a0ab241ac04b0dc50b4637082d082370ec408d47f180d2218a0f2c3d903c91a668a8824907aa0b041cd83b30d31076e1d789cc824b076c09244a98b1212a23f4c3af12b11f3e3aa88b68f770754489427f8e2e09fa3d6c3a7120d051e1e381468e6b15a442446ed839a2472360c2330fd101261dc80488d671584359460b84664c72208c561074e03ea129c2bb191907c61dc841082070aac20840f18dfa149a025c1f101e24e0c0f880f1081207c4078815b009607c426d80f107aa09241d9915121fa1c0c0819293269603140a280030f75012e0f880f102b607c402587350ebe1f3c87d883d221a094a208d10d0c1508ee022823a84a71fc450a423b8086104454640f18f5a07c41d980f10d824dc4025873501b219cc5028e971f5e0a046ad8f6681e308ec36081f10e6a12ec37680f084771b040f883b309764e743398d5b00961cd4453823b21fa20d46c587d104a51bb68df8d5b24fa1bb41b180772375204611a8fcc8c174ecc30546c18e6a204426d86c110ce46fc6ad86ed061e49f429180d9115a14f420f843508fd219e39a81f109762044078c6c10ce603c411dc4390c6208ea360c5930d81204639a804b03e212ec3af87cf102115e633185789023131c50288f1142d1eb625d81f084771ba4314422d847608b47fc478f9d4e031c3d6476da396525a34cc2ef04d51a4e29e9256880b415c202907c8b9b14fc29e85248a5f19fc7cb4435808e010c28140a580d601bc9d6404b83e2012c9c180a50096053a193c4351f863ffc10e905e8423033c59140a5809607c410883270149104e7169043044a3ffa1ffd04320be089c7ff4327809607c41d9821128e612ec39a859306d2356c465867309ae190c1ff838d064e1bfc382876d0f050c9e2978673003a47ec02281f30bee16ec12943019f363d741118f6c84a722f47d642118096053c12981f1097619cc02587350b2614bc10888cb09ae18c407842d39fce0b4c71b821b20150b4e11894e884a743f457a81f1097619cc155804b0e6a164c2978643042218ac46584bf09ae11e423687830c6252a436f853d0a9215f4294859b1b46210443086930c8a25e412e8412842312ec33983b3273a356c2e688e304be3d4a0efc1df118e08c41128fb883bf1a6480641698dd207ec31a41679eea041e083822720c1041e7a582191ebd03fe7f380ff0466086481240ffa0fe087480540f1a696190c0ef40e5a692148a071c1831bd9012e0f884bb0766012c124815b05820f544698a5b01c6256c90e915f00ea01c40f9852928de09b2071c2c104920ecc9df810a8097036402540d1a4863812025c86703e21d7c87e84bb0e6a0344339804b0c86038c1b68785012e02646ad877109c603c40af80e50e021bec169878281cb14bc03e8887277a4cb49a58af50992039423785250a7a15242be85e10b3602c44208793020d039633988c881c707c425d804b01a21d7c1d98735273e4f5c6ad852f148e1e3c421806f0a521bec37e80fe809707c425d86730c860344433875f07661cd49cf8d5b0a5e038c00e8a9f2412012c6c5878281a3219c0f883f701ca1e146ad80d1012e02643b881a902be06743c7810d0cd5034607287851ab607c41fa83f70ebe12ec1d987350342068c0b1852f249a4824129825d0e9a03443cf40e583e20fdc433875f07660394376816702d24c3c8df830f00da010c022927d0e1e084419385c30b6e0c0446c41698e6a07c425d875f0766219c1fb80e502ce14bc33986ed07ea4a0495f948d00d6218c42188db04e605a423c881082d318a43e8416781ca1bb40f883f507ee219c3af84bb0e6a19cc29788e7237e0c3c93e924108fe059c0b480530ee1239ea46924d11bb190c3c140e583e212ec6ad80e527ae19cc523878f04be0974421806f11ba32fc29288df8a7a152425248dd8a5217f432183768f1f1cd40f884bb0ebe14bc339886711b614a437a86fb0dd21b7c2698d4f08ea190c3e8878e91b711c423784d31a9d03966ad81f107ee219c3af84bb0e6a164c297924d24121bec12f825d01ca11cc2368cbf24f2148c29e89788a5f132429748d9a712) (ReplayFast.packedGroup 6 0x1f3e1d28917155519461b586508d8b0b1c36241638e36163c26d899f02be058c393c7270051082e1ae820a8eb70fc476841d583aa22a2249c1a90eb500d60bb803486330b5418c424b817e092a12cc2d504b10fce24983f28663198419847c180264454010479f940e072c556407380e6084a36cc36d034100c6095803081f7160c07d45b38b661b623b0c76112cd03ee1e580fa8f130d24587474b8cca1e7a39ccbf517de51ec5de413382ba04ca393c1ab0e4d1cbe373872c89fb05340d484fc8e5b0d9410383d9120e0082393c5710ab2122c01446539492194c520470b827e109c28346c5867e489a2a9c3a50aa51b0e1e387ba8d432ba46088ad68d0b2b546088acc8ca7304487f809c8aa70cf43974545898e1984453446588ca28040e68a4a88cb072c0ea8ae887372cf45b38c1116bd0bb626083ea85a3160c1e5891285430c0c017820a849f1b4ca0f4213a506084c30d848084170b24731813d03df06ac12741e597b630445fd415b85762982081c2d50206164c0ad81ef01be01240f285530a8a1534670820b0eca0b44432420b8e5a0a4432941ef85aa040c0ad88350afe00d487e8a6913be299c48a8a54806b0b5408184650e3600d46669130806b43f416a810302b61a1441a8035055616447dd883f108e1e8c40081ef1666282c0c78b0483df0fb487a834f160500d6025816f106a0b54081815b0d0a11941dc8035016216447dd883d0f4e1a84a358abb0e722aba01ac3dd077209241cd82710d8609ac4128d2d0fa2233c3f682a103de0bb417c919910b6082c4d480348d432ac48ad8b488d0b119416a82790205119694c82d50206056c2c9876524ce4a6416a810302b620d42bf86a108ca130439c855f07522cfc49291e08cf712243c1465fa5061d2431285288af3167c3364215a3aa08522bbcddd1ed9145622a90b8849b093438444119caa37dc2878e44861f14fc9e7422d84920c3a071c0e3045a3792071d06d102238ca01ac371006a05f407140359e2a3c4c7878df3006a3b1a203c92315350ec63308bee872b3cdc28790b286f71c9c1bd867b0cfe43621bdd0e30d0a436a150c395059a05c415042058f82081218cc31902050d6e2bf84d30cbe4bb218cd0fd1c0509362dd85b70de5040e12d88350206093408d835b06f60c6415a8a7314ea295447884bf099a0804535437b886e0c621add4b7063329b44b3883b22124bb453a42c591ea277a15ac55f0ac22972066c0cd1bed0936081825b106a0ad416282c90aee0da41d8850d049a0dec61b84070b221b2c7dd8411299e221441e424d858a0b242bb8369076214341f28fbb082220ec41e8c33221209349768abc849b0b241b491f507a60ec40d38ea7049a018c20342c587621c6c1ad42b58206096c41a857706d2046c232855f1f7620f441d87e107620ad42bc8b3f02aa10dc55e8c33058a0c645884465967a14545b342b587ca3eec2bc883f167e1e8c50b818f1621040e41a825b2532119453482b5079215fc52a810314e50ad65348437079215fc1f28a73056a0ea48f0446588ca1afe87e857f0b223eec423880107920ad4101890b1575119687e887b1f762d24558883d10822a4c1d787a7221a205c5a181b3036a1cac3948119016219143519395160a105c20f8b41099a022431684648d432ccc28a8b4a8bd328540e58aba8b2b0c4c58144118af22d9a081c4110676040a2c8c55f0ac22aea1f2c55f0aba2d6212dcb1304b3096412d93090805096e12c83e50b222c8c2ca85830abe0ec441a89290b3620ec41e910918222c5412d8105155516563578b208b23046c1f2457589b2047c35284310b2a365436a857486b717a4a29872d06b6153408443e584b2164458b83a90772157c1f28b1b0d8a4e9458a8e8b0a610f961b5804b163a259c41e8a9d21fa2aaa081c3a90772157c08183e48ca31afc3aa8d550f9e1e24328853d071a193435080d30e1618543a54591a5322c8212dd1290a8604e40d3836707620f4c16488a304b64bf2201caab0396281212ccb130806298c45b811b1646160c2bb8b210abe0ec412c8aab038e2c6c2b890fb0b06071c58d883d020a1fa458e8515162909661b483b1034e24a441a84371d4e031c28a8b1b023204d458a94dd07a60b2435191f506060934017825904b60be403188210b224afa201ca6321fa4a642018b1715562c8448e8b1b0ae22bfc12987f90ffe1fa43fa88b1163924a62698a048953304436988930eee12a23cbc83d12cd12c60418796895315840d284d9096212a4288486f90de1bca3cbc4c9019e1e5c20a492398222a22490c56117ed24762c081c68497092c965491b8abe158456949178b02131c1ba4915878e244e2b083a70f75137637084dc8c5f0dac362862f274a1c4c38682cd27d5040e41e810323c1243e08c8ea6921715844e047398afe0f1c1d4855f0e7100a62b8802887b70f6c3738365120f0574a3648b98c8a4512212c4a12372109445c4385870a4b9a0bac011001a05d2482c905120e08cc10c9032920f3fd41138fbc920b42447ea821d202123fe95c8e4891fb393c86c8229205105b603c816c91f716dc22048f9a17a3aec25690cc90a321448ce44df870a262a099c2cf0266137a464c36524e115de2bb88c884a309448b248eb83424724387464b86ca194432547ed872a0b344bb474f8fda))) (q (q (ReplayFast.packedGroup 6 0x55c12482c1279907f6133858321fa055c01a8593101a07f41e08249029e450432b88750b3220ec41e88190f4e0cac0e8869f016209cc5e785fb03e61c0426983b122e250cc022848511b611fa195c80d07f109e687e80350a622b72133c83506560e4c0e88267069209e21c9d0fd006a2af2195c83521fa063c01a857f0b3220f43d3880d10990a5e439815684f343f401a8acb03a22e6213bc0351661099e01a81d514a1096e01a8b6684b3040c13e8a8684a7323c26b420b94ba502c5514203806a164c1de41fd906a27ec52281d183fa502a0e6c8350afe27c450789670ec2231441e8a0718220ee40828a08831f00d42b0855d15ed055e41a818f09a607340ab839304b6298c3788aab0b3a20fc3d18ea7023213dc57f4157839a15fc0ab818f09a6164c8c894810b2216f42cd825b16422aac41e82170f4e443432294d10d3e19bc89041cd8afe055c0c784d3006a0734598810302821b1c21b8b670b222af410b859b0c8a20f442087a7221a205c3c0912101621a8c6ac939516222d4c20b832a839b00d40c784d3039a29d43788abd0b3a20fc3d18ea7023213dc58841cd806a15fc0ab818f09a6164c8c88abd0ac2166c41e87a7221a534434f8119016207345b39121293e1a8c322949c839b52040abc835031e073412c815703a20f942de415784b20ee4081857f09a600d44a98b5b12ce20ec41e884710561e9c886880125322d9c1018b4b26120d9c55e8c3310661e04575949f05921aa405a80b30c8e055c59f41cd831e073410583e50b7a096c59087611635082e0c781cd03a3134c8a086a30726096c58d826729ba243c55541cd8afe134c01a8b5b16621acc87e8abc831f00d472f8a05142e317c45a8896806b00d40c781478b26034e87e8dce806b14240e68103106a15fc87e80351166134c267859b15da030c57a4035a1fa142401a81cd0206074438d83dd226a07bc41a857f107a051c26982bf01a60f1c8f282f281a744343d3810306d61c6c1ee913503de0ee439d8b3d124e2abc1e68911186643dc32286490c8e0e5c08c8cb307d2034c3ba8fa30c021a542d94147908e20042bf8a09078e0bcc4f881471405074638d8035039a0f7489a810303de063c41a857f0b2643f428481d121f620ec41e882b0f4e443449784c71562282c5a48b33042e1e0457591210c8a192432380b1016a02cc08c86a302ae52745a141ef87720d740f7820b05924bf473188ec839b073428490fd123620d42bf8277098e166c4238801155a281c5978217057e244c32286490c8e0fb41e3833b164a09e45328253160109e613b81cd0a12246c2bf84c70b3620f48868b2f12221a8c3d38aad21ee04645038781016602d40588593107620ac3738fa30d2a09e4a4e8b2884f3046448f857f09b2047c218851302a2067213bc1cd031e2c9a0abc58109b215d421981570a2500d613c81cd04b60a5c01a8276852f073413c825b106a1afc0e687e904f2096c328827784ee281a13cc1cd031e09e401a8b2684f307340c788350afe09e414b87e91692282c59384d306d6166c41e90fd153a2ac214bc55f03a22a6213cc755031e0a5a0e6c1cd02ee43f40c785931a72073413c892109c909e620582790abe073487e90fb108e20041298aa884f3103413c8461a1fa2aea206c40b21fa142455d855f0f9d102e0c783f9a1fa2ac218cc3c70fc10ade36a815707f1073687e818f0b26373c0e642b58ffe283a0e6c83506320adc87e857f081615fc2af83a521fa0734263859b107a211c88688010e521cac04e86a30c8a10341fe876121fa164c55a82b5155d10363b08593141e282415ac70b06121cba0e6c57f0abe0e9426381cd0b360afc23082b4881729544ef83fd8abe134c15f84610b350f263618aae856b0ad455541cd8ec215fc5078a0513e2073425f84cd0402283218cd0fd056e142418c857f10690c662c88a15098e166c15f884710021e241f642f39576244c50a429781b20a5a15bc835056e1d841d6855f0afe43f40c785931562282c5a184c7130a15c41794309849602aca4d42f385e620f432287a70f9a1a7c2a7840a856f063c15b827916910ade0c78b4901b2063c87e875506123a5c34e88c30b2e27ea15ac3c90f750a5e14b8a0a83fb1e9c3cb41d19c76464443d418f881a20340fe81770632063c12d8a0703a22cbc2af82b709622c020c7c1fd0096017c378875907fa157c1d6889d0d4e07447dd883d107e44343d187290e561a8c32284d3031e3a9c063811909ee2c2457f859301b22044a4780cf0569063e5508aa9031e2aba353c6f105e10ff6025805f0de228540e88abb161e134c753834d0106167408c91cc85e343f44f841fda1fa07f215ac48d1d6907f69dc8a6327720c6443282b507660f5c4428737106a15fc2698a6514aa085c2cd86470c9220f43d3910d0eb24e843c08aeb22422a841fe80b50166047435389b714ce07f41784885a772277a432d3b914e520de1eb8759276d0c2616283089043040c4f246b383961acca05476da68220da20ac76d0829204671e948e8fff033c58d47dd87560b540f38bcf29ce1f7218dc33f06351f763ee94d08b2f15842bf84c70b2e20f43d3865111111fd60ae92e08fdb14dc25b47e9863229921bad10d0f4e0ebca4f81b70c8a02c498941cd874e07342b083748fc30eac41e8cd1108d) (ReplayFast.packedGroup 6 0x1f620a3c009161904ae004828882171df4172410380122d9207dc0091659032e5d48553173d02760048b6280bb002458f404b8012284a01acb470013002401a83df028d00d601a800901f6017201ac05d035a00242c98dcf006a1024201403580ba06b400480350396285c0258a110afe02742b0866311ee224488691210d46243489380cb1412040c3cf8d590952283a081c00900ba06b401a81cb142e012c50886c515f5032e004805d039606b42b08035142e243489385931b9e0db404e88f71122443489086a3293e19141d9930126e2040c507882f0f3e445c06582c902620c0c3e081ab0cd5040e2c9870b02660c243e0409d80ba027400480fb835a380a04ec05d013a00240d685931b9e17a4357879e813b0274204805d001206b48f8409d80ba02740d680090bd2100c01a80090396285c0258a11035a23dc44987e3076e282457d86d306350276004805d039629245148009006a01740d684650396012c508856111ee2244411820322822914351812b226d017602e90fd1c06002202ec05d013a43f42048009080600d44f88abd0e42012c02f855f06b5032e16483b326e20d8498092fd033a068c33581610b950276004859321fa207c4fd405d80ba43f42f4800880bb203417880090b2643f440f400981f61c8404e80090206055c27590fd0b26012c1dc80350eca042c02e862f05a2073202ec0090206055c275805d01f6157c04e88351416032c599410b8012040c0ab84eb21fa017407d855f106a15fc55889f107520f2207dc09d0012040c0ab84eb21fa20d42bf805d25322cf45a483cf05e501760ab80090492040c27583b9006a164c02e876519c2338c463409d8726027439080090206055c2758593106a15fc01a876519c2338c8988a1716961304489409d80124a6412d405d8e32124c0f74009821600240fe80fb031a017404e82d1164d017600480fb031a20d42bf805d013a28cc18e84bf099a080451a418d8012027487e89f704fa2b3a07dc09d04ed002604e8b2f00ba52dc004805d013a03ec0c6820305a22eea0c6c09d00ba080c51c40fb806a080c5e4400980ba027487e8ad3296e43f401a809d15aa2b3c1e589f709a601742ce81d5062a20ec420833b0746442443088350d0a2b048ec80090c8a18b43d0405d8216063c0fe810b031e1c8407d8583013a06940e3805d10420964541405d831e042c2af80fb0b06166441e87a7075e0174575910d224202740d284ed288618e42ef883b221220d460884c703a206340d286a50b06071c2af872105a226041b28545077a1b3c3a7835283a3042c0c780fb0b06027418e8a32834b28dc1688bb4831f02740c7880d165d063e07d810b0ac202740c783a7072e0b4451c418f813a2c9a0c6cbaf05a228c2085c09d21fa2ab207dc09d21fa00d42c98a3b13222f1456a818f09a603ec5e488350afe22c426c821703fa20cc41d883d0c92191c5de87650d461a9441587a703aa51ac575833b016a02cc08f843124d2144207dd0fd031e027401a8ad5178a28ec41a857f1162136441e87a71046450432b86a309e2105c07d880d177903ee0d2891328d60df405892ff090a45c2065c3cf0da61e6a004c3c10ae61a7435e91d903a6193403192f90e1e0024065409d81f6042c0e8809d031a160c0f285610b3220f43d384e5041607f42c185610b3220ec8848a8f182220d2105c5830ac2166441e87a709ca20ec8848035041650bc37684071069082e54c8a8f067a1bb20f2c835021607440c684610abe160c2cc883b221243f4133418d81f6042c0e8809d041606340fe81e4831b027487e803514be2b745008afd06820eb441a855f006a43f47dd8155107a20fc20a910d0f462bbc3948ce50319082e07d810b03a202741058279106a00d437888b115220c6454d42798ac200d45fa8aa711422f7a105d0fd055a00d452f8afd15d20d2c2af8278813b00d441a804b041622c441d910905ae20d410588b10ac220f43d394d1221a0a5c41a820b116220ec884809d1822194c1688bd0813b082c41a88b1107644240258035013a0b5e0fe839a813b082c2b08835116220f43d394d1108e2004886809d052f50bc47991210d460b5c3ee8f48813b00d45fa809d17bd082e41a857f21fa082c230855f0b3220ec884826798222aba105c8350afe43f40ab803515ba2bf42af85991076211c8848801013a102435041fd82ae20d416083b3076a22c20f2c035154e294c26485ae83a307441b1915102ad074608580350e7d042e07d832b040503ee87e8157006a07f457a80fb03a2160c2cc883b107a211c88487a71002099c1d588350d3e502c60880b103ca0174a1786450bae042c5e640fba1fa07f457a815703a2160c2cc883d108e1e9c40082670756139434f94d1016203ec105805d285e19142eb810b10b103ee87e81fd15ea07442c18599107a1e9c133940b07560a5c1e683cb01f61f841a48b96879b43f40fe8af503a2160c2cc883d0f4e099ca058bed285e0d941dec0350b261d94847426783fa43f457a81d10b06166441e910d080107460fe90fd006a20c41338835077a15fc0e8873907fa2fea1dec26702ae00d441a82c10766074445883b517f5099e87e803515ee2bf43b0883483fb20d413381fd074a0f2c87e839729ae0c5618a8918872f055c12483cb0b06478415593cc8657)) (q (ReplayFast.packedGroup 6 0xfd625d803482730f4c25d80fd02720fd2072d25309b603921fac403009504be7a68f61025e3eaa1e9c75729d90f4635a85b5282e017a1dac4db0dde494c0af872687571b7c27043939e72143c86f41cb83963c421bfc1af13b90dd626a80ea86e70ecc9b840cf819e2bfa1b8c58b086d021604280c086cf131406043478ad648ea03dc62700f6162c8c441f7a43e07dc50543458cc21994517417d88864dcc0d09172819b0dc40be80cc867f3cf40bf8e50865f424c83f8681208909ce197833f04e506960d2848301810ca61a2832920810d16344867f210505f60be81831be10cfe344852e865f3dbc46c8f94865319f4824431d805e4d54178c48d10d10b8e21680c085c311b48e242d1838602bc07d42438b12090a044c089018103ae24080eb01810b2603c92f6854f4f4c0604297848a012a077c0ef009602bc19c87f30b5903be02580af284a03bc6e740fd806a03f41ef8dce850b15c42b383af0f4e44343e681b5293e153c45c4283a26a07ba139cf6b0cfa3dc2060c273224e3e943b180c084e72d041398b5327c60302139cb070576449c87e8cf1156509163aa812a84870d141e583a9127e07141d5421d8b1625ba100c201143d0836106834f069a0bc2106c29706960b420fbc1c513e107d650789f11412281c29d8a1483d328f45228a4913f614ec51941e787ba4fb20e0c09b014601bc23d40fd815e012a077c0ef0b5901861c0806101de051c07e811b03ce0e4c1fb82c1061203ec081833f1d46198c0e041e784d603f4184805d028e012c03080ef01fa046c15e81f702060ed433193cb1ee103f61c08759009603bc43980d908160d1c47140ef828e012c1d9836d106e454415e820d0702012c1b6915100ba0ecc41b810307a20af403083d30f0a1ad42c392ed1122224c44a87db0f921f5c43080ef0662017433182bd044e119a077c2bd00ba03ec077862d224e102c315866320ba0a14122837306fe07d410e81e905c60b8435181190e1e06740d1815d06524eac00940ef8cc60af4348868d09a203bc07e8645224e41741428243048a07d40f38273017e03143e0815d065d0186030804b09d60e043ac8147057a083602e830908161d04081406180c20d9c0b085cf00da068208dc759070101861c080610eb2040a030c4eb00ba317487e804b015e13ac1b383810766224444a910d0fae218408d875f00c20834141838d07ea051c02e830902060abc0fb8663054e0a1437a830501de400c08c868f03a6027439183748507012c2758061041a0e04057811b112a21843eb8891221a0d9c1d9910505560e4c18e82c90dea445c0a38309020607dc33182850506032407782450d2207a412587710352203a164c39305560e043af90fd009602bc08d8367054f051c184810303ee198c14280ef0d22074c04e862b054e4482030c3810096046c44a87d709d60d9c1d983d326020aac1c981030cc60b2403081f508cf102c14242c9859247d437586e10dea018c1018845222e322a232c05d18ba040a1dac0fb067e0db47fd43ab8f5a20749b783b501421a5431b86d10be50a2614482f1074e09f2144c3a507560a22205c0cf00b9100e91180ae81d703ac201840b1c89094614f8251054511864c68947044225aa117c22f08c23f1c11c8ff488c308cc1159068845f411c848822f1fa904be308812e886f4abc2d441fd838a07f2219c3a703921da42334415a102105484a86832125105684084150cfa424220ac6792101103631f84a28817114c72644079fce5334a5d8e1e8807117c28a426384c60e821fed0bd250a436a0c0c1810e963e7a0c0c74b2112060479e43f98a7e4c7a1f8d01b205e143c79143efa11a14b483a43e987064a321f2c68310250f36386840f0e250f0e1f883c287933df44248f1087871d6c702817b1e210f062db9188877f150496e43bd8fca48ea1dbc4412736187c25743b58796239a1d6c58d0bcd0e8e3698258872f0aec3d542a185920a849ec4393858201721c0c12b00950df64338549109503360668f2c86f34084792850f207509b68cd8578844752146138c0904463032135c40900960df407d831906f209ac0e9915104da203404e426d8676048c12482c10766159ca3d8e9f07020c54351864506c609b418482c70fb909ae025837d04920b041d980c71d4e328c135437d815e13ac1bcd0fd0b590d860d68dcf009602bca3d80fa86b727243fc435388ee011c214412f86261a5443686db000221dc3e3812e8013002468f434780122eb21a0c0091a290cae00494be815f0024057431d80122f7218dc0091a810c660048a70862b00245ab430980122cea181c009152d0bce0048a8485e300245dc42e580122a9216bc00914f50b460048b78852f00245c4428980122b9213ec00915a109e67e88277a10a0874806406980d234f2133ca17157a07245a5425b879624b212cc5850e8a224c44a87770ef21fb428842178b16196a105c39d0549080e38e871f004908067308347147907f61d392a3131d07961ee936883ab00245ae8b6525da2c7a0e9c0091571074639991271f4907361bc870e8397240c7d141c7919211bc81e41b980120f0a0d2c8ff034a432422d90a4834b117c71740c180122d3a05dc0c1077e0fbc0dc80bb0fc9063e94985070a8e125c2d3418d912222648868801105e1b5c51141578dc2) (ReplayFast.packedGroup 6 0x15940cc4361a40a00b2103d0d9217610dc72741db9c9e0736853845321b1071672790a7080642ea07ec44f214d01768d286fb0a45009e0e2834f004d0056870839321a1002601a8297013a012c15f80fd002a1b9c1cb81d30ace012c0e483a706ca002402e80fb07d63f1421987f90d4604640d181cd03b500561cb83650dce081c14b83db03a6012c07e8dcf013a0afc07d83610ae2051c1a4838307da00543e087f90ee202b405585e103b50e5e01a8297063203f40e9809d0ace03ec1cb81468247048c1684445a1fa074a13ec2d104f90e0e7bd804a8607414482a84031c6507fe1718451216d053e18c8763029d07c623088090efd053e2228a750b12053c9c18673058a03643308ec4829f43f40a7841914ea29a45398661075229d41e587431122226440081ff26de0aac1818383057e0cec0f889dc88af123427d444b94ea11169f18318883343f4a55438393ca0afc5414303857e012c4f783cb276a223c4f6947521fa2772179ce2d0806413a172d05f209e0fd482942d7870649da122d299111e012c17982d7025609143af82e510520c0a200c6ff03950e561ca90ce87cb3a0c2878eae86b30d6405143d78e0e03aa12dcaa91622096c58743c79d5a3abc1fa8eb6877b0b8c2da435986b20c021d9c11d27bd0e8e73c839b9ce20fd47394359a82a018415cc2bf006904ee09d8ab48567437c1fa90aa815302a415982b916dd0cae17c814c862b19845c54309855e01441ac4301857e0af458242f585c6391206ec74701b90b7e9eb92c4856b162c43442b180360c5c4054283801a10a20fac45503e9090610c9034847f0b8c1d141f58112396a0e0c1c10349009e0448026833343f45078b09047e2d0c15c8ab503f20a0c0cc8b5b03ea0fb43fe87cb10c2132c3bd80c9056a09241ee82b108aa1a443b78240856314ac18a4283961208fc5a18ab503322d6c18a8a0f0a56021a11fc23f166e0c543b18aa084e31154198423f96120c543b18a0f07660af406b8455047e50641e283d706622d6a11fca0f161229b4041830d08aa028c20c8e5d05824de417a8b1a83eb0c541a1863d166d06661d381992556283a0ccc3df03f105e61ec828282e7263c0e28d3482d719d442982e882c714a423783bc823b0db4050c16b023a02840cb836502f2011c0b184290ad616ec2db93fd088a04a437982b082c704740508197033205cc968816303961bf41384179814206640fa811d21fa02840cc81791f4906a63f2937c82f31c0c3ab88cd156a2d0c584817916b505ae0508199023a0b7c7d28703032e08fc2da86fd039611ac283836525061d5c0b582ab1da23e847c3830109de2c220b5c199032e028487e811d05be025c1b2836b047e16d40d4833b07da1fe488687f7221213544cb816b0dfa1d740e5839b08023e6c97b83e5293d06a61b28b33132e14ac37e88031695004e0d581a900250b7e05082df08f24b5a16fc11d0142065c38386ff05be16a43f292cf05610b7e2c594d30563072c2da42af9f363e341fa8f86855b14fc3f293770c0509c637c8734847f08fc2c5812901e211bc1fc423f8b1616ac2d4846f24f507d62b481f483f304ec50741298b1604a20fac5030a0e151c38185a8831f1aac50a41298a4a14fc9fc937c824b0ee413840678b160fe403383bc823b028487e8199031e047419d836506d604a208ec18f023a02842b590fd032e066419d93fd06ca0dac0fa89ad02e604920fad13f0b6a4b441718e7301c23aba0c7c0a10ad643f419d8a0b13e2280c1d3876727fa099a09dc1c916850476050856b21fa066419d93fd06ca0dac08e888f027616a42d58547092e140c092413b867615ac9fe8703031e0492094c56b27fa13544cb816b0eba0496133812515622ab455482ad0ecd04960e48b4316922ccc29d8b26823b0dac1b290fd0142066419d811d09aa265c0b5875d03e90476050836b06ca15ac02090fd032e066419d809f00de223c08e85a90b56151c24b850303e9047638386fd27f216d41978455140504067c28a1f056228a2054cba3148a0abc5c340a186ca0db401a90fd0612012c1ef881f065602bc14481d3009602bc07d81470676012c09d87fd0f961e4c3fb83c70572065c0cc807d058e19a4050812b0e0e1c0c37e8fa3024a0c5c08e8c9b01661fbc0548100824b066419d807d047e3e8416f8ed0823b076418b81f91d8e3c5478985b10d2a176443586ac81430b1c09d87fd0f961fe488687a70fee0f1c15c871501422bac3c088f30fde18ec094811d0166049411f441b8896106a060c4630181020604080c088ab18b4060445388ba0302043c0870181114626180c0889f116c060444d88b2030203fc07f018110de22b80c0885f1154060440b88a60302201c45101810fd622780c087a7113406043b7885e03021c9c45f01810cbe1c990b886530ca4197433f867e3e7a1aec139076d0a861ae82a085c3186417041138a3a044a1a9c5ef06a50ce62b387cc83c3080c0f0416b87f24e020b1c5b5296e017a09cc3d30272163c25d86e5009609141fa840b24a6136c15f8163067215c487e89510d46100c20584db0ae204e4372858f24a6058c87e895102d635d2201c0090805058e0b1840a885b12f429a84b88817012c12284bb21fa0d8604e81d306c20c5209cc3d3097604e498380fc880702740e985671f89)))) (q (q (q (ReplayFast.packedGroup 6 0x10c02081bb155100de08e8043008206ec04c8045006e0c2485c839b02373be47ef81af017708cc55440a5813e11bc23c8147217200dc84e8177023a064c83a809f0bb63be401e80a52036182411380bb094e3f7c174885510ae201c3f5841b09de42fc99682d506aa0c4c86186f5218102ee2ed811a814b064c04f8165023a41d477c85db0026465c3a48df91a1a079c30085b7217a02947ef8233023647ba052c11d006e41d46c48f8d014a07cc05d9151077206b411c85110e1e414c34d91a0828f00dc04f847908de04740ce81c726b60b440a3816b20e9051e0a3809e85a30b4484f85e521890b462ed85d9214105ae80d90b90c12089c79a816b24e9071e04f846f08f20b4485c846f023a051c0e3907504662c0c2b5c6071e690b462378fde828f071c32f40a586060b441c084db014a10d48c68147013d00de1818037070202949884037806e12641a3403786a61504023811d006e3f847e7856b100a005c04f873100da3c6c7db822726c500de01b8541023a41d201bc3530a82011c0bb90b90ade3be40c985351e6a0fe423a9311092e447c0368e73217e00dc80d456f808e047408c91ad0ad711d41a344a9817e12a22a0c04700de2932292c1690aaa234206ec3030a9e1504a1d863f0a4a037413e45698df614a200bc00f002e027a2b0c3f521c1157e12981ab22850c4626d918c806f00dc18886c08abb0c4c1aa45558bda07ec3864553a0a6415c1e9904e889b1134851909d08164292226c44d21660fd4864444d87a6113485c40ad845608e47f44009815a0022254c4a9001107960f280088927124c0044551a5b2002222dc45b00110f6e1ed8008855b0ab40044129825200222a2ce250011058e0b18008835306a400445358c06002215ac2b500110eb61d6800880f701ec00440d781ae00221bac3750011085e10b800880cf019c00445318fbe0022297d2f3001114b630980088a57199c004437186e2002210ec21d00110d761ae80088a47252c0044515911e00221bec37d00110d1e1a3800887f30fe400443bf877e0022288c9ad00111426a1580088a0f14ac00444af895e0022281d21b001113de9e3800889e3229400444ed8cb60022275c5c500111396515800889c325cc00444df8c7a002226bc96100111356438800889a724d400444c7932e0022261c795001112aea6d8008807300e400444999786002223fd4df0011119ea0c800888cb48ec0044445a6ea0022218d175001110369be800887d7497c00441bb837600221cfd28b00110e0692280088697212c0044341a46e002218dd22d00110c668eb8008862b460400443038b160022168c56900110ae62c68008856f135400442a78eba0022150c75700110a5e2d58008851316a400442858b4e002213ec5a5001109b62d1800884d7168400442538ad6002211bd04f08a638b20f3c1e7001108c600486210ad61814206802484430884340868921b5088673b8221204a43544278e4a844319fc86640e58012162c47086fb01c9087e330844a841f00242b5861504d908363b1800883fb1a5c00441d58b6e10a20e9c2bb057e280a0dcd3fd001106167ce81851c9d06b655483150323072450141838012152c1cf85550aa2150c2e9407580ea1562034c069243904ae03792f682470cbc3448394823f0e5486886fd01fd040e23f82a681f7060c129404b8d620026004804a81df1c1c06640af81de3f0c057856e81df226c11b875081a7034c1818e57215a088423340d38e0e083c179821f046e08842019008815f08641188e1881072f3c3a681a480c312ac256904922463a9201ad28313e90026041831900c200d409583df001202ba04ec6a5023e16142188513056e1442004c0ef057e0f7c06980fb074a002488081028107027401a809d0702020c057c0090ec9020e0dc80af013a0644a4c87fb0f461fe43d38083070250840e981230012130c0d692bb191d06461a580fa810702740dc80af041a02740dc80830f461feca4c8034810704640dc8083032106b60428190823746ac174409d87021d7c0d681b9015e43f408d827d03a6027424c87a5221209ac0ea41b9838611120d6c177035a16b40e982d102720e040dc875f013a12643d2910904d611920dcc1ad03a60b4409c81b9006a0d0415f834b03fa52040cc41ad835a1112129c4c71bed051e0c98f7e8107020c0a3407580ea467a0c5c74b067d060e0c58f7d03063c42004d0fd00960ae402580d3015e0a2400481d3052e00d418d83eb0ff21e9c88680fb2816066404e8aeb224204643518253050902b605680ab2301061e1dc817905421c7c0c3413ba1fa04ea268d37125aa137a267c661218d133687094d32185132617190c2898f212471c44c585c642e2261c199281603ea25ec2e320a506e609c81b889774ed4330888c8403398410044b98b861102258c48d00a213ec990410185760402091c12303a512a62b592ac83cb185431a9287251607ec0f2400b8f22002a249c34725a1120e85390d907ea42ea240c3e301da282a233d01b08063882231ce051f0e100c7c64461a43a467c25242b18c220ac222fd0a31c92100c85942f385e6414a22ec519273507e60fc8ab488b7168c44f41e5921207946d64459881e0392219c079245e03421f6c45127e10f6e3ae8d4a872f49541c1d39b25864dcc8a741b7836e) (ReplayFast.packedGroup 6 0x34a6983030c324d2400584171b6a09b4380817b0102083415a855901ce43f411d806501de3b4c01189ea81cf01fc30c86fb21ce1c1c84394d30e020c2c75c850d24aa0b8470a812f01ce393a072c41701fa393a03fc0bb29a5002e00590d900fe002c0728db529a6468c0069321056a12341c0407f801642bc30c93491e66534c286807f24aa406412980e51b6a05ec28c90e70c6a17c46218fdd0d2a086c158417b86060eac244943b03f60092072cdc91af217bc0f1408183421bfc38381a880ff002c7218e590bde30ac6da94d32346003421482b5091a0392005c00b1c9d0166129848d08b9002e0e68059010a01fc04083932196002c92a9029060614341c990cb1b6e02246da8253091a156428c851b21ce3cec158817b0d2a3bfc96990e48017220c814860926e6022c9618f3b092e3ae48718e7b0502029c0054059872618ac8658059110623f4441902926e64e6c0458f3b21ce125c75c801b06c239ea02cc393219636dc6da8303063a3fac11a82f124aa40a424b8e7b060614346db8db504a612342ac85190a36439c79d831700361f0c3e2879d066e01640168eff1d7201440ea830a8507110c22085b705050dce2218441003249b20e6c62b03990ace15990c086e33e6c2058f9286b30e9c9b7425187b20942184c2e31d6108ee26d94c0843b434472b842f21850816244866c83b31a541584153a4c21bfc383821c8017002c0a98204801707640054237857612ea0ffce5721c2114c85641f7894e41d20cac23720bd06465548191160905d67028f9b08a63e1a0a3cf9b1c0a10dc7c640bd88be02f472083d31c8901960fb94aa802f051c12980cf0c36185430b85c10b6e170c25782c321fa07fc1b882890b6a151c15681cb002e118c007823b032a1c149494017802e047488581750c1e0192156c16b05c6431a0ffc0cf21fa0b0c30a8617095e051c0ff85b509aa0174007827f88c605ac112d0bd2152100c72841ff8e0e185430b84af028e12fc067861b0c560b8c0ff827f03963d647bc8219044a3d1c700806b200109fe87e86150c2e12bc0b590bc83ff43f41558f8d04ce12ec5824147819e185430b84af0c2e0fe40fe85b521fa1854090816b03fd04862288f92819f09fc18d836d041a048430b837109ae051c30d913f101a4e0c1b9805f02ea06749ad80ce82eb01ac0ba809e819f0f941f789b90f1e1b4c1bc8219019e287213fc20d0c2e0dc426b81470c36083418d836d0242068c9ad880d06e6017c2e88b110da62c0a11dc3cd032f4b4c0d1400f8492125c30d8615092a4c849aa800f001a0fa46cc416b8cc2099a0a3c6172182051c72a8197080642ac24b8e7d04760b8c0b5423b8c2e430420190ab092e39f46e0861521d6186c817830309aa0c7424a93211fe2439c007800d0436178c25a87b124b23af20b5c16b1421051e30b861b205e08ec0a385290dc5051e051811d211a064c7d183b31e0646b473e81af008a3fc410c81468477185c17190c0832f114430b90ce82d703cc7d1415f81e60dfa05ec45f085e113c84e405d806e10ac181825309da017426d84350a8a135400182d080bb02ec10690fd00ba00dc21580bb27f20674021811902d614a437d82af0a6a153c03382ad02721444001830302ee13f416a86fb0d9612fc0fc82670cc2454c44a8861017a1914a37868b07ea42a205ed15311221e9c25f842b197e02c497883c7017a2d242b188ef156102f60e983b722b20fd422a841b272e3cbc80b8d6f07c21ef413f87e680bb0d1c18180bd01760c2409c826708a207e40cb816b006e10ac277805d04761bec45d864514160fb43308a0b07c64ed420d885c80bb0d6405d80bd060613bc09c826700d620141bb8645197e01740af437787da4d4c599423b82d602ec05e8309060607e42778197032600dc21594a90a22000c0af82ab06ee22ec38794bd047646b21bbc03708560c0ca5486e905a21f4498d415f81760c0c277826d08a2065c0af806b006e10aca548511002e442c01083c7008a12d428e86e90dea1f442ff84a509120dda28ec139060622ec38786450d461a3c42f910d0e4a2d241f68b6689df064c1d944a7a10a106e1fa9070817b057c0358193017a06ea184c037085605ac157819305531c04466819882d7047413b8253060611942468003104e011c88f842927aa0d4c0b582d1033a005c0108f8b00da04e48af82a921fa357a154d355298e364415482c306f50b4618187310a3a157a0b5c04702d509de1298303038f083414441ad9fda42243058f0082d70d4c88f870e8177094c20640a5877e14ba01bc0a5006e0d1a052c11d060601ac037809700da14d4402853f051202942b490b8814b41d480d856b044e2c0a01bc11d014a026402080450086201401b8ef31fa206ec05d9075250618ac7be8e6f04ee06bc4f980e1227e3aa205dd085250a41d201bc11d014a010c0ce804103760264402804502ee00dc9418521250a05ac0d680bb038e409c10c8ac30626437a11cc20d0e21071e7cd81af1cf102ee16c823323de1edc3f580bb038e3d742ae8fa2838f08cc0c8860a835b06b41198f030b2a3b9a0d6cf091dd20c4c10c8b0282d706ec7348edd1f7205ac0d78f4882d73fa47f8822706262b0a01bc0451fbe010c77c8f8d013201044028037007605ac0a381af1ce505ae10c901a828f)) (q (ReplayFast.packedGroup 6 0x36c22a8a81006a16d47cd86ff06ae072a01ac05503420d9404080350251047e08f818d042e01540d08365005216d40ce870703120a5a0cec9f525063d240e58f9b046a1bf4704418d8a4601540cd813f03420dac9a783fb277a457c4ec411f80aa06841b2836b033643f46af82b7023d0626236840082c74d3c9ad824d07f5047e14b80830426286206dc05503420dac0cd817508c61c1c382808110fa43f423f8d5e80fb01f4060c2a11f4901f602a81a100cf00a419d8365160a130450194990fee44249e08b1080ab019c04c80ef00520a8402a8479261a1bec0b185b5072a01a623c83bf01324c3423b820f062a4bc406d405581de0a841538067023a067408c8013012e00a403486cb0dea017427682b70b6a43f42a3857d231613cc9a38055030a099c0c881f90e7a22443d3910d00fa132c5058a15079606341d485630e56191427280b1036e27dc05f813c80fb432403e811f179e04f4254825f080901f64728625115e3f9c07b82330522420a02ac06700ba00a42da82b700aa3e4a034c06702c604740ce80290e1e4d6c2da90fd00fa11ac23783bf21fa0474014825309da01a418a849d00f60644132888680fb0fbc19781cb137208cc0c8406780ce10ac01b92d080cf017401485b501de0a84033862b0df6072c0c282e3073e0ff2033c05d21fa00a42da8067039607141974067823a067407782a100ce0174136826b097e000c365818900fa3334246855908ae503a03ec41700ba43f401485b5097e01f413382e322a6224c40a81c501810626365811d054243f401485b503ee0abc0c2826705c6454c44a8779085a12040e2915880cf03bc03386fb02421132033c02900ce073c2da40ef852e0adc01480ef25a2060626485b482634a1c15640ef806e103421585cc805300a418d40cf84a60a12014c80d056e033c9dc802922be09dc0c492d1081203bc3a5820d0262431a077c189019e04742fc820d0e2500a601482770312033c96893b9030206b489f82a9078e4e5c0fd861d01de0f5435b41ad8312011c2148497091a0b441f580cf27720b040c4913f023a0f7c0bb8673041a03bc38984ff04721d2c0d642398ce61d2c76041338ce61d2c7584029819e094c0c482772772047489f820d24060a2446982390a8e197421a813309a201ac0c98029231a125c9654239871e0e1c23341fb8312047411c40cf8312047413b92cf03f6033ca3042a9878e0abc07083a28303060412983ac83030fac0c082c10689060620481810ce6083413b81891422131c06c878f25a20c220c0c2770ce608340c48a11098e4b440c0418986da083406b82a904ee0622168c25326aa030c2f042a9855208341b683eb0aaa035c00b863485530aa4236831a8553186413b84470db10a061818311084e09fa0a0c54303061192061c0c3028109fe16883b482831f4c0a0836b01e907ee2f681fb041a1c32121c08501120d7c5128a1f115627cc5138243143909ee032817484e70bd42da423b860208ea127c5c311020eaa11dc19528a20bca0edc25303b61034103c1e50272078c106870721fa09fc92a82e103bd076e0f18207098604e412984bf055610340ed8103054e083487e823b0676091c1b5836503f2099c22a84bb164e2d24599853b1561091e87e8064847723ac0324207840e040c0ff925502ea08343818e1326b603440d18418840f1c143808525269207420f1c05d0145076e15781750856075601b80a2821b09540868daa812b025480b419784a6385a0c4c7110e264e6c0cb81028263158485640f58346011c8d640cb86e23e32054c6930509018e0d2844d085600da02ac50d097e0a5c03180690152015407a81ca81530a5c2868069023a0c6c28183bf07f20c54297847b25e2494413482650aa21c0401d82a304f6072ca7281931f3e0c1c46683b1068a02a40658b9c80d30efc238846b02560c54297826504e5018e25f84ed0132047404b850d077e018c238846b00f613cc18a833500d205743b84063897e0a5c1fc8063032606248c682a908f5018e276811d012e143425f829703963df42a884f30dea3e6c210841f1f42018c5e78f4905b608cc2658a1a80c7072c14b8551033a04c403140f588ee11d47cd85031d3a19f47cf4055832604740358055054211ac23b8421083e13b42a581890af604448ea81d5179e03d47cf8673225e0a542bb41d585420a9c0ea870f01ea3e7c8b082470d9103d633e80f51f1d07568cb81670996280a0c4c4ed083e108408e806b08ee0574031c54b008e1dc415082a701b248741ec84e502f2193c031870f0d9206248b0924904e5048609081cd852e0fe4129846509261ad40e6855106a61c04949850b039f11441ca41cd852e083412984650d6a124c87e82e308a242d40e2c4550321061687e816a82ab05543388aaf098220740cc418185c6133a0bdc6730301057e58281cf14c104be6108db108a635c2087c4890916009421f802081fb0c0c22c40ef8f1e19cc106890081cf0c0c13e40e58d6e0b0a03fc9e714ea27b412789e88017002c103807f0016071203fc4971c9e002c85d8e7b01ca3bfc03f80e70e0e06ec0c28f9d0346057a073c253051101fe005807f217503966db8db5096201fe129830305c60f42011c051021e21e4a60400b8046002c20b81da8047002c01180e52195008e03f80032346) (ReplayFast.packedGroup 6 0x377c6f480e11c0d00d607582b708aa00a487e82c3051a0a440818495091a094c019803504d600dc3a9919703361aec22b84fc806f115401490fd055603ac25f89d90976099a01ac029081a13ac2da82ad1f5100ce0148a0a803b00d415b801d014200cc01b80690a820374313841f10fe384c87e80290a0627d41b2836b00ad037601a8069084200cc15b8128814300d4034842100660adc0948035056e0c6c0198253037e00d4019803700d21504313801d014101a601a8033056e0efc18a403788d219ec18a4033806a00cc01b86190fa2048201bc033003a00d415b842b00d201bc431811d006e4a8444382650d2613b2034c03300d200d2019c541003a00d42348253056e031405f8421092200cc9508c58814301944fa40578312099a019c303272210ec10188ac803b037408b825d006a028402b8bcf15021504019836906d63a9c00e411781ba00d421082b7025210e421e81168253094c01287d10ded045e06e80350142015c5e7854100664bdc1b582b709ca2a047538bcf05ce108c12f81170496036446a801d80ca007208bc02106be05bc15b83f9022d037601a80a100ae0adc06e843d034a04744214121856e029206ec035056e01d412980250bee02a203ac25300e9028615b82530c3211a42f8802500eb12242cf82690a61015e02b8035056e10ac06e806f08d6210c01b92a1025601d405081010546002406a40dd806a0adc0d28033059601fe12e825f09c9015e02b803480eb097c12e834080af00a415b84c709da153403d814f00ae069416580d1179e0bac335405780de210a01ad25500fe037493580350052015c165807506320484221844126e6053c00685b703e6097434c817a824309dc01a410b84a6071a03ac03500fe495406e926b00ae0b2c12983ad058219ca02bc03501ba01fc129805707ee01d400693570e1210349cd41098c86009203ac3f704a610342214057806a00a406e926b00fe49544658057093e1b7416286730e9607d202bd25526ce235406c403581ba01fc02b803524aa49ac16581a504ba076c221939b08824dcc006870f0b6e07cc9ad81a1266209ea01ac0dd24d600bc03f8057034a042c0ed8109025e094c116827b00ea013c01a410ba4d6110c220800d0b6e07cc1fd8ea706d609ea03ac30300f2146c03a885082130b0c080819481bb01fc92a80dd25a2316206ec07f00ae078c06e81db0349037603f9255064d01fe02b94d300fe0c0c1298207051101fe02b94510149015e1ab810900fe187c02b810b024204a412984a3256a01e406e92c282531504001849124aa28b4961830304a60fe42ac4121a6aa0974212410ba56a003496183030a8249540858499063a0c949ab8a810955042e7a0848d256a0034961854124aa28b415a84290272457a03fc54124aa3164085848d021200bc24c85fd00a62f3c32180250c4601fc18182b50dde49ca03fc54100fe00a40a78089021f1154726407fa6e6022c24b81430556150492a82c301ca0e0c0f38391078a01fc13580c300ca3e9203fc49504a60f4424b81430d8e123427d819b0786019453a827100fd042e084810b021e0974272410f8a82495462c410b8a82495412f8451080d04262a0925502161254084410b86f6042c2dc92c30c3e04e4336410ba56a003400c92c3060649542a081f10852043c111886880af17d402b4109a64e042482f40bd88fa02f2084ce2d0726415a034c2b70349018e07884bf00d2042c084800d0132018c22182e48217011c084c11d01b646b487e8029021206447b64109802603c425f80690142015403580f1023a01a482f904307fe08cc7e1867d115e188483140f1823a01a401480f10026025c04c905700aa060c0858f6d20be43f4090815d03220ffc119832d1f861074387810905f64cb2090d0fd00d23db408e802902420ffc0c841219eda015407880970052465c6868df903ce0614831410b823a410a078c05d25a200a425e85b480d300a4034805d0b6901a6034850d259e12f2034c47900d2415a071c477024101a6034847708a101a607184ed057201a2071c4bf0aa6017496740a1834a11ec014842b006e028495083fe81b7064c02a4083840a128a040c281027e0c0c13f404f80aa02040d0819b060604a4464836b2506020c07884e309b605340278c588107050402a82970a5a06a402c81fe8103115404080550342066c06d852301c61bf437c808281c700a42da805503360684197888318b223ec1fd4083800600a42da8365052e14b40b187090b7e038c0ff832300b20a44156408180aa068401487070e0a02042da80db0106148c23f83570261020e06d80550342020c3838705052e11cc23f408380aa06840cd836b02160adc041410b80aa036c0c781a106ca042c941818c831f12fc049418d856e101a08fcaf3276a2cca085c0db00aa012a06dc05503420d941b5833b0336357c06d810b023e0dd40148d5f2506462c97b84af04ce0adc0c4c297080e0a9c26581e90ece0ea450a411f87f6013c1e087a8821700a42da80550336068437f934f0c622afc8c489b907e2086c20840db86d6357c01481f90b6a04641b2833b01b61bfc9a7887d1372104410d8ca107e1036e22a84d90052393404389f1141615945048a07058e036c351810b09e9036e86e9141031d01f603e803580aa00a40d0819b023e))) (q (q (ReplayFast.packedGroup 6 0xe9c0138a5101fa09ca026c005005600dc315800f002200ec0f28e50808f27a411b844a807702244f4844b08a208da01ac1e5081e12bc728821d0e0e087c71c834f0cc2292a007c0870056004400e8273010e004401b840f003a00ec15e8035003a004401b840f09aa00ac02385ef0c6a38b400782c2808f004400e81db05e500ee015801104a6119424a81db047500d601a80bc806f115401d8087003a0014008802b21fa03ac0818495092e00dc2468c29008d00ee00e8005002200ac07584bf007627a415d84550976112a023cc271c8e0ad41de403b88aa00440448e4c806f040c075849918f20ee401b8087021d00de0a4832108aa3bf201ac4d503fa0134187402b81ae00140a780890022083472b40258022001412981a70aae023403286451802128c12e844880270adc008801d052208243218025084202f2008c005002200748ab803504a60a1428184d30e9623e2008c0050026028c01a8011005600dc02b84a0806f094c13280a8802300740098037000a00d405188c1261e01fc0084037800a00dc01a8346806f001400993d7258a00d401b85b50076007437e90fd008301940e5403b800a00d414b403787ee0a5a017c02f226a2f3a009c03b006e011c00e8005002600d4051930f0136216c21082a300d605c41a385b500a6010411e4053854616d4091804184a24a7a01dc037008e0014987885b093d00de00e8005002600d423d80050145004e01a802b002500d615b80a2805711dc05140138056004c01a82a30076186c1ec820a806b1fc4298854909da028a015c2530bd61a4c25087f110c601b41518633073e09f2009c171041d001600e800500120adc009847b00ea1e0a009c009056e001400e85fd00a62f3c1dc8041049600ac094806301d6036c04b8013107200d401b87730c3a0c1415181970a9214aa01bcbcf077200d4017912f005200dc14a91a10c5100d601482c30069018e00285fd001200ac15b8631025100ae00485070056002415b801d000a17f412e80290202018c0758673014900ae00282570bfa09740208bcf04a6002415b802f005200740bc8073267e3b0c9a082a501d605c4015806880e7001412e8009056e00a400e8073006e03aa039c3dd072200140178bcf02f2014c1298009056e00a400e8477005601a44da836b082501a603485b510de08f2034c56901cd0106004841f000a2f3c02985fd056e00bc00e91d501b207bc124804101d601cc03484a901aa44f404c825d01420a74052c6310211028687e836b033e0cac6028c09192e303204cc24904a6128c092855705260be4177912a80d3002415b8041003a03ac02bc6310fa101061298009056e0014014809725e2467c251825f006f018c015c301002f0aec5054009800a00740048d050056040c2f892c10c6a034c00b8102806b04040314009800a0024015cbcf01864d52004c005003a002401a802b020617c49608635002e0a8a01ac01d000a0794081802b808a047406d91ac801300a4161810100c60bca002c029003a0014015805d0b6a43f401a861b275e00240f2850905c600a485e816b1f1900260158005006a00ec036930b0c36036c15b809900121f443b886550fe900d60158005005200d40318101049200dc15b801308ee002415182d7053e083c1c6882480130024885403783ca44fc15140358056001400e8035056e00dc00b92c6806f0adc89f82b703ca00a406d80e507660fa201ac0e3014a09941df8530805700ac14b8005003a00ac05e85ef0df600d4211804b0a0e18c43c18707006e010402b839d0c864944118829b053243f464f80bf0e5a1db41094057805204dc0808da3047a16d2020c02905860a443214037800a007401580bd0bde00d43188203054e1c1c3c185070df6108c02590fd00520b4c0578c910586190c0948659052a497405880bf04aa1cb401b81fd0b6a0bf40d182670232047c265889114161e9c50a83a90ece06dc1a189f8806f04542738d9f0ee100d6002801d005602f42f786350c360a5c38381de8057001415b840f003a00ac87e81e5044a12bc014816b08c500ae15b85ef0c6a186c0ef82b70bde18d430d87070b8d001600e8005005603ac24b810280570014014801d0082017408e80db21fa015403583b3056e11ec00984ed0936140c2a592f11d3600ac03182c304c21dc408882490742468414a816701fe24140b5868304821052015c2ab01ee1a1c117401184f2015c01b4005803a00d408e80db21fa001427080110055015e11982271f7100ae01482b701fe059c272850304ce07e432286570996282c50a93b522aa13e2008c005003a0adc23d8421006a0474118801100c603dc194822b1fed0046002801d056e11ec21080350026025c460802900ba16d408e82c305160a34147877102523a6c312802b04660fbc6ae8010805700a402e85b5065e36cc008c11104c61392002c01d006a036c08e805d005201a422a805700da027c008802b008e0e8c0fb844d1dfa3fa405684bf05b2075c07882c322960a3c32183c7014e02dc3c3878d000a1ee40f684b30baa3cc401282090af5015e00e803501b6047407a805703ed01a600e803501b6047407a913f0551015e01b8233044e3edc1fa8fb4806f3fa410c9026806b00a407582b7020612541378c7907720e2c1c48c5905860a3c22a8035010e) (ReplayFast.packedGroup 6 0x9c00d830300f24dcc8c485c30b6e1b2415384c6803f14f42b68027003601ec00683030572052c00f922f23124bdc22180d50b8616dc36482a727fe45ac14b826508de0a8c0c54027a1fa006c03d800d060601940a4802304ea05bc10a807923920b249b9918905be16dc31880d103e61c2418f89f504d603940748a0280470c0c2a483c325a2023c237806f10c614c200dc2470032008c00d8247001a0c0c2da8027052e072c37e86fb247e2304075809b21fa45ca013c01b048e0c0c2da829703961bec06540238036091c18185b50046151c0e582970dea1bec9a380ca8037091c00c8027048e0a5c00d8701003a03aa00dc3030a8e4a4c61e8f93268e006c7024027a1fa0c0c13a800d23d6008c14b801d07ae0342011c2470031007618182de803710bc7c6401984d63e92008cf3f02fe395a006c303001a003e263818100160c0c28f94d30e21003620c800c800f03ac0e68006801b0a9c15c8a7514d229cc1d4815b2201002e007800b001a0044075400da1fa0044006800f0016051c1b58103179e00a40c8804f18b247042e18004801b0044005800f00320034005800f002208340818253092a103426483d08033002c00780110206006424b84308033002c0078011003a040c013830304d60602006c065028d002e015800f0146002c019800b0056003c051820d03fd002e0158023001608341b1801a80170d7419d8023003200ac016800b11064dcc2208443273616dc24b800d0852050c1b78385088900b625c80048017028c9b984412586110c2db800d0852000c005802f04d60cfc1e1816b199a115a015c023005243f41ae84410b8600140c880668033008c007833b0056006487e8029034a0d7422084430116170c2db800d000a10a4228819114063acc058849b07b6096c5824019801e00ac0d2802311060064225814f2586022c01686450936114475989e904424fc2016c45122310066015825309ee008c9b984430032003401a82a7041a00b487e814500ca090c70240358046003c01581a527364dcc38492d3005b114445f402ba5a2008e00780bb0dfa0d1c011836506d64a0c1368003041a10ac0ea830300560ed487e819102ea125c2468827005a066c35d814c804702ec1a386fd041a10ac0ea800f067600ac0118033848e05d2011d25504da000c106842b03aa0c0c0138497091a00bc011802d80f24ad401640238606149c2788023078500be22589e114ee295c2c4866102be0d62016c30300f2146c22d83910c1a0394048402b8606093c002400f8e0a00ac00787070c560b8c266402b8e0e02ea00dc16f00150056005846f052d002e00580ef0146002e005821d0036005472b401ba9a60c0c129827c8017000c79f802b03fe00bc6e28e5721c210dc861803321e6123424a849724aa002c73f90310452006c3df87c5234e0cdc2f1802d1fe63afc24c82b5011500ce72b8437218637140018058805f00ac0ff8f3f11d24b4c0ff80031b8a395c87890e1086e02248618495001619dc8768a8b258640c402c850d03b243ca015c02f0856074401988e9198a4b4c02893210a8a003c01586ff21e500ce01780bb006600ac20790f2806716d4014814e805f430ca698f3f0c3200bc2f68634805f1434017816921e500be878869524aa40c415882e10b8d00ae2878f3e804f069c24b844503760eec22b83f2804b19640328319004a198450b81c3157900963308a74803b36cc02d8c24800f00740098007004e03b407c8025078e02ac1d14027800e040c08e81f707c600ca012c10301da442c1e34013829e1062003c103002207dc00380db0145004608e80a2800f00442da84c5003a0b940098025213a009c7ef91ef05b21ed43db878b0f321fac015901b055e001c861839b04ca120c226826d04d63f7c1198d8706aa19dc1868313217a0acc30e86f50e8e123c37985ff0b920782003c03d035e04b400380b8805700940138103272e0e8c87e811b055d009e19d8103008a0d42012c0110779007608181770145004e77b83f51df1004608180290145003e2da803900bd001600b8011003a003c15b80eb017a17bc01580050c62004c0948025098e1c1c90f920904ba0c047b64013804e003c15b801100ee084c00e80eb0c62368c002802b017a17bc00b87830c8600940099123243e03a2013c01d000a00ac0078011056e03ac05e85ef002e00bc3c1802704a6190c3398291057a03ac05e936d00d201245e7402f8c620adc37f815324c216d40208025818e04a200bc02b002e0094008801d001e0adc0758631006a198401380bd0056094c01b803b209240fc8208d310ce6494404184ad00c23a9405780ab053a2f3c01791af01be01c4034403b805600d40028a0b069e09144f683a9083226ea012c011003a003c15b80eb0f061c7c31880bd0bde012c01580050586190c0948291052a09741308025021a00ec19d80470ba227a43808349060e2792023c33b04020d3c1a692fd164d00ee00782b7002200740758631017a17bc0158129018e145401a8a0b105a1d9a01ac0270022007400782b701d6012c015800504a629d45258a5105760d3c318803524a2020c0638173140100de3839066806b004400e800f056e237407540278a0e003e0158011000a007487e80370c56003c01d8035097e011c02681e5081e12bc3308a4b1402)) (q (ReplayFast.packedGroup 6 0x3c1234013802a004c000807923921454276800326e6468c8ce808100ba093c28d870f0b6e068c364855f02790056003800f001a43f490f4005a1fa0012008c001097e033a002c015000a003c0088ab0800b000400280150e761454007866100222d24276800b002e2bac08c81a300ba4b442da82e31f2245840048b04802f002c007851516921cec33087a50f5e4424445915322421b2c351870f250e3e7a00ac00500fa03040038001002e001428a800f16962d9c15f80150ace13b4005801b02ca0174176835b0345006e2da937305c63e3200bc0c11579001600080050896003c12984ed0372002c5a58007010a028c9998b10800b0014008c007002a4aaa002c001000e13b40078a69010a2c140518455000a235c7034007804e285c87e802307be001c032801c800f000400b834b21fa285c00b802307be0044a4093b51132200444a877911261ddc448910d0b12198438b84e900061144005801b142a00341d48151010228441718025096e1b3c36685330a72121c395932f03ba1924003855a803743f400f8a16802f285c00b802307be43f400d81f9276a22448868a07105e145450a401b80464ed4448910d003627f44fb882f0a2a27fa00dd3b511221e9c0cc940b140d005e87e801b142e005c00fc023003b27c41d389bb1405005e01183df21fa362c00b8190803700042768a170002008c0018a1104a6161c22882e3276a198444a8779096e121400e8673003627c40d3855906e642f200dc66108a2008c9da88910f4e066400d898f003e282200eca110b0e198422882e300464ed444a8779096e14dc24288930eee00a406483df0022094c00d82590a262824365815107b20e5c00583331b0e0b3c00e402985c64ed433088950ef210b2013c2530371009622882e30fda145a011c00f1415007e00083df09be007c3c283650b6a008c330867309da003417193732179008e26f8a16803f137c28a83df13da190453a83a907be1064880401d80020e64093401b879e08fa00ac3a7002900662b388ee8023282c1e58a16801f042c000c0010022083400790ec80230044000802921fa0092007c00109a6003c13593828023000400c831a801f0c6c000d0fd057200444f88ab1157a0f2c9da8899100200549558001155a001e36b819080030ae4181800121fa004455e8ab1276a226440083cb13e20afc00a83e706764aac0068891221a132c9f88645066218ac2a4853d0f664a640cc8abb0ac61ca400786a304d61c3c88b84a3239202fc00380eb012e036c41c8e88802b0e9445e92991559004600882b9142e282c9da889910020f2c00a8a152532281c36b8a02802b004450582b9142e00549da8891221a4484351889910020f2c1d390fd0a8e074c1f38191068600140ab8a08802b0e9c0e9910080230c0c00085b50572152c0088b4b0a2a2d2400a801d1122401c9768b1702f22c9ca3d801b0331007600a8011000214545a48567075e43f429e85470f4e443419c81b50366527c44480b1023219141b5921911be126463e4015802214545a4856706060ae45a586610b6a14f42a380150276007c00e8891112a44343bc949f22421914351837d0a0a0d9c08c80e111dd007600a813b00220ae4181801d0b69007e00a813b0606004415c85b50f4a442400ed007003713740028b04802b004428a8b4905722d2c18180010b6a152c00a87a50f5e4424445900725da20bc58b8179164d00560088001060643f428a84e91692159c1d782b91696198426585b500622c9c1b5801511de04640c88005059a1ae4744400f8606003a00ac3030a9214f405880f9221e191425188df04d60adc141818080230afc0e483a7220200440e480010572152c00a8b3125322d9c1dc8179020a1d2c59182110faa1fe414340158572072400a87f90ed6526200ac0110392000415c853d0a8e1e9ca05819906722d9c153864a80230e9c0e482bf060616d415c853d0a8e0bb43fb87f90ffa44243d38861276a2cfc265801b1662502c19e8199067200445b3801500160b8c15381bd239241ea00dc2b9057e0e9c0e482ed0fee44249da8b3f12a61fe488687a71056130400083030b6a1ecc94c819916ce13642b2922b09f23f1457580b50166191c324809c802b01f40004011856e06c2006c05503410006181854700360004011800b001a01e49179380801b006c000801f00460054006801d04d600447d2401d8126002a00ac3030a7a151c047801d0a021c0c00a4023803e000400d83030a7a151c01192d1011e11bc21a81c08047007c000801b001a0c0c219830300461c4c387826b01264e6a011c0cd09fe06941358cc4803f000400d800d060614f42a38619250a534c23491890a0201e438280fa8003006c00683030002009c13a80430045000600090fd00360034181801f01a205f48b99189231618c4387401f803e43f4032800d060616d415c833b185e0d7c0aa8f10804f01bc04d4001803e006c006830300024c1c09a82f702da03ec03781588003007c00d800d060601940008275185e47ac16f80d0800300041e182f70791000616a807b06064b44942808f08de13cc68882971f4618043818f9b247e3df417f9335020e475474d85dd05d2215442991a70cea07ac000803f0129007e00d800d0606009c00f8065029200ac1e1923f25a211bc38182968057) (q (ReplayFast.packedGroup 3 0x198400980111692005c5588567075e002407c80f3035e443c322801914b644f403884610356157c00d809f0345006e000800b25a612c422b81130e1d006600084ed1bce017406d85b505c63a02004c00721fa19840068ab10e76006ca028b33100a16d4171836710361e9c88680192242002406c8132801320142da82e302c2061c0048b27243a0b74736401b800e224444a87a70ef200641b381190b6a01740d140178002001c007801521fa13b4005800d0026032407680e100122ccc1e781c50661002612590fd02c220140ae80210b6a064406282e30012115446b8e748027000400984ed0015004e0098177002b) (ReplayFast.packedGroup 1 0xf000a43f4000802704cd00060008007001e43f400884ed00060afc0e284ba8007001c0008015001e145487e84ed001600340018253050a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30458 : (runProg 6 (evenMask 217) (s30458,get4 s30458 0) p30458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h15 h39 h44 h56 h64 h72 h79 h80 h84 h86 h102 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30458 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,Z7572,(R u1 Z3 1)⟩,⟨Z959,(R Z4767 u72 72),Z959,Z959⟩,⟨(R Z1657 u80 80),(R Z5970 u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2575,(R Z6784 u80 80),Z2575,Z2575⟩⟩,⟨⟨Z156,Z3874,Z7707,Z156⟩,⟨Z1167,Z4974,Z1167,Z1167⟩,⟨(R Z1869 u108 108),Z6154,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2850 56),Z7044,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z374,Z4148,Z374,Z374⟩,⟨Z1354,(R (R (R Z5195 u15 15) u79 79) u84 84),Z1354,Z1354⟩,⟨(R Z2183 u108 108),Z6388,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3089 124),(R (R Z7274 u44 44) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z571,Z4425,Z571,Z571⟩,⟨(R u29 Z1483 29),(R Z5357 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6570,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3352,(R Z7440 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R Z7604 u64 64),(R u65 Z29 65)⟩,⟨Z995,(R (R Z4789 u72 72) u84 84),Z995,Z995⟩,⟨(R u102 Z1750 102),(R (R Z6002 u44 44) u108 108),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2614 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z191 u84 84),(R Z3978 u72 72),Z7738,(R Z191 u84 84)⟩,⟨Z1196,Z5037,Z1196,Z1196⟩,⟨(R u102 Z1973 102),Z6242,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2942,(R (R Z7100 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z470,(R (R Z4202 u15 15) u79 79),Z470,Z470⟩,⟨Z1394,(R (R Z5233 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2235,Z6428,Z2235,Z2235⟩,⟨Z3158,Z7323,Z3158,Z3158⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4526,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1499 93),Z5526,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2469,(R (R Z6604 u44 44) u108 108),Z2469,Z2469⟩,⟨Z3433,(R (R (R Z7471 u44 44) u80 80) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,Z7635,(R u65 Z62 65)⟩,⟨Z1014,(R Z4847 u72 72),Z1014,Z1014⟩,⟨(R Z1812 u103 103),Z6062,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4030 u72 72),(R (R Z7780 u44 44) u108 108),(R u86 Z290 86)⟩,⟨(R u86 Z1229 86),(R Z5075 u84 84),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u39 Z2035 39),(R Z6304 u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2986 124),Z7159,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z501,(R (R Z4229 u15 15) u79 79),Z501,Z501⟩,⟨Z1416,(R (R Z5258 u15 15) u79 79),Z1416,Z1416⟩,⟨(R u109 Z2315 109),(R (R Z6466 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R Z7398 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z722,Z4654,Z722,Z722⟩,⟨(R u93 (R u86 Z1535 86) 93),Z5615,(R u93 (R u86 Z1535 86) 93),(R u93 (R u86 Z1535 86) 93)⟩,⟨(R u113 Z2511 113),(R (R Z6646 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3501,Z7501,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R (R Z7668 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u86 Z1135 86),(R (R (R Z4921 u15 15) u79 79) u84 84),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R Z1840 u44 44),Z6118,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6934 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z355,Z4094,(R (R (R Z7822 u44 44) u64 64) u108 108),Z355⟩,⟨Z1328,Z5141,Z1328,Z1328⟩,⟨(R u109 Z2121 109),(R (R Z6346 u64 64) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3029 124),Z7213,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z546,(R Z4264 u84 84),Z546,Z546⟩,⟨Z1445,(R (R Z5302 u15 15) u79 79),Z1445,Z1445⟩,⟨(R u45 Z2333 45),Z6512,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3306,(R Z7418 u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4735 u72 72) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1618,Z5710,Z1618,Z1618⟩,⟨(R u49 Z2528 49),(R Z6733 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3572,Z7533,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,Z7579,(R u1 Z15 1)⟩,⟨Z980,(R (R (R Z4772 u15 15) u72 72) u79 79),Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5978,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z6792 u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z161,Z3878,(R (R Z7714 u44 44) u108 108),Z161⟩,⟨Z1173,Z4991,Z1173,Z1173⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6172,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u56 Z2859 56),(R Z7070 u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4168,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,(R (R (R Z5201 u15 15) u79 79) u84 84),Z1358,Z1358⟩,⟨Z2187,Z6402,Z2187,Z2187⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7281,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z579,Z4444,Z579,Z579⟩,⟨(R u93 Z1487 93),(R Z5368 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6576 u44 44) u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3373,(R Z7448 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R (R Z7613 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z999,(R Z4815 u72 72),Z999,Z999⟩,⟨Z1762,Z6008,Z1762,Z1762⟩,⟨Z2626,Z6818,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z3984 u15 15) u72 72) u79 79),(R (R Z7750 u44 44) u108 108),(R u1 Z206 1)⟩,⟨Z1200,(R (R (R Z5057 u15 15) u79 79) u84 84),Z1200,Z1200⟩,⟨(R u39 Z1978 39),(R (R Z6265 u44 44) u108 108),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2963,(R (R Z7121 u44 44) u108 108),Z2963,Z2963⟩⟩,⟨⟨Z476,(R (R Z4206 u15 15) u79 79),Z476,Z476⟩,⟨Z1402,(R (R Z5240 u15 15) u79 79),Z1402,Z1402⟩,⟨(R Z2239 u108 108),Z6442,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3181 u64 64),(R (R Z7336 u44 44) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4534,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1504 29),Z5571,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6616,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3454,(R (R Z7478 u64 64) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,Z7639,(R u65 Z66 65)⟩,⟨(R u93 (R u86 Z1070 86) 93),(R Z4857 u72 72),(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨(R Z1817 u103 103),(R (R Z6074 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2745 56),(R (R Z6856 u44 44) u108 108),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z300,(R Z4046 u72 72),(R (R Z7797 u44 44) u108 108),Z300⟩,⟨(R u93 Z1281 93),(R Z5083 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2039 39),(R Z6318 u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2997,Z7177,Z2997,Z2997⟩⟩,⟨⟨Z508,(R (R Z4235 u15 15) u79 79),Z508,Z508⟩,⟨Z1424,(R (R Z5266 u15 15) u79 79),Z1424,Z1424⟩,⟨(R u109 Z2319 109),Z6476,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3245,(R (R (R Z7404 u44 44) u80 80) u108 108),Z3245,Z3245⟩⟩,⟨⟨Z791,Z4670,Z791,Z791⟩,⟨(R u29 Z1555 29),Z5652,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),Z6656,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3510,Z7509,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,Z7673,(R u65 Z115 65)⟩,⟨(R u86 Z1140 86),(R (R Z4926 u15 15) u79 79),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1847,Z6126,Z1847,Z1847⟩,⟨Z2828,(R (R Z6952 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z359,Z4118,(R (R (R Z7826 u44 44) u64 64) u108 108),Z359⟩,⟨Z1336,Z5147,Z1336,Z1336⟩,⟨Z2136,Z6354,Z2136,Z2136⟩,⟨(R u124 Z3033 124),Z7221,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z558,(R Z4292 u84 84),Z558,Z558⟩,⟨(R u124 Z1452 124),(R Z5327 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2356 109),Z6534,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,(R Z7423 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z906 u22 22),(R Z4740 u72 72),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1629 u64 64),Z5716,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2532 49),Z6742,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3582,(R (R Z7546 u44 44) u108 108),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7583,(R u65 Z21 65)⟩,⟨(R Z985 u84 84),(R (R (R Z4778 u15 15) u72 72) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5986,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z6799 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z165,Z3882,Z7718,Z165⟩,⟨Z1181,Z5001,Z1181,Z1181⟩,⟨(R u102 Z1957 102),(R (R Z6206 u44 44) u108 108),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R (R Z7075 u44 44) u80 80) u108 108),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4184,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,(R (R (R Z5207 u15 15) u79 79) u84 84),Z1368,Z1368⟩,⟨(R Z2210 u44 44),Z6410,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R Z591 u44 44),Z4465,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1491 93),(R Z5377 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6586,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3385,(R Z7457 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,(R (R (R Z7617 u44 44) u64 64) u108 108),(R u1 Z38 1)⟩,⟨Z1003,(R Z4826 u72 72),Z1003,Z1003⟩,⟨(R u39 Z1782 39),(R Z6028 u64 64),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u124 Z2662 124),Z6827,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z247,(R Z3996 u72 72),Z7760,Z247⟩,⟨(R u56 Z1208 56),(R (R Z5062 u15 15) u79 79),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u39 Z1989 39),Z6272,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2970 u60 60),Z7141,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z488,(R (R Z4210 u15 15) u79 79),Z488,Z488⟩,⟨Z1408,(R (R Z5246 u15 15) u79 79),Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z6450,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3205,Z7356,Z3205,Z3205⟩⟩,⟨⟨Z692,Z4550,Z692,Z692⟩,⟨(R u93 Z1527 93),Z5588,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),(R (R Z6630 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3488,Z7489,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R Z7651 u64 64),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),(R Z4888 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,Z6086,Z1822,Z1822⟩,⟨(R u102 Z2777 102),(R (R Z6865 u44 44) u108 108),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4054 u15 15) u79 79),(R (R (R Z7802 u44 44) u64 64) u108 108),(R Z321 u15 15)⟩,⟨(R u93 Z1293 93),Z5122,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2049 56),(R Z6326 u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3017,(R (R (R Z7195 u44 44) u80 80) u108 108),Z3017,Z3017⟩⟩,⟨⟨Z512,(R (R Z4248 u15 15) u79 79),Z512,Z512⟩,⟨(R Z1435 u60 60),(R (R Z5275 u15 15) u79 79),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2323 109),(R Z6490 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3261,(R Z7408 u80 80),Z3261,Z3261⟩⟩,⟨⟨Z795,Z4692,Z795,Z795⟩,⟨(R u29 Z1568 29),Z5661,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6676,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3525,(R (R Z7515 u44 44) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R (R Z7690 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u86 Z1145 86),(R (R Z4932 u15 15) u79 79),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1854,Z6134,Z1854,Z1854⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6994 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z363,(R Z4128 u84 84),(R (R (R Z7831 u44 44) u64 64) u108 108),Z363⟩,⟨Z1346,Z5172,Z1346,Z1346⟩,⟨(R Z2157 u44 44),Z6362,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3044,Z7239,Z3044,Z3044⟩⟩,⟨⟨Z562,(R Z4310 u84 84),Z562,Z562⟩,⟨(R u29 Z1468 29),(R Z5339 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6542 u44 44) u108 108),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3327,(R Z7430 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u86 Z927 86),(R (R (R Z4751 u15 15) u72 72) u79 79),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1637,Z5742,Z1637,Z1637⟩,⟨(R u113 Z2552 113),(R (R Z6757 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3591,(R (R Z7550 u44 44) u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,Z7592,(R u65 Z25 65)⟩,⟨Z991,(R (R Z4785 u72 72) u84 84),Z991,Z991⟩,⟨(R Z1735 u38 38),Z5994,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2604 113),Z6806,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z182,Z3886,(R Z7729 u64 64),Z182⟩,⟨Z1192,Z5010,Z1192,Z1192⟩,⟨(R u102 Z1966 102),Z6228,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2921 113),(R (R Z7088 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,(R (R (R Z4192 u15 15) u79 79) u84 84),Z459,Z459⟩,⟨Z1381,(R (R Z5225 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2229,Z6418,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7308,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z605,Z4496,Z605,Z605⟩,⟨(R u93 Z1495 93),(R Z5402 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6598 u64 64),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3417,(R (R Z7467 u64 64) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R Z7629 u64 64),(R u1 Z42 1)⟩,⟨Z1007,(R Z4836 u72 72),Z1007,Z1007⟩,⟨Z1799,(R Z6042 u80 80),Z1799,Z1799⟩,⟨(R u49 Z2687 49),(R (R Z6832 u44 44) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4012 u72 72),(R (R Z7776 u44 44) u108 108),(R (R Z272 u22 22) u38 38)⟩,⟨Z1218,(R (R Z5068 u15 15) u79 79),Z1218,Z1218⟩,⟨(R u39 Z2000 39),(R Z6294 u80 80),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u124 Z2976 124),(R (R Z7153 u44 44) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z497,(R (R Z4216 u15 15) u79 79),Z497,Z497⟩,⟨Z1412,(R (R Z5252 u15 15) u79 79),Z1412,Z1412⟩,⟨(R u45 Z2310 45),Z6458,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3209,(R (R Z7377 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R Z718 u80 80),Z4584,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 (R u86 Z1531 86) 93),Z5603,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u113 Z2507 113),(R (R Z6638 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,(R (R Z7494 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,Z7661,(R u1 Z90 1)⟩,⟨(R u86 Z1128 86),Z4910,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1830,Z6106,Z1830,Z1830⟩,⟨Z2787,Z6869,Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4070,(R (R Z7818 u44 44) u108 108),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1321,Z5128,Z1321,Z1321⟩,⟨(R u45 Z2084 45),(R Z6336 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3021 u60 60),Z7203,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z4252 u15 15) u79 79),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R Z1439 u60 60),(R (R Z5296 u15 15) u79 79),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2328 109),Z6502,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3297 124),(R Z7414 u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4708,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5671,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R Z6710 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3543,Z7522,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,Z7703,(R u65 Z129 65)⟩,⟨Z1154,(R Z4942 u84 84),Z1154,Z1154⟩,⟨Z1863,(R (R Z6142 u44 44) u108 108),Z1863,Z1863⟩,⟨(R u56 Z2843 56),(R (R Z7016 u44 44) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z367,Z4143,Z367,Z367⟩,⟨Z1350,Z5185,Z1350,Z1350⟩,⟨(R Z2162 u44 44),(R (R Z6376 u44 44) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z3082 124),(R (R Z7258 u44 44) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z566,Z4396,Z566,Z566⟩,⟨(R u29 Z1474 29),(R Z5347 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6552,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3335,(R Z7435 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z944,(R Z4756 u72 72),Z944,Z944⟩,⟨(R Z1653 u80 80),Z5782,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2556 113),(R Z6779 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3615,(R Z7556 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7575,(R u1 Z5 1)⟩,⟨Z960,(R (R (R (R Z4768 u15 15) u72 72) u79 79) u84 84),Z960,Z960⟩,⟨(R Z1658 u80 80),(R Z5972 u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2576 49),(R Z6785 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z158,Z3875,Z7708,Z158⟩,⟨Z1170,Z4980,Z1170,Z1170⟩,⟨(R Z1870 u108 108),Z6156,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2852 56),(R (R Z7061 u44 44) u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z377,Z4152,Z377,Z377⟩,⟨Z1355,(R (R (R Z5196 u15 15) u79 79) u84 84),Z1355,Z1355⟩,⟨(R Z2184 u108 108),Z6392,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3091 124),(R (R Z7276 u44 44) u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z573,Z4426,Z573,Z573⟩,⟨(R u93 Z1484 93),(R Z5358 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),Z6572,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3355,(R Z7441 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R (R Z7605 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z996,(R (R Z4792 u72 72) u84 84),Z996,Z996⟩,⟨(R u102 Z1751 102),(R (R Z6003 u44 44) u108 108),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2615 113),Z6812,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z3980 u72 72),(R (R Z7741 u44 44) u108 108),(R (R Z192 u72 72) u84 84)⟩,⟨Z1197,Z5040,Z1197,Z1197⟩,⟨(R u102 Z1974 102),Z6246,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2946,Z7101,Z2946,Z2946⟩⟩,⟨⟨Z471,(R (R Z4203 u15 15) u79 79),Z471,Z471⟩,⟨Z1395,(R (R Z5234 u15 15) u79 79),Z1395,Z1395⟩,⟨(R Z2236 u108 108),Z6432,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3175,(R (R Z7325 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4527,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1500,Z5535,Z1500,Z1500⟩,⟨Z2475,Z6606,Z2475,Z2475⟩,⟨Z3434,(R (R (R Z7472 u44 44) u80 80) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R (R Z7636 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z1015,(R Z4849 u72 72),Z1015,Z1015⟩,⟨(R Z1813 u103 103),Z6066,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2731,Z6843,Z2731,Z2731⟩⟩,⟨⟨(R u102 Z291 102),(R Z4031 u72 72),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u102 Z291 102)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z5076 u84 84),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6306 u80 80),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z2987 124),(R Z7162 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z504,(R (R Z4230 u15 15) u79 79),Z504,Z504⟩,⟨Z1418,(R (R Z5261 u15 15) u79 79),Z1418,Z1418⟩,⟨(R u109 Z2316 109),(R (R Z6468 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),(R Z7399 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z788,Z4656,Z788,Z788⟩,⟨(R u93 Z1536 93),Z5616,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3503,(R (R Z7505 u44 44) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R (R Z7669 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R u86 Z1136 86),(R (R Z4923 u15 15) u79 79),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1841,Z6120,Z1841,Z1841⟩,⟨(R u56 Z2796 56),(R Z6935 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z356,Z4102,(R (R Z7823 u44 44) u108 108),Z356⟩,⟨Z1329,Z5142,Z1329,Z1329⟩,⟨(R u109 Z2122 109),(R (R Z6348 u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3030 124),Z7215,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z547,(R Z4270 u84 84),Z547,Z547⟩,⟨(R u124 Z1446 124),(R (R Z5305 u15 15) u79 79),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2335 45),Z6516,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3309 124),(R Z7419 u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4737 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1623,Z5711,Z1623,Z1623⟩,⟨(R u49 Z2529 49),Z6735,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3575,Z7536,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z7580,(R u1 Z18 1)⟩,⟨Z981,(R (R (R Z4773 u15 15) u72 72) u79 79),Z981,Z981⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5980,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),Z6793,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z162,Z3879,(R (R Z7715 u44 44) u108 108),Z162⟩,⟨Z1175,Z4992,Z1175,Z1175⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6182,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7071 u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4170,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,(R (R (R Z5202 u15 15) u79 79) u84 84),Z1359,Z1359⟩,⟨(R Z2188 u108 108),Z6404,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3100 124),(R Z7291 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z582,Z4448,Z582,Z582⟩,⟨(R u93 Z1488 93),(R Z5372 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z6578,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3375,(R (R Z7452 u64 64) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R (R Z7614 u44 44) u108 108),Z35⟩,⟨Z1000,(R Z4816 u72 72),Z1000,Z1000⟩,⟨Z1765,Z6012,Z1765,Z1765⟩,⟨Z2628,Z6819,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3985 u72 72) u84 84),(R (R Z7752 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1201,(R (R Z5059 u15 15) u79 79),Z1201,Z1201⟩,⟨(R u39 Z1983 39),(R (R Z6266 u44 44) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2965,(R Z7127 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z478,(R (R Z4207 u15 15) u79 79),Z478,Z478⟩,⟨Z1403,(R (R Z5241 u15 15) u79 79),Z1403,Z1403⟩,⟨(R Z2240 u108 108),Z6444,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3182 u64 64),Z7341,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4535,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),Z5576,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6618,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3455,(R Z7480 u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,Z7641,(R u65 Z67 65)⟩,⟨(R u93 (R u86 Z1076 86) 93),(R Z4858 u72 72),(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1818,(R (R Z6076 u44 44) u108 108),Z1818,Z1818⟩,⟨(R u102 Z2768 102),Z6857,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z306,(R Z4047 u72 72),(R (R Z7798 u44 44) u108 108),Z306⟩,⟨(R u93 Z1286 93),(R Z5087 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u39 Z2040 39) 56),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z2999,(R (R Z7181 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z509,(R (R Z4236 u15 15) u79 79),Z509,Z509⟩,⟨Z1425,(R (R Z5267 u15 15) u79 79),Z1425,Z1425⟩,⟨(R u109 Z2320 109),Z6478,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3258,(R Z7405 u80 80),Z3258,Z3258⟩⟩,⟨⟨Z792,Z4671,Z792,Z792⟩,⟨(R u29 Z1557 29),Z5653,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),Z6658,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3512,Z7510,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,Z7675,(R u65 Z116 65)⟩,⟨(R u86 Z1142 86),(R (R Z4927 u15 15) u79 79),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1848,Z6128,Z1848,Z1848⟩,⟨Z2831,(R (R Z6964 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z360,(R (R Z4122 u15 15) u79 79),(R (R Z7828 u44 44) u108 108),Z360⟩,⟨Z1341,Z5152,Z1341,Z1341⟩,⟨Z2144,Z6356,Z2144,Z2144⟩,⟨(R u124 Z3034 124),Z7224,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4294 u84 84),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u124 Z1455 124),(R Z5328 u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6536,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3321,(R Z7426 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z907,(R Z4744 u72 72),Z907,Z907⟩,⟨(R Z1630 u64 64),Z5732,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2549 113),(R Z6747 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3585,(R (R Z7547 u44 44) u108 108),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R Z7587 u64 64),(R u65 Z22 65)⟩,⟨(R Z986 u84 84),(R (R (R Z4779 u15 15) u72 72) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5988,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),Z6800,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z166,Z3883,Z7719,Z166⟩,⟨Z1182,Z5002,Z1182,Z1182⟩,⟨(R u102 Z1961 102),(R (R Z6208 u44 44) u108 108),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7076 u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4188,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R (R Z5222 u15 15) u79 79),Z1369,Z1369⟩,⟨(R Z2211 u44 44),Z6412,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7301 u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z593,Z4470,Z593,Z593⟩,⟨(R u93 Z1492 93),(R Z5380 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,Z6588,Z2435,Z2435⟩,⟨Z3395,(R (R (R Z7461 u44 44) u80 80) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,Z7618,(R u1 Z39 1)⟩,⟨Z1004,(R Z4827 u72 72),Z1004,Z1004⟩,⟨(R u39 Z1783 39),Z6030,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u124 Z2668 124),(R Z6828 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z249,(R Z4006 u72 72),(R (R Z7769 u44 44) u108 108),Z249⟩,⟨Z1209,(R (R Z5063 u15 15) u79 79),Z1209,Z1209⟩,⟨(R u39 Z1993 39),Z6278,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2972 u60 60),(R (R Z7145 u44 44) u108 108),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z489,(R (R Z4211 u15 15) u79 79),Z489,Z489⟩,⟨Z1409,(R (R Z5247 u15 15) u79 79),Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z6452,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3206,Z7357,Z3206,Z3206⟩⟩,⟨⟨Z694,Z4551,Z694,Z694⟩,⟨(R u93 (R u86 Z1528 86) 93),Z5593,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R u49 Z2502 49),(R (R Z6632 u44 44) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3489,Z7490,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R (R Z7653 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u86 Z1122 86),(R Z4903 u72 72),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1824,Z6094,Z1824,Z1824⟩,⟨(R u86 Z2778 86),(R (R Z6866 u44 44) u108 108),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4055 u15 15) u79 79),Z7803,(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1299 93),Z5125,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2050 56),(R Z6328 u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3018,(R Z7197 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z515,(R (R Z4249 u15 15) u79 79),Z515,Z515⟩,⟨(R Z1436 u60 60),(R (R Z5276 u15 15) u79 79),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2324 109),(R Z6492 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3263,(R (R Z7410 u64 64) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z796,Z4702,Z796,Z796⟩,⟨(R u93 Z1580 93),Z5666,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),Z6680,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3536,Z7516,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3855,(R Z7696 u64 64),(R u65 Z126 65)⟩,⟨(R u86 Z1146 86),(R (R Z4935 u15 15) u79 79),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1856,Z6136,Z1856,Z1856⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7002 u44 44) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z364,Z4134,(R (R (R Z7832 u44 44) u64 64) u108 108),Z364⟩,⟨Z1347,Z5173,Z1347,Z1347⟩,⟨(R Z2158 u44 44),Z6366,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3051,(R (R Z7241 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R Z563 u79 79),(R Z4312 u84 84),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1470 29),(R Z5340 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2361 109),(R (R Z6544 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3328,(R Z7431 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4752 u72 72) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1639,Z5746,Z1639,Z1639⟩,⟨(R u113 Z2553 113),(R Z6764 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3596,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3682,(R (R Z7598 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z992,(R (R Z4786 u72 72) u84 84),Z992,Z992⟩,⟨Z1736,Z5996,Z1736,Z1736⟩,⟨(R u113 Z2605 113),Z6807,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3946,(R Z7731 u64 64),(R (R Z188 u72 72) u84 84)⟩,⟨Z1193,Z5011,Z1193,Z1193⟩,⟨(R u102 Z1969 102),(R Z6235 u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2928 113),Z7089,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z460,(R (R Z4198 u15 15) u79 79),Z460,Z460⟩,⟨Z1382,(R (R Z5228 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2230,(R (R Z6422 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7311,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4507,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1496 93),(R Z5411 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2459 u64 64),(R Z6600 u64 64),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3420,(R (R (R Z7468 u44 44) u80 80) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R Z7632 u64 64),(R u1 Z43 1)⟩,⟨Z1008,(R Z4837 u72 72),Z1008,Z1008⟩,⟨Z1800,Z6050,Z1800,Z1800⟩,⟨(R u49 Z2688 49),Z6833,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4023 u72 72),(R (R Z7777 u44 44) u108 108),(R u86 Z281 86)⟩,⟨(R u56 Z1219 56),(R (R Z5071 u15 15) u79 79),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u39 Z2001 39),(R Z6298 u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z2983 124),(R (R Z7154 u44 44) u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z498,(R (R Z4226 u15 15) u79 79),Z498,Z498⟩,⟨Z1413,(R (R Z5253 u15 15) u79 79),Z1413,Z1413⟩,⟨(R u45 Z2312 45),Z6460,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,(R (R Z7378 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z719 u80 80),Z4588,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),Z5606,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,Z7495,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,Z7662,(R u1 Z91 1)⟩,⟨(R u86 Z1132 86),Z4916,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1831,Z6108,Z1831,Z1831⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6870,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4074,(R (R Z7819 u44 44) u108 108),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1322,Z5133,Z1322,Z1322⟩,⟨(R u109 Z2110 109),(R Z6342 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3023 u60 60),Z7206,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z536,(R Z4260 u84 84),Z536,Z536⟩,⟨Z1440,(R (R Z5297 u15 15) u79 79),Z1440,Z1440⟩,⟨Z2329,(R (R Z6506 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3300,(R Z7415 u80 80),Z3300,Z3300⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4730,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1592 93),Z5691,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),(R Z6712 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3564,(R (R Z7524 u44 44) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R Z7704 u64 64),(R u65 Z130 65)⟩,⟨Z1155,(R Z4947 u84 84),Z1155,Z1155⟩,⟨(R Z1865 u108 108),(R (R Z6144 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2844 56),(R (R Z7017 u44 44) u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z370,Z4144,Z370,Z370⟩,⟨Z1351,Z5186,Z1351,Z1351⟩,⟨Z2171,Z6378,Z2171,Z2171⟩,⟨(R u124 Z3083 124),(R (R Z7265 u44 44) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z567,Z4404,Z567,Z567⟩,⟨(R u29 Z1475 29),(R Z5350 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2365 109),Z6554,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3337,(R Z7436 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z945,(R Z4757 u72 72),Z945,Z945⟩,⟨Z1654,Z5852,Z1654,Z1654⟩,⟨(R u113 Z2557 113),(R Z6780 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3616,Z7567,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3632,Z7576,(R u1 Z11 1)⟩,⟨Z962,(R (R (R Z4770 u15 15) u72 72) u79 79),Z962,Z962⟩,⟨Z1659,Z5974,Z1659,Z1659⟩,⟨(R u49 Z2577 49),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z159,Z3876,(R (R Z7712 u44 44) u108 108),Z159⟩,⟨Z1171,Z4986,Z1171,Z1171⟩,⟨Z1871,Z6164,Z1871,Z1871⟩,⟨(R u56 Z2853 56),(R Z7068 u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z378,Z4162,Z378,Z378⟩,⟨Z1356,(R (R (R Z5197 u15 15) u79 79) u84 84),Z1356,Z1356⟩,⟨(R Z2185 u108 108),(R Z6398 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3093 124),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z576,Z4442,Z576,Z576⟩,⟨(R u93 Z1485 93),(R Z5363 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6573 u44 44) u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3357,(R (R Z7443 u64 64) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,Z7606,(R u65 Z31 65)⟩,⟨Z997,(R (R Z4797 u72 72) u84 84),Z997,Z997⟩,⟨(R u102 Z1755 102),(R (R Z6004 u44 44) u108 108),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2616 113),Z6813,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R (R Z3982 u15 15) u72 72) u79 79),(R (R Z7748 u44 44) u108 108),(R (R Z193 u72 72) u84 84)⟩,⟨Z1198,Z5050,Z1198,Z1198⟩,⟨(R u102 Z1975 102),Z6258,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2952,Z7107,Z2952,Z2952⟩⟩,⟨⟨Z472,(R (R Z4204 u15 15) u79 79),Z472,Z472⟩,⟨Z1396,(R (R Z5235 u15 15) u79 79),Z1396,Z1396⟩,⟨(R Z2237 u108 108),Z6434,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3179 u64 64),(R Z7331 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4528,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z5537,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2482 u108 108),Z6608,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3451,(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,Z7637,(R u65 Z64 65)⟩,⟨Z1042,(R Z4852 u72 72),Z1042,Z1042⟩,⟨(R Z1814 u103 103),Z6068,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2734,(R (R Z6849 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4032 u72 72),Z7784,(R u102 (R u86 Z292 86) 102)⟩,⟨Z1254,(R Z5078 u84 84),Z1254,Z1254⟩,⟨(R u39 Z2037 39),(R Z6314 u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z2988 124),(R Z7169 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z506,(R (R Z4231 u15 15) u79 79),Z506,Z506⟩,⟨Z1419,(R (R Z5262 u15 15) u79 79),Z1419,Z1419⟩,⟨(R u109 Z2317 109),Z6470,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,(R Z7400 u80 80),Z3237,Z3237⟩⟩,⟨⟨Z789,Z4666,Z789,Z789⟩,⟨Z1553,Z5637,Z1553,Z1553⟩,⟨(R u113 Z2513 113),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,Z7506,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3842,(R (R Z7671 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R u86 Z1137 86),(R (R Z4924 u15 15) u79 79),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R Z1844 u44 44),Z6122,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6938 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z357,Z4104,(R (R Z7824 u44 44) u108 108),Z357⟩,⟨Z1330,Z5143,Z1330,Z1330⟩,⟨(R u109 Z2128 109),Z6350,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3031 124),Z7218,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z548,(R Z4272 u84 84),Z548,Z548⟩,⟨(R u124 Z1449 124),(R (R Z5306 u15 15) u79 79),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2336 45),Z6518,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3314 u120 120),(R Z7420 u80 80),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4738 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1627,Z5712,Z1627,Z1627⟩,⟨(R u49 Z2530 49),Z6736,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3578,Z7537,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R (R Z7581 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R Z983 u84 84),(R (R (R Z4774 u15 15) u72 72) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5982,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z6794,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z163,Z3880,(R (R Z7716 u44 44) u108 108),Z163⟩,⟨Z1179,Z4997,Z1179,Z1179⟩,⟨(R u102 Z1951 102),Z6186,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7073 u80 80),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4172,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R (R (R Z5203 u15 15) u79 79) u84 84),Z1360,Z1360⟩,⟨Z2189,Z6406,Z2189,Z2189⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7296 u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z588 u44 44),Z4450,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1489 93),(R Z5375 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z6580,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3378,(R (R (R Z7454 u44 44) u80 80) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R (R Z7615 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1001,(R Z4819 u72 72),Z1001,Z1001⟩,⟨(R u39 Z1770 39),Z6016,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u56 Z2647 56),(R (R Z6822 u44 44) u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3988 u72 72) u84 84),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u65 Z233 65)⟩,⟨Z1206,(R (R Z5060 u15 15) u79 79),Z1206,Z1206⟩,⟨(R u39 Z1984 39),(R (R Z6268 u44 44) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2967 u60 60),(R (R Z7130 u44 44) u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z480,(R (R Z4208 u15 15) u79 79),Z480,Z480⟩,⟨Z1406,(R (R Z5242 u15 15) u79 79),Z1406,Z1406⟩,⟨Z2241,(R Z6446 u64 64),Z2241,Z2241⟩,⟨Z3183,(R (R Z7346 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z671,Z4536,Z671,Z671⟩,⟨(R u29 Z1507 29),Z5580,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6622,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3456,(R (R Z7482 u64 64) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3771,(R Z7642 u64 64),(R u65 Z68 65)⟩,⟨(R u93 (R u86 Z1077 86) 93),(R Z4867 u72 72),(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1819,Z6078,Z1819,Z1819⟩,⟨(R u86 Z2769 86),(R (R Z6863 u44 44) u108 108),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R u39 Z307 39),(R Z4048 u72 72),(R (R Z7799 u44 44) u108 108),(R u39 Z307 39)⟩,⟨(R u93 Z1287 93),Z5115,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2047 56),(R (R (R Z6322 u44 44) u80 80) u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3011,(R Z7188 u80 80),Z3011,Z3011⟩⟩,⟨⟨Z510,(R (R Z4246 u15 15) u79 79),Z510,Z510⟩,⟨Z1427,(R (R Z5271 u15 15) u79 79),Z1427,Z1427⟩,⟨(R u109 Z2321 109),Z6480,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3259,(R Z7406 u80 80),Z3259,Z3259⟩⟩,⟨⟨Z793,Z4676,Z793,Z793⟩,⟨(R u29 Z1564 29),Z5656,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6660,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3517,(R Z7511 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3850,(R Z7677 u64 64),(R u65 Z117 65)⟩,⟨(R u86 Z1143 86),(R (R Z4930 u15 15) u79 79),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1850,Z6130,Z1850,Z1850⟩,⟨(R (R Z2834 u103 103) u120 120),Z6983,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z361,(R (R Z4123 u15 15) u79 79),(R (R (R Z7829 u44 44) u64 64) u108 108),Z361⟩,⟨Z1342,Z5155,Z1342,Z1342⟩,⟨Z2146,Z6358,Z2146,Z2146⟩,⟨(R u124 Z3035 124),Z7225,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4296 u84 84),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u124 Z1458 124),(R Z5330 u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2358 109),Z6538,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3325,(R (R (R Z7427 u44 44) u80 80) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z908 u22 22),(R Z4749 u72 72),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1631 u64 64),Z5736,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2550 113),(R Z6749 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3587,(R (R Z7548 u44 44) u108 108),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,Z7588,(R u65 Z23 65)⟩,⟨Z988,(R (R (R Z4782 u15 15) u72 72) u79 79),Z988,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5990,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),Z6801,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z167,Z3884,Z7723,Z167⟩,⟨Z1183,Z5005,Z1183,Z1183⟩,⟨(R u102 Z1962 102),Z6210,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u49 Z2895 49),(R Z7078 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4190 u15 15) u79 79) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R (R Z5223 u15 15) u79 79),Z1370,Z1370⟩,⟨(R Z2212 u44 44),Z6414,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7304 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z594,Z4487,Z594,Z594⟩,⟨(R u93 Z1493 93),(R Z5381 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6594,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3397,(R Z7462 u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7619,(R u1 Z40 1)⟩,⟨Z1005,(R Z4828 u72 72),Z1005,Z1005⟩,⟨(R u39 Z1784 39),Z6036,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6829,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z258,(R Z4007 u72 72),Z7770,Z258⟩,⟨(R u56 Z1210 56),(R (R Z5066 u15 15) u79 79),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u39 Z1996 39),Z6280,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2973 124),(R Z7151 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z491,(R (R Z4212 u15 15) u79 79),Z491,Z491⟩,⟨Z1410,(R (R Z5248 u15 15) u79 79),Z1410,Z1410⟩,⟨(R u45 Z2303 45),Z6454,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3207,(R (R Z7363 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z695,Z4552,Z695,Z695⟩,⟨(R u93 Z1529 93),Z5601,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),(R (R Z6634 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3491,Z7491,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3794,(R Z7659 u64 64),Z88⟩,⟨(R u86 Z1124 86),(R (R Z4904 u15 15) u79 79),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1825,(R Z6098 u64 64),Z1825,Z1825⟩,⟨(R u102 (R u86 Z2779 86) 102),(R (R Z6867 u44 44) u108 108),(R u102 (R u86 Z2779 86) 102),(R u102 (R u86 Z2779 86) 102)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4056 u15 15) u79 79),Z7804,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1307,Z5126,Z1307,Z1307⟩,⟨(R u102 Z2067 102),(R Z6332 u80 80),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3019,(R Z7199 u80 80),Z3019,Z3019⟩⟩,⟨⟨Z522,(R (R Z4250 u15 15) u79 79),Z522,Z522⟩,⟨(R Z1437 u60 60),(R (R Z5292 u15 15) u79 79),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2325 109),Z6498,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3291 124),(R Z7411 u80 80),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z797,Z4706,Z797,Z797⟩,⟨(R u93 Z1581 93),Z5667,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z6694,Z2522,Z2522⟩,⟨Z3538,Z7517,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3856,(R (R Z7698 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u86 Z1147 86),(R (R Z4936 u15 15) u79 79),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1857,Z6138,Z1857,Z1857⟩,⟨(R (R Z2838 u103 103) u120 120),Z7003,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z365,Z4138,Z365,Z365⟩,⟨Z1348,Z5176,Z1348,Z1348⟩,⟨(R Z2159 u44 44),Z6368,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3079 124),Z7245,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4378,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1471 29),(R Z5342 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2362 109),Z6546,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3331,(R Z7432 u80 80),Z3331,Z3331⟩⟩,⟨⟨Z936,(R Z4754 u72 72),Z936,Z936⟩,⟨Z1641,Z5752,Z1641,Z1641⟩,⟨(R u113 Z2554 113),Z6768,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3613,Z7552,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,Z7602,(R u65 Z27 65)⟩,⟨Z993,(R (R Z4787 u72 72) u84 84),Z993,Z993⟩,⟨(R Z1737 u38 38),Z6000,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2612 113),Z6808,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3950,(R (R Z7734 u44 44) u108 108),(R Z189 u72 72)⟩,⟨Z1194,Z5016,Z1194,Z1194⟩,⟨(R u102 Z1971 102),(R Z6236 u80 80),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u113 Z2933 113),Z7091,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z465,(R (R Z4200 u15 15) u79 79),Z465,Z465⟩,⟨Z1383,(R (R Z5229 u15 15) u79 79),Z1383,Z1383⟩,⟨Z2231,(R (R Z6424 u44 44) u108 108),Z2231,Z2231⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7313 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4510,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1497 93),Z5514,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z6601 u44 44) u108 108),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3427,(R (R (R Z7469 u44 44) u80 80) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,Z7633,(R u1 Z44 1)⟩,⟨Z1009,(R Z4838 u72 72),Z1009,Z1009⟩,⟨Z1801,Z6054,Z1801,Z1801⟩,⟨(R u113 Z2708 113),Z6834,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4024 u72 72),(R (R Z7778 u44 44) u108 108),(R u102 Z282 102)⟩,⟨(R u56 Z1220 56),(R (R Z5072 u15 15) u79 79),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u39 Z2002 39),(R Z6300 u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z2984 124),(R (R Z7156 u44 44) u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z499,(R (R Z4227 u15 15) u79 79),Z499,Z499⟩,⟨Z1414,(R (R Z5256 u15 15) u79 79),Z1414,Z1414⟩,⟨(R u109 Z2313 109),Z6462,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),(R (R Z7379 u44 44) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4651,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1533 93),Z5607,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R (R Z6642 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3498,Z7496,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,Z7663,(R u1 Z92 1)⟩,⟨(R u86 Z1133 86),Z4919,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1834,(R Z6110 u80 80),Z1834,Z1834⟩,⟨(R u56 Z2792 56),(R Z6873 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4078,(R (R Z7820 u44 44) u108 108),(R (R Z352 u79 79) u103 103)⟩,⟨Z1323,Z5137,Z1323,Z1323⟩,⟨(R u109 Z2115 109),(R Z6344 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3026 124),(R (R Z7208 u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z541,(R Z4262 u84 84),Z541,Z541⟩,⟨Z1442,(R (R Z5298 u15 15) u79 79),Z1442,Z1442⟩,⟨(R u45 Z2330 45),(R (R Z6508 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3302 124),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4733 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),Z5701,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),(R Z6716 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3566,Z7526,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3868,(R (R Z7705 u44 44) u108 108),Z141⟩,⟨Z1158,Z4968,Z1158,Z1158⟩,⟨(R Z1866 u108 108),Z6146,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2846 56),(R (R Z7020 u44 44) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z371,Z4146,Z371,Z371⟩,⟨Z1352,Z5192,Z1352,Z1352⟩,⟨Z2180,Z6380,Z2180,Z2180⟩,⟨(R u124 Z3085 124),(R (R Z7272 u44 44) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z568,Z4414,Z568,Z568⟩,⟨(R u29 Z1476 29),(R Z5351 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2382,Z6556,Z2382,Z2382⟩,⟨Z3339,(R (R (R Z7437 u44 44) u80 80) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z953,(R Z4761 u72 72),Z953,Z953⟩,⟨(R Z1655 u80 80),Z5954,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2558 113),(R Z6781 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3617,Z7568,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3633,Z7578,(R u1 Z12 1)⟩,⟨Z979,(R (R (R Z4771 u15 15) u72 72) u79 79),Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5976,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6787 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z160,Z3877,(R (R Z7713 u44 44) u108 108),Z160⟩,⟨Z1172,Z4989,Z1172,Z1172⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6166 u64 64),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 Z2856 56),(R Z7069 u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z379,Z4164,Z379,Z379⟩,⟨Z1357,(R (R (R Z5198 u15 15) u79 79) u84 84),Z1357,Z1357⟩,⟨(R Z2186 u108 108),(R Z6400 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3096 124),Z7280,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z577,Z4443,Z577,Z577⟩,⟨(R u93 Z1486 93),(R Z5366 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2394 45),(R (R Z6574 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3372,(R (R (R Z7446 u44 44) u80 80) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R (R Z7612 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z998,(R (R Z4798 u72 72) u84 84),Z998,Z998⟩,⟨(R u102 Z1756 102),Z6006,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2617 113),(R Z6817 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z3983 u15 15) u72 72) u79 79),(R (R Z7749 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z1199,Z5056,Z1199,Z1199⟩,⟨(R u102 Z1976 102),Z6260,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2953,Z7112,Z2953,Z2953⟩⟩,⟨⟨Z475,(R (R Z4205 u15 15) u79 79),Z475,Z475⟩,⟨Z1400,(R (R Z5236 u15 15) u79 79),Z1400,Z1400⟩,⟨(R Z2238 u108 108),Z6436,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3180 u64 64),Z7332,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4532,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),Z5550,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6614,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3452,(R Z7475 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,Z7638,(R u65 Z65 65)⟩,⟨(R Z1065 u22 22),(R Z4854 u72 72),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1815,Z6070,Z1815,Z1815⟩,⟨(R u56 Z2736 56),Z6850,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4042 u72 72),(R Z7793 u64 64),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u29 Z1255 29),(R Z5081 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6316 u80 80),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2991,(R Z7173 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z507,(R (R Z4234 u15 15) u79 79),Z507,Z507⟩,⟨Z1421,(R (R Z5263 u15 15) u79 79),Z1421,Z1421⟩,⟨(R u109 Z2318 109),Z6472,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,(R Z7402 u80 80),Z3242,Z3242⟩⟩,⟨⟨Z790,Z4668,Z790,Z790⟩,⟨(R u29 Z1554 29),Z5645,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,Z7507,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R (R (R Z7672 u44 44) u64 64) u108 108),(R u1 Z104 1)⟩,⟨(R u86 Z1139 86),(R (R Z4925 u15 15) u79 79),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1845,Z6124,Z1845,Z1845⟩,⟨(R u39 Z2807 39),(R (R Z6945 u64 64) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z358,Z4114,(R (R Z7825 u44 44) u108 108),Z358⟩,⟨Z1335,Z5146,Z1335,Z1335⟩,⟨Z2133,Z6352,Z2133,Z2133⟩,⟨(R u124 Z3032 124),(R (R Z7220 u44 44) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z554,(R Z4288 u84 84),Z554,Z554⟩,⟨Z1451,(R (R Z5312 u15 15) u79 79),Z1451,Z1451⟩,⟨(R u45 Z2339 45),Z6520,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3317,(R (R Z7422 u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z883,(R Z4739 u72 72),Z883,Z883⟩,⟨(R Z1628 u64 64),Z5715,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2531 49),(R (R Z6741 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3581,(R (R Z7539 u44 44) u108 108),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z7582,(R u65 Z20 65)⟩,⟨(R Z984 u84 84),(R (R (R Z4777 u15 15) u72 72) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5984,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),Z6795,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z164,Z3881,(R (R (R Z7717 u44 44) u64 64) u108 108),Z164⟩,⟨Z1180,Z5000,Z1180,Z1180⟩,⟨(R u102 Z1954 102),Z6202,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7074 u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4183,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1362,(R (R (R Z5206 u15 15) u79 79) u84 84),Z1362,Z1362⟩,⟨Z2209,Z6408,Z2209,Z2209⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7298 u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z590 u44 44),Z4452,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u93 Z1490 93),(R Z5376 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),Z6584,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3382,(R Z7455 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R (R Z7616 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z1002,(R Z4825 u72 72),Z1002,Z1002⟩,⟨(R u39 Z1771 39),(R Z6026 u64 64),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R Z2652 u60 60),Z6823,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z244,(R Z3994 u72 72),Z7754,Z244⟩,⟨Z1207,(R (R Z5061 u15 15) u79 79),Z1207,Z1207⟩,⟨(R u39 Z1987 39),Z6270,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2969 u60 60),(R (R Z7138 u44 44) u108 108),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z483,(R (R Z4209 u15 15) u79 79),Z483,Z483⟩,⟨Z1407,(R (R Z5245 u15 15) u79 79),Z1407,Z1407⟩,⟨(R u45 Z2297 45),(R Z6448 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3201,(R (R Z7355 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z682,Z4546,Z682,Z682⟩,⟨(R u29 Z1510 29),Z5587,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2492 49),(R (R Z6629 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3458,(R (R Z7485 u64 64) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R (R Z7645 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R Z4887 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,Z6080,Z1821,Z1821⟩,⟨(R u102 (R u86 Z2770 86) 102),(R (R Z6864 u44 44) u108 108),(R u102 (R u86 Z2770 86) 102),(R u102 (R u86 Z2770 86) 102)⟩⟩,⟨⟨(R u39 Z310 39),Z4050,(R (R Z7801 u44 44) u108 108),(R u39 Z310 39)⟩,⟨(R u93 Z1292 93),Z5116,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,(R (R (R Z6324 u44 44) u80 80) u108 108),Z2048,Z2048⟩,⟨Z3016,(R Z7191 u80 80),Z3016,Z3016⟩⟩,⟨⟨Z511,(R (R Z4247 u15 15) u79 79),Z511,Z511⟩,⟨Z1430,(R (R Z5272 u15 15) u79 79),Z1430,Z1430⟩,⟨(R u109 Z2322 109),Z6486,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3260,(R Z7407 u80 80),Z3260,Z3260⟩⟩,⟨⟨Z794,Z4688,Z794,Z794⟩,⟨(R u29 Z1566 29),Z5658,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),Z6666,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3521,Z7513,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3852,Z7688,(R u65 Z118 65)⟩,⟨(R u86 Z1144 86),(R (R Z4931 u15 15) u79 79),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1851,Z6132,Z1851,Z1851⟩,⟨(R Z2835 u120 120),(R (R Z6985 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z362,(R (R Z4124 u15 15) u79 79),(R (R Z7830 u44 44) u108 108),Z362⟩,⟨Z1344,Z5156,Z1344,Z1344⟩,⟨Z2156,Z6360,Z2156,Z2156⟩,⟨Z3037,Z7232,Z3037,Z3037⟩⟩,⟨⟨(R Z561 u79 79),(R Z4306 u84 84),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R Z1460 u84 84),(R Z5333 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2359 109),(R (R Z6541 u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3326,(R Z7428 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u86 Z926 86),(R Z4750 u72 72),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R Z1632 u64 64),Z5737,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2551 113),Z6753,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3589,(R (R Z7549 u44 44) u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R (R Z7590 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z990,(R (R (R Z4783 u15 15) u72 72) u79 79),Z990,Z990⟩,⟨Z1712,Z5992,Z1712,Z1712⟩,⟨(R u113 Z2603 113),(R Z6805 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z176,Z3885,(R Z7726 u64 64),Z176⟩,⟨Z1184,Z5007,Z1184,Z1184⟩,⟨(R u102 Z1963 102),Z6218,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2902 49),(R (R Z7081 u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z455,(R (R (R Z4191 u15 15) u79 79) u84 84),Z455,Z455⟩,⟨Z1380,(R (R Z5224 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2215,Z6416,Z2215,Z2215⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7306 u64 64) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z599,Z4488,Z599,Z599⟩,⟨(R u93 Z1494 93),(R Z5401 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2457 u44 44),Z6596,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3399,(R Z7464 u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R Z7622 u64 64),(R u1 Z41 1)⟩,⟨Z1006,(R Z4831 u72 72),Z1006,Z1006⟩,⟨Z1789,Z6038,Z1789,Z1789⟩,⟨(R u49 Z2682 49),Z6831,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4008 u72 72),Z7772,(R (R Z270 u22 22) u38 38)⟩,⟨(R u56 Z1211 56),(R (R Z5067 u15 15) u79 79),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u39 Z1998 39),(R Z6290 u64 64),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z2975 124),(R (R Z7152 u44 44) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z496,(R (R Z4215 u15 15) u79 79),Z496,Z496⟩,⟨Z1411,(R (R Z5251 u15 15) u79 79),Z1411,Z1411⟩,⟨(R u45 Z2306 45),Z6456,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3208,(R (R Z7370 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z696,Z4572,Z696,Z696⟩,⟨(R u93 Z1530 93),Z5602,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3493,Z7492,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3797,(R (R Z7660 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u86 Z1127 86),(R Z4905 u84 84),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1828,Z6102,Z1828,Z1828⟩,⟨(R u102 (R u86 Z2780 86) 102),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u102 (R u86 Z2780 86) 102),(R u102 (R u86 Z2780 86) 102)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4058 u84 84),Z7808,(R (R Z349 u72 72) u103 103)⟩,⟨Z1317,Z5127,Z1317,Z1317⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6334 u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z3020 u60 60),(R (R Z7201 u64 64) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z532,(R (R Z4251 u15 15) u79 79),Z532,Z532⟩,⟨(R Z1438 u60 60),(R (R Z5293 u15 15) u79 79),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 Z2326 109),Z6500,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3296 124),(R Z7412 u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4707,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),Z5670,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),Z6696,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3540,(R Z7521 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3857,Z7702,(R u65 Z128 65)⟩,⟨Z1148,(R Z4941 u84 84),Z1148,Z1148⟩,⟨Z1860,Z6140,Z1860,Z1860⟩,⟨(R u56 Z2841 56),(R (R Z7009 u44 44) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z366,Z4140,Z366,Z366⟩,⟨Z1349,Z5177,Z1349,Z1349⟩,⟨(R Z2160 u44 44),(R (R Z6374 u44 44) u108 108),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u124 Z3080 124),(R (R Z7250 u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z565,Z4382,Z565,Z565⟩,⟨(R u29 Z1472 29),(R Z5345 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6548,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3333,(R (R Z7433 u64 64) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z941,(R Z4755 u72 72),Z941,Z941⟩,⟨Z1650,Z5778,Z1650,Z1650⟩,⟨(R u113 Z2555 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3614,Z7553,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3688,Z7603,(R u65 Z28 65)⟩,⟨Z994,(R (R Z4788 u72 72) u84 84),Z994,Z994⟩,⟨(R u102 Z1749 102),(R (R Z6001 u44 44) u108 108),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2613 113),Z6810,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3970,Z7735,(R (R Z190 u72 72) u84 84)⟩,⟨Z1195,Z5020,Z1195,Z1195⟩,⟨(R u102 Z1972 102),Z6238,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2939 113),Z7095,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z466,(R (R Z4201 u15 15) u79 79),Z466,Z466⟩,⟨Z1392,(R (R Z5230 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2232,Z6426,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7320,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z615 u108 108),Z4512,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1498 93),Z5525,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R Z6602 u44 44) u108 108),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3428,(R (R (R Z7470 u44 44) u80 80) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,Z7634,(R u1 Z45 1)⟩,⟨Z1010,(R Z4842 u72 72),Z1010,Z1010⟩,⟨Z1811,Z6056,Z1811,Z1811⟩,⟨(R u113 Z2719 113),(R Z6838 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4028 u72 72),(R (R Z7779 u44 44) u108 108),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u56 Z1221 56),(R Z5074 u84 84),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2030,(R Z6302 u80 80),Z2030,Z2030⟩,⟨(R u124 Z2985 124),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z500,(R (R Z4228 u15 15) u79 79),Z500,Z500⟩,⟨Z1415,(R (R Z5257 u15 15) u79 79),Z1415,Z1415⟩,⟨(R u109 Z2314 109),Z6464,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3233 u64 64),(R (R (R Z7382 u44 44) u64 64) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4652,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 (R u86 Z1534 86) 93),Z5611,(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R u113 Z2510 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3500,(R Z7500 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3827,(R (R Z7667 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u86 Z1134 86),Z4920,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1837,Z6114,Z1837,Z1837⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z6886 u80 80),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z354,Z4079,(R (R Z7821 u44 44) u108 108),Z354⟩,⟨Z1327,Z5138,Z1327,Z1327⟩,⟨(R u109 Z2116 109),(R (R Z6345 u64 64) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3028 124),Z7212,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z542,(R Z4263 u84 84),Z542,Z542⟩,⟨(R u124 Z1443 124),(R (R Z5301 u15 15) u79 79),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2332 45),Z6510,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3303 124),(R Z7417 u80 80),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4734 u15 15) u72 72) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z5707,Z1606,Z1606⟩,⟨(R u49 Z2527 49),Z6725,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3570,(R (R Z7532 u44 44) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z150,Z3873,Z7706,Z150⟩,⟨Z1160,Z4969,Z1160,Z1160⟩,⟨(R Z1868 u108 108),Z6148,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2847 56),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z372,Z4147,Z372,Z372⟩,⟨Z1353,(R (R (R Z5194 u15 15) u79 79) u84 84),Z1353,Z1353⟩,⟨Z2182,Z6386,Z2182,Z2182⟩,⟨(R u124 Z3087 124),(R (R Z7273 u44 44) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z570,Z4420,Z570,Z570⟩,⟨(R u29 Z1477 29),(R Z5353 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),Z6560,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3351,(R Z7438 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z954,(R Z4766 u72 72),Z954,Z954⟩,⟨(R Z1656 u80 80),Z5958,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2574,(R Z6782 u80 80),Z2574,Z2574⟩,⟨Z3618,(R (R Z7571 u44 44) u108 108),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30458 ok30458)
