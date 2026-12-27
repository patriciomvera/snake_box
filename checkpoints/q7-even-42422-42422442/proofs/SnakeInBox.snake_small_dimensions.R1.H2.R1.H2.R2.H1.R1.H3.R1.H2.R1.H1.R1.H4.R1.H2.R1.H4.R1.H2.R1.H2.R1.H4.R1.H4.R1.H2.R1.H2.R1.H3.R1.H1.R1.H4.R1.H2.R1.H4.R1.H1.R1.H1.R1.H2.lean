import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s38935 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408255) (lf 5534689831825006821388) (lf 155653)) (node (lf 127005338427527) (lf 92369446043676) (lf 127005338427527) (lf 127005338427527)) (node (lf 1044953874766045320) (lf 7527172396562072010796) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 140203773485231) (lf 1130517865075179532) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13490004103) (lf 1134996726899245086) (lf 972867689397911572) (lf 13490004103)) (node (lf 131403384971431) (lf 139648446742556) (lf 131403384971431) (lf 131403384971431)) (node (lf 65427317907527) (lf 9298113871936450363438) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577781975) (lf 85222218039318) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 1144009971319988270) (lf 972886382169604132) (lf 7748434236364146507923)) (node (lf 450601) (lf 112160789856286) (lf 450601) (lf 450601)) (node (lf 8523604055) (lf 139650191573046) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 16846094404) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 1008916274136809507) (lf 8707908146763358076998) (lf 103914386137229)) (node (lf 12819292319) (lf 8265006128515753967656) (lf 12819292319) (lf 12819292319)) (node (lf 1099008067021611172) (lf 123159664394326) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3260743) (lf 1071986464089030764) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 810733699330375708) (lf 7674737324360576057356) (lf 1335435)) (node (lf 335909) (lf 9371720694350722990108) (lf 335909) (lf 335909)) (node (lf 12249124497688531337228) (lf 9371900847131911159852) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 893009) (lf 747682759824424974) (lf 893009) (lf 893009))) (node (node (lf 11610988683) (lf 13087604776) (lf 1153035863748902932) (lf 11610988683)) (node (lf 532521) (lf 9297915704756752678942) (lf 532521) (lf 532521)) (node (lf 9076770979996205891734) (lf 7527136372163099492404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443580633) (lf 1130538756467507222) (lf 16443580633) (lf 16443580633))) (node (node (lf 117110136348821) (lf 963869282075697204) (lf 1153049058962374692) (lf 117110136348821)) (node (lf 2056381) (lf 9298167906335885885470) (lf 2056381) (lf 2056381)) (node (lf 15101321433) (lf 112163071557696) (lf 15101321433) (lf 15101321433)) (node (lf 3195149) (lf 1130517868967493702) (lf 3195149) (lf 3195149))) (node (node (lf 1581213) (lf 1135019269370642508) (lf 9003074071839315427408) (lf 1581213)) (node (lf 1663171) (lf 116559507521576) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 698136016694919176) (lf 16040911047) (lf 16040911047)) (node (lf 3408215) (lf 7305577260705321746440) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10000343173) (lf 13087506460) (lf 6124994650483552600078) (lf 10000343173)) (node (lf 1044928033423917192) (lf 8264952078723155656732) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15101206733) (lf 9371756733043346669614) (lf 15101206733) (lf 15101206733)) (node (lf 13724936101522781667380) (lf 140747891392526) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1171471) (lf 900827139401121836) (lf 1153012774138593302) (lf 1171471)) (node (lf 103915996881045) (lf 7527055295275178770462) (lf 103915996881045) (lf 103915996881045)) (node (lf 680011) (lf 9371864822732938641460) (lf 680011) (lf 680011)) (node (lf 14020088513050675347516) (lf 1071946881670430756) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 84023517546408279781031942) (lf 954863182198366262) (lf 936857579513495620) (lf 84023517546408279781031942)) (node (lf 4094074925) (lf 7084333443002902364200) (lf 4094074925) (lf 4094074925)) (node (lf 942147) (lf 9371909865326282195008) (lf 942147) (lf 942147)) (node (lf 3359007) (lf 138003206504528) (lf 3359007) (lf 3359007))) (node (node (lf 88255274414894044227608610) (lf 1135023662652096579) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 963880284776317062) (lf 7527055302971760164908) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449976939) (lf 1130517864806744072) (lf 7449976939) (lf 7449976939)) (node (lf 3195235) (lf 8707601867903835865096) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4765048839) (lf 810737553727979550) (lf 8560181040999756775438) (lf 4765048839)) (node (lf 130303739125925) (lf 8265006121918684200988) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135043605) (lf 9298023799943902789678) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 138003206012948) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14026924173) (lf 878300895061114926) (lf 1153051257046138902) (lf 14026924173)) (node (lf 100617327796375) (lf 7379517371482252951582) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956932425629850) (lf 7896071254737473241142) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099734106334) (lf 1130533259983028262) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 172041) (lf 963877535526600768) (lf 17181638724) (lf 172041)) (node (lf 9298023808193998979228) (lf 8264952085320225423400) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8929278100447367282850) (lf 9371954905720602493000) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 130856380489838) (lf 3326247) (lf 3326247))) (node (node (lf 8412526037914533249156) (lf 6641539521041959993372) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12101532530700077006856) (lf 7084369473998944649260) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 139104127639757) (lf 140754333794312) (lf 139104127639757) (lf 139104127639757)) (node (lf 3211639) (lf 972891877848776712) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 548883) (lf 711654507528044572) (lf 1153003977374351372) (lf 548883)) (node (lf 8486285992611741450374) (lf 9297915703657241051164) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 112161729380396) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 1062934733606715404) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 900812293645844612) (lf 1144021518340046878) (lf 936830091722784788) (lf 900812293645844612)) (node (lf 1071952929991475342) (lf 9371954881531346681884) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104422856248672278) (lf 9298167915131978907694) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310421687) (lf 936833944711200790) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 46731190509587) (lf 878307492533633076) (lf 972891879727824932) (lf 46731190509587)) (node (lf 532521) (lf 9298077834343338311710) (lf 532521) (lf 532521)) (node (lf 17114603743) (lf 8265105215404137693238) (lf 17114603743) (lf 17114603743)) (node (lf 3318163) (lf 138004547862596) (lf 3318163) (lf 3318163))) (node (node (lf 10551960965571011592206) (lf 1144024264971190339) (lf 1153052359779008582) (lf 10551960965571011592206)) (node (lf 17114325151) (lf 109962437656616) (lf 17114325151) (lf 17114325151)) (node (lf 7047274535) (lf 139653010145376) (lf 7047274535) (lf 7047274535)) (node (lf 3162443) (lf 1099009161364930670) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 878301993364799516) (lf 1153030365653811212) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 7379481341585722294300) (lf 7046766629) (lf 7046766629)) (node (lf 1062963875027697804) (lf 9298167914032467279916) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986913395) (lf 891797947900542990) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552835723) (lf 1008898686447255592) (lf 1153052356423565332) (lf 112711552835723)) (node (lf 12148170899) (lf 6715389548831227346974) (lf 12148170899) (lf 12148170899)) (node (lf 119311441764553) (lf 8265006135112823734324) (lf 119311441764553) (lf 119311441764553)) (node (lf 140753999134936) (lf 1130494776941264932) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 954862087519248530) (lf 1135006073083625524) (lf 118758396428326) (lf 954862087519248530)) (node (lf 2056383) (lf 6641602578033813061672) (lf 2056383) (lf 2056383)) (node (lf 15101305041) (lf 9298077853035035983936) (lf 15101305041) (lf 15101305041)) (node (lf 3211535) (lf 1130531063107223622) (lf 3211535) (lf 3211535))) (node (node (lf 123158188507292) (lf 14228676692) (lf 140753059381352) (lf 123158188507292)) (node (lf 97926090784102505085681668) (lf 8265096200508301541416) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15503777959) (lf 698140414741495816) (lf 15503777959) (lf 15503777959)) (node (lf 3391835) (lf 8707529810309797806088) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 963877533110681628) (lf 738668408778031118) (lf 11074183301)) (node (lf 11745468587) (lf 7379517370382741323804) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 100067235512366) (lf 5839167571) (lf 5839167571)) (node (lf 16443662549) (lf 1130485979774369812) (lf 16443662549) (lf 16443662549))) (node (node (lf 1215997189164187654) (lf 11544059948) (lf 140747555242006) (lf 1215997189164187654)) (node (lf 1098981675319574692) (lf 8264925058224903012382) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810635) (lf 138550545711156) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131228) (lf 140754334023716) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100615985488007) (lf 1144014369366499382) (lf 1107994367903711300) (lf 100615985488007)) (node (lf 8389107757) (lf 7822203205952626606120) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 112163608428616) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 1130533262801600592) (lf 3522847) (lf 3522847))) (node (node (lf 99517413531813) (lf 1008923970718318659) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 9297942734051098345516) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 138003205914632) (lf 15906726059) (lf 15906726059)) (node (lf 3211625) (lf 8707610875103090622472) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355786375) (lf 864780749256523806) (lf 1044953870336065550) (lf 13355786375)) (node (lf 1062952877763674276) (lf 109961632350236) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311307530389) (lf 8265042160611307880494) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826975260727) (lf 1130533258775068692) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1155209) (lf 878307492130979886) (lf 7674593222366639472676) (lf 1155209)) (node (lf 135801968320663) (lf 8264961087021922041886) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304989) (lf 109963377180726) (lf 15101304989) (lf 15101304989)) (node (lf 9408965512754617893054) (lf 1130537658029604902) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 253979) (lf 1135012667535679552) (lf 140753326932036) (lf 253979)) (node (lf 4362592287) (lf 7379517376979811090472) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 138552156323916) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 138005219836022) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120685952419553314) (lf 86871887822876) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107668906183) (lf 7896026213243641315372) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127590573) (lf 1130484879725854732) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342711) (lf 1153035862943596552) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1204357) (lf 878294296783290396) (lf 972867688861040652) (lf 1204357)) (node (lf 2751782949) (lf 6715389547731715719196) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 9298077842039919706156) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976937) (lf 1098963530625744908) (lf 7449976937) (lf 7449976937))) (node (node (lf 7453250302387237781643) (lf 783718705078321192) (lf 140747421024276) (lf 7453250302387237781643)) (node (lf 4362461229) (lf 6641584558137745408030) (lf 4362461229) (lf 4362461229)) (node (lf 135804250415303) (lf 7379517383576880857140) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249001717) (lf 1044920335768289302) (lf 17249001717) (lf 17249001717))) (node (node (lf 5704687637) (lf 918833285130903604) (lf 9076734923155465437220) (lf 5704687637)) (node (lf 1007677) (lf 123155906297886) (lf 1007677) (lf 1007677)) (node (lf 17114587295) (lf 9371954895824997842998) (lf 17114587295) (lf 17114587295)) (node (lf 3449251) (lf 138005084799044) (lf 3449251) (lf 3449251))) (node (node (lf 10671546511) (lf 13691805772) (lf 1098997070293794896) (lf 10671546511)) (node (lf 17248559293) (lf 9298059825442386935848) (lf 17248559293) (lf 17248559293)) (node (lf 7986798663) (lf 9372081013107238862932) (lf 7986798663) (lf 7986798663)) (node (lf 3457357) (lf 140753461534830) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630585349) (lf 900805692213190684) (lf 1153035863212032012) (lf 4630585349)) (node (lf 7046766601) (lf 8264925057125391384604) (lf 7046766601) (lf 7046766601)) (node (lf 1712209) (lf 7084360467899201519662) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 118757658837006) (lf 16577880275) (lf 16577880275))) (node (node (lf 11611119757) (lf 1144021519011135528) (lf 7305649325995941199894) (lf 11611119757)) (node (lf 16308920467) (lf 7822194193255813709854) (lf 16308920467) (lf 16308920467)) (node (lf 14564384969) (lf 109963242962996) (lf 14564384969) (lf 14564384969)) (node (lf 1024123) (lf 118758262923300) (lf 1024123) (lf 1024123))) (node (node (lf 1237015) (lf 1144013269854871604) (lf 1153030367398641702) (lf 1237015)) (node (lf 1400987) (lf 94569274638376) (lf 1400987) (lf 1400987)) (node (lf 17248821465) (lf 123158187999296) (lf 17248821465) (lf 17248821465)) (node (lf 3408153) (lf 1130534361642156102) (lf 3408153) (lf 3408153))) (node (node (lf 417827) (lf 15033983072) (lf 140753864687732) (lf 417827)) (node (lf 1630279) (lf 9371909852132142661672) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 747682759421771784) (lf 15638257865) (lf 15638257865)) (node (lf 3318163) (lf 972859992011096072) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 1134992876326379548) (lf 8560027918612425900046) (lf 1543577607)) (node (lf 15772016811) (lf 8264961085922410414108) (lf 15772016811) (lf 15772016811)) (node (lf 14295916691) (lf 9297978763947629002798) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 1130494775867523092) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671480967) (lf 963864884029186092) (lf 8560226081394077073430) (lf 10671480967)) (node (lf 1098981675319459988) (lf 7084360459103108497438) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827019) (lf 9298122882434240004148) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 1130512369261789222) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 819742003734659206) (lf 918841539252813888) (lf 1062963868517138500) (lf 819742003734659206)) (node (lf 12953559197) (lf 9371729708147047514152) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 138551887888456) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 1130537660848177232) (lf 3260709) (lf 3260709))) (node (node (lf 125906229469349) (lf 1144031966183538774) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874311) (lf 7379508371979579588652) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 1130533257969762312) (lf 1941613) (lf 1941613)) (node (lf 3408241) (lf 118756383162376) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11208417415) (lf 900827138461597726) (lf 6124994653782087483412) (lf 11208417415)) (node (lf 1062952877763625100) (lf 112160655638556) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098999269854716114) (lf 9298077843139431333934) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13798700558169410289718) (lf 1130537656821645332) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 114358739894408) (lf 900827139535339566) (lf 1153012775078117412) (lf 114358739894408)) (node (lf 1107986125593821334) (lf 105563719991326) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980353229) (lf 112162400469046) (lf 16980353229) (lf 16980353229)) (node (lf 17249067233) (lf 140754334040102) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269899) (lf 1144021520621748288) (lf 8707800060372300988486) (lf 1269899)) (node (lf 4228243487) (lf 7896026211044618059816) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 9298113888429124780108) (lf 7852564517) (lf 7852564517)) (node (lf 3178821) (lf 1130533264412213352) (lf 3178821) (lf 3178821))) (node (node (lf 100617059377319) (lf 9371657643955939688476) (lf 100617059377319) (lf 100617059377319)) (node (lf 119311039013001) (lf 7379562415175108132908) (lf 119311039013001) (lf 119311039013001)) (node (lf 1135037413930598572) (lf 1130493675819008012) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3375485) (lf 1098997065461956616) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204359) (lf 783715955829489692) (lf 1153011673955860492) (lf 1204359)) (node (lf 7046766631) (lf 7822194192156302082076) (lf 7046766631) (lf 7046766631)) (node (lf 59928820162573) (lf 138550008840236) (lf 59928820162573) (lf 59928820162573)) (node (lf 909417) (lf 698139315632504846) (lf 909417) (lf 909417))) (node (node (lf 42333143932933) (lf 900827139132686376) (lf 1153030366190682132) (lf 42333143932933)) (node (lf 532527) (lf 7527028273677414498334) (lf 532527) (lf 532527)) (node (lf 135804116066455) (lf 8264961099116549947444) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001689) (lf 1071941933532561430) (lf 17249001689) (lf 17249001689))) (node (node (lf 117108525670547) (lf 13087703092) (lf 140751985213476) (lf 117108525670547)) (node (lf 1564861) (lf 9371900839435329765406) (lf 1564861) (lf 1564861)) (node (lf 193520556818512) (lf 7822320312737077985344) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211529) (lf 17181139012) (lf 3211529) (lf 3211529))) (node (node (lf 12953313437) (lf 963882483530252364) (lf 8781695128555888640080) (lf 12953313437)) (node (lf 581699) (lf 7896125290236420390952) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 9372081019704308629600) (lf 16577798375) (lf 16577798375)) (node (lf 3424597) (lf 140754334695542) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 918823944650850332) (lf 1153049057351761932) (lf 2483200005)) (node (lf 128104447385737) (lf 7084360458003596869660) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223433) (lf 7822230230848925761582) (lf 6510223433) (lf 6510223433)) (node (lf 68727329415253) (lf 1071941932995690510) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 112710479093893) (lf 878300894926897196) (lf 9076536757075279380502) (lf 112710479093893)) (node (lf 7852171285) (lf 9371720695450234617886) (lf 7852171285) (lf 7852171285)) (node (lf 15101272265) (lf 7822338320538517733428) (lf 15101272265) (lf 15101272265)) (node (lf 2056435) (lf 1044925281758674980) (lf 2056435) (lf 2056435))) (node (node (lf 5838921751) (lf 900827140072210486) (lf 1044953871946678310) (lf 5838921751)) (node (lf 1548349) (lf 9297933724652820332584) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 8265096213702441074752) (lf 942181) (lf 942181)) (node (lf 3440925) (lf 1130538759688732742) (lf 3440925) (lf 3440925))) (node (node (lf 1466531) (lf 17047249022) (lf 1153052362329145452) (lf 1466531)) (node (lf 127008023060679) (lf 6641611587432091074604) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241449) (lf 137997836648456) (lf 15638241449) (lf 15638241449)) (node (lf 3473761) (lf 6125057697579801018376) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2617368583) (lf 756694358199435294) (lf 1153012773601722382) (lf 2617368583)) (node (lf 7315234853) (lf 7527136358968959959068) (lf 7315234853) (lf 7315234853)) (node (lf 8929188018558074372242) (lf 105564793733166) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547829) (lf 891797948303196180) (lf 16443547829) (lf 16443547829))) (node (node (lf 96217938911367) (lf 1135014320024813612) (lf 1071975468637208598) (lf 96217938911367)) (node (lf 7986405415) (lf 8264952079822667284510) (lf 7986405415) (lf 7986405415)) (node (lf 2056403) (lf 9372080995515052818484) (lf 2056403) (lf 2056403)) (node (lf 14093884496544365527102) (lf 138003206160422) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 963870386419851398) (lf 954868685058244672) (lf 129756868476996) (lf 963870386419851398)) (node (lf 16980091061) (lf 7527082322370501181480) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 9298113886230101524552) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 127557845606504) (lf 3211559) (lf 3211559))) (node (node (lf 125906229436549) (lf 1144052856904466556) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 7896017206044386557996) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389500973) (lf 1130537656016338952) (lf 8389500973) (lf 8389500973)) (node (lf 3277173) (lf 7674737322161552801800) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1122313) (lf 13087522846) (lf 8707538824106122330132) (lf 1122313)) (node (lf 7449468967) (lf 9371864809538799108124) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269653364884) (lf 123156980039726) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880247) (lf 738675561106538518) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 11678277678) (lf 1044925280483311652) (lf 12013707411)) (node (lf 3691421737) (lf 9298023791147809767454) (lf 3691421737) (lf 3691421737)) (node (lf 1826911) (lf 9371864823832450269238) (lf 1826911) (lf 1826911)) (node (lf 17248821441) (lf 114359611818052) (lf 17248821441) (lf 17248821441))) (node (node (lf 1279038238836817932) (lf 13423370312) (lf 1071975471858434118) (lf 1279038238836817932)) (node (lf 12953575599) (lf 7379562412976084877352) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 9298167931624653324364) (lf 15638241445) (lf 15638241445)) (node (lf 3342661) (lf 1130537662458789992) (lf 3342661) (lf 3342661))) (node (node (lf 127005875314855) (lf 6715371533333206204444) (lf 127005875314855) (lf 127005875314855)) (node (lf 972891882211819656) (lf 7896071249239915102252) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1135037413527748780) (lf 137998105083916) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3506557) (lf 9076842994153359736840) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 1153002877862707212) (lf 548869)) (node (lf 127005875298439) (lf 7822176177757792567324) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663051) (lf 109962706092076) (lf 1663051) (lf 1663051)) (node (lf 140203773452463) (lf 118757658820620) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11342520453) (lf 1134993975838007326) (lf 8560027921910960783380) (lf 11342520453)) (node (lf 131403384938639) (lf 7896161312436369653788) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426780905495) (lf 9371900848231422787630) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 137998776172566) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 1144021519413788718) (lf 8560181053094384680996) (lf 1220629)) (node (lf 4362510377) (lf 7822338308443889827870) (lf 4362510377) (lf 4362510377)) (node (lf 6376054815) (lf 7896161326730020814902) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 127553751547972) (lf 3219847) (lf 3219847))) (node (node (lf 8117414155484147122316) (lf 1008916280780783688) (lf 9076843028238220197958) (lf 8117414155484147122316)) (node (lf 17114325175) (lf 9298023796645367906344) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 138552827412566) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 1130534364192292972) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 878300893853155356) (lf 972886380558991372) (lf 1597579)) (node (lf 2751766537) (lf 6641611578635998052380) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323533) (lf 8265105209906579554348) (lf 130306155323533) (lf 130306155323533)) (node (lf 860241) (lf 1130494775464869902) (lf 860241) (lf 860241))) (node (node (lf 13758472331) (lf 954870334661230632) (lf 140751985082388) (lf 13758472331)) (node (lf 1369129474180087848) (lf 9371702681051725103134) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 9076798002144061472918) (lf 105565196386356) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248887001) (lf 140747891458070) (lf 17248887001) (lf 17248887001))) (node (node (lf 117110136283269) (lf 1008905279020367907) (lf 1153051257985663012) (lf 117110136283269)) (node (lf 1564851) (lf 9371954882630858309662) (lf 1564851) (lf 1564851)) (node (lf 15101321425) (lf 7822338327135587500096) (lf 15101321425) (lf 15101321425)) (node (lf 3244301) (lf 118760544624710) (lf 3244301) (lf 3244301))) (node (node (lf 1843357) (lf 1144026463994478659) (lf 1153051260938453072) (lf 1843357)) (node (lf 1728707) (lf 117659019165736) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 1130481580922486792) (lf 16040911015) (lf 16040911015)) (node (lf 3424599) (lf 7674512142180183867400) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074084997) (lf 954852741669879836) (lf 972859992413749262) (lf 11074084997)) (node (lf 127554691580040) (lf 9297969746852769595420) (lf 127554691580040) (lf 127554691580040)) (node (lf 15101206729) (lf 7084369475098456277038) (lf 15101206729) (lf 15101206729)) (node (lf 13724904574675183108148) (lf 140754333843470) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 25840603750411) (lf 918828887084204067) (lf 936831191234412566) (lf 25840603750411)) (node (lf 134702859460773) (lf 95668115193886) (lf 134702859460773) (lf 134702859460773)) (node (lf 12765696389844098957338) (lf 116560312827956) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 1711436586065756220) (lf 1130537657895387172) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 100615985488019) (lf 1135007169977540662) (lf 118760543928388) (lf 100615985488019)) (node (lf 4094074909) (lf 7379481348182792060968) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 9298167925027583557696) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 1044949473161969744) (lf 3408159) (lf 3408159))) (node (node (lf 88255274378863047984037892) (lf 1135023667417153620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035937878814244998) (lf 95669054717996) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742795) (lf 118756382826504) (lf 7315742795) (lf 7315742795)) (node (lf 3309923) (lf 1153011673687425032) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9597689991) (lf 810734798842003486) (lf 1153030365788028942) (lf 9597689991)) (node (lf 130304812884133) (lf 9298023790048298139676) (lf 130304812884133) (lf 130304812884133)) (node (lf 1531287650685304900) (lf 9371810776238875213870) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 134705544077493) (lf 1044920335634071572) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1171593) (lf 819750800632234030) (lf 1153052356557783062) (lf 1171593)) (node (lf 135801968418983) (lf 7527091324072197799966) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305045) (lf 8265006136212335362102) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099734106302) (lf 1071947981182058534) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 153933104447496) (lf 1008911880586788928) (lf 1062977062656868420) (lf 153933104447496)) (node (lf 1564735) (lf 9297969753449839362088) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 116561923440716) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 138004682965102) (lf 3211569) (lf 3211569))) (node (node (lf 8412526040113556504708) (lf 6715326497336932417564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013063) (lf 7527091331768779194412) (lf 119311039013063) (lf 119311039013063)) (node (lf 139104127639725) (lf 698136016963354636) (lf 139104127639725) (lf 139104127639725)) (node (lf 3252619) (lf 8560226073697495678984) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878288799225069596) (lf 6125057699778824273932) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 9371702679952213475356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772246155) (lf 7822338316140471222316) (lf 15772246155) (lf 15772246155)) (node (lf 139654017663150) (lf 1130533258238197772) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1006739467) (lf 774711505823563816) (lf 118757188468756) (lf 1006739467)) (node (lf 1071961176664260750) (lf 9372080982320913285148) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248573974) (lf 9371954891426951331886) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140204310323383) (lf 1130517865746268182) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1946329093) (lf 900818892459933748) (lf 8560226089090658467876) (lf 1946329093)) (node (lf 1405158271735988264) (lf 9371864810638310735902) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 15101321375) (lf 9298122883533751631926) (lf 15101321375) (lf 15101321375)) (node (lf 3326211) (lf 130852286480452) (lf 3326211) (lf 3326211))) (node (node (lf 10551960982613777399830) (lf 1144024269602144328) (lf 1044953874765250640) (lf 10551960982613777399830)) (node (lf 9371810785588483047582) (lf 7822320299542938452008) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7986864231) (lf 139654889193596) (lf 7986864231) (lf 7986864231)) (node (lf 3293515) (lf 1130537662861443182) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1089541) (lf 864780749122306076) (lf 972891878117212172) (lf 1089541)) (node (lf 335881) (lf 7527055294175667142684) (lf 335881) (lf 335881)) (node (lf 8707854109071898132620) (lf 9371954890327439704108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 1130512367651176462) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537246853) (lf 1008913530189774888) (lf 1153055654958497812) (lf 10537246853)) (node (lf 16308936883) (lf 7084324430306089467934) (lf 16308936883) (lf 16308936883)) (node (lf 14564384981) (lf 9298023803242437673012) (lf 14564384981) (lf 14564384981)) (node (lf 135256306680024) (lf 90170355908644) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 954862087049461892) (lf 1135006070465912884) (lf 140748628983846) (lf 954862087049461892)) (node (lf 1466539) (lf 7084324435803647606824) (lf 1466539) (lf 1466539)) (node (lf 17248821469) (lf 9371864829330008408128) (lf 17248821469) (lf 17248821469)) (node (lf 3244303) (lf 1062958374113345606) (lf 3244303) (lf 3244303))) (node (node (lf 303139) (lf 14362001475) (lf 1099008065946943596) (lf 303139)) (node (lf 97926681079912863791333380) (lf 9298113868637915480104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1130485978969063432) (lf 1908841) (lf 1908841)) (node (lf 3440987) (lf 1153002877594271752) (lf 3440987) (lf 3440987)))) (node (node (node (lf 738671712145571973) (lf 1008895937198424092) (lf 7305649321597894688782) (lf 738671712145571973)) (node (lf 11611234443) (lf 7527091322972686172188) (lf 11611234443) (lf 11611234443)) (node (lf 5704933395) (lf 7822239238048180518958) (lf 5704933395) (lf 5704933395)) (node (lf 16443662517) (lf 738675560972320788) (lf 16443662517) (lf 16443662517))) (node (node (lf 1215997190170861574) (lf 11543273516) (lf 972886381230080022) (lf 1215997190170861574)) (node (lf 1098981675319574676) (lf 9297942726354516951070) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056413) (lf 139650057355316) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131196) (lf 91269867536422) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118208171532423) (lf 1144021519950659638) (lf 140750776483908) (lf 118208171532423)) (node (lf 8389107741) (lf 7895990182247599030312) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 8265060189303468556360) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 1071971070926241872) (lf 3178789) (lf 3178789))) (node (node (lf 95119098552453) (lf 1008923977362178134) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120453701) (lf 9371729710346070769708) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 1044920334828765192) (lf 16040943819) (lf 16040943819)) (node (lf 3309929) (lf 1153012773199069192) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10134610055) (lf 864777994370547742) (lf 140751985033230) (lf 10134610055)) (node (lf 1062944631225090188) (lf 7896107269240841109532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134705007239381) (lf 9298059828740921819182) (lf 134705007239381) (lf 134705007239381)) (node (lf 69826975031351) (lf 1071941933398343700) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14026907785) (lf 900815587817930787) (lf 972868789983297572) (lf 14026907785)) (node (lf 855784546461073558) (lf 9297978755151535980574) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832804045) (lf 7896107283534492270646) (lf 14832804045) (lf 14832804045)) (node (lf 17249067261) (lf 1107976778201088038) (lf 17249067261) (lf 17249067261))) (node (node (lf 1286299) (lf 1135014321366990912) (lf 140753461166148) (lf 1286299)) (node (lf 8523358271) (lf 7527091329569755938856) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 139651667968076) (lf 7315693637) (lf 7315693637)) (node (lf 3391803) (lf 17181638811) (lf 3391803) (lf 3391803))) (node (node (lf 88859811084653856798556166) (lf 7895918118056491204636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125705) (lf 8264961094718503436332) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307497500845) (lf 698140415009931276) (lf 130307497500845) (lf 130307497500845)) (node (lf 3449251) (lf 1044953869933412360) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 774708756574732316) (lf 8560027917512914272268) (lf 1335429)) (node (lf 2751782949) (lf 7084324429206577840156) (lf 2751782949) (lf 2751782949)) (node (lf 59928551710733) (lf 9371864818334892130348) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976913) (lf 1130537656284774412) (lf 7449976913) (lf 7449976913))) (node (node (lf 1155085) (lf 810740302842593320) (lf 7674737328758622568468) (lf 1155085)) (node (lf 385069) (lf 6715371534432717832222) (lf 385069) (lf 385069)) (node (lf 119311441649815) (lf 7527091336166825705524) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896681) (lf 1130531059885998102) (lf 16577896681) (lf 16577896681))) (node (node (lf 29139004465157) (lf 918841538447507508) (lf 1153035864822644772) (lf 29139004465157)) (node (lf 516123) (lf 138549069316126) (lf 516123) (lf 516123)) (node (lf 1144037465621446814) (lf 9372080996614564446262) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3514795) (lf 135250333057092) (lf 3514795) (lf 3514795))) (node (node (lf 14966579351) (lf 954875276826345539) (lf 1108004269548552272) (lf 14966579351)) (node (lf 140750441922748) (lf 9371846801737359360040) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798631) (lf 9298167937122211463254) (lf 7986798631) (lf 7986798631)) (node (lf 3490125) (lf 140754334629998) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409392645) (lf 900809546141335580) (lf 1044953870201847820) (lf 1409392645)) (node (lf 92919941079177) (lf 9297942725255005323292) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750395977) (lf 7379508373079091216430) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 1044920335231418382) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758603405) (lf 783720904101576748) (lf 7674584207470803320854) (lf 13758603405)) (node (lf 1482805) (lf 7895981169550786134046) (lf 1482805) (lf 1482805)) (node (lf 123709622493385) (lf 8265042163909842763828) (lf 123709622493385) (lf 123709622493385)) (node (lf 1040507) (lf 138003206144036) (lf 1040507) (lf 1040507))) (node (node (lf 2080563219) (lf 1144021519816441908) (lf 972891879862042662) (lf 2080563219)) (node (lf 2056363) (lf 7822194198753371848744) (lf 2056363) (lf 2056363)) (node (lf 17248821457) (lf 138551351017536) (lf 17248821457) (lf 17248821457)) (node (lf 3424537) (lf 1098987171132375110) (lf 3424537) (lf 3424537))) (node (node (lf 1351843) (lf 16912449603) (lf 140753998905462) (lf 1351843)) (node (lf 12027736542807803314182) (lf 9298167911833444024360) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257833) (lf 1130494775062216712) (lf 15638257833) (lf 15638257833)) (node (lf 3375457) (lf 8559964864919107715080) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617319431) (lf 1135014318951071772) (lf 8781388847497343172622) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 9297978754052024352796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309215443) (lf 9371765740242601426990) (lf 16309215443) (lf 16309215443)) (node (lf 16980549845) (lf 81368424079380) (lf 16980549845) (lf 16980549845))) (node (node (lf 11745222791) (lf 1008900880973791267) (lf 1153035863883120662) (lf 11745222791)) (node (lf 1499191) (lf 7527082316872943042590) (lf 1499191) (lf 1499191)) (node (lf 2056415) (lf 9371909858729212428340) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 936839992360697894) (lf 2089087) (lf 2089087))) (node (node (lf 963857191810515078) (lf 12886237248) (lf 1107999865461932100) (lf 963857191810515078)) (node (lf 16980123837) (lf 6715425583125804515368) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 139651399532616) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 1107999867945271376) (lf 3309861) (lf 3309861))) (node (node (lf 125905424130181) (lf 1135030262339436640) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535120453641) (lf 7527082324569524437036) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389501035) (lf 1071941932593037320) (lf 8389501035) (lf 8389501035)) (node (lf 3482023) (lf 1044909887320522760) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 918821190502998046) (lf 675621312529612820) (lf 13355901063)) (node (lf 1433647) (lf 7822338307344378200092) (lf 1433647) (lf 1433647)) (node (lf 990910679573217428) (lf 9371864819434403758126) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 113039213249465437307715638) (lf 1107970730417373204) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1204243) (lf 918829992434565166) (lf 891802890871013412) (lf 1204243)) (node (lf 1107989974220062870) (lf 7822284265248361283614) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832738461) (lf 7822338321638029361206) (lf 14832738461) (lf 14832738461)) (node (lf 17249067201) (lf 108856349327387) (lf 17249067201) (lf 17249067201))) (node (node (lf 1286173) (lf 918844280247222307) (lf 1153035867104346182) (lf 1286173)) (node (lf 8523341871) (lf 8264961092519480180776) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 9371900864724097204300) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 1071984265065775208) (lf 3195205) (lf 3195205))) (node (node (lf 96218610196615) (lf 6346436651858344083484) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107132035209) (lf 7527136367765052981292) (lf 128107132035209) (lf 128107132035209)) (node (lf 1067481769849749676) (lf 747682759690207244) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3391869) (lf 1108004264716713992) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335431) (lf 783712101566103580) (lf 936825693676273676) (lf 1335431)) (node (lf 2751782921) (lf 7895981168451274506268) (lf 2751782921) (lf 2751782921)) (node (lf 59928551661581) (lf 139649520484396) (lf 59928551661581) (lf 59928551661581)) (node (lf 909393) (lf 698140415144149006) (lf 909393) (lf 909393))) (node (node (lf 42334217805837) (lf 918826688060915747) (lf 972891878654083092) (lf 42334217805837)) (node (lf 4362444841) (lf 92369580261406) (lf 4362444841) (lf 4362444841)) (node (lf 9076798002144061571270) (lf 9297978767246163886132) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577798361) (lf 1130534358420930582) (lf 16577798361) (lf 16577798361))) (node (node (lf 117110136283283) (lf 954862087988478004) (lf 8781695104366632828964) (lf 117110136283283)) (node (lf 1548467) (lf 8265105202209998159902) (lf 1548467) (lf 1548467)) (node (lf 23623114846) (lf 8265042170506912530496) (lf 23623114846) (lf 23623114846)) (node (lf 3293449) (lf 17180876868) (lf 3293449) (lf 3293449))) (node (node (lf 15100797085) (lf 1008918477656555596) (lf 9076843033735778336848) (lf 15100797085)) (node (lf 614467) (lf 8265060171711282511912) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 85221278965768) (lf 15638257863) (lf 15638257863)) (node (lf 3473749) (lf 7674476113383164837896) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630683653) (lf 918820090991370268) (lf 1153051256375050252) (lf 4630683653)) (node (lf 92919873962120) (lf 7527082315773431414812) (lf 92919873962120) (lf 92919873962120)) (node (lf 1513262256791060552) (lf 7896017207143898185774) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68727329300565) (lf 1130534357884059662) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 112711552835717) (lf 819749701120606252) (lf 1153011674626949142) (lf 112711552835717)) (node (lf 64324987297813) (lf 6641611579735509680158) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008925627905638600) (lf 7896125296833490157620) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2056427) (lf 1130531060825522212) (lf 2056427) (lf 2056427))) (node (node (lf 30238650327059) (lf 12214255651) (lf 140751985229862) (lf 30238650327059)) (node (lf 4362575917) (lf 9371720700947792756776) (lf 4362575917) (lf 4362575917)) (node (lf 827459) (lf 9298113881832055013440) (lf 827459) (lf 827459)) (node (lf 3473693) (lf 140750777180230) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 963886874261880899) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 6715398563727063498796) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638012073) (lf 891797947497889800) (lf 15638012073) (lf 15638012073)) (node (lf 3490145) (lf 7674584199774221926408) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764852231) (lf 878294296917508126) (lf 118756785815566) (lf 4764852231)) (node (lf 7315234829) (lf 105563585773596) (lf 7315234829) (lf 7315234829)) (node (lf 1744981) (lf 7822284274044454305838) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 936833944576983060) (lf 16443416757) (lf 16443416757))) (node (node (lf 783713206178758790) (lf 1144008871808360492) (lf 140751985098774) (lf 783713206178758790)) (node (lf 7986405399) (lf 9297969747952281223198) (lf 7986405399) (lf 7986405399)) (node (lf 1728667) (lf 7379562420672666271798) (lf 1728667) (lf 1728667)) (node (lf 115457101795695841518534718) (lf 1044926383417786406) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1543675913) (lf 954870336271843392) (lf 130856380121156) (lf 1543675913)) (node (lf 12684992669) (lf 98967321215016) (lf 12684992669) (lf 12684992669)) (node (lf 1925283) (lf 8265105225299742343240) (lf 1925283) (lf 1925283)) (node (lf 3227943) (lf 138004280311912) (lf 3227943) (lf 3227943))) (node (node (lf 6641602578041397330052) (lf 6198817663272125448220) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259970569) (lf 8264952087519248678956) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 1107970729612066824) (lf 7315497005) (lf 7315497005)) (node (lf 3309941) (lf 972886380290555912) (lf 3309941) (lf 3309941)))) (node (node (node (lf 4899282953) (lf 954849988058832926) (lf 1153003977911222292) (lf 4899282953)) (node (lf 4228243471) (lf 117658213859356) (lf 4228243471) (lf 4228243471)) (node (lf 1098999269854716052) (lf 138550143057966) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 17114783975) (lf 747682760361295894) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161191059) (lf 13087653934) (lf 1107975676206022692) (lf 14161191059)) (node (lf 450613) (lf 9371810767442782191646) (lf 450613) (lf 450613)) (node (lf 6510338135) (lf 117659958689846) (lf 6510338135) (lf 6510338135)) (node (lf 1157564759124213952) (lf 138002668585028) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1279055281468424212) (lf 954873085252239432) (lf 1098997069622706246) (lf 1279055281468424212)) (node (lf 12953575583) (lf 7527136365566029725736) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 9371954907919625748556) (lf 16443613413) (lf 16443613413)) (node (lf 3162439) (lf 1108013062084804712) (lf 3162439) (lf 3162439))) (node (node (lf 127004935774343) (lf 7084306414808068325404) (lf 127004935774343) (lf 127004935774343)) (node (lf 1044949476249747592) (lf 8265006130714777223212) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 891797947766325260) (lf 1957999) (lf 1957999)) (node (lf 3539325) (lf 1153049057083326472) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 90119) (lf 1597475) (lf 6051207673089068548108) (lf 90119)) (node (lf 6715398561535624495238) (lf 7895963154052764991516) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328511995280900106) (lf 7896107278036934131756) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139654017663206) (lf 1044920335097200652) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 13490004101) (lf 1135014319085289502) (lf 8707601874500905631764) (lf 13490004101)) (node (lf 855780147877691534) (lf 9298122869240100470812) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248672326) (lf 9298122879135705120814) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577650871) (lf 891797948437413910) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946329107) (lf 819754099167117364) (lf 8707755005684329529380) (lf 1946329107)) (node (lf 532533) (lf 7896125284738862252062) (lf 532533) (lf 532533)) (node (lf 8523603999) (lf 8265096208204882935862) (lf 8523603999) (lf 8523603999)) (node (lf 3227907) (lf 138004279394372) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 1135017068199903304) (lf 1153049061244076102) (lf 1302559)) (node (lf 12819226783) (lf 9371810772940340330536) (lf 12819226783) (lf 12819226783)) (node (lf 7986815079) (lf 139652339056726) (lf 7986815079) (lf 7986815079)) (node (lf 3342663) (lf 1130537662727225452) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 819744752848519196) (lf 8560181039900245147660) (lf 1335443)) (node (lf 7046766629) (lf 6715398554930970476572) (lf 7046766629) (lf 7046766629)) (node (lf 1062970472298815690) (lf 9298122878036193493036) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1657385143260479568) (lf 85221681168398) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 95118293049483) (lf 963877533915988008) (lf 1153049057888632852) (lf 95118293049483)) (node (lf 92487031301390908245950482) (lf 6420241643651337650206) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798001593970114710) (lf 7822284277342989189172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153056760913527000) (lf 140754333909014) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 810733704834072708) (lf 1008905283517022260) (lf 1153052357497307172) (lf 810733704834072708)) (node (lf 1564843) (lf 9372080983420424912926) (lf 1564843) (lf 1564843)) (node (lf 17248821471) (lf 7896125303430559924288) (lf 17248821471) (lf 17248821471)) (node (lf 3293453) (lf 138003206422598) (lf 3293453) (lf 3293453))) (node (node (lf 15101075613) (lf 1144026468625399884) (lf 1062977069904658536) (lf 15101075613)) (node (lf 46734412161093) (lf 123156577386536) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 698139315229851656) (lf 16577781959) (lf 16577781959)) (node (lf 3539287) (lf 972858892499451912) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10000375941) (lf 954870333855924252) (lf 8781325797102559870990) (lf 10000375941)) (node (lf 127554691563656) (lf 9371756723147742019612) (lf 127554691563656) (lf 127554691563656)) (node (lf 123159329734856) (lf 7379517380278345973806) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724936101521842143284) (lf 698140415546802196) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 9961448981879698046982) (lf 918828892922937388) (lf 118757322686486) (lf 9961448981879698046982)) (node (lf 134702322458773) (lf 7822203200455068467230) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 117659824472116) (lf 1827037) (lf 1827037)) (node (lf 1711436586065690684) (lf 1130538757407031332) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 118208171532435) (lf 1135014320695902262) (lf 1044943972181000260) (lf 118208171532435)) (node (lf 8389107765) (lf 7527055300772736909352) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 9371954901322555981888) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 1130531063778312272) (lf 3440927) (lf 3440927))) (node (node (lf 88255274414891845003001860) (lf 1144030862041055299) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 7895990184446622285868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 118757658787848) (lf 16040960235) (lf 16040960235)) (node (lf 3342691) (lf 972868788104249352) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10134560903) (lf 878300893987373086) (lf 972891878251429902) (lf 10134560903)) (node (lf 130303739076749) (lf 9371810766343270563868) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531270608053633044) (lf 7527172397661583638574) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9298262528114529304756) (lf 1130531059751780372) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14026924169) (lf 878301994572759086) (lf 747687702660694052) (lf 14026924169)) (node (lf 105015642742935) (lf 100066161770526) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 9298023804341949300790) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099733975230) (lf 1130534359494672422) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269787) (lf 1008913531800387648) (lf 1108013059601662020) (lf 1269787)) (node (lf 4362592311) (lf 9371756729744811786280) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 117661435084876) (lf 7852597349) (lf 7852597349)) (node (lf 3195187) (lf 138005085618292) (lf 3195187) (lf 3195187))) (node (node (lf 1368103) (lf 7084261378811794538524) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 100067101294636) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307900154029) (lf 1130481581190922252) (lf 130307900154029) (lf 130307900154029)) (node (lf 3277175) (lf 8707800026287440527368) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1106053) (lf 756694358065217564) (lf 7305649320498383061004) (lf 1106053)) (node (lf 8486322024707295297670) (lf 6420241642551826022428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053954476615417994) (lf 7896125292435443646508) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139654017630382) (lf 1071941932861472780) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 5033287691) (lf 878296496611885096) (lf 1044916484390289428) (lf 5033287691)) (node (lf 1071961176664227982) (lf 6346436652957855711262) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748119) (lf 9372080992216517935150) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310192311) (lf 118757658902550) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3557007381) (lf 900827139937992756) (lf 8781587017975575740452) (lf 3557007381)) (node (lf 516157) (lf 116558836432926) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 9371909859828724056118) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 138004682096708) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399822) (lf 13691543628) (lf 1062968273274765392) (lf 10551960982613777399822)) (node (lf 1581121) (lf 7896107275837910876200) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 9298122900026426048596) (lf 7449927751) (lf 7449927751)) (node (lf 3375437) (lf 1108016360619688046) (lf 3375437) (lf 3375437)))) (node (node (node (lf 872488965) (lf 864776894858919964) (lf 8560226075896518934540) (lf 872488965)) (node (lf 860201) (lf 95667980976156) (lf 860201) (lf 860201)) (node (lf 1062970472097464460) (lf 9372080991117006307372) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662547) (lf 936833944174329870) (lf 16443662547) (lf 16443662547))) (node (node (lf 11610988677) (lf 1134999476013858856) (lf 6125057705276382412822) (lf 11610988677)) (node (lf 12282388627) (lf 7527046288075924013086) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509769) (lf 9371810779537410097204) (lf 123709622509769) (lf 123709622509769)) (node (lf 140753999036632) (lf 891802896575283236) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 7822230220957683957892) (lf 1135014320561684532) (lf 972886382303821862) (lf 7822230220957683957892)) (node (lf 1466523) (lf 7379472340983537303592) (lf 1466523) (lf 1466523)) (node (lf 141302345441489) (lf 116561118134336) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326231) (lf 1130533262130511942) (lf 3326231) (lf 3326231))) (node (node (lf 319523) (lf 14362894422) (lf 140753327816812) (lf 319523)) (node (lf 97926681115941660810297348) (lf 8265105207707556298792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047028777) (lf 738675560167014408) (lf 7047028777) (lf 7047028777)) (node (lf 3490139) (lf 675614715459846152) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 1008892084880957468) (lf 7674584203072756809742) (lf 1105927)) (node (lf 15772000427) (lf 100066027552796) (lf 15772000427) (lf 15772000427)) (node (lf 14430150867) (lf 7896026214343152943150) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576213) (lf 1130493676355878932) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671480971) (lf 13087637548) (lf 1153030366324899862) (lf 10671480971)) (node (lf 1098977826827436180) (lf 9371729702649489375262) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810587) (lf 8265096207105371308084) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345000124) (lf 137999849914406) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782210711) (lf 900825489529700416) (lf 118761215098948) (lf 118209782210711)) (node (lf 12953559221) (lf 8264925063722461151272) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 117661166649416) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 1130534362313244752) (lf 3195173) (lf 3195173))) (node (node (lf 125905692598437) (lf 1135024766928781398) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259987013) (lf 6715425585324827770924) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 1130531058946473992) (lf 16040943787) (lf 16040943787)) (node (lf 3342697) (lf 891787497708224520) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11208351879) (lf 878307491057238046) (lf 1153049057485979662) (lf 11208351879)) (node (lf 1062952877763674252) (lf 8265042150715703230492) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510599237781) (lf 112161863598126) (lf 121510599237781) (lf 121510599237781)) (node (lf 13798732086116386390102) (lf 1130534358286712852) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1712269) (lf 900815593925050414) (lf 8560036937906308562980) (lf 1712269)) (node (lf 1107989974220161190) (lf 9371765731446508404766) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980353237) (lf 8265042165009354391606) (lf 16980353237) (lf 16980353237)) (node (lf 141304359002337) (lf 1130538757541249062) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1302683) (lf 1144019869408149568) (lf 972891882009526342) (lf 1302683)) (node (lf 4228309023) (lf 100066832859176) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 7896161338824648720460) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 17181925592) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 8264852999531353325596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147913) (lf 9297978762848117375020) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127393965) (lf 1130485979237498892) (lf 139104127393965) (lf 139104127393965)) (node (lf 3187075) (lf 1062968268442927112) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 774704902311346204) (lf 8707601870102859120652) (lf 1597573)) (node (lf 335911) (lf 7527046286976412385308) (lf 335911) (lf 335911)) (node (lf 59928820162629) (lf 117659287601196) (lf 59928820162629) (lf 59928820162629)) (node (lf 909421) (lf 140747891376140) (lf 909421) (lf 909421))) (node (node (lf 24740957888523) (lf 819747494782369827) (lf 972886381095862292) (lf 24740957888523)) (node (lf 4362461225) (lf 7084306415907579953182) (lf 4362461225) (lf 4362461225)) (node (lf 135804250415255) (lf 100067638165556) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896665) (lf 1062934734277804054) (lf 16577896665) (lf 16577896665))) (node (node (lf 46732801187861) (lf 12080930868) (lf 1044953871812460580) (lf 46732801187861)) (node (lf 1007679) (lf 139648580960286) (lf 1007679) (lf 1007679)) (node (lf 1843297) (lf 7527172407557188288576) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 138005219033156) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140077751713934) (lf 954875284275494988) (lf 140751985573968) (lf 8191210140077751713934)) (node (lf 1597507) (lf 112161460944936) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 9371954913417183887446) (lf 6912794663) (lf 6912794663)) (node (lf 3178833) (lf 1130538762775740532) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 900805692213452828) (lf 1062968268711362572) (lf 2483134469)) (node (lf 128104447402149) (lf 9371729701549977747484) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436448841) (lf 7527082325669036064814) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 1130531059349127182) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13758734477) (lf 878297596391964716) (lf 972867689532129302) (lf 13758734477)) (node (lf 3557072917) (lf 8264916051025648255006) (lf 3557072917) (lf 3557072917)) (node (lf 15101272277) (lf 9298059832039456702516) (lf 15101272277) (lf 15101272277)) (node (lf 2072827) (lf 1044925280483049499) (lf 2072827) (lf 2072827))) (node (node (lf 3691241495) (lf 864791194952532022) (lf 8707800042780114944038) (lf 3691241495)) (node (lf 2056347) (lf 7895981175048344272936) (lf 2056347) (lf 2056347)) (node (lf 9445746397716005191888) (lf 139650862661696) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3375389) (lf 1130537660177088582) (lf 3375389) (lf 3375389))) (node (node (lf 1368227) (lf 16913031292) (lf 1153051262549065832) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 9371954888128416448552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608430249) (lf 74771354312712) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408225) (lf 8707538817509052563464) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764803079) (lf 1144000075715338268) (lf 1153011674090078222) (lf 4764803079)) (node (lf 1417261) (lf 9371765730346996776988) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 7379562416274619760686) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 85222083821588) (lf 16980549813) (lf 16980549813))) (node (node (lf 11745353871) (lf 1008900885470511148) (lf 1044953870872936470) (lf 11745353871)) (node (lf 4228309031) (lf 98966650126366) (lf 4228309031) (lf 4228309031)) (node (lf 1826971) (lf 9298167918430513791028) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902529118) (lf 1130517866820010022) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 963870386419851410) (lf 12885450816) (lf 140751447654468) (lf 963870386419851410)) (node (lf 12685058221) (lf 7084360464600666636328) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 7896161336625625464904) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 140751448268880) (lf 3326245) (lf 3326245))) (node (node (lf 99517413499013) (lf 1144037459110920259) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 98967589650476) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478797) (lf 1130534357481406472) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178869) (lf 1107960283043233800) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13356032135) (lf 918841536971112478) (lf 7674521155976508391444) (lf 13356032135)) (node (lf 3154468879) (lf 7896125283639350624284) (lf 3154468879) (lf 3154468879)) (node (lf 9003002018649834406036) (lf 116559910174766) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783987) (lf 140747891441684) (lf 17114783987) (lf 17114783987))) (node (node (lf 1543675923) (lf 918841538044854318) (lf 936838887815807012) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 7896071241543333707806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 7896125297933001785398) (lf 16980353181) (lf 16980353181)) (node (lf 17249050849) (lf 108862053597252) (lf 17249050849) (lf 17249050849))) (node (node (lf 33537050976269) (lf 918844288233209928) (lf 1044953874094161990) (lf 33537050976269)) (node (lf 8523341855) (lf 9297978760649094119464) (lf 8523341855) (lf 8523341855)) (node (lf 15906709733) (lf 9298122895628379537484) (lf 15906709733) (lf 15906709733)) (node (lf 3227973) (lf 1130534363923857512) (lf 3227973) (lf 3227973))) (node (node (lf 127005338443943) (lf 6420223628153316507676) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906121) (lf 105564659515436) (lf 128107668906121) (lf 128107668906121)) (node (lf 1135037413930401964) (lf 1130494775330652172) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3416479) (lf 140751984984072) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597575) (lf 878297595318222876) (lf 118756651597836) (lf 1597575)) (node (lf 7046766631) (lf 8264916049926136627228) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386436) (lf 7896161321232462676012) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315726417) (lf 1130485979371716622) (lf 7315726417) (lf 7315726417))) (node (node (lf 9887797121270128132100) (lf 918841537642201128) (lf 8560226080294565445652) (lf 9887797121270128132100)) (node (lf 368681) (lf 7895963155152276619294) (lf 368681) (lf 368681)) (node (lf 8191327264458147414166) (lf 9371765743541136310324) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248985321) (lf 1130537656955863062) (lf 17248985321) (lf 17248985321))) (node (node (lf 99516339626117) (lf 954870335466537012) (lf 9003056033251550101540) (lf 99516339626117)) (node (lf 1548459) (lf 9298122870339612098590) (lf 1548459) (lf 1548459)) (node (lf 193520556818512) (lf 9298059838636526469184) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326217) (lf 17181925444) (lf 3326217) (lf 3326217))) (node (node (lf 1581215) (lf 1008918479804039244) (lf 1153049061915164752) (lf 1581215)) (node (lf 680003) (lf 9298077839840896450600) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 698134917183275016) (lf 15638257831) (lf 15638257831)) (node (lf 3539285) (lf 972855593964519432) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630814725) (lf 918841536836894748) (lf 6051198666989325418510) (lf 4630814725)) (node (lf 127554691580068) (lf 98966515908636) (lf 127554691580068) (lf 127554691580068)) (node (lf 123709085556937) (lf 8264952088618760306734) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329169461) (lf 1098963530759962638) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112711552966797) (lf 864785697394393132) (lf 972868789043773462) (lf 112711552966797)) (node (lf 99517816152213) (lf 6715398556030482104350) (lf 99517816152213) (lf 99517816152213)) (node (lf 778323) (lf 8265060178308352278580) (lf 778323) (lf 778323)) (node (lf 2072701) (lf 1062939682415673380) (lf 2072701) (lf 2072701))) (node (node (lf 47830836371475) (lf 12214362166) (lf 1153049059096592422) (lf 47830836371475)) (node (lf 4362575901) (lf 6641611585233067819048) (lf 4362575901) (lf 4362575901)) (node (lf 827427) (lf 9371900858127027437632) (lf 827427) (lf 827427)) (node (lf 3490077) (lf 140754334302278) (lf 3490077) (lf 3490077))) (node (node (lf 29140078370853) (lf 1008922875703066708) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044231) (lf 7084333445201925619756) (lf 127008023044231) (lf 127008023044231)) (node (lf 1049465172316979368) (lf 1130512367248523272) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3514795) (lf 972867688592605192) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617434119) (lf 878296495940796446) (lf 140747018371086) (lf 2617434119)) (node (lf 59926403915789) (lf 7822284264148849655836) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158341) (lf 7896071250339426730030) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461525) (lf 1130517865612050452) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9597722761) (lf 1144021519279570988) (lf 8781695096670051434518) (lf 9597722761)) (node (lf 65424633258007) (lf 9371756724247253647390) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056395) (lf 7527136373262611120182) (lf 2056395) (lf 2056395)) (node (lf 141304358953199) (lf 1130531060959739942) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 188437) (lf 963875884313002048) (lf 134154915053636) (lf 188437)) (node (lf 16980091053) (lf 7822230227550390878248) (lf 16980091053) (lf 16980091053)) (node (lf 1990851) (lf 9371909869724328706120) (lf 1990851) (lf 1990851)) (node (lf 3260711) (lf 129756868862060) (lf 3260711) (lf 3260711))) (node (node (lf 8412526040113757855906) (lf 6346391615862070296604) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874249) (lf 9297969755648862617644) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792429645) (lf 1130538755527983112) (lf 68726792429645) (lf 68726792429645)) (node (lf 3342709) (lf 8560181037701221892104) (lf 3342709) (lf 3342709)))) (node (node (node (lf 9740205152082650513412) (lf 963857187447791646) (lf 7305649324896429572116) (lf 9740205152082650513412)) (node (lf 7449468943) (lf 123155772080156) (lf 7449468943) (lf 7449468943)) (node (lf 1761367) (lf 139649654702126) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 1130494776001740822) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013723795) (lf 1008913530592428078) (lf 140748494766116) (lf 12013723795)) (node (lf 4362526761) (lf 109961766567966) (lf 4362526761) (lf 4362526761)) (node (lf 8523620447) (lf 123157516910646) (lf 8523620447) (lf 8523620447)) (node (lf 3162371) (lf 14496071707) (lf 3162371) (lf 3162371))) (node (node (lf 1279055281468424204) (lf 963880277192015907) (lf 1108004268877463622) (lf 1279055281468424204)) (node (lf 17114341567) (lf 105564391079976) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 9372081008709192351820) (lf 15906676901) (lf 15906676901)) (node (lf 3211591) (lf 1130538761970434152) (lf 3211591) (lf 3211591))) (node (node (lf 100617059360903) (lf 7379454319987958022172) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044953874296258696) (lf 9298023798844391161900) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8523735147) (lf 1130512367516958732) (lf 8523735147) (lf 8523735147)) (node (lf 3359103) (lf 1153051256106614792) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 548871) (lf 734173611149213724) (lf 972859992279531532) (lf 548871)) (node (lf 8486322024707362447522) (lf 8264898035527627112476) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772262603) (lf 8265042159511796252716) (lf 15772262603) (lf 15772262603)) (node (lf 1144045712696983726) (lf 1130531059214909452) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13490266249) (lf 1144001175226966046) (lf 891794094777991188) (lf 13490266249)) (node (lf 1071961176664260774) (lf 9371909845535072895004) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12617996332616565440534) (lf 9371909855430677545006) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310421719) (lf 1130512368188047382) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 29139004465171) (lf 864790095440904244) (lf 1153030367264423972) (lf 29139004465171)) (node (lf 434217) (lf 8265060166213724373022) (lf 434217) (lf 434217)) (node (lf 15101321431) (lf 9298113876334496874550) (lf 15101321431) (lf 15101321431)) (node (lf 3293443) (lf 129752774836292) (lf 3293443) (lf 3293443))) (node (node (lf 10551816850382935736334) (lf 1135017070347386952) (lf 1153051260267364422) (lf 10551816850382935736334)) (node (lf 17114325167) (lf 7527172394363048755240) (lf 17114325167) (lf 17114325167)) (node (lf 7047274567) (lf 138553498501216) (lf 7047274567) (lf 7047274567)) (node (lf 3457353) (lf 140754334613612) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597587) (lf 819740898585133084) (lf 8707754992490189996044) (lf 1597587)) (node (lf 2751766537) (lf 7084333436405832597532) (lf 2751766537) (lf 2751766537)) (node (lf 990906280989769868) (lf 9371909854331165917228) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1990771) (lf 137998239301646) (lf 1990771) (lf 1990771))) (node (node (lf 112710479093899) (lf 1008898681950502947) (lf 9003074038853966594068) (lf 112710479093899)) (node (lf 12282405043) (lf 6641602572536254922782) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509781) (lf 7896071253637961613364) (lf 123709622509781) (lf 123709622509781)) (node (lf 140753999134952) (lf 747687708499165220) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 954848892909928580) (lf 1008913530995081268) (lf 891803990382641190) (lf 954848892909928580)) (node (lf 1564827) (lf 6420241649148895789096) (lf 1564827) (lf 1564827)) (node (lf 15101305049) (lf 8265060184905422045248) (lf 15101305049) (lf 15101305049)) (node (lf 3162383) (lf 1044943975603830854) (lf 3162383) (lf 3162383))) (node (node (lf 1843393) (lf 14227767363) (lf 1071984269159415912) (lf 1843393)) (node (lf 46734412128261) (lf 138549740404776) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577781927) (lf 1130484879457419272) (lf 16577781927) (lf 16577781927)) (node (lf 3359067) (lf 8559955857719852957704) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 963856087936163868) (lf 6125057700878335901710) (lf 11074117765)) (node (lf 1400875) (lf 7084369465202851627036) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 7527091332868290822190) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 675621316220600340) (lf 16980549875) (lf 16980549875))) (node (node (lf 1215988393071165446) (lf 918841537910636588) (lf 1044917583901917206) (lf 1215988393071165446)) (node (lf 846776247694688404) (lf 7895990176750040891422) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810643) (lf 123157382692916) (lf 1810643) (lf 1810643)) (node (lf 141304224719085) (lf 140748495478820) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118209782145171) (lf 1144014371850010678) (lf 1062958370958917700) (lf 118209782145171)) (node (lf 4094009373) (lf 95668786282536) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 9372081002112122585152) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 1062963871671484496) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414894044026257412) (lf 1144030866671910996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 8264925065921484406828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 118756383612936) (lf 15906726091) (lf 15906726091)) (node (lf 3178857) (lf 8560036922513145774088) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208302727) (lf 819741998096760862) (lf 8781587005880947834894) (lf 11208302727)) (node (lf 846771849111306380) (lf 7527172387765978988572) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1531287650685304852) (lf 109962840309806) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2023543) (lf 1062934734143586324) (lf 2023543) (lf 2023543))) (node (node (lf 1712271) (lf 864786796906020910) (lf 7305658340891777351716) (lf 1712271)) (node (lf 135802505322663) (lf 7896026205547059920926) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980386013) (lf 9371810780636921724982) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099197104318) (lf 1098969578946330662) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 237595) (lf 1135012670153392192) (lf 140753058463812) (lf 237595)) (node (lf 4362592303) (lf 7084369471799921393704) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 123158993305676) (lf 7047258181) (lf 7047258181)) (node (lf 3277113) (lf 135254427000950) (lf 3277113) (lf 3277113))) (node (node (lf 88858040197222780681601030) (lf 7526983236581629083676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455614601) (lf 7822239236948668891180) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127590605) (lf 698139315498287116) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309943) (lf 9076734907762302648328) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1138821) (lf 756690503801831452) (lf 7674584201973245181964) (lf 1138821)) (node (lf 1384489) (lf 6641602571436743295004) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 8265060173910305767468) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983726) (lf 1130534357749841932) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9597722763) (lf 783718697226534947) (lf 1107966880113000468) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 6420223629252828135454) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110881943) (lf 7084369478396991160372) (lf 122610110881943) (lf 122610110881943)) (node (lf 9372058511608756486326) (lf 138003206029334) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5704491029) (lf 918833290969448500) (lf 9002947946860493013028) (lf 5704491029)) (node (lf 499739) (lf 117658348077086) (lf 499739) (lf 499739)) (node (lf 14967038111) (lf 9298167919530025418806) (lf 14967038111) (lf 14967038111)) (node (lf 3416479) (lf 134150821412932) (lf 3416479) (lf 3416479))) (node (node (lf 86441664369572064459407374) (lf 13690830915) (lf 1071975472529522768) (lf 86441664369572064459407374)) (node (lf 17248559295) (lf 8265042157312772997160) (lf 17248559295) (lf 17248559295)) (node (lf 7449927719) (lf 9371954912317672259668) (lf 7449927719) (lf 7449927719)) (node (lf 3391821) (lf 1130538762373087342) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483101701) (lf 878307490923020316) (lf 8707800028486463782924) (lf 2483101701)) (node (lf 7046766601) (lf 7895990175650529263644) (lf 7046766601) (lf 7046766601)) (node (lf 1062970472298815628) (lf 6715425586424339398702) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16443662515) (lf 1130517865209397262) (lf 16443662515) (lf 16443662515))) (node (node (lf 13758472325) (lf 1144006675268616232) (lf 738672806824542230) (lf 13758472325)) (node (lf 16308953267) (lf 94568603549726) (lf 16308953267) (lf 16308953267)) (node (lf 15101272279) (lf 7527172400960118521908) (lf 15101272279) (lf 15101272279)) (node (lf 140753864818904) (lf 1130512369127571492) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 954862087519248516) (lf 1144013272338382900) (lf 8560181054193896308774) (lf 954862087519248516)) (node (lf 2056371) (lf 7527046293573482151976) (lf 2056371) (lf 2056371)) (node (lf 15101272273) (lf 117660629778496) (lf 15101272273) (lf 15101272273)) (node (lf 3375385) (lf 1071965573368102982) (lf 3375385) (lf 3375385))) (node (node (lf 352291) (lf 15033172035) (lf 140753462034542) (lf 352291)) (node (lf 97926681115943859833552900) (lf 9298122875837170237480) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282128667113555558440) (lf 1130493675550572552) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539291) (lf 7674521149379438624776) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1006706695) (lf 1134996726765027356) (lf 972867688995258382) (lf 1006706695)) (node (lf 11745452171) (lf 7896026204447548293148) (lf 11745452171) (lf 11745452171)) (node (lf 16309199059) (lf 8264961095818015064110) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576181) (lf 747682760227078164) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222795) (lf 954870334929666092) (lf 972891878788300822) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 6715425577628246376478) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827027) (lf 8265105214304626065460) (lf 1827027) (lf 1827027)) (node (lf 9445872513899808129212) (lf 891803996086911014) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118209782145159) (lf 918839888039215168) (lf 1044949469739221060) (lf 118209782145159)) (node (lf 12953559213) (lf 9297942731852075089960) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 123158724870216) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 1098992668690514000) (lf 3227941) (lf 3227941))) (node (node (lf 99517145063557) (lf 1144031961552699459) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 7084360466799689891884) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 1062934733338279944) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3285391) (lf 936823494653018120) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 900806791725080606) (lf 1153052356020912142) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 9371846795140289593372) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704738771093) (lf 7896125293534955274286) (lf 134704738771093) (lf 134704738771093)) (node (lf 13798732086116386390070) (lf 1098963531162615828) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1712265) (lf 900815587818102830) (lf 8707610890496253411364) (lf 1712265)) (node (lf 1107989974220161174) (lf 7527136360068471586846) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832803997) (lf 9371846809433940754486) (lf 14832803997) (lf 14832803997)) (node (lf 141304359002305) (lf 140748629696550) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1269907) (lf 1144019866924638272) (lf 8560226107782356140102) (lf 1269907)) (node (lf 8523341879) (lf 7822239234749645635624) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 8265096220299510841420) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 1062977065811017832) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952352403462) (lf 9297870667660967264284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668971721) (lf 9371765739143089799212) (lf 128107668971721) (lf 128107668971721)) (node (lf 1135037413930598604) (lf 738675560435449868) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3219847) (lf 1071975467697684488) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 878296495806578716) (lf 9076536751577721241612) (lf 1138823)) (node (lf 2751782921) (lf 94568469331996) (lf 2751782921) (lf 2751782921)) (node (lf 44535388872717) (lf 123156845821996) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944145) (lf 140754333827084) (lf 7449944145) (lf 7449944145))) (node (node (lf 24740957888517) (lf 819747502097350696) (lf 8560181044298291658772) (lf 24740957888517)) (node (lf 385065) (lf 7379454321087469649950) (lf 385065) (lf 385065)) (node (lf 118211661586583) (lf 7896026217641687826484) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001705) (lf 1130533258909286422) (lf 17249001705) (lf 17249001705))) (node (node (lf 99516339626131) (lf 12080144436) (lf 1062968270321975332) (lf 99516339626131)) (node (lf 94905178124558540946620442) (lf 9298113863140357341214) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 193520556818512) (lf 109964048269376) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178761) (lf 17180426267) (lf 3178761) (lf 3178761))) (node (node (lf 1302685) (lf 963882476215304259) (lf 8707908152260916215888) (lf 1302685)) (node (lf 565315) (lf 7822338313941447966760) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 9372081014206750490710) (lf 16040927463) (lf 16040927463)) (node (lf 3391829) (lf 140754334679156) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 900827138327379996) (lf 140751985016844) (lf 4630618117)) (node (lf 128104447402121) (lf 6715425576528734748700) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223437) (lf 98967723868206) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 1062934733740933134) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049477) (lf 810742501865848876) (lf 8560027923010472411158) (lf 95118293049477)) (node (lf 7852171301) (lf 9297933719155262193694) (lf 7852171301) (lf 7852171301)) (node (lf 14564368585) (lf 112162266251316) (lf 14564368585) (lf 14564368585)) (node (lf 2089211) (lf 1044925283906158628) (lf 2089211) (lf 2089211))) (node (node (lf 5838725143) (lf 878307492667850806) (lf 8781587019075087368230) (lf 5838725143)) (node (lf 9224227824150015983770) (lf 8264916056523206393896) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 7896161332227578953792) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 1107994370387132486) (lf 3391773) (lf 3391773))) (node (node (lf 1400995) (lf 17046683715) (lf 1153052362060709992) (lf 1400995)) (node (lf 12027736550504384708614) (lf 9372080988917983051816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241481) (lf 85221278515208) (lf 15638241481) (lf 15638241481)) (node (lf 3440993) (lf 1153003977105915912) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1543626759) (lf 1144021518205829148) (lf 7674593210272011567118) (lf 1543626759)) (node (lf 3020201997) (lf 7379562406379015110684) (lf 3020201997) (lf 3020201997)) (node (lf 16309182611) (lf 7527136368864564609070) (lf 16309182611) (lf 16309182611)) (node (lf 16443547861) (lf 137998641954836) (lf 16443547861) (lf 16443547861))) (node (node (lf 96217938911371) (lf 1008913530458210348) (lf 1062968269382451222) (lf 96217938911371)) (node (lf 3691307031) (lf 7896017198347805163550) (lf 3691307031) (lf 3691307031)) (node (lf 1728715) (lf 9371954894725486215220) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 118758397141030) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 963870385950048390) (lf 13087801408) (lf 127557845188676) (lf 963870385950048390)) (node (lf 12685058205) (lf 7379508369780556333096) (lf 12685058205) (lf 12685058205)) (node (lf 1990891) (lf 8265096218100487585864) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 140754334384208) (lf 3162407) (lf 3162407))) (node (node (lf 125906229502117) (lf 1144052852273938499) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 7822230229749414133804) (lf 57729796874309) (lf 57729796874309)) (node (lf 8389501005) (lf 1098963530357309448) (lf 8389501005) (lf 8389501005)) (node (lf 3195253) (lf 140746615717896) (lf 3195253) (lf 3195253)))) (node (node (node (lf 7305658333200028598407) (lf 10603749406) (lf 972859992816402452) (lf 7305658333200028598407)) (node (lf 3154436111) (lf 9298077833243826683932) (lf 3154436111) (lf 3154436111)) (node (lf 1098997070630109332) (lf 117659421818926) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577880279) (lf 140754333892628) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 11677319203) (lf 118758262210596) (lf 10134659219)) (node (lf 4362526773) (lf 8265006123018195828766) (lf 4362526773) (lf 4362526773)) (node (lf 9298167940976408625308) (lf 9298077847537477845046) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249050817) (lf 138001997414468) (lf 17249050817) (lf 17249050817))) (node (node (lf 10478020865789331144716) (lf 13422362691) (lf 1062968272603676742) (lf 10478020865789331144716)) (node (lf 12953575607) (lf 9371765736944066543656) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 9371909871923351961676) (lf 16443580645) (lf 16443580645)) (node (lf 3293509) (lf 1099005862830047336) (lf 3293509) (lf 3293509))) (node (node (lf 100616656707719) (lf 6641584557038233780252) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044953874766045382) (lf 7822284272944942678060) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9298226494919463764140) (lf 85221546950668) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3441021) (lf 8707908112678497615880) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204363) (lf 810737553593761820) (lf 140746884153356) (lf 1204363)) (node (lf 57727112241161) (lf 9297933718055750565916) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124497688531386380) (lf 8265096202707324796972) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893033) (lf 738675560569667598) (lf 893033) (lf 893033))) (node (node (lf 10537246859) (lf 11275624488) (lf 9002947938064399990804) (lf 10537246859)) (node (lf 532525) (lf 8264898036627138740254) (lf 532525) (lf 532525)) (node (lf 9076798002144061571222) (lf 7379562419573154644020) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248985305) (lf 1107970730551590934) (lf 17248985305) (lf 17248985305))) (node (node (lf 117108525670533) (lf 963869287243235380) (lf 9076843009546522525732) (lf 117108525670533)) (node (lf 1548443) (lf 9371909846634584522782) (lf 1548443) (lf 1548443)) (node (lf 23623114832) (lf 9371846814931498893376) (lf 23623114832) (lf 23623114832)) (node (lf 3178765) (lf 936857584546742342) (lf 3178765) (lf 3178765))) (node (node (lf 1843359) (lf 1135019264605519939) (lf 8781713142954398154832) (lf 1843359)) (node (lf 1630403) (lf 9371864816135868874792) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 1130480481410842632) (lf 16577847527) (lf 16577847527)) (node (lf 3359063) (lf 666607516205088776) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9463472261) (lf 10469531676) (lf 6051207674188580175886) (lf 9463472261)) (node (lf 1044928033423917192) (lf 7896017197248293535772) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027432137) (lf 9297969756748374245422) (lf 14027432137) (lf 14027432137)) (node (lf 13724936101522781798452) (lf 1130538755930636302) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7527046286980775231620) (lf 878307491996762156) (lf 8781397859094644441110) (lf 7527046286980775231620)) (node (lf 134702322573477) (lf 7084333437505344225310) (lf 134702322573477) (lf 134702322573477)) (node (lf 778315) (lf 9298077846437966217268) (lf 778315) (lf 778315)) (node (lf 1711436586065756268) (lf 1130533259848810532) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 47832447049751) (lf 13087719478) (lf 1153052357631524902) (lf 47832447049751)) (node (lf 8389140541) (lf 6715398561528040243240) (lf 8389140541) (lf 8389140541)) (node (lf 843843) (lf 9298122889031309770816) (lf 843843) (lf 843843)) (node (lf 3522845) (lf 118761215713360) (lf 3522845) (lf 3522845))) (node (node (lf 88253503491431971867082756) (lf 1008922877850550356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575462789314) (lf 7379481350381815316524) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925227) (lf 936833943771676680) (lf 1925227) (lf 1925227)) (node (lf 3162467) (lf 8560027915313891016712) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764917767) (lf 878297595452440606) (lf 972886380693209102) (lf 4764917767)) (node (lf 95119232770189) (lf 7896071240443822080028) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327135158293) (lf 8265006131814288850990) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461493) (lf 118757658886164) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171597) (lf 810743601377476654) (lf 1153049058022850582) (lf 1171597)) (node (lf 65424633159703) (lf 7084369466302363254814) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 105565330604086) (lf 1663131) (lf 1663131)) (node (lf 141304358887615) (lf 1062940781927301158) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 188425) (lf 963875879145463872) (lf 135254426697796) (lf 188425)) (node (lf 16980091037) (lf 7896017203845363302440) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 9298167929425630068808) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 138004548747372) (lf 3309863) (lf 3309863))) (node (node (lf 8412490009117514285188) (lf 6420178592157042720796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12101532530700077023240) (lf 9371756731943835041836) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 68726792233005) (lf 140747891343368) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162487) (lf 1153030365385375752) (lf 3162487) (lf 3162487)))) (node (node (node (lf 11342520455) (lf 1008893184392585246) (lf 7674584206371291693076) (lf 11342520455)) (node (lf 61026049777679) (lf 138548935098396) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426781003847) (lf 8265096203806836424750) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114783927) (lf 82467935707158) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161207443) (lf 1135014320159031342) (lf 7674737337554715590692) (lf 14161207443)) (node (lf 532535) (lf 8265042151815214858270) (lf 532535) (lf 532535)) (node (lf 6510338079) (lf 138550679928886) (lf 6510338079) (lf 6510338079)) (node (lf 3187075) (lf 14496784452) (lf 3187075) (lf 3187075))) (node (node (lf 10537312397) (lf 963880284506996808) (lf 140751985492038) (lf 10537312397)) (node (lf 12819292335) (lf 7896071247040891846696) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 139652204838996) (lf 16443547813) (lf 16443547813)) (node (lf 3227975) (lf 140754334580840) (lf 3227975) (lf 3227975))) (node (node (lf 127005875364007) (lf 7527028272577902870556) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560262142083443769480) (lf 9371810775139363586092) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8523735087) (lf 936833944040112140) (lf 8523735087) (lf 8523735087)) (node (lf 3383707) (lf 1153052355618258952) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p38935 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cfe2ba9310a67b16341d9533b8aae182299cc46116b94cde16b9304a66b0e7c2cd83ed078548160da9204a6671f8c06447c1a56618a433887c10ec1496e34282f088f706d492d447788ee131c23d53318d0a1282997c3b3265b0324395877ea657151c304532989ae134424d532781c64132992c31d05094c8e16d8670a6430b5c0f6531b88de4c6c87a52b3835a4aca96ec59b073e0fa496e531f8aa61554014531d87320b7c972930525eb4bd43c1525d873e16641f4925ca63715bc88747e78c0a0b9e33a856085c70b8c17383368f831db43f447778fde1f042a146738b220e6497284830f0619cc3d887e6841706d410547098e121dda98cc6710fab1f5498bc7ed0fbd4c5600f80bea62706b402992b38b264aca988c5c50be54c3e1cb803107594c362e28608a617165c30453098e6e1d0a94fc251066d1dce94f8772a60f060409653038b360e7c1f483c2a217442c9819108a60b06b42ca81eca6071a8c889530184ee07aa97fc27301b54bf63c192f503d54bee0bf804524fd4be63148670a5ef057c85952f58f621d7a979c4d10849123e2cf868f0aae183a246c48f091a1382978c5af07664bbe94887c6a5db09e40f544a383220552250c4a1099e128a975c0750c5d4ba6226849ea5af0b7c96b52e7805e00b480752e58b22120c1da419383264b12971c7b10e354b86032808885e7169403483c485e30bc419182f2a5af06b496b52df818a1f8e3ad872b8fc61caa96ec49307894b6e008800d02a14b660068152a5af162402e81ec877f0e7c1df52d580de0f0a168c1cf02460b36168831b05994b4e0b486b309fa0dd436b91c90315481603a9204a5a312441df4159899613141c186e482ab056400c8154a4bf19fc92f52cf8366011c0ed45f981ee04922fac5f90a8e17d2966c43d09ca10ba965c5870b5d4b26174823ca58f0dfc17552c581ee054a961c76d0f99070e0d5803504ba070a960c0f702554afe09082caa57b06d4106c5a704194aee1bc921ca573113c31a52b78fde1f5a95ac1b7049600a294dc05525354ace16c81eca563006c2b052af8b2a0ece1cc83b2a55b0e6403083b48fb31f3c3ec52ab854e0cda954c31f0662099a953c1b50b461582952c05300aa44ba951c60d0e2d4a8603e874d8e9a4a7e3f78718a53b18343e34795a5221e5294dc399076601f43bd87ed0e2d4a661ee83d11b794a5e12482848fe70ad473847eb88c61fdc3ccc7eb0f3118c62b086b90c621382387c7f30e1e4a563da851aa5270cfc36043ab872e0eaa948c7ed0ef54a3e26684df084d4a3616c8b68a51706ac0e146c18d621b02944c2850c114a1e35883450d8118b635c862ca50b0e5c2b383d707554a0e391874e8c5b18b427052818cc21b3293fc0f7024d49f628883890dcd49ee2758426a4f31adc286868d0dc949de0b4836d026a062a93ac3490bbe1b12939c6b509da194c368527186fa1b9a3a2c4890e071c443a246cf89e21b3a097c6b50d9a1b3c315857b0ac104a60948011025d1c0600587030e0149be2e5840ca4cf01cc933526d8d6e19d437284cf0c6949ae28e86d924d31ff43d947338fd61cca933c39f093216941e35265870e1ba2931c579046a16f2930c569038549061cf9240a4bf0e0c371525d89220f1292dc59d041549661578336a4af196c3555255854e0bb2929c01f02a51e8e0b587a2a4a303dc0ab46e98d6e1ba23b3c7cf0ecd0f061cf83c0a49f113427047db8492099a384c7090fb5493671d8e3909c1492e92387c8a4931ec43bb52478fde1d321e0c49307c60f02922c3e52487166c91d524189260f8c1e2523f81f20cda3aac0f700920b14095470d8e1a1d52048c17101211e8e270832103051d063d18740a47b0e7c1e0523b873e0f0a91cc5a1246f16a4143522b836a48da317c39f24550afe15f857f0c5e199291bc20b0b3a16a41fe523589fe305a910d2210e8148ce2fd828a8e2b1c543a052318afa17ca35fc6b10d7d48be2e28604a45b1adc10685a30b4e1ba2915c5a9078548a62d3820aa44f06d4106522581fa0542911c0f702a148863ff87b2a43f047c08c8028a43b0924145521b89d611ca90cc39f078d485e8ff851ca42b0e7c2d483c6a42706d42d4820ca423139421e8426a41f1bc437986eb1a8548363ba87238fc61c8a905c4e5084d482635a86cea40f1fbc3b952058b52082a901c7b30f3f1ffc3cf52018e6e1ed238ac7150f6614728ffd1cd0f691e8e3ff87f08e231c443d151fd8eee1ec43a951fb89e210b28fcc34f23bd47de2dd84008dc71adc37151f58ee61fbc3e451f38b8a17c28f8c59f0c0947be1248286839b09242f581cd04d147b62a885570c0947ae2a285470c0947a638987f8a3cf024c2e891dea3a70d1c8e951e58ffa1fc28f1c2f506560a3a8f0c1b703720cda8efc24904d9477635a835d0bda1b42361c6b10d851cde3fa8736a3b707248ecc35504cd475e1d083a309c147562248488a3a7176436251d1854e1efe1248355066d05ee0b3817a888f111c27047578e9618363f687568c17182c2a7860c8dff1bfc3df8542a39f113423a51cd8fea1fca8e5c7ff0e81472640187478f7a1d1a3fec7ff0ff9471e049826ca38b0c6c17651c38ffa1c543f886c4a3830d5c164473d86aa09a2389c7130e7946fe0b3833d02f546f60b484ff06d2062a8ddc4070849) (ReplayFast.packedGroup 6 0x11ac53482cd0c4632c408690828c571abc31586ac8e170554674819d05fe345a234c0f7258a1f3c0c9815702da067c0cb82e103f212ec2fc846f08d2498c23682c906420d541ac91d709c200a420584090ac217d42c0427b84f60c5e1e883cb21f109ee032923d23a509d6957924082eb188c1cc813120a23ad475c911f2026420c02d8591011600cc1d9877f0f0a1cac06480c704ea09ec0c2815301e61c2c0d8897d0902062c3a18317067205d40c18830a5df0ecc9779364a63b188c88a531b8b721a6c35086350ac14c161bf82eca603027c01452eda482165413b92aea5cb47343b752d58b2e48ba95cc0c90fc607aa957c7850ec207aa940c22d042a43b293ac5a30411498688083cb21ed48b699981eea3a7188c88151c385a605523ffc5a907891fd62cd83c48fdf1ac48e1462da3ae18b23f6c06324751f962c4936a8faf1634976467380be19ca3e9c1b524591f3e03887d68f8b013c98d47c185b21f023e1c05326011ef6030931c8f770e6497247b180c24cda3d7c1ab24c11eb635892748f571ad4940418782d2061a0c6c169031907060d581c0838f06ac0e341bf835606fa0e2c1ab038905f60b3817c82ef059c0bb417982ce05e21d4c39707510ebe1cb83ae831f05a40c7418b82d2062a0c4c169031107be0d681ee83cf06b40f343b587320ed20f5c1ad03d507a60d681e88db71acc36d46d78d661b5a36ac6b30da91dbe35891d2876f0e641db46c58d621b1236cc6b30db11d263b787488e7f1dbc39f476b8f7a1daa3c9c7bd0f751db63de87928e171db4385471d8eda1c72382c7b10e091c1e3d887068f071ec43c147258f621c923c8c7d30f211e1e3e987868ecb1fd43b243178fea0c5a3c7c7f50f1d1e263ff87888f531f3c3f242a58fde0a92390c7ef0e4110163f684048dfb1fb437e45438f8a150a3d3c7c30a85130e3d784c28f171eac26147898f4e130a3b5c7ad09851d963d484c2880b1e2420247058f16101218bc76b062d0a963b282a480171c1400546fd8dfa002a383c70700151c2e385800aa53b155c2f8527d8b420efa93cc05b267949c6030930485e70e7c179526f873e4b52931c6b92571070e2b681c2a48301849575229874249ba367c6b50d9d484e35b9270878301cc1e051dd80e64902889c59d24c504060b781008c6b1ae431a4253836e094a370c6b70dc11b9635b86e48dcf1adc3734209836a0822103c1b5040d10361d0840c830705ac0c141e38366078a0f0c1b303c107760d981dc83bf06cc0ef4205836a08122e7c6bb0b9d1b3635a86cc8d971ad436546c98d6a1b221e2c39f078911661d1845883b706cc0ed419582da0652368c6b50da144461a586c2a21701c491451098b4a4d4287fc38324f143d635b927ca1d301d4909504d89e24772823c05b00c2411a393c32b064a0bb2138c27121fe1c9c02d904c878f113424d427184e20f1c9a283eb221142ce9a38770878718a43214271878643a488583c721ea159c1e4858904e2499c888936b00b24c9a1e1c39f078e09c40329369078541369b7904c83db16240d6929d03d909c61e390b326be019c13880e3209a015c317872684e342cc88483c707d6444c02f90fe84d709ac18e8270a6bf42cc874805d222644229a2c5a9078e4746034923aa2270f1c393910b26be0fac887c069221b168491d507f87d60e7c24882f2a01f17142f747df86fe4742393d10b21fe1f7c8858727043a4dc487f858725e11c9e88590ff0e4e1f7e1e690f48ef703f40ab4727a1d21c9c88493670ef51f5e07b93728ef7444488990ff073241fc9b8910b045a4b2c3e387ed0ef64b948598587076a11f41e3806701ee055c17082d30fbe010434f910f0c5219bc3eb9343096e49fc8e0812a8faf442c87f8587073241fc9b8822d25961f1c3f6877b076a11f41e38067216603dc0ab81f10da643fc99e860b22191c9e87483c700ce43fc885815d216644249b887d7041a48a4174849504e6083c0aa92cb030a06443e3904d0fda03a43939345201d1f5e888910b045a444c884910b21fe1a7c88782b926ca18a43e487ef0fae4d2487a47618eda1d8297bc21d25ed4dd623e8156a6e70ba40ab5371a216159c87a536f81c60f1a9b6c50d24c94dae10e92b3253b4a742d75229836a0ba49144ceb85b6120c67552d18b4a4b42990c7b50f2f1fd43cb462d8c5a138407f8458875b0e5c1d652fd835a07b297bc1ad0b124c82976c1ad267a09fc97e420d80e206d4174820c9f7705fc09247cd835a4bb21e3c7cd22123eec97b87cd073e3eec0af90b300e60f1c9b4d10b0b424d7e30c910ca637162498052f789264bda973c06f24311f367dd816122123eec87f815f2166015488583d5045e41fc98d92fb25ce01f438e876d0f9a4d94887869f22254c6e02a910b07aa08bc98d90f526be4b2a9b3c69922254d962b292caa6c7171436e8604a6c3171c270535f8062442c11787cb0e371ec438d807ca6bb01d490a535ba3ea4b2a9acc6c70bdd4b0e961871ca6af1d842a1876d0f894b7603992dca6ab11a427053538b364d361cf934ca6a30e7c039849907894d3e2758474a69b0f241e147c18436014c2c987c0a4d713f4935534b846e02229a4c56f08c2190a9a3c7ed0e4d4d1604580c4a687010404447698ffe1da418b53418b721582980c1ad042e4c02396c76d0e59)) (q (ReplayFast.packedGroup 6 0x43ca9c7c58d271b00b494d45cf880e173a9c5c2a705dd4e261d693878ef21c7403e538580de490a9c1c07d254607aa9c0c58d25354dfe1f2926ea6fb16a4104537b8dfa1c7c04e537780b24de29b9c03504ae4a2a9b8c3f5008608e497043b788fa0eda9b7c05d05ae4bf29b4c49323c54d7e2bf81e0a49700f41e681c524964b2a9adc2a706fe0bba9aac4c5093d4cde2a2923aa66b010c044532d86aa477a98ec0b508514be60338088a5ef165c2de52f58cb6498a978c57903bd4bb62ce8579255f082c10481e10fbe077a93ac0692669447602181da885f01a4921421f8b12087c0f544298852132421742758b2a018413c8274a1f3159c9ad846aa0970a0c2d192268f9f0a0c93a478587020bba319c4570c660402236c46d26a91ca63238560818f031c39440cb8f66146a063c0cb0f9e08dc03380e90b3a082413980c707ea0f24138878500b643dc808808b082e00dc82547858f9e031c2d58784a1670ddc1c950138a361d943da47cf84e2031c1e480cb00ce1f3c957862321f2016c38585a32242021c0748209202609cc0458037082e032485983ab0ade1a7c88e52afa42a4452916c05b24f209f499652158c4609c28e9c2a7058d43b62d38208a1cb0abc93147cf84e21f3c8e950bb84a21582840c5870ace4bc2827c54f0bdd1f3e065806724291e163c2922d22051e161f583ed2229032e065872984e2031c82783f50f9d032e06383c904e21ca402d80cb21d60fd4876858707661df43bf87210e5603a43c2500b8cb611c23c2d0e520164abc0458037013a0a4c06440cb8e52016c06383c924821e143b0859504ee07bc3bf872b019604d4394805b018e0f2492087850ec2165413b877f0e56032404590bb2101439e0998700a17742ec0654729818e09c439490e707da188c876520d8ad6022c01b825b013a48341d5472984e2031c39491d3245b0fd4880507da68e41f2394c3c907da03a4311827700b243e4809808b006e105c0648729240e1c841d5809d0a6e0a749b7511f8a2a06a288dc471025542ee0c291c303dd42c69a380c4a15f0e0c19b5083a3da1a3a81fc4e70d91401639b91be9d6b0194962497d80ba4bda3fac4e308e51e0602c92ec8e0f139421240c784e2031c75a80670e0e40fc3c08089008225f23c0c2370f9d1c1e13880c70e0e3ad403387ff0f0208dc044802b007e16741048273200a01045c487f50d420b341838cb0a00b42c4857900500b6022c20b904ba0960322828c15d21051e0613880c70e0e3ad49b480670ffe474c98e80570c46414489085910f76120c16d869f0f0244743d492f8a0a7046c08050518c46447c34c9120a02f15942d7446b806e11aa75ad051202e41448298eb521d5414e063870720a642ec97a92410f0a1d842ca805b026a09dc0f751078ade0eb285dd2410efe1cac02d82770192022c840c0e92009414e8299050a0fb04cc0625053a1f6441c351910095c304e409b8ae0a0a31c1c11e9281171135366a6813919d141265c68137152d40f613b81ea8feb057484047078e0e09c43fa90fb209125f60ae903c8feb25f482880692236185c82947078fea031c138870700ce1ffc85d823726864d7c351933702ba41f285dc70700ce1ffc18bc31704e11f8e2ca827724591c1e13887f523c61c1c41883cb21ca1fd48f187e30e0d002e00580c88fc7085435180c72176015c88385950f621d7c3c183b7026e1f8a383d1e3018e09c49b992810e0e4ddc02b80e926e24de6045936ea6ef16242ca9102a6e7439c1e890eca6e3404c1e8900ca6df09dc95c47f58fea09c29b5c137076d4da631190b6a6cf14dc1d5535fa1620f2c857400b8e56002a9a2c4732667135c21347f5a4c201a43fa90f707ae4452964c2370b79478e034923ca1f701a43fa50b98a22065282ac40901213abe7568eaf09c11c1e85b83d1216111a61bf91e284f70b5c16c90b882eb1c1c3af40c784e201940ba8011005600fc13d934502a606149648469018e405e82786a320a9031e02d92f5018e442c2ce820904e6032c394872b240e1dfc1d985370b2243ec80b90f3882e0eaa063c05b20164394957808b018e412e394872b240e1dfc1d58537076511a69648175002201940a9818502ae4d1413d87f5007e00ac138904b201a43cc0458417033e11a42ce933307521dd4391809d04b644149a8c5750b794cce22d84bb220111a616993332096403423490e6a68b019413d87f504e249843518271220e4cde1e590fca667085487344698116016413b8468a093412c1e5904884f74b2403281750022054c138827b171206741848d16a64f2e3c21b8b86a5eb016c920877f0e5609dc06552c9810605d2957d00b082e439218bc31722060f5c879528580b209dc2c481eaa23716841e2497da0a20f4482547e380b209dc0f587e301951c2e311861b223505d6138817512fa1c2a8e2d24125ea49c24bed2e100ca48f411b8831208e1a8c82a80e9046e083c4be4eb9a38a0e4a4bec97d1d6b1a8c878497d8b2a09dc0f5875b0e56032404586a3203120c635191068e1709c40ba8065247a0224074820f046e4404823904f202243ac13b808b0b2a4ae2234c0c50fc6079a0bac0650112019498e823d036a11a413d817525921c2a0bac065247a09ec98e91d301d205d23e7c62320a111ae20b928482eb05d429384bb09de) (q (ReplayFast.packedGroup 6 0x2f5a7c8c61f0c2a3dcc7c886a31ec152760b08e58a8a313fca28549b8056137c26a84cd09b6526403e805500a23abc73c92dd1d6152660af8eb11cf24b7475583cf1d59525e0738da0a92b036c9265493821a2f4aa43c59d0411520e0b08e54a5ff124417748c1863e0cc4136816f02e24bfc46081b328ea00a4a41948704b618547065487899a137c216833102d60c9c7048f81290e0a1c76f827911ea026c40e5487846a51de30c8f6e918b039c14548c1a5fe0c7c198826d02de0c9c0b8949528e62314a49828b050e06d4014948728e605ac40b8e091d7a3c1c04c841711823d1c7b780e528ee088c6e75493a8e622d40b8816d01b605bc0b89491036a23340145473a92651cc704549589be1334216549384ae096c75e5491a92209f413b8ee2a923137c26a84cd09b6388413c924ca91f05c40b680daa9133b2c13b8e24a8eb05bc0b89488a5ff4bfc18f833104da51d40b781712906096412d8def036600a42a581df041e523c3108dfea91f096c1cf8dfb1bee37cca4780610b2a03946ce8031079e522aa47c5590aa6523619883272511522e0b8816d01b609cc9c1548983be06cc2a58028a9070c7c198826d2905521e0739484918b05bc0b888c5118e00a2a42d485083210546fb54859bfe106c77c548382de05c446688c900515206a408211044636c2a40cea7042e36b2a3fd47f044a0864753547f9d6e084476d52ff863e0cc4136947502de05c4a3f80291e0e0c7c198826d1dbe06cc75e82111c12095c445855509be13349e3842d0e96231430684171e8e4bfc795923b248a021c11f52ff82e205b42ca806125fd51fe18f833104da51d476f8e0902e205b41cf8f071e5600dc2ca806128fe3af412b857304224a2ca40874aa8ff3b7c1cf8f2b00c2165478380370a9605c40b681df041e51fc7b782391b9e0f3c03e87172903183497fd03d03d64bfc71b547f841e3b7c1cf8f2b00c2165478383cd28f651fc3c183b2a8ff1d7c94286231c6e03947a3547b8b56090aa3ac4df02de13340b881b500520e7c2a5842d28ea38247838f2b006e51ec75e81df041e08cc11a8dcf1ede0f6ca3ec055274d51ee78380370a96168c12b88c7082e3d1c4608f6f28ee083c11185bd07e6373aa3bcf070ae6095c01b839f1e56223411b8dcf079e51ea460c39f1e563c1c1e682250f5e23044468753010e4b8c6e7805500f951d626684df085a51dc12c88c728fe51d426684df085a0964463947f063e175ca3e8e14a8ff096418f84cd0836187c78185d71e3251f646c869d0da151ee02a93baa8ef152ca3b825b118e106c75581df046a51e630f8f02a8ef37bc0ef823528eb187c70248b582de05c445a88b3005151ce12c8deea8e304dc0c447ab89da0d643d5546f813605f2a36c57b08e151ae2878685029a127a2e5c6bb0b961382a34c1b7036a0a12a33c12328cb196c23b5463828a052c014546189fa1acc0b38764a8830b14a20545f849e0a2aa2ec3a10849197e327865f0ac1516e934851aa8b313ec27e8d40a8af10041fc859b24315156900851aa8a7488428f40b98172060aa28c18d289f488428d4fe3a29e3f8c1e7916ea89b0f641eb8ffaa89745547eb83dd22cd512627786f50ca65112a01c6b12805511e2e3840ca88b0d7c36654438892119aa10c4f528414fde18e831903e64fdaa20c57f03c550fe1c3828d8cfa14343724289851a0c94144543d83e20bc2a01d4030d8950ee1bf81f128731c9c14354378dea4822a1ac57903c550ce28486f1070e1b9aa18c379050d50be22a8100a8370d4c90447f7a8361fdaa16c5ff28570dd428286d8a85315f40ef53ed82064fb2919c0c12465509e2be81dca84b19fc37254238afe15f4368542186be4822a0fc6f5283b1954366541b8f32119aa0cc66705e1505e0fe92c6a82b0dac36b5413868a18f4361540b815a502aa08c249070e0a2aa07c1c9058d50362ff86d8a81702840145409839208eaa03c2a70595501632993fea8071dac3fc54018cce04c417853ff86ba1bd49fec4e70d991db63b6841c840f168c10353fb8ffa1b629fcc1fd27ef034c142479d8e7e1e729fac26727e715f40f053f18696174436253ef83920b229f6c63705954fae0368028a79f15249e753e98f26145a9f3c0732445420e2cf9082a7cb47240c653e3821a05ea9f0c32b04d14f7e1928268a7af12fc20f434181360d02210c66b0dad0d061d2834127ae10821a0c341013604540bb53dd81aa0a2a9edd1eb25ed4f662ce8206a7af1e4439d53d58b4a47423b6c76d0ff14f4e13393d1849a17ba9e7c5570bdd4f36098866705dd4f2e0f88284a79315e40ee523d80e648f29e3c57326e54f162bc93c38086077a9e0c22126e543ee1f690faa77f03ec01453bd8b2a07aa9ddd2a126e5412e036904aa77300bc95093a2a76f142437253b580de4432883c461220d1c6e38d875e8f9f01b43e753b38116079c09dc0c502761c029d8c7170c1a1f12961d2c30b5d4cee2a8933aa75f0ad40df53ad8ebe0f2438d53ab846a0782983c045260d4ea6024857f058a07829d3c567274b01f497187cb25954e8e2b49372a74300b4027807ca73f103c1d5539d80624a6a976c23525d91f362c787cca73711f490c53998b1e1f0a9c8c2b727214e5e0399242a72b103c9c9c57307554dfe2cd937ea72315c40e250f38ae6) (ReplayFast.packedGroup 6 0x141178687294e230c96185830b463b3c029948b00fa4ec471452c38ace171430493631e6e1614961802d274201f4714805305063b3aa53c7831c624e8c0b8816f03663c8c1cf80290092529a343c5c50afa06cc26a832729823c8c1cf85a10ac2486430286870dc953064618f3aa97f3bfc4618ef4a7471e0c7a79215005a08bc02a807d25c61f2c9d18eff25961594787869f1e314e8e3c18f4f242a08bc016947ca42b380c6fb86191c1a00c490a4e319e9e1e0c30c8e311c0637bc706802f242b230ca648dfa9c6318647a78783045e00b471894c50b0e01549dc807d25c61f2c7558eb18ace16ba718c22f09be135426684db1c62230c76093b9009e039c9264e319c623ac27a7cf4f0c4637fa7a7c783045e00b47a786231e3e51f477c4f4f89be133490a8427000a15f43c1802d045e0e7c9d185c50bde532ca5f8719240e53043118ef91eaa441c3638f4ea99f09cca4754cb8c463cfa9d1c6230c323d2a90ac783045e532ca62921527461864718875325c6188ca5f8f4aa99b4ed407854cb805a532611794c78b0e4a6aa62c22f0b56137c26a84cd09b63abc9dc861900a6013c7978ecf1c5209143e74e31845e4ee430c8053009e3d8476b94a51c61530e72a949302b63a02a60c16f02e206cc01480491cb611ac72a54bf805a4e8403e805300a2524c73d94a51c351e0e3c194bd8c32374aa5dc0e71b7d48b6045922c8f0708b40028ddf1b6e37146ce94b50b8a05c40b688c31b76161ca5c8ddb0f0652f406d8da100b652eaa5ed4bb00c2016c6d882831b4152ee0b7816d0f760ed46d4935988fa054a3c1c0370ace1df43c19207248e1f2c1d594b726ca103c6d68dd70afa4d62a5cc59f26c552de11293a2a96b188c6df54b380aa0ed2a58c16f02d6012409354af9bb64d8c6ef54a98b8a4a9aa51cf371e761a44799549f8b0a16baa4bc54f0be5524e0b7816d0926054aa42c1d504cd51de0b7816b024d51ce13392c8a63f0b6449c47ed8d421fb2964d28f0be53e4616c89049f030f242de4e6782de05c498f4e11887e16f26cdc28701b5302e2ce92c89183171498d85bc8fdb1a8c36645c385b22d4a002c8c1063e0cc413680051e0e170c6e7804328e61fb404280ef1e563d1c1e58c028fdb001446085c31b9e1fb4042910c8fdb00147c09477000a23042e18dcf00863af47838e090fda00ac9a98c0a8fdb0cc4193820f0422089476f8f6f0b3a08241f687ed0515302e9e38753249243cc0778f468b8700144608f07005638242e18ebd00920592461c3e32219170e11193c70ea64b8c4618f6f0b863cac02a83cf00f9230e11193c70ea64b8c1ed93a100fa186471b80531f02523c1418ede8b87088c9e3875324924b8c9a993a121e638dc9bf8f4682cb0584733400591820c7c198826d000a05942e184db099a010423984df085a384412d8eff0836302c72f816b021e28522e1c00502ca3712225c08b0139059618f833104da23047c88005290a0594202c6211b7d0596002831f066209b44608f91290a366c708825b0056137c0b284cd02da10c4a4b83970ad6106c21688c3155a14bc0738c0f1b4213fc28c808b241a1ecc04e83c90e3e1c8c88687751b760ebca4986fd08961e242e18404a92f0c7c198826d11823e4400294851b6d524e02d9496a90b384426f84cd085a524c07780411caa096ca428e14a927133426f842d0082010c12d841b1c2a524c3108e5aa927106c26684df085a0c7c19683f1221a300472c83cd1cc61a8416794a89c2b05ac50a804100860c7c19682c7292538466ce8043008251cc30f8e051c221a7470a4e119bce37bc6fb831f099a0cb426d8e11059e11e4a4f4005800a187c7028e030d463852a3cc05502e205b406d82831be6085c763c595291500167c888c100560014763947900aa528c30f8e33291e0a0c76d82170b2a522ca56c3cf1e05528e30f8f03079e4832a3cd4790c3e3c9aa3cc5a124760f24a3c80e70c3e38caa3cd20d28f1520e1e483dd276a3c9a763c0050c42187c7a140059f2223040158ec70ada088ca41800500aa4eec1e7949b87a63be2002c079005600141e480f1276a5262002c2230ada4dcc3a7872304b64eec00294850139520e76382230ada4dcc3a992e31f222304015817102da4914a4193bb274201540298e2929463b3aa41c31f2906096c198826d29320f3ca4d54a782c2397aa4dcf0f099a0c7c36881bb09be0cb416482b7294e10b45e954999e461a8c79d54838d3a1a847b54ec784b6230418f833104da137c26694991d8e526c02481cf085a52a4a56841b290552b60b58a1517a604343508e5ea953133426f842d063e05ac26d86d108f252a45e98a151822302ca55c63d022a39baa54c41b1e1e395415c94a78bae2f72a4dc07904754e1e9c383aa9d8f526412d8079063e0cc4136949b2902529c34e8ec6a94f137c18f84cd0da22ce42eb842d165d526e460831f066209b426f84cd00924f24216825b063e0cb411594a6a933096c7c888c1063e0cc413684df099a0cb41159499293601249e4842d294f0b2c597869d08363c62a4dc7cf1c3e022ca4d54999f2208d4a4c94a582e205b4a51c28301b5526612d88c10056387c04594a3009e08ac015949900f9526e115825b0056526ca51c7190e42027420d8eaaa41b106c90654a181c60a2aa4fc4610576)))) (q (q (ReplayFast.packedGroup 6 0x5c40da85a9005201247818eb704464f1c3a992e311c22d069a693a08c5f1a1c1a08dcb11ca0cc4096832716821e0c1458b491c0a38cc7b98e631e0631543178eda98ab0e5c045804f005a06b43e687591eb21c041e080f51d212d26107821726fa3b6a5a0c3e31eb1239634383411e4e1a1c1a08dcb025a3dcc7028f03079e48b4470c0e71c650d069d1831f06620d0413380050aea04b419380e7051623945a083ef11c2444c2de94910b362d0c10b8e38968323940738331025a0c9c1458b410b3a166ca488e3918aa085c5a34b4191ca039c198812d064e0a2c0b8816f063e0d0413385bf036600142ba816b099a136c5a08c550412524462d802903aa01242398e39042e014c4fa8b3d00fa2d2438b81150c1a39ac9cc8e189c7337cc7718ecf245a388262dd49111f5315609680e711ca0cc4193828b02e205bc18f834104ce06cc0e58235005252445dfc5bb11e12d060d9816f02e20e7c1f28b4091cb05c40b7831f06620d0413381b3000a15d41e488e528820e7c2cd8b418052072c2de48e5825a039c18f83310682099c00283c922265244193828b0aea0cb447085bd0b32399c35182ed03aa0e4c1158b41167a0bdc59f48e1863e0cc41a08267025a039c8899491064e0a2c0d9816f065a05c40e581c900522384351869b07260bb447482f711c928a6143948e918b15d418f84cd0b7a153c35086a30d9a17ba2dfc02d006237da1a0c12d06620c9c4628bbf291e04b42df9245145208aca488340945305bc18f84d5064e0cb426d816d0b3a489c1c986970d46529a1a0c5bf068210fc9228a2918aa510411d8b42945305bc0b5817103663154a2088f114522d0c01481cf009230cc0868e5e98ab0c7c19386a307252efe1a0816b02da11040d443418b7e08ac00285f5099a0c7c71c86cd02e205bc2ba85f30ab2156c014802b0b7e04b421885d1066205ac193832d09b63d3ca6080491eee073c14384791c7a1a5c37b80e705da52445df8c55177a315c6188c5b0682289a62ac29f17760bdc5dc4bbf977e0a7c62a4e3d87920fbc1f2948f1c821c6438b9207252238f47c68efe9c7b3ccc7c492791c793e368838e5e9e9f0c7c1968e39059200140b8816f0aea17cc2ac855b0052012c2fa84cd02d6136c9c384710251390603e80551e4538e61938e39000a17d4363831f02d605b42218393035138e600285f50d8e05c40b785750be615642ad80290056153c0b585bd0d42083c34986550ca638e4a608129009538e62df812d01ce39047c68ee31c72164c7a74e419dde163c7208f4f809e1f0c3af92e3248a510403e45bf825a00142ba8d9d1e9e17d42f885bf0a9e05c40b7855b0ab200a4a62869d1bbd5326941809ca98b36dc6e98331064e5314a658da1051609f4a6454cb881e4dfc6dd858d299608d47bb54cb9bae15bc01b8397063e0cb46d682c90356095c15b93c117ba1d2c3a986ff249218e41d754c99bae0c7c1968209046a36b41648257056e2ee2a62cdb71bae15bc6e98331063e0c9c266832d09b636c41438279291e368402c94c90092369423c82cb298953266d88dad29024dcc3ab87cca98b118415c8c389eef0c7c19693c91eee51d2a60c31f065a08d49e494750caa3dde02482ca9e9f4e1c6e2412d800a17140968f771e9d510679183cf1dfd4e1e18f84cd0fd94c7e017802d1bdd4a9630286eb28493dde2ba85f10b2e0c7c26a8327099a181437586cd0d261b927b3c223278d3d3e002812d0d0e38146e58f03005a08ac7a78eb7278e15cc3a992e31ece4eec9d080531c66529476d4f6787920f3c8868f269e9f372c1158f4f1ece160c2d085a3254a3b6c03e87172916230a7b3c57d262208ac98f8f67009e52947194f678afa4c4420785c50be208ac78184d5064e01f438c9207075615bc7bb86c71eb218147b386e4a6b30124a20531f9db610fc029910d00fa3c9c38b80e70b2a230e30687c31c6504b6002868706620c7c133931f025a38147a78f591e0615f44618f27005a4e1c7bd822b0b2201540b7816d00fa1c5c94887bb29664d64748538791863c9c02a802d0b8a3d9e18f84cd0d321a547bb86cd0ade17bc115840f270d04b698f86871e9e3d9c34d812c9ecf491400285c509aa0c9c70886e50d46380c7918f67005a1644a55c22b253538462cb8604825b165c34380050b8a0c7c19882670afa3d3c0b8816f0366133426d86970d2611c436685ef298200a409691db1c2104b60b7816b03c204b42dd897b130e2434a558836a983165c0d980150fcd4c7e3438005063e0cc41338f4f1b964c7c6e254bd8d2e377aa53c49b2933054c177531f8b2e15f40d985c5064e0cb426d83ef0d3616f48898ddb05da4c6c98f8db09e9f0f248868f4f1b964e8e6e292378d46377a7a7cf4f079e52647934f4f9e063bfc3518f188d0f1a1c7a792370792443496183db07aa52fa961cdbb079a36da91bcf4f0d0e0f2491b8dbf07a253346dd52378d0e3d3c1e483dd07aa533478f5215a42a0f6c1ee8ef8a42b36fc1eb8db69e9f1a1ca5e83db1d631864785478386620c9c0b8816d01b648dc93746878f0608bc7a79215005a1a1c9618e310b0e015403e92e30f9618647588f0aa5871a1c7a792c306620c9c0b8816d07c648ec2d4828701b6524463352c38c323d82718c6191e5d1a1e7a78e31274652fc3c19215005a) (q (ReplayFast.packedGroup 6 0x25cca3f8b2704ae3aac1eb8eb6964f020c593497389be135426684db12e6490c701462f868226341938331050a23e418f88f504ce025426f816f09aa133426d8171084e0ea40148de328fe18bc1f68e039c063b3a317d47f09be135426684db248618bc701c2111d5d378e0428083168526361938331050a23e447a80951bf637cc6f18def042209dc4c64d9b8dd61b324c6c39f02de05c44b98e67005248ec043889092e7020c5a348f991ea0254198816f064e05c44b9888d050a26346f98de31bde084413b8b4711f230060418028931b0c9c198888d050a137c4b9831f11ea099c1a08095099a380c2138d9b082e263471e8257010a300271ecea7208e387c2ca808b04ee4cba4c6c16f02e226340144e038796366e7558e251d96095c13b8bc294cf0f2c7814a2986620c9c51449738ab20c7c19888f504ce00142a592c891eb0254002833102de0c9c0b881b30086399c014888d050a23ec9869490916b09dc47d488d81c602521d4c39f012a37ec77a841701c60e7c7678331064e0a14714827711e90d0604a816f02e20d0478f839f07521e0e0d9804300510ea67698dff012a0cc418f832704ce09c412b821101c60a147168277164e020c45a43419da602541a08215075237fa343c16f02e2222c446802887531654030817102da036c9bc8e2c86830cc4193812d81c60a1204ac331064e05c40b6812d14ce0ea409680951b7e0d0478f80550b7e37fc115868704e225cc9dd85731df11a1e096868706821e0c04a8dbf1e3e16fc115859d14ce3d2c2c68055046a3be410583cf00fa1c5c94894b308fa366c34d8f3e9b3705bc193832d02da5262533c12d012a36fc1158a67000a1714343812d06821e0c2cb8609012a36fc78f80550b7e0cc41938d9b050a3b1c7694d9b800a1714343812d06821e0c2cb8609050603c2533c12d0682025478f8dbf12e70f3c77c48e1842e165494d409591c216fc4708341012a37ec1e9812d29561634706947901e10256343812d06821e0c04a8417081e00142ba861b1e163c642e285970c0a1bac2f748e1812a367420b8db6812b1a1c09683410f06137c2668095084e36ec6db83cb1a9248dc1fc43a99b3603c20ddc575037502561a0809507a60f6477a41bb8b8a4e1c2f84095868202546fd822b00aa16fc6fb810980fa1c649038108812b1a1c09683410f06001426f8331063e133401680950376088c4708267084e3bd499f938f1e150256096868706821e0c00284df06620c7c26a84cd09b602541338eaf04564e3c7014095812a00b409680050d0e0d043c184df099a109c4b98a67041e08d4767805300fa1c6438b87210c1a112c3e683a894cf05c40b781b302d608ac59789ff113a00a402481d51cb204345ac497380aa137c09684cd084e0254016868706821e0c002822b00fa4e3c38c8721089625cc1d4c235036605bc0b883a9267e072c01485bb12e925ce26f812d099a109c5ca43a989be0cc426a8327099a136c0b8816d050e525204ac3a90e2e183438c825704aa00b409680050d0e0d043c1822b12e6299c04a4e039d824a3c99f4a67a71e481c12a802d09be1334213933f1e1604261d5853725350256903825704aa137c0b584cd1d5a109c77a933f072e0eac797853d0ade1f347998ecf26b208d472c89ff012a04224b9c12d0d0e0d044b987828753095c12a812d0d0e0d043c183a912e701540298ecf1d5a08d4a3a804929390ea601683a88f07137c0b7816b099a05c47028dcb1e863c9c01683d3073201543c18e0304ae3adc0d9842707f63c0c533897312ea025401480491cc6042438c83a9845601f2084d2070e0204241d44e039c0a372c7a18f270f060f4c26f816f02d613340b88e031d6e06cc21383fb14ce30044ba802900920754731810d195d380e3c1805507a600b40b8816d04464e3c03e93bb1ee61c6429b8721089638cca4580db05063b6a3c1c4171e050d06343812d0f06372c1a08f0302e205bc1cf81b5005200ac7028f4311c23adc0248c5b82c2398a470c3d911c23d9a3c1c341025a0014198831f0aea1e0c2e28c5b046a51ca62dc575073e171495384df099a0cb426d92050cf2109c31a86470bdd239677f83d91e7d1e0e92183e9025a3cfc92183e90c363d821a0c12d0f060d042cd839f09be133462d842711ca0fa46e24c5b8f0604b45a4cdbf0c36374a3c1c22b025a0d042cd839f09be13343c18df300a62d2421385bf00fa1c5c30687cd1c1a23941f48e0298ab01f495187cc96931e0c0968dff07b237da3c1c34126a61e0a5a0ced307b23b2a472c0050aea0cc40b7831f02e217142f985bd04ce072c0d980288f0704b41a0859b000a15d41cf84df06620c7c266832d09b6109c3c185c50be617bc13381b30ac2191c31a86970d991e0e016878300a601f438b860d0f9a4c0c7b047838f0605c40b7839f036600a40248e4f02b639ec96e8ed68f0700b43c18ed31d963a9c9e388e1a3fa43ca3c1c02d00a601f438c8717248e18343e68ec1278e3c2a317ced31d963a9c20b825718010d0609686871c0a372c7a18edb1e06014c10b802d082e0f6403e87190e2e481c30683ab0a6e1f0c0f594cf1c6504b6343812d068238147b98dcb005a239431788e11db6085c02987cd0eb21d7c92392e300fa0f243c18e331682399c0248f031ece3ada470c39f02de) (ReplayFast.packedGroup 6 0x5bc0b88e15005110ae2158dff1b9e019c3c18e15873e380e78383cb1e5537fe2158de787b23c1a215c42b00ce01c46d2ce9502be373a215c0051c12011c0d9843102de05c4014839f12f210ac119823507f510ae0b8816f03660014704804700522284074822b1b9d032600280df1c1100166d28dcf085638dc049800500d603226d2c42b1c6e024c6d2478382de05c43c1442b9bce3b7c060843109be1334049842b06620c7c0b5832704da0a1413b8a2d18da026c5e14de79bce373c04980670009379e0608431012601e4078458f84fe163c95c4ddf81a602526ebc5050319369603180049b3b0f4ca414c01809251d24c6c5a5078925ce7a587cd1da523061a586c4914b04fc3358e9e90b70f6c77f477f80ea4df229ec10f18e9101629781a8876f0f4c9c740c982be3a52000c0011b42032407384051b9d03261db809500023684037806d1b6201ac19883270a7a374c1438279297a032229ec3b7012a000429e8da08ce74d8c097453d8b2e14f2313c5750036007419684db0b2e230229ec5c501a618221dbc0011b42372c31194ba819336a46d88dbb09aa0c9c19684db1bb60bd4252848305be3132000c095000236ec03a8073064e030419882851b6209dc0648da91b620c9c19682eb042a0b5c59f40c9812a00046dd8075064e0304198828500e6135426d80c90b3614f46e780f107ca18546e98ddf0c160efc36e83b68a7b00046dd80c90b36025403a832701820cc4142853d07ca4c345a4453d819200046dd809500e6166c26a84db077e377c34b83b78d46127a064c095000236ec03a8242800303241db800104fa374c2d182731b8a367429e82351b960ec46db92c310b514f66ce84df06620c7c266832d04ce36b412b82451b6e1a840dd8dd70592373c21682b708362f4a064cd9d06620c7c06482671b5a095c1108b30840f10443c440c9876e000413e8dd304e6081c0648dcb05a6168c04a80711b520ec46ce801d1b6e4b0c9068dcf0b8a15f430392a70da6189c34486731bb5032604a8071001a0074198831f25e225cc13640019b3a36dc01b80951b3a37141db80711b5203240f9833101820c9c145872b009a080400d800d003a14f421f80008a7b36dc297844507920fbc9068dcb1b9e159c2e2853d0e961dc4a5b898d1b5a116c2be94770bde07846d2865f220e375a29ed2910f7652ba000cdb7012a36741d88dc5076e01c46d480c903e61cac02680010732022c00684df099a103c2168c01114a112c38f86fd0a7a06ac1d5877f1b59229612a88a498031dc43ba86fd0e4606ac04e8dad04aa50a2000c52f01160134006800101ea3694a3b846f08b636dc6eb856f131a41f43b8477fa2264b0c6e5472b818203c2064c095076e01c46d48d9d011601340b680c90e561dfc6008dd30b1a4dac5614c01876e168c9868d9d06620c7c1368dcf04b62f0a593c41b089526366db83ad075e0f242078444876f0ec46ce808b01820254026816d1b620edc03b47e38de61b921dbc2770b2a1f8c06482d30e5605543bf83b692e71714193832d0aea4a9c33c82ee914b095ca148dac911b19f424d485ba61a48346e7470b807a15cc6f393c68d0f14cc3664095868203bc04a4341812a001426f84cd0682109c38585a312e61a1c7a18237164e082a343c095068206d44b98ef902de05c42d5898d0d0e010c014839f1e3e0f34116839f02de05ac0b6881110b622641fb888d114612a40a988a5026e3a22446c45b021e52c472d468792e61c2c4c680951df200142e284df099a109c198831f09b6099c4468271044a1a1c5978041010a2cb41d285f3166615ec23c498d812a0d040da80050e16171426f84cd084e0cc40b7831f02e208cc13380830052152c2f94973812a0d040da816f02e225cc4c6820f046e08cc6ff839f180137fe3118f031d6e3c9c20b803704ae15cc94583cb1bcf47f41d54d4987a20f5c77a498d8c4600141a084df099a02540da84270e16168c1058b2712e60cc40b7831f02e23c0c20b898d073e00a4021804104ce3adc73182571c292636781816f02e23c9c1e58991131a3522593c5a30b8a13541938de692e70d0438585a3000a171426f84cd084e1354193897304162c9c7028de78aea4a942f74b27868225cc04a81b502de05c45938043005208b44504b27836a37dc1eb816f02e237bc1128b27114200a2593cdef044a01046f38def063e0cb416382b5010a2d5a4b9c095068208dc59348f58c323832385c4df012a0d0426681b5084e1c2c18f83310466099c00280831bfd1c2e4b9870b1e9618647a1470b812a0d0419883270e16010c73388f48e1702544b9870b06620c7c13384df099a109c6048b311c06105c6f782251c09380e78182251d5537fe0b781710052378e2a585590be51c2e12a8de30e1622326f1c04328e91c2e59382570e152c9e3118e04931b02140144973812a0d041988327046e167447ad4a1041122366ff846b84ae09c21a0c88d06810ea626f84d5099a136c6fd82571d5d0d0619888f5068200141938285131a0ea4a48862f11e623e4a5b8753249211aca4448f99c6609dc76d48f39d4e09dc70f462f8b8a4c2a1d4c98d064e0cc4142831f11ea099c0b583a91166206404d928f11e50ea61a0898d064e0cc414288f9063e23d4133809509be05bc2668171084e18bc1d483c90052))) (q (ReplayFast.packedGroup 6 0x5ac0b8807d0f061c6412a9207273e02fa028c07700f200143a6839f00a200ac018802f01921ef2028c6230e9a01443e2821f076252fc77c47c580a23ac210fcdff009a01d4037807d1d964ec471240518c461d3403b8dff000a0cc40b5832702e201443e5800d009a01bc14287c5084638f405f825504ca01f43c188f3043d1f163e28ed28f970144311874d00ee00143e58c551da6014c5984c5586620c9c71e80e105092cc62c48b308f8b38b438d87c4966337fc0028331064e38f4a4582848f97014431180771bfe2cc4a4887cb009e01f410fc7170c1a087c74a4b3181821f2e30c87ca80a301dc3a6839f0192011c02285a900ea159c3118dff000a01440b08e4b1cb618642118e6b0b8a529470c804f293e1e0c739825526c6379a3e5c4df09aa133426d924d01c23d2a028c00d0f964b8c03e805102c23914a498e5e8f7b0274755474d80ee1ef43a6802b006200bc311800502d605c444a80bf04ca3aaa3a6c62318aa2cc46ff800502d605c478f842301c202fc714825504ca013c756807d0e9a1eba6cec04f01be38a262ac0050b8a02b40578047008a37fc62a871900fa0154a4e4c559bfe00149238c551caa3aac2b481c50be60aec2bd8f0e98ab491c9038dff0ace0eb45988e591d5a04440e247bd8f7a38c4598cdff298d23d612a80be912b108c77c47bd80623ac2390c265017d04f6029800d0056522a04ec2431c2901de04a807700da04f474a8dff012a01dc036813d1c6e3b7c390806b013a02540268dff00fa1c5c306821f04f20254035875f82be3a62390c095009a381476d8f73005a315209ec07701ce00142e2809500ee01ac0368e371bfe04f46ef87211e4e3b6c74887bd1b4a3dea390ce3700ee04f404a804d1bfe1c843af92e30b7e01f2390cdff1c6e01dc09e8ddf000a171404a806b00da36943908ecf1d0a4b5c79b4721812a01dc035806d1bfe188c7698e890f7a3d4a09ecd9d1e860f5478f409d805a225203bce37027a01dc04e8f2687531354193832d09b618d436386e4813b38a46ff8dfb000a3b5c9d087170c1a4a1476787190e4200b4045857d012a006c006801d065a136c71885c50b464a9c304860503e607840ef8255013a103c2f788f51e7501de002813d0afa38dc04a8dff07520f542c3807700e24e3444a48f58cbe1b7431a489582be37aa03bc5bf00f2025403b858707aa01346ff816d00fa1c5c3069291076a11f444a88f51c4122561ea8095009a37fc03e871725c61f2c3068719240e0c9c1988285112923d68e19270912b37fc1ea800509aa0c9c9428e390b8a182c6d286e526ca3b9c36385ef1d96103c380c56707550ea604a804d1bfe3814719802d1d8e01f438b860d07523a440388edb0b2a1f0a1d4ce331c0a025409e8e3700f204c403b8005001a3b1c9168f730b461714026857d003600741d4825503be07cc30443a9800a1714045802d1bfe0c7c266807d0e321c5c3909291013a1eec2078f7b0ce617ba09ece37012a01346ff8331064e05b4954931f1dbe01f438c8717248e4a441d4839911ea09cc14281fd00e207cc44a8eb71c0a38cc74881ab2776095c04587010a6e2a3409e83b4912b0e6404a804d1bfe4c7c03e8717268e4a442c383b51662387c6f78e790116031409e813f112a1bf2598c095009a37fc2c393b9273a37da1d4cf2707521ebc75648f5812a2cc403c823f03f601346ff931f1c6e3b7c03e871725223c1c7958ebd277223d2795d30d00093c1e04a804d1bfe4c7c71b8edf00fa1c649238eb71c0a4f1c7814edf9d8e3c9c76bc3db1de93b1e1ea94ac966337fc9548b309d7b387c93c8ec096632cc41498b469c6f025403a8079048638da74acedb0c323b8a733c06f01e1390690b86c49c6f001404a832700de0cc403a82851bfe38dca488e3d8b8a16843044e37864e0254037833100ea0a145a34dff800a37fc1078e371c2a08ac0004e15808e385271bcdff045608846d647098e124d22533ca671e8538562be826503bd382604083409bff38241078dff1c6e03bc1fa808900c6019c034862701d2385410a8ed31d960f2c71c4e3781d2025403382151dad385610a8ece9c1308b470482151db5382603383409c07037404a4a6794ce3c9a6ffc00d007e02526f3c31f099a17d42f9857b0d99373e0b781710ab2156c014434181de03a41a04da58b3e182245ac041024d001645a80051e8e36947b783ef1eb9369645a80051e8e36946e783f11eb9369645a80051e8e369479583e31eb9369611788b50b0e3c1c1e4939c916b00147a384df099a3d74297844501da10b2215c3cf076505960768094819305bc0b881b500ea00a2002c42b1d7a3c1c21884cd09be10940648e37000a38240b581711b4a373c1ec804f116a1e0c12a80bf008a05926d2c331063e05ac0b8803f04d202fa45ac42b044e3af23c1c573007a4a84945442b800a38240b781710366011c2158edf0f0636940148f07073e3cac0308595116a03746e78031042e522a45ac0051c1205c4023816f1b4a06cc014842b1dbe0cc41938e37050a22d26d2cda51bfe3a526d2cda50f0610ac76f81310192379c71b4dff9b4a3cac3c1842b1dbe01ac0328e371b9e085c3c04de786620c9c060827700ee0a140408c669b4b01cc0348da48f071e0c6f38dce8f071e0c0348e028f07001470480470366) (q (ReplayFast.packedGroup 6 0x1ba417684a50189013e0158dff000a05ac0b880011ba636c43e68db7009e1d642119247017e09541328dad01c300f42b9928a80a337fc0158005012a014401f821f009d014600280950aea00ac6ff8dcf270e17bc2118050818b05b45478b511696229459f4051812a03a4027cdbb1b7e374c6db8db1079609d2015c04f00565104027802b027a0314028402b80f200ac04a806f01e20144015809500e603140af8e8c818b0c7c19386a3072605ac0b684048057037c002839f005603240288331064e0a143d7804f079201449cb839f00560324a48832706620a1402783c9065a03b45a088e525a20bd43af83d91d023c4c03bc2df1891013e015800500a237fc198816f064e05c43398721009e0e7c06483e526fe0a1471e949111da00a4026807301da0c9c1988285292223ac477832d00fa1c6438b860d268e01dc3e68df31c4239ec09d82eb188901de26f84d5099a136c7068ee3249a4ecc74c404f800a014401586730e4216fc2ba8dff1dea013c04a801d0036013403e87190e2e481c306807700da3b3c3e68f2f0b8a165c30285610c120ea413985ef0f8a07aa03bc4d50b7e133426f84db000a014401586731dea013c6fd87211bfe0254026807d0e32491c7b38eaf0e2e4d1c306839706620c9c71487e701163cbc14587cd04fa3b3c062823500e2223c8738e84809f37fc002816b02e2108c07080bf1c52099402780771d5919ce3c085bf000a01443398783112a3ab40158dff1dea367403b47838b7e1e04339802b000a37fc0b581711d9e014c3c182651dea02fc018840f00fa1c6438b92070c1a0eac959856f29451e0e3c085bf1d9e014c339800500a237fc756802f00fa1c5c30687cd1e5e17142cb80df291901de017807d0e32481c0b581710f0601dc9c947818ce6037c1cf802b01921e04029804f1c411e06193839f00560324198828502e205bc42d80290366373c33980510b3637fc304878090b719cc0288005073e00ac0648dff066205ac1938171009a01cc03782850f5e52443c08265017e103c461803100fa1c6438b92070c1a0eac42d85370d3a07ac77748c382be3a0242dc031075614dc2b781eb1dcd1ebe2cd930c8f031e0430d8ef912e600c438d478182d605c47608f0b005e1e0c03e82550e3202fc90393948ce716fc04a86731e3e01cc3afc15f1d1119ce04a80791cce02542df8051000a1d3430d8f2e8b7f19cc2df8673005e00c4755800500a219cc0188dff112a3b2c3c080df1c491c86017803102d605c42df8eab08461c82339c6730ebe015401580511bfe00143d7889501be01f438b92911d7a01546ff807d0e32481c0b581712536216c2c68255017e103c9c98f0a912b08d470a46738ebe001402885750b8a19cc2f780b50be119ce0288597000a17143af857506620c9c339860901be0a149538dff12f216ec45047bb803a4ac2339c5970b8a15742af86728753171418f84cd07511d7e04a800500a200ac3af87e700d601b42cb85c500aa37fc03e871725221834304860504e64ef473d87bb1dd61b7477747e78b2e171419883272512025400d85750b2e00742e28561065a136c3f386350c96191c9d592a90be11f9e00d85750b2e00742e287e68277022c09d475f80aa37fc03e87170c1a0254461889500e24a6c2c6875e9187025403687ae912b0ec471c949127791ebe47087ae8e9b006c00e85750b8a165c2b0860509aa0c9c19684db0cea1b9434e863482130eac8fe928a80ef103c47a402b801a025402280511bfe001403b81090e9a52740b0800d012a011401593811cd5216e38c8717248e4a441d985370b1a4a2c76047c381be02523a6c00d012a510409e8423270e02b42fa410980a21d342ce800d012a005400285750b8a0424953474d8e9a01dc00680950026005400280510aea37fc3e18ecb1d9e0f3c01587afa7023b8a3a6c077001a01446ff800503ca014c3a694410f5e28a4a48885b0e2e18343e681eb0b2a3cba42dc02b00f91f2e26a83270dda1b9a3d7c00d012a004c00a85750f851d360f28077001a02540098015000a01442ba8dff0e9a1ebc3e1c5c50b2e1584084c1090b8a004c00a8673863e133430283a98ce60ea23d7c02b00a601f438b860d25221f349208f2e843f003404a804708460fbc10f474d801a02540238079079204f4211821f8476231209ec13d079e0f6478f413da9363bd2084c5ef017617c203bc16100a2003404a804500ee397a04ec00d248501de006930280a301e4002807700a202741ea83dd07b6485442d88951dea04240068045298504261cf8dff000a05ac0b880c9017e3b2c070825504ca16247128eab0f8600bc3ab87ae813b014403b8f0307b203b47a140519bfe0144781803102123b6c3a68f27013a1654029807d027a230c38b409d80a2042476d805300ee01e4002821f013a3ada3a6c05102123b6c02980771e0600c46ff800502d605c43a6800d00de087c719807d1d6e1c6438b8265240e183405f903d0f8b103c9b3474d873e014403b816f02e21d3475b87bd8366011c014474d80ee04240288edb1bfe014c781803100fa1c6492392070ae6087c1d681c5008a0444731410980a201dc084839f0e9a0322084cf03006237fc002816b02e23c9c02a87bd1d6e099402380bf081e04223dec055043e1d360228c5a843f3c0c2b980311bfe) (ReplayFast.packedGroup 6 0x7547b352338a0a0dd415382ed21f23bd633381311de9489e2fd942aa42b18dc16451c98b3a09128e1c4530cee192c733474588921d12777c3750a0a3bbca154fc39ff608947e14dcb845608b46e55107879a3f627b0c3751ec143e615382ea9bff0d2c6ff4f8d81263e3276dc34b1db53ac675888f4a1e71fec36050ed8ffa1082873c22d1b9942ee1148d9ca17301940a850818656099a6e9c4ef1ba541f67bf82291d91412e7bf82311bc141263a3880310b504fe2818375084204fc7775047857a0cda81ec7f90e261f5a7c6c71311e93e2636b87e710013dee1aa81d5023a0b1a7bbd0db02be3fd27b9c2a70cfe0bb27b7c06502ad3d9e01f82669ec3092414291ef018217ec7a38dd69ebb075c2024f5980ce43b27a9c06704153d3e122823d00ce4af27a5c04105993d1e8e4942a9c730e1c71c4f438cfe189a79bc50118a93cce1c287be9e5f1a140a682ee9c0b13bc7024f2b8a0a49da793c4190d893c2e1538ecb0fbe1ae47854dff82f644440818dfe9e470c2417f8b72841b14441c4820c9e3f0aa407b82c69e270cfc3614f0f8d1a1ba2785c2a70fbe0dfc35d8dba9e0f07241354e398c06180471c41598dd619fc0ac86cc9e0719640e882cc9d03475c097420d841a3a047044eff82620baa77ac85b1ddf47240c54eeb90b64f340c54ee7898e135c2164ee38372395276fd42b2466375a76dc6c523d223d276bc5d126593b4e19182c69d9f1aec12683369d970d540eb8ec78cb20b2271bc0bd1c6d3b068e686c49d7b05bc15487be81b30d2c758817a81af036406b4eb7823a02e2758d1e922213abe03882089d5b045c08e80289d5713140c14e998b8a09a23e9c35506560af4133420d841a1f4c03683a89d2b15149954e81a0961f4c03881949ce70cac18e83311c5939ae195831d0591035e06b80289a13342409b8ae89ccf0aac31a47098e1223b2731c2c90596235e02481de91ab235446b8560981f17646074e5b8556192c9364e598cfa4db272ac2a9005138f632c86a69c730d543df91e1055615826edc4eb1bb611c271bc4f3030537fe31b82ce8d171a2c6ff4e3383e603641444e31850e38941454e2da3c242ec19b4e29808e4bc2712c06d0415388615583369c3f0cdc8f0824d0ac1386e0eb826a9c33007c0ab4e0d88020fdc03492189c1314441c486e89c0b04840c14e038c0615826ffc6890ac137ee22784709bef09342e74df3896e11da6f7d111020618dc23b4deb8c02173a6f3c381066d377e09f85030315376e26b84249ba70d5409080bd0305373e2eb86c49b7f07441224dbb8ac236c40ff82ec9b6f0a9c598426f857a09ba31cc6390eed36c633c86830ac11e1615387849b5b07241224da584464eea6d0c6b324d5302e1f98c0a8b1f01642c74d9d8ae6492a6a4c3d121f1316e1e69080914b196c4524c5586e65032533c4fb23a904ee09d8a66885701542154b498a0651c25a0c34327c52cc61aa93ee945300e49d7497380b240f2152c1b105491c161cd870491f30d1ca37485b8a0a216a210c36f084116fe1ac85be91eb0d2c0be48f3807a4e4a477c061277923b601d910691d7086494248e589ea5112470c23927891ffe03a87fe918b10dc28e48c3823e060a452c2a7257d225628287f123961ff40c6888f84fa50aa42dc3750dad1f9e1a58737239a05ec9f691108faf043c3e2c34b02f51ef60f892c68843140421047af8a120e0c372478389fa146a3c0c13523791d7e27d851a8e8b1d140c5474d8a0604dc0c5472189fe1acc28e926b0f6617ec8e592bb0182063238cc51b24d21b5a339c37f2795189e28883890dc916fe32a86ca89bf0cac18d81c904d1023e143828b011e4faa202c35527c20b221f2c35503924f849f743e38bda1b3a173c67b05cd0ea61c490b8843f15eca544181808a060498a930683770194928413d82de05c43de41098b421812064c4b10d59014632986cc805701ac06d4001805600040288dc4813b36fc3118dca80a301440318e0280a301441a0806901de000403bcf231dfe0f2c79f4051800237fc1a0833109aa0c9c26d816d00d20204033806500fe0a1424e8b43209239ec13b8e1a809f15cc08440018002013c0348340800b02d42f740018056013c00083e91b960f8ca5a400180560004002816b02e201446e580771b5a011c13280bf0376108c5a440778056000406f802b000a013c0288dcb25ba36a4000839f06620c9c1968da1013a06ec6e9828b04fa490c96880751bb60bd403b8db0813b4b746d48057000a36dc01e8573073e37fc12a80ad251603243a58db10c1a40f43e685931ba6376c313925c80a300ac000805101da4852028c02b0002013c0288dcb01be02746d0839f06620c9c0648db1050a09dc63340518056000407694b4809f00ac028800101da014401594b5009d014602883408277352478f83cd1df10146077804f00a2188c78f40519bfe014402780ef02760f341e88ef8827701fc5c4404f809e00ac6e58dff06620c9c1a0806700c60a1447c807f168d01467048050821300f408440c580c21f5a028c04f07f600ac0768000809f00ac02783f5246d013e00285750056013c2ce85bd046e48da027c0050aea013c2cb874d037616f404a826501d208ea027c0051bfe0cc426a8327065a136c1438051001a0134027806300ca524403f93510b32))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c0bd555186b21b429f4d3e910054fee9fd87b2aa9f13f4a0a554d86460c64164554b8cb611e207dc0fb024d54e60d99538aa9313d4368554786d63682aa2c34b17f9550e00882a902364d62702c3571c09414e2289052a5eb0aac97a554187b645326f3c16d1bcd439e11590e6aa7f1a7c165553d8fce1ed2a9dc33d02f954cea999157079e45d2a9cc1b704d154dea998fd12a6b0f347ed553387aa0f6c8a1553180aa316aa82c3571d5a3b8ca82552f8ba20002a96cbf1074a2fdaa95c25904ae40baa94c5770af20b2232fc3590cbe1b4238cc4fd0e313f1e116822b042a3f1aa93c4f1084954961ab8ee305960b240d98eacaa470dc4a8755158366545238ac4ff0e2a0622a90cddf12b9547e0578028a0a70aa482953c38afa4f0aa8ec4ff289e0622a8dc6630591546623982c508e1387e1aa8e1eaa2f0c643745515836a08eaa89c73711f154468b6918b07aa3f82344c3830d12531250fc33d06760cfc50f5221a442062aa87c4ff289e062a857c6b7054e42baa86c06b00da43e272ad1e11caa0cdaa85c4ff0a39542628e92210319541e10c88eeaa0b060c01484c70201121627d84849c33005c70c4edf8ffa472c124837f1dbd195e3248656a5bb0e2496e549389da524aa13c3710e994b3ea1392cf0851540e1a58737239a23d43628093299d540662a91e51b9d53fe9e5876ea9fb064c178538d8aea15ec3534d09a71a3422a7dc57523e553e60f887270ce552b6a568cd4a9ef13bc2394e81871205ac35b835f23c23a02a7ac3891e860a340ab54f382ba4282a78c5e90ca21b2a96ec16d0d6e478496e54ef89da11c271bc35b1c6d230e277835b016e230aa76c1832752099a9a3c36f268d51161bf9444a9d71a140a954e986a60ddca4f54e786a60142a72c04904cd4d5e0d6935703d1538e19f86c48c63169431854e18222510aa6fc36d06ea3442234c0c108d13bd61bf81f106ea14143de8ef505d93b062ec83491d8135e68f5900e981f303c6bc85db1851303e2eb8c0e87c70d741f140bb839602eaa6ec35d0c8e1b32a6dc35d066d53669f08742a9af099c2e294d58afa17baa4dc67d2935534e33f86e8a9a31ea433754cf8ba209aa05dc0bb04cd53361be86f30725532e54f8a0728530de41a79428a98b0abc17654c383e20dfc7b054c183e20dfc8f7445788ae18d2a5fc6b905620cdaa5ec5550ab61812a5ad1cb0ffa3b7aa57c5bb096e10029a3c501268d52260bd911102065222a56c2f71a1d52ae1a28dcea94f4fac8f49412a94b4f8440054a3836606d411e405189da0142a4ed49d1b11527e37b8392a93b17fc63c549b89564ba2787c4f11e1d11a609886670bf611a2a4cc5fb051d3c3e2f386510d911ca61c18f0e8d9f13c436786cd0bc2179c39454958b361582a49c6530d9152462dc8242a91f1bac7a1528b87024a2aa46c1f108d14cbe195932ea91716ec121543986fe07c4a4587471006216ca1586670bf650e2a45c3750a0a375c0c580c10262520ea4186728fc70e0c33f87e2a91318dc9524eb986ee1bcc33f8eb8a9070cac3de53e186964f82a37c57d28dd51fe0fe8284a8f30b841425477855a0cdaa3ac24923be51ce134804728e315e40f052638c92498aa37c04303c151168e587fd1dd60cac76f54298492479c40087431dbd50962bc826aa81b184c36253ef8ba210a29f6d21b09ae49ea712c59d1c494fae1a1811502f5479e1a58737239a479a76fc3751dbd377e1b68ddea3cf23d48f386c4a7cb19ec2de53e38e6e05ea9f0c737239a05ec15c9110a7bf0de41c953cda2224f2e3fc87131681195e32b8560a1e70d2c87988f4a78f14140c54645874611c2320c047008a0b1a29cc6450a721902701c6011c054f160a483a8a77b168c30253bb8ad207129dcc00d024d4ece1ac92b10da14ec693f9358a75f0b2c02482c8a757010411d53a3859207442f953a18a0a0dd40c5539f86b2198427686d09baf0dd46eb539d8246486a9ccc4eb085a135c23c5395a6b2010c1634f239e46338c1808b80a72708747e540a7849e029c82a538f8af215dc166538d827204d458d53878952113490d537d8292505a9bcc57b0be14db608e936b83b20b32997c6dd265d4d9e0db81b5050d4d8ea1583750a0a4f929acc2c7257e077a9a9d1eb03bd3d1e7a38f2aa69b15f42f853478cd61b6a99fc2a70cb2192c6dd529f8d764a7a997c28105d94cae22684a9244f13ac23842dd8a9e17c2123c7fd244e1acc1b6816923961ff46eb82dd01821da4123828aa63f05240a18028a62b4c0c0388284a61713ac95242dd86de141442d82dd0315388635c8e20a60f011402382cca6070a2c14285a30415366e1ac86551b35493e275924e9d0313d40b594211d02171487a52e38caa1bac47252dd89e21b3c2f08e809d6f13cc1ab8eb6a5a3115427052c98c6e040ca214f2f87023cba4cdc99b133a00a295cc65b09de4ae2775c50506ea472c3fe8eeaa5870e0ca1252bf858e15fc1654de7854e379a3a2c5030e894ae609092a4a5630b242be8e62a55301ac0a852a58956473a951c50f03294a8633f82eea53713ac212528f8e66058a945c50f029a0652879c73f21e54a2626c84cb08e54a1628891d6a4d70cf492ec10f02f5492e031806705093a0635a862721ea14442cf8e80a4834f7c1c952378aa615643024f6786aa) (q (ReplayFast.packedGroup 6 0x15fc0e88ee911da39440dd80f70926446aacfd07f1db1565eacb959f010e4422acfd1c50c1a568c071959eab4708cc768805b2b43038c711559f91d60184715559781c6565aacec0872769565eacb8233238a1834ace88eb05b238faacec62301de3b52acdc5a10c1d565e0438233065e0ca41768ce8a6d30fac9b451c58f8e08cc11c820f1e6a3b749ab8f292b2e0b648e2559981de3d12acbc2390466083c3e38f352b1f3df47ad86991efd4d5e11c93571efa4e6e83f8f5aa6af08e41198f05072e0e7c76e820f0d761ae419486b7065e06cc333859305b20bb4ac785610ac615f42bf8f711ef218a49ab8f7527365656139860ea7373b7416c859300d2083c0f4875d0f524e6c338535784f217049ab558f9dba0b6419983290b420a1c7ba8279188a0fac7ad4f359e6a54261cf86bb0d7206ccac785610b061684a8455938c323c32ac8c6191f05563e2be857f2b16162430f8ee0ab17187c80b8f849e6b562480b958b1e6a3c9434f8f3cab17405c9998f111e3a1a7c78055898b0e162476855098c32405ca848f8aab07188c7a655099ec61a7c7c95279a52218344758ee524f23b42a3ccf291e0a0f3c6e6541f8ace159478853b98b2a08444b9875701c1404612c9010a6ff10dc2eb8e40a667159c1e692ca8e130ae438452ad89d64ccc23c51b1865651e28d5c5ff1b4140561a485d91c8138e635b8e389f0313fca844d1989fe39020c0c1810b3216f25f8c35909ce507a593c10f0f8a071e900875e807300e42b881c68ea70d543df8ecf0c111d3e032934283cf1a6c34b874f03ce1d4c11b913a8ea70f2434d86972b124582392cb2722fd079e34b869b0d261d3c39283c922c246c48ca9589041e08e488c803d27221d2c30681e7221245fc2ca897301ca41aa0f3d3910e96183486d87b105ae01748bf81e726fe09dc8354725841e0f242188bf113fa08e411b9109227645848d8911921b600f416b805d27221d2c30687cd03ce46bc13b93b520d514de01a825708961d6c39285370ea64f023adc97308961c8c3ad4cb59fea058485149fd93fa45fa64fc2b5056e42aa5f8cff522c20f648ca4b279fea0f3c8b049fda2c20f2c8ca48f3816610a23a7c1bd0b323e02217c053042e01f2181c595255906f618181bd085e1a5c34d917e885f1a5c34d85790aea06041819161085e1d3c39191ad22320f2c01e8259232a03ac0729037164e41aa217c6970d361a4c2bc8575277245842179117235600f49c8442fa232096407043038d361a5c8b086970d363fd434b869b0b6e560c0c041bd8b6e10ba0c0c8f30b7215d42bc85b70d261a5c4fe83031a3a2de4a1085bf29264d9c3658f0f14ae327c68c8bf11a2a04540de809b0bb642140c09014860727f42dc85750b6e1a6c34b830317224d9c7878b2d2b162e1a181c6970d3616dc2ba89fd0b720c0c65a85bf06122e4265accb526ce3c3c5e88caf2b17176c8d654a5a7c620024fec8f30b7215d42bc85b70d261a6c34b958b1a2e27f4a528b5705fa3242a52c9fd0b6e16e44798d17294a0bdc5b454a58b6e23cc1818d1693fb1a5c34d86930b6e15e42ba85b911e6562c68b867f294a27f41818b9293fb1a5c34985b70af215d42dc869b11e6562c68b8685294a27f41818b8c93fb1a5c34d86930b6e15e42ba85b911e6562c68b866713fa52961508b5693fb27f414c829f05422d0c596835b28e927f62809415054252944fe558bab16563c66d830116f1563e1538ecb17e217648d6558da39a2302ac5c29f054210145965589ab063fd29f4c4fd27d25052ac3c4e308e149a627f851d24d2216a264c4d7099211c2877c4e308e23f2626785349f8343bc7e082131f9143be113821b21dd561607780e908515606033820891e723cc9dcc5790d361a5c9dc557da232089c7fa53b984424462924c019277149061a7924091e71a5c34d86930b6e15e42ba85b92afa56042b188f2a3fb02d413548f3881e45848d891fd08b6458431e84612232103c01e81c50ea6492447990a32b063fd40208089003206840935583879e057c8bf910921b547f688c91b1007a4e448fe83aeab0356042eb91acab0346b488c91b10bb20adc597840516b155fe2ed8b38aafb16e434985750d2e55dc5d3557b869a55341c95579888213949798534aaef0d4c3655575826a0db4a87546d8dea23928e7c4e3094e473a9f7c7b50e6e473447a88c101264fba9b0d46d0bde1aec9b053098f8a4c240c5557396824c243a655718dee506aaa8c6552aa1539e37b94e6aadf0e1c371556d8b360efa2e7c5e10b9d55ae2f3865d0da11fdea09863d0fed063e1ba818eaa8b0dcc38c54f1867a55129b3c35d29e137ae1288dea914b0d5c45244578562115a198c3310002174418f826c8e430dd4390408fa6ce023aa01c33f28054c6e2d9931aa97f05bca5f4f5d8aee3d7242fc37310bd22561b38894aaaf05f454353fb89fa4fec28d54678926555a9dfc65b0c8a519c80593bf08ed5446a9995112ad33f441eb8fea8b030d1c0be41d983b216027dfc22d045608847df556786320bbaab2c7ad142555161a39544aac713f427f84fb163d558639b87d6aabf47a43d6555d86d21d32aadc0712589556639b88f501260d54136832b0fcd471e3f388f50656471aaabc07307894886910851caaab16a42b05535aa663f44a9a8feaaaa7) (ReplayFast.packedGroup 6 0x6b2248cf011e4a0f2c7a0404d809a1d54782804d079212447668075221a564a248c1e51d0e564a16fcf01283e1a7c78e404d873e1aec19984dd0d720cd4269832909960cbc0d9849107b60134a3d86310ac216842c4807300de01a46d582f5051e368c6d98ddd1baa0b7c13f8c488b1312441ed81b3009a51ec1e483d7035a36cc35c86bb073e15842d084d30996137419a86311bba37046e4805d06520cbc1e08dab05ea0b7c2a1cdd51b660ccc194828704321c6a0d6c05d2669013624883db079215fc2be85450ace0e5c194832f24de4cdc026807300ea01a46d58db31b9237446ec8da30b123a1c6ea85c104fe06b46ee82eb03a506b60d6862905be150c3b081eea3bb0174044449180ba1d542488dcd079201a499a4755836615e49ab449187b23d142488f5a8e3709e459f4491878223aa0e9c6b90d6e1694248405d8eaa017438d82351e521aec35b8619277a3cc202ec1b30e3651ec2be85a90d761adcaaa871b046a017499e81b328f615f42bf85a903a6074447591dd1e8a187c7a448eda3ea23b28eec4cb09b247742389278aaab187c30c86051f0549e69609278a8f71aec35c839f2aa94cf631086230eaa1c6c11a86b91e523dc430d839f0afa52a47ba405d8eaa1c6c11a805d0d761ae40d98dcd1b7a0e7c2d485610afa187c6e8475580ba1d5438d82351b9a1aec35b8619277a37525dfc49528f51d561d8871b046a01743aa94790e3608d43aa805507623c140188bbf0e2e4a44a4a933d1ee92efe38d8235177d525635d86b727791d5602a820f18b61d52987c45b261d4bbe9998e83a3ea4c3a3aad2ef1e2205840af8f011cae3a0c2378754a8f71ae435b85a705d21a3a977c3d50b0e015410792eea7ab0f542c392070f92405a9b4c3cd11d94c3e2b383db261d3a1e35d833306521adc2d093b5050a183a6fcc0e71c691c6e02e871b04852efe02e820f28f201f238dc5b30e3525fe2998f408e3706cc2bc9357177e017435d86b90ac225fc77b80310e3604b43518f3c8e37083c38d86971e791c6e76880531e721c6c989497f89a60ca435b832f09b237e41e78e8705da4da42dd898b12720b643358ef112fe1a8c24d53699dda0ccc19485bb1d160a1c7c7827911e13a1e34b869b1ed937e678086a31e392efe743805d036637342bc85b326ae1aec35c85611b661aec35b9369177e37e29b4c12d0d4637829abc6bb0d720e7ca4a527982c2398288dc59b04853a2e35b9236977f0ccc19485fb04f20a1c5df4e8780ba51ea713c41b075537e63028dd491d7057c749449189221a3a3d4c3d5093b0f6c77b44999e7a0ed678e83cf1bc105d63358eed05ae3a82096cdc91e4a0f3c780405d846604b41e483b5223601749ea817488473c041eb8f4082eb05d4197832905d61ae426986b709b21274347859f238905d683f88eb079a126202ed11b076a04b41e482330d76134c35a84d900ba562425289731c3a05d43d48ed11d0e3bdc4be85670eb2481c30f8f3d1e5a14b42be85ef0846103c6fe8037075e116c25d47a987920f347418ecd12fa0b5c241852f0eba057425d87a91cae19c423786291e2105d679c83cd1e29017688d83b5025a08cc10780ef00d20e7c02186bb0666137419486b7036603a40718285012200a4079805d2b3637e202ec39707ae3a2c76a8e011c5e01744be81ad006e022c0ba4df99d9a37e47138f0d0116163a88dc12d0792446c93c923d892648f293cc12d0792446c884839f076a08e435d86b903661aac2bf85610b42471630c8f629e9b18647a6511b876a04b479ac0ef1c3b38741e883d71ded387679083cd1df525ce79283cd1e0123ae34c8f3c89331a6478e448f81de3d5a1dac12d04720ed47948f05079656621dac23904663b7409683c9076a123c13c82771eea4ed471a448f81c63b7474982d7065e0ca41758333091d0ed611c82331dba04b41e4833306520cbc8848f7d05da0b641da80e3091f0a1462443b5847208cc76e827904ee3dd4ace8e34825b08e4096848f076a3ca2247c12d0472083c8e2860d04663b7494886b700c21654477927106061f344b9827305a649e423e848f1ee90ed6096935683d318547b8412da38a4a443068233041e0ca4197812d05d60ed42c481e926de3a3a0f4c8eb0b12126470e8f351d420b6493881e91d0e09e41f593b51d353cd635b907f1d0e018447783030f9a09cc23e848f1d3512662c4936e876b08cc09691c5252239f41da95891da2017c1d943b5825a08cc73e832f06520bac8e2931706660ed42d285a11dda0a1c77282db1db20fac622827d2b410ed61da8069073e1aec35c81b30ac215fc774959f1dda0b6c314867108fa0f141f58ed8876b1614acf8eec825b083c1198f350f92481c09685830b12446cac4412d841e471430686b90d6e565c09688eb25fa0b4c93c83b50b4a126434743b5a522083c30687cd25fa0b4c47584dd0d72134c26586b709b20ed4347859f01c649321dac47d076a038c7155279841e471430692b301c638fa096d597046647149488329065e4da476883b508fa49e409682ed2b4504b635d833306521adc2cf812d0c1d49e693c95a0ab4708cc0dd8e51041e3cd43e492071db205540438ecd0ace00ec1d6845b033e12ea9b4c23326d23b6288dc32f065208ccacf82ed073e010c35d86b9099613640d985611d9a))) (q (ReplayFast.packedGroup 6 0xb7c9d4809f08b607a40d6804d1ea215bc1db8dc10a5b0154018938888573a0c9b2409f83d2013404f842b1b820154018849d274e3d1224cc89d093112767a086a31ead10ae04f82df03d206b41dbc30300ba4ea4024804d06660c841db8f4525e203a413643b79e923d442b785872b161f2490383b701d238021dbc0371c4d0c0e35d86b529a9027e16f81e9035a1aec35a8303082a105c04f8579076e17bc13ac579009a017435d86b9036610ac2b0859d0b2e3b8413a8f82885722641fa8f5e876f012402e92f10af2013435d86b903660e9c70a8dd100624e047c185970ac2009c0588126874f15e435d86b50bde382a04fc417082a0174026809f17160e9c02f83b71c0e51f46cf43b780ba38546e8815f25f63a5a02fc05d0e9e017a04fc415082e01240f483b107f60edc04f927f00bf03a46f6805f18b6381a04fc41700ba4ea4024809f0a96077c05880e31c0e379402d8c5a876f012402e81e10afa03a4705430383d206b402e8b9705be0edc0f481ad00ba227435a8b9d009a2e1c9d4804907621aec35c81b3085618f45ac84b109722e645cd8b2713fe127418183fa893b227404fc33309ba0204a92809f01c60242215c2df00ba07a40d686b527521aec2158f790c3a53547c2442b80ba227435d86b906520cbc0d985790ac216742cc82ed1dd23e5416c8b6a876f01740f481ad113a01345c383b10d761ae40d983f7060715e424c42df85be07a472e81ad0996136423c92890afe1a8473286bb0d6a18742f78e6885bf07a40d68e5d05be3984181869f1ced0c0e0f48e5d0762013402e86bb0d720c8435a832f036639c416584a303c2005402180470ac2369c1fd8de9076e165c73642df80ba0c8426586b5065e13642be857f257e39a47388479082a2e5c5ce863d16b107b61178dd083d301340f482df0ace1274780822d1ed215942c390170f921f1c903860d25224da42158e611b9207b476c85a70d761adc30291c483db01844be81ed06063a3c169847d037512762b382df009a14b41f885af093a37842c390170f8e4a44308449d8b5e14b41f8849d209518462158f1c8b5f14b41f8856703d21a6478a86392a623772296c56703d210c4026805d0d6a1adc2d7852d0c221a6431cc231043a37743848eec8c232e445c98b8f09fa145c3d987b50ffa473436b86d5061a184436245af8ace12742d7821d20961c2477845af8ace0b7c78e85650b0e01342d787c7252210ac0778de08acf07a424e958e85bf07a424e82df1eb63de434a8f7c85bf18e42b382de8c7307a402e863b0f8e183494887a90fca3c44116842b1bb21df474e87b10c723ba2215c58708551f960f4869f0d2a3e623d4cf691eca1a447b6463b8b0e18ea384c05d0c7118ee026822d0b5d128e5c88b8b0c7a2d5a0f4c04d0d761adc0f4863b19d6128c7808f0d0d3e507c9de8e2e894733ac251863b03d21274218804d00ba03bc38487e50a5a1adc35a90e717262e445c784fd1b420c3430f8e408e13159c02686b50d6e3d8c6ea852d0d3e08c43d486fb1f163b9438493d5261d33ae25181e90cce12741d8804d00ba134c194832f09b23d6c7ba8ecd0efa3a4c25282ef19d53b363338329065e3734a4a8edd1bf30bb410d928c894718ec0f48667093a017419486b50d6e0cbc6fc852d0d3e0fc437d84b7071a128c7ba8f791b9a525476e82ed043638ec16c875d16ea2dbc3b3863d0615128e6fc863b096e1adc35a852d0df60fc434f81e90d76128c38493bd1e191c2635d86b7277a01347c58dd50c521c24736804902be3a6c0d0927e894718ec6fc869f283e12c41f881e9009a128c76687a91dc93b3635b860a9c5f1ea476644a3865e0ca433382ed06661ea46d9815f1cfa128c1424df983d212747ad8f011ec61f962b3804d0d761adc3d493bd1db11ea603087e48efb010c1f892e08c7707a424e8f7f1f263c7431d861f1f0d18ee2b3804d00ba1aec35a86b71c2a15f42f7934d1c2e103c12a803707561dc43ba860d0e46112c72187cf0c163bc4139950683d318640f4463980860fc497c41e9893a07a4026805d1c2a381c9168df8893b017435d86b9099606cc2bc849d00aa1ea41f7843f084a16c42b087bb00460054a3893bf0c723d9434e8f6c8c731adc35d86051ec606cc35c85610b1a0e6402686b51c5e17f41d989b5135220143be863b0c7147d624d89ac9c77086c9894e2f8d6a1adc4d289d90bae3d7a6dccb930bfe2d0a3d4c0e70f5136ae2ff8d528f5303b402e857925ee0ca4199828b009a1ea47078de504fa319a3d4c05d0af24bdc19483330516127402684dd0642134c26584d91b5609b4978800d290e1ea49268f0d241a3e0a6d5c02d00ba15e497b832906660a2c02686bb09ba134c26586b509b210942de934d2226103c2c182550f523b9492682170eb51ea69168e23042e09e45a1449d81de12722e0c3330642170224ecde10d46372224cc5b10ac1109635d86b50bdd06b602e84dd0996109c70a8424809b06b4026812d093a1a8c24c449d893a06b402694788e371ea438d8dbc9b474a646e083d51e4112760d6849d07aa1c6e1e68db8893b01340d6849d1b791706075826c835b06b4077806700c601741948333050a1adc30585c11daa186c77245c18d6e182c2e08e2f0c3638ea2e0c277042a2d1a2c4cf291e0a0f2c7a241ad8792) (q (ReplayFast.packedGroup 6 0x1cfc3fd88c10ede174498e88d48c3b149429591d68c2310c4308851b0f6a1cdc8e685af0ba623d446080930ba210a4309c7d71329184627c83a3073e183c24d84fd08620fe4043867d0d0a22c4180894a8c1f13ec4d645d386961cdc8e68f2711e9170621b89908b5f1cdc8e68def0f89166620b84151db515fe8f488c08ad71cdc8e687c508c244422b2c3a309c6159423985678c6e040c06c45658746561a2a1c6b70a12475a296c3a30e6e47343e29111020618dc23c449d8742517421385d10933024c76d446b9e323c7429191d6885f0e841d184eb08e24a6c21386370ba2024c879442b90e249dc49c43af88c20eba212c0ef01d211ac81543c18b8a172414543b78a8a525a1d6c111021a280a1d5cb5d021e27da181c16121150b7e915837f290d07a61a485d90d89042612b80350832070c941844a81cb105c385405f807a0eb202ecb7b05fe2daa026c2ed1bba0b642a1403b8076013402e920500ea16a43aa80e500f2017c2188329065e4bac90c840109264bfa026c10900761d54072805f009a18747828edd006215ac20a83b7075506b63118f7082130f0401d87551ee2188c02f403b81ca01e402f8431035a00ec026805d1dee042479483fb05be3cb470a8dfd082e07a216fc03b1dee0424794805f0862039403c83fb035a013402e841503d308bc5c3410981ca00ec77b807900be10c40d6804d0d761ae40d9857907823cb420a86131e62165c2b089751e7a1a8c1fc40e5807603943aa805f086206b431083031e590396072803b00be3ca41e0861d1e59039607281e905be0f0435d81091f050f0602f8431035a0c0a16fc61700bd07a6072839f00be10c40d6805d0d760ccc35c832903663dc47828e150afa381ca3d8561082e3b742d08f75050e09e410a8b4481cb013407281e91e0a038c71a80e9241a381a0f4c61d00bd039602f861d1b99017e01d805f01ca174416f83c1084a3ca40f48dcc884b1d546de85c111c10f0616f805f00760f04794803b084a16c401d80e50d761adc30a86051e6110962bc804d00ba1aec35c81b3084a15841158898884b0ca419785990b3a3ce46fc8ed087831d5416f83c11eea017c30a80e487831aec084c6b702110b7e02f861f01c907a6021806907ce4772072c03b03d23bdc796805d078236f49e182551c2a37f401b82df1e520134181840f0e021dd4391844b01ca38aa1e0c05d1c2a37f401b82df1e52013435d86b70c323cc418193bd081e3b4438083b78ee610ba16fc57d009a109416f8dbd076e3b4421f9112876f1aec35b821700a610bc38b860d0f9a384479842df809a017419983290d6e0fcc60592f71da23cc414382151b7107a6026805d0d761ae40d9839f0eaa07a47828f711c2a15f4703947b0ac200dc76e85830b423dd413c827501de373213ac21700a64e0a0f4c6bb0d6e04240f441eda5d63a1a0f4c1b303d209d4a3d857d25d60f9c0f64275843208bc0778db283d301340d981e92b2215f4a3d950883d31f1c306839f0d76137419a84d3099606cc30c8f830afa51ec3188ee51f1e4b5c74d83c11ec5017e35d86b5035a09d401d8f210eaa187c7a2403b80be07a401d82df045a3d1216fc1e9035a15e4212857900be00ec0f486bb0d7206cc16f85610b3a085476a42df80ba0054978805f03d20b7c01d8333064209b402e801d06660ca411582151b823b5406e828b290d0b7e35d85970d6e181202fc6bb0d6e017c70881e9035a0c0c16f86211ee10b7e0f481ad0606017c01d805d06660c8435b83a705be024c13683b700864d4a1dbc61d03d90e9e35d833306521adc302860b0b460a1216fc03b00ba1f3c16f83a7045e03746d943a7843200ea16fc2191be9027e2d1860e80bf186c0f481ad060618847c1403b83d200ec0d686bb0d6a017ca6a8f0880bf07a401d8efb00be1874782405f8af207a401d8efb0d761ae40d986131e1a165c7458560807707a40d6804d00ba1aec35c81b3013e00ec2bc805f082a12645c3405f807607a424e403b813e017c08181e9035a017426586b509b200ec2bf847905be18747a884611756175c5cb42df9e8a3de420a8461172d00ee04f856b00be00ec0f481ad0732013402e86bb0d721ad435b81b305be3d1420a8b9d113a226c5cf83ab0ba615843b886130b0618347ba86ff254e167c76e8f7d0cd249c216fc61f013f07a40d686bb0d6a027c13ad4d51e91027e0f481ad013e09d42bf86bb0d6a17bc7af427580be040c04f928903d206b41d8804d00ba0edc2d7846117160fe41fb830304e9027e02f81e9035a027c16f83a7076e16bc2b7846106063dc413a852c876f040c02e83210996024c20b8183172e043c4ff43a780be0b7c0268d49266623b42d742df8d3e1a847bf8d491f0e017470a8e16813f017402684b71711017e0f481ad009a017426584d905be4ea404f8471076e017c20b856480bf0edc02e82df27521364265809f08e207a40d6804d0ace01749d485af074e116c21584b700bd10ae2158dd125de3dc2215c04d00ba38546cf842b1c0d16be02e8f851c2a384a1d3c45b00ba4ea41d885af0c220e9c2968e150ade3e12308c04d00ba134c19486b7065e13641fa937117264d0c34d84a500c60bbc5c6819516d22b843358ea08a5b013402e83a71c2a14b46e845af809a01742b3c4150acb12dc5c343b780ba) (ReplayFast.packedGroup 6 0x152c1cf80e901c614dc11c823320c240948c2912f006e184412a825b0be24602308c39f0eb6164c34c91828a6f0f2c1eb80e301d2083c1cf8669007a15cc29b82370c2114de1e583d70cd214dc1cf91310d4644ba334c39f1062440a29bc3cb0a6d184683090250116095c2aed4c926e514de07180e9041e0e7c11e86a320c614dc814452d8f62104c0e183d7079616641ec8625041e0e7c7ed9175047208dc930912d075f03a407190230a6e417a0e1c7b10c4a14b4209839f03860ebc8b683cf079a3f848c58239046e09c489980e3084a4ee483243af8a5a104c1cf83af01d213dc7f1855d079e1a8c7f4455d8a5a0e7c351917289ef0f6c88343af8a5a104c013801d002a008c1d783a5133610a42e88668875f14b431284130ab2154c2a5839f0aba18441d7873f0ff623043d685d10836235481083cf079a09ac7cd823920590ebe29686110c4a15642a9854b0aba1f1447c810311aa2d043d489268387083c28f87b50e6e473427b87c511ea44444608033012615bc2e88429075e1de438681c304e22d0448981c904b6231a3d8c52d0f6245541cf9141229a104c3e880e90fc91f4629687b122aa0e7c8a0914d08261f443f2cfcf07aa1a8c8a747d18f6214b403c84130fa2454444687e50e75223629687b10fa2454420980792036096c3128b41111a147c3dc87e58f0e1f92446c5590aa6152c2ae88d51e0e249a3f2c61f07c11f461a586bd0ab2152c2e885ef1182103c3fc87130f26147c92e86108f630e7c3d887d10c4645123e8c7b1073e450c351914a8f631894107841307a60f443d88fd722ce03a411b80e3203e44ac82e859526ed1ec6209852d07a20f4c0b98027002a0e843d88fd301d226c42198991084e13ac4d48127021e42323d8c4130a5a189435183d107a6083c1cf89fd1fa2455c11c823724c244a4391c0610d3a079c8ae915f0ae24acc3ac924726e61c2e074901c8c4b104c1e4801d002a022429684130e160e7c3918fe11f9e3fa47ec83cd0c491c8e1cf872307960f5c7ed87759fbe1a8c7ee4723873e3f5c7e88fcd07a21a8c7e9470b8a5a104c1cf87230e161ed428f83d907a60f748a591430d464512385c4130e6e473438588f51182024c2e8842900f62272391c41300f622aa385c413073e174c27b915522820f548a686258d463f8a296c4130e4603bc3ba88ab0a5a01ec00a8027004600744cd88ab07921af42ac85530a9616f42f785d70b5a3fda296c7230eea1c2c4df84130d7a13ac29687d1115610c42ac854b074203b4073842d0ba217c42d68625052e0a842fd88fd257625923d4c3550392476c19582c68aff15fc3e2477d854e0d54a0747758e161c8c4df85590aa6152c2ae87750f8a1cfc3fd9111118218dc2e8877d124e0f943b788d48efb1f1439f87fb222218dc1a58173004e007400a83a300460acc092847909d6373c4cd47758e161c8c4df87750cb604344934775820615642a9854b004e007400a855d0746008c23c84eb1336043449382cd039223543b9d55f11f11dc61a794cc8e47104c1e484450e461ed48e688c10ba21c2c076873703d20e8421684eb119e2d0448e8755a39a23042e895588e4710c428f47178f6a147a385c43113621c26309851e8c8b1db44604413882626c4217c42f0c8a1c0629785310a42149c7aa8f5723ad1916217897908861c2436b87010c8a4652384c42f0a5214ac8ca47019e7e1bfe2998f6a8daf25fc7b64669a07a2302322c52523ad16be3a1834d0ad70a9c3f3449d8c6e036222fc39f07462232209c42f12f21274209845f12f21ed439b91cd11ea230404985d1097f10fc2144413882612fc3da84f78e6e473447a841b118112fe2178979093b147427c84f688bf10bc28f841312f21ed42b585af1329104e217846b12f212fc20985af0f6a19144d844138826117c217846b093a26fa322c4f70a3918ee27586448827104c21f897888bf12fc217897908be13dc28e8613aac21ed225fc42f09f2117c28e87b50e6e1f5c1d084f9085e131422f851d0f6a473446085d10e6e23d4049842d12f216bc24ec4bf1329117e217846b1361104e217846b136210bc8aa897908be104c24e84c509ee4fbc28e44f7873e0e8c27d84fd135a18ec4dc445f885e25e41cf83a3096e16bc1fb87b50d2e147427c84fb23e9104e2178ef91df611ac0b981670d7a1ac427b91d709f214743d987b50e6e47343e288f52222230430984130f12117c4d445af896e16ba31dc4b1111912fe1a5937f1b9e175c25f876c88d718ec299852908d518ee8aa8efb1df21872318c791083915962989154885f25e41a5842f0aca18c425884b9096e272c4df844924ba043c31cc7390f321192318c42f0c62174c31c4631885e18c431cc7b50962183a318c4310e6e23d404991cd11821744214842f0fae18ea2b2c979085e166421885650c62184431c87b5239a230439b88f501261744214863b896e265231cc60f095226a2318c42f086212cc31c89948c2326fc4ce84eb093915962cc8979085e10c41a585590aa6152c2ae856b0f6a1594258860f133a18c492e460f8c1e146a2b2c4b9085f18442b2842e8c73139424e45658aca18e439f87fb0c42230231cc7d7135110be21886bd0ab2152c013801d002a008c21785ef133616642eb9158885f15642a9854b0aba10bc4df87d70c63)))) (q (q (ReplayFast.packedGroup 6 0xe842f680b523f514e635a816b09ea475a230d155083640c21f8c4ed063d0596153807b86ee0baa01cc1650e0a1af427384f107e215bc3bc825500f6118442289bf12f626540868433123a14e43ee870d007211141cf801d002a45cc13883cf039202247f4407b84aa1d5c3b38775021e04344bd891d0a7210cc3ee91550e1a00e407790fd1fae072403d88a28eaf009c00a8127108a20dc3ab811110461e9e0e482cc8ef313c42738779021e21023bcc845137e25ec4ca88cf086623e43add2010a3d15be0138015024e42441cf909902ca13c4273856f088a42822b7c3cb130610dc4ba43f182ca1c140138015024e21043ae83f12142424427884e70ade105c801875b136115be2e0899c87e3009c00a812710821d741e483ef07e242947d5909100620e7c84c80550ade08bc9d24775821e26fa3b3c10f13291d7608789a88eb703b42e090a08eaf007400a8089102201ec7eb4723806e043c4e1418981820622382c841063f00dc4da42bb86e64fea0b2c027002a0aec8eb816b063e3c643668f6b02ca049c3828e7482cb1c8c78c839f1e7605ac00e84a90a1605941e58f548e4705ac0b68027003a054c7518723006e273409b88848e47212409b880a80ef01dc259850a8e0b118437fc9c3006e211215dcf1d00760c841978027002a0aec22d84611cee0b24095448f86d61c6215dcf6d00763b2415d84b70dfe123c15b890c891f0e7c79e8f1d0796123c1da46ff80760c8419782c8857700ec190832f05760b2448e42bb80763b24013801505660aec0958e768daf04c433384a084a707240f882528cdf0e0c7b94481826246f20f0c23903c110be00e83a1074610bc35a84e709021bd45f8863b0a86138428381a7034619bc3348375108226b4ab989188cdf2744444885712e224cc1b495728cd32194182886c8c7f0dd4ab9463b89aa059429a448189ce1ad41d083a30901189627385090dda14d230ec16b09d2150a217c08d136a10bc0d188408bfb02d421345918a0e126a285c987006e20da240c16d0a150ebe2eb85d9118d0e56112821122710c0e01b896a83870de494b408d811a12041d78591060608dc0e1912904720e54107872322c1070e1d78591090202341818239072a08dc107839f079600f4899806113fa079c34e919303864642295c0e320c9070e0e192b28a17142c27043af873e02348a18481075e44b411b852a8a6f03a481143af873e450c29b91010902083c046859122da03a41d7841720451646077808c8a6f0e7c8a18481011a08e4295d17507ae03bc8b64481811a0f2400e80150111117610a9132872b0e7c93082708617095c81a4303860645341e6918a86070f441e59156811b0f242a9854b073e0234a9985bd073e0234a99845d0d3a1a5c18186d3072a08d4107845f061614da1cac08d073e12048be917b225a18a471d82d90b260e52240c3cf22be457489485910c5238ec16c8395a9a21d72185c3950da60234013801d1cd60c2c1e7915f22ba43dc2c88629005e4e443a593170cda19bc24182d302ae4312185c39505660e7c0469441004e007400a914322fa45ec88080310ade18a49c887510fb2190c22d812706ae42bc0ab815f09010c0e1cf808d2a66117434b869d041e14ac013801d002a0c0c01883cf22fa45ec2b786290c4a44b411a910127220adc2fe87510d7a1d9c3ec86fb2692190c1c6909508b60c2c093815f05a618742404625873e45ec3148e3b05b205843ac875d212a4adc3b38395056618fc18586bd071a1bea1cac027002a0e8c1ca4303873e0234a9986970d3a51040968027003a00541d1914322be457418190f725da44a43e0816108fa120c84590c502ae054c1c09255072b0e540954303873e0234a99869722be1a748ae86290a56009c00e8015005e4e442b882b70bfa1d4435e87670fb21bec321838d08b60c2c0af830305a64314093861d83320542308d32108c917f601793910ae20adc3a887d90c7d14de0468161073e0c0c1e79094890302341cf90cb079e431222ec39f0e49063e329818e872b11c42778124811b0e7c04695370c3a3faa046c08d072a18ec4d44395879218442958444831f0e8ca77408d873e1c947f88fd108c20e7ca9b8feb011a3f6c30884310a561a5c7f98483090226c428b928f0f6d02364d685370aa60e7c30884311fe23f6c6e18dc71fa214ac2ac83a30c4a103c3348ff30936128427c850d0a1e04c43028fef136226a431485910ade11744dc83950bfa145c40288790f4e1ecc8e58789031e02343824669873e54dc0f38fea8c4b0f2422245378a960e7ca9b8feb0ab20e8c31d8471098a13b42f78fed0a6e079c24d461d8d3a1c9229bc9990bae273222fc50d08bd14ae1cf812d0a6e18441d083a30a5518461cf86111fa23f6c1e58fe08c230e7c30883d307b2450a308c39f229a0f3c8b64537873e51046e2452d89fe0db4910446b851a1bcc17f882e88271394a2e4037882600dc03bc46b073e0e841d180770e0214c4290852707963cec79e84e080ef0e7c29b852d0dfe01da29bc39f092210c436b452d873e0e841d1861d13fa14ae294852309c111ae1cf83a1074611ac218852d13fa14ac292849100ee1382296c5310a42149c78e8f1923ad070e3ab9390806f189420986bd073e1ec40e183d90b320f2c1eb852d0eea0f5c1e5820f0ab2) (q (ReplayFast.packedGroup 6 0x256c01185530a960c0c2de825d1bc6454413a8271007a15cc1cf91710606018411b8fe5079e01546d289a1205d018612e8de322a209d41388573041e104c8cf839f22e244d403083af04f21f343ac9247278240bc06e828911f50ebe11d8275882609746f1919f073e45c42c69151060608d447091351fca09e41e7803104e90c0e2ac854b0be60974209919f0c32465a12ec3030c3e0972181c5d10046069c4d883af06a600e437b93df293e55dc1bd86a1060602346d588f084bb104c30a91988047152c1cf8015170e09741fd802304e2021c0ef40238ab2152c2f98b8708c2008c37b8461873e09741fb85590a9617cc5c383af10ea45c48a891970d3e231c8d0425d8ab2152c2f98b8710ba09741d7918c84bb2e1c42e839f07f2238413885590a9617cc37b8023802a008ca1091a3017e118412e903090eb15642a585f311a9217643a81a110b921d61fa85590a9617cc5c3887511ab0ebc8d14875803a008c1a98999072606741bc80da90bb0fd45c381a7136226640ce80c10a3e1ecc3da91cb0e6e21d4377885d10ae269447c88dc90eb15642a585f3075e23547f2815f2a3921766eb8875101623e442e4b87834e17044d849a181be266600a802301e2068405f499181be0a2a4c5c03b1d65231e15b90ba8e1f1c3c362425d84ba231a444c3331111261e1e883dd1f9925ee2ff88fa92f3112408887f692eb0354945485fa856217c36c495b932210cc4bc4951a002105c8394945869a42ca496c25920312466182893291fb0dbc6d048d98eb62d02446c9a113b2214c46c84fd11f91fbe7eb89191fbd013e12c804e8e031fbca154413874248dc3808431082626c44a2895109e2549c44684270bda024c0598965125a21024a8c31f128a1c0421882531081251620989b10b821c02496c51b0f6a1cdc0be846b868e2332129c3a104a5104e3808431246e11ac27284132a5e150a235c46b09721c044bc8435132124661e68ffa9213069c236445f8ab2152c22f85f291fb260c28b43af875e23642ed89a08c3b187423648ed8162060a380d2370e0211b2455c4e70a851c06380846a911300ec134487186f222aa436c37527f520f68aa9173079a4672417d44d289520a6081809302f1208e1ac941c900b1c6ca3c47238dde0d4c476460f93b200dc42b450b89fa13fc444446d807226c2235c42f136200e491b445f89e217c2181c42f136202344c5887112ea0dd421b8da084a713cc436403984a6067412983890072117c4b0828d0dd60c0c0cb884088bf094c01c888d07121444013801d002a065c41783030dd6523c27884ed29ea24dc4a8895b024e065409c8437021e039c83a43f182c241da01cc039011a117c12983890a2215642a9839f004e00741f8860921ea3824375867f0d2e055c0ca819701c6039c1fd850a87e3094c013801d01aa0ea40cb94f50dd61c1201cc253032e094c4ce845f111a0e242888515073e009c00e80390dd613b4a7a84bb032a039c402403984a6117c44683f104a6223430787b5239a1cdc288816d0d6e1c8c4298845067e0bfc3619413105218dc01c882308d61c321f8c60f0f6a473427583f1107911ae34f801d004e055c1d08737239a11ac23684eb107a00dc19e892d02fa2684153809b05960d5446c483d90a620f4450c33f1b9d11ae39b87231081117e12983890a220e7c1d1845f0cfa12ac14684b1094a1bac0a688a10a1610e428f87b50e6e1c8c23588288e471c8c8df48a1832e094e5c382530ab2154c013801d070619fc47e828d0dc6054c304943d11420c1c48c4865921222144328037068a202c9bf893f10e923f612989450dd623f443c8909936a25ec4c3833f068a24224c3c965127e4dfc4cc895092f700dc420493f874202cc279842d084e17442188e4091fb1bac33f838304a6251435b85150a1a117c25584b10dd21a8c0d488fd0a2a15642a9801d002a259430485c1088a146c3da91cd127e266c04480e329f124fe4868987282625ea129c9450a2a094c1ab81a884a725145cb893f0d6e15642a9854b004e007400a8023070619fc3869255054e054c22f84ab0d3e0b2c16494b1255e094c8574c0b933221d25cbc945172e0e0c49f4b97804e007414681530e1a2e1e4a2893f92ae0bfc49f494586fa1bcc46781a1128a21025aec43f07f12516379837d07260d4c013801d051a054c4e8803712892b8637989fd86fa233a4e8c37d0cfe0bbc18d89cb8de642ca44cc35b113123fe40e803711fd270e87a86991c11266e1cf899b1fc60f344dfc3d51f9d2676351869b0c4d266e1cf914109ee45ba4ccc3691332265609b950e9307544c3da488d82da22324bfd20124b925f639b925c925b00dc8df810d12591f9609087e492270e2414648b9922622e447c882291ab2354405496589fe21e24a2c94505f624b249cc519124f48045a048fd82d613cc8eb48ed86fa0e4a46ac0371109233e1a6839291570d3c1c948a39da60e4a44ed0d92196410c91690069137195437b88e4913302c48ef488d8d6e4a123ced3eb0f3a119a436c0b3084d2126333938a906f02cc7024831854e1d9a408c8c123ca50aa402c0e307f51f961d184ef2a951f7627980b303051f461d194f68f830d7c0c147b1870e47ba3d4c1df05991de61a694068eeb13c46cd47678caa1d5e1ac82ca8e1b0a9c1c192a08adf) (ReplayFast.packedGroup 6 0x31401d8ec901d63784113802f0d761ae40fb807504063cf43dd827f1efe0f54a63427f80763b240758de1044e0c8419785772a523e5c1da82b716ad074e194832f05da01c417740c581d637840628071085503160628f9904fe3cf40e98f6c84ff3bc42ca80c51f3200ec76480eb1bc2089c01786b90d6e3db434a8f9727221d2c30688ef26de3a9403584951c861a3c13f859f1f250316778803b1d9203ac6f082270d761adc246806b00e6390c79e83b5018a106c7c98e11048112360758de10857057c75240eb80763b2419984d306520cbc26c822101d6018c033806900ca390c1428ef11e7a3a94175827705ae10ac7cc84a509063132075c03b1d920884190832909960cbc26c8f6d01d6142c246869b0d420bb417782c9046e4b849a1803f1cee11e40c1839e8a1700ec76482b70d423e5a246c0eb1eda00ec76482210642132c19784d90d423e5c164848d268639dc78e84792671123600a869b1f321aec19784d9046e4c6c7c88ef0885f00ec76482b70d2a3e5a075cf7f1eda10bc83f8f3d01d6188c7ab442f9efe3db401d8ec904420c841948393065e3e643538f1d085e1234177850b1b3a3cf42d494668a1700ec76482b3056a39dc020846f2581123678e803b1d92088419986b906421ad42858e77008211bc24682b30cca04ac2bd80f71f0e09a4752825905b60c145f0448d80761234764450b80763b2411082b5091b3674236d2eb1e7910be7cc803b1d9208841908329065e3bc411e82ed05b24d0c73b82c7056a2d4a075c03b1d92088407592470f924ccc78e40eb80763b24a5b80eb1c2d10ae01d8b3f188a079c7a7441b86520cbc33382ed2519105622684a708e1104e0878178875f0924339837f066e1ef4000806b0ba2094c13443ad802a0dfc12482a70fbe3af40b883310c8200a4a86947e87570cac18e82c687470054051951e815700540559300873f0eb41d542e3802a15f4a544253802a04f404a418f80224b62046c0150d12380a03bc077011a40ac20a901c811b106420d914c80ef463481a841722b100f61b4950e806f040c8df40238cce299a00ed0050f69005600e8197108200740cf89b108da00f4a2d801d033e26c40cb8015004611b401e816d07461c140c78653095611e428d81030f6a1cdc8df8036804f03541c2921c804700740cb801509da1c1200ec0270c3a009c00a8023035210bc00e8076804f009c00a84ab002a008c21781a90fa20484046891912e102361d78023085e06a44d88965004e0b8c00a87d1024210bc4d8808d073e104c3d98253060a2432129c2530b81104e8e587fd237a1b5ca0a43af804610bc0d480150fa20484334402790f226b42818027002a0ebc25a89b0875f140c00a80230a2a06a428985390fca2192013c015004610bc4d881a90a261f4429c812110c900562098015004e10bc29885270a42150c19386e6804f11b400a401d88261f2c4554015804e005400e842f034614c42938521024e0ebc3ae8840875f39dc73a91d6803b007417143a1870a4f7200ec9b906d60ebc011860f035214e44d8850b0f061ecc8e587fd282a1b643338c550a26207439084b1003a15bc14f88cc803b008c0d484f50d6a0e840b5848d1362256c222835f09ea1fb42ac854b004e007400a87150d3e1b442f980b10492060c133812b03924d6c044899b08551c5630c919c8c1f26c40cb860f09fa1c5428d460f832e215c42291bf0e6e00f494a43af85c60ebc0cb8704875f26c401181a90c1e0ebc4da887906d2543caba8853054204c44a588b10d0a50f2429c369067e4fec30d86151a310ebe285851b0f66472c42983af1109214e19f937f127e302a307c60f032e0a6440ec50b103a032a307c60f11fe0dac2ff93fa806f00dc0b98023004e00541d1896112e225ac35a84ed08f2040c092842102f63cdc49b834711d21f7c45f4845821e271a40bc5090dc1202e07484268e430e7ca0a8667094204c48de88788e2b1ed439b884124d626a22e0c5c10a39094e21f825285c7255c011c1a1102e069c4d8819d1212142c28e87b30ffa008c40582e3006e183c4428c550e4223fa171c19d0d6a21e440b81a713620674484850b0a3a1ecc3fe82e3103a31544dc42e3902e069c4d8819d1212142c28e87b50e6e1ecc8e58023069e104c1bc92bb049211ac39080c10e2a063493b8b4102620c344a5893302f64e2c171815b01c652ea40ec7fd120625ec42f480b902e069c4d8819d1212142c28e87b30ffa008c42b880b18aa1c8440e48178046069c4d885c1034215bc38246ff86ea514c3a6455386ee4e2a28cc4fd18a90dce1b991aa88d70de48f744618162099a22fc1350a590c7e081817a80731bbc909402388be008ca73831e804706840d389b1004600e442b4023834e26c40d0845f102e008c21884fd202a539c429445f834e26c401c81a713620684011843108be00f423086ff108a13c437b893910462472230c1a7136206840118431007a14643da8737108211ac92e445f834e26c401184310eb615642a585f3034e26c40d080230862210401b8b411172223437b85be875f27644e6830386ea1d3213ac221250109761a9949e81bb0df43714023919a008c129802301ba069c4d88093033a21044b2834728aa05f206ec3a1084e117c2144061868e497201ec4fd1371008e0d389b10046))) (q (ReplayFast.packedGroup 6 0x8b42d5803b00c609045c986b51722017c06283330642037c1338b2d038a0d242e880e502eb14c45c740e589fa1c3a031c02f013e08b402f85ab018a00ec190832f00c608f49a182c716ae1a7c15c409f805e16ac01d809f048a439c0ba8b88813f00bc04f80ef0c32560a04fc0e5013d05d60ba802f25d63cd204fc6bb0d6e027a0bac02f25d61c6a07bc6b7167a2d941b98b6081cb039407b87cf074d03de072802f25d616ac19983290516038c87380e71b462e22072c02f0b5600ec1998329048a528400a86b90d7606d40fa85610d6e47aa070c0f71f75017e0ba80e5005e3c04975803b1d6608a42b486b90d6a3c946ce92cb056610ac3e49207248e017c070845b0cca15ec236441b96ae504c5c5417581ca00bc975897281cb00bc07281751b920f6c7804175805e16ac01d80e5048208b4190832f02ea0b245ab8f65056e3aca0bac02f0b5600ec07282410d6e08b45c9832f0652031434882ed16d20dbc31b817505fe2de20bac6b717261ad45c8802f018a0c8437c8b8f02ea07a435f8b2d0ba222220bac4fd0fe21fe43fe87930db2185c28e40e5818a00bc072803b0b5608f4116841b0d2205d44b981ed238905d635b8b9306520cbc1758b6909a6136424f81751719106e194832f005e0394175803b0b5608f4116832109961ad426c82c908e2106c5b484a31dd20b5c74e441b805e03bc21140e5807616ac11e822d06420cbc3a782c708360ae45ab89732212039220dc74f09b2132c239803b065e0c84163833309ba1ae426986b50cca15ec13492e1007e071421687a316522ccc5978b2d13e60e9408a8e5681e70b6c73e40e5865e00ec19082c913160cbc19482ed1db203947b440eb81d617642eb8bd281d732fc2ed8bdc81cb084c2e1402f805e031407986a30d72031420d869d00761aec199832101ca03ac2ba8269007604b4759842f08db09647af442f965210ae15b8f64825b00ec09640eb8d721aec07280eb0aaa16f2096c221045636ba075c0150d721aec07293570ac21674199832925ee0a1c35b812d01d63d8a072c0152a2a039220dc03b06420cbc1e1c69d05910ae601d83c31d860ae472643c3856e1fca1dac5750be103ce0178333065203cc1da859d046e3abc07183a705150ed606280f306520cbc1da869705d90ed600a80650d761ae41e1841b011216cc2dc819f076a158220dc19f25b50f0e35d86b90d6a1adc1e192db033a1bea1e1c01500ca02242d985b90df615840ce83b5804a0542079c0c50d4603ca13fc067046e4d0a079c0c50d2e0ca419782ef01e606fe2ce82371ea503ce07184d909a6127c01d80f301de06ae11080c681e7134c26c849f007603a407780c721f606ac2ba80f2835743ec19983210076099c35d86b50be203ce24884d309ba0ccc194828509961adc26c83a701d6463c9268e0f02123e0a072c5b3268100be062803b06420cbc01783b5047a039407982c701d2399401d8ebb04420ccc26e832109a6132c35a86b709b2381c13387a304ae28a45ee8bdf141e1d440ae810f0fb23d6c7498531177e2f6c7be84fd0a361ed48e691110ae20f0a079c0e5005e00ec1da823d00ce528c75d8221002a010401d8ebb03560ccc26e80e301d238d40488e07011600a401a825701e603dc0df8e930e96015c37e83971e090396017803b076a08f4a518ebb04420adc7bc8f0501ca038c07480ef1c6a381c7a2827f021251ec2bd8f7081cb00ec75d80e901de381c0728f44876b00bc01d8ebb044210ac20d8b57056e0ad47bc8e6500820ed4044441b885600bc01d8321065e0b2416380410112019c20d442b885600bc077827e885700bc01d8ebb00d210bc21582b526863992217c06900760c841979343058d10ae017803b1d760884975939b1dba0ca41978f7d05da170a017c03b1d760884190832f1b9a0914017842f05923de415b939116ae1d2c306842b25d62012215cdcd00763aec11086bb0d6e3b7402992b30f9a3df47ba842b0b3e3ca4aca88ee883700ec75d82211dba106c3488f7c885f1a7c7ad442ba21223aa1dac041003204ac2378f5a844b00ec11282191d5109fe70e8588844f08941088edc838b00ec11381c51d7d089e12c82571c15074e0748266838b096c6f8419b9b0a17fc63b40eb9b56319a062c0eb1bc2074c7bf80c503363cf4884842a833700ec7648569044e00bc1ea92cb0f923db492381c4818b00ec76481d31efe15a40cd80c501d637841138f990b0a09fc9758f3d07aa4b2c0af81610f8e3a9473b929101ee4dd4a59427f83a63e647bf803b1d9203ac6f082271de2090420d83db1e39074e7b681d30d363e620e9c0150336031401d8ec901d63784113802f0d760cbc26c86a11f2e4e443a5860d1c763bc40da859d2636082a0cdc1d308da00540e981b501d600ec76486bb06661ae4190832f03363dfc2ce85610aee15d4a948f97076a3e1c13482b704b22f420cdc0eb1bc2066c21541c5885e07120cdc58700763b242b480eb1bc20f540628227005e4b2c0b087c90f8e3db473b9247252203dc9c881c529663e5c159847d08de054c25d819b0251074e169803b1d9203ac6f08227005e0ca41978ef105da0bac884848c818b00ec76480eb1bc2089c0178329065e031416981d304fe3bc41758073091b3cf49388759248e4e447cb8f6d0d2610bc9dd8f7e84ff) (q (ReplayFast.packedGroup 6 0x137c16c82d70aaa157c40f82ff021e241c48d837b0ac6478425586b70d1e3a8226fc1b5036e06e417d82ff02ba241c73e837b066d0b560ae84db062e06d40db81b903660b5473e90ad066e0ad41b18861103e043c85e84df12350b5617d82d509b60c5c430881f05fe043c483891b09be158e0db81b91d1e0cdc1c790da89bf12ac25a891f132a249218bc1b50026006c012816d02d6136c092831702a2137c2b18861103e04d473d8e4505b205840878e9f1b523a3448d907f01de1a6c25b8e851d123a441e8890a8ac7009400d816d062e05440da81b30ac60ad473c82d71d4d158e72782d71c89137e0128317002605ac26d8125064e06cc4128905021a392c18282b7126a39bc72f869f07250c5e193816d036a006c01281b9062d136e0098025037206cc16482c70cb6049a235c16b0d6a0d7c8f0432d89fe14146c4431785d60996a7582ec827b24a41828966816f0c6417540a586fe0924145816b06b60cdc15682af0c1a029405b80288277166c973409d83e24952047c16f02e200a43e1946880db1b841bc834d0726092404e806d02da0cb419882c7059606cc0e4813d075a1a749258dcb034e2e9454d957516d901b603680b50dc20de412482650e7a075c0368ebd008e023c24885fb02761f7c0ce8317086e33c45808f471ad50c5e12486e100da0de41a691e11d7a027407480df01da0904142807105450af627f937e85470a8c7d7816120e90a8e0ae815f1f450996036837904920d34710809d04ca0b342bd80df03830a2c215828482770de41a683930dee01b41bc86e10f7e0d348f08ebd04920e4c0e0873d09be075c023808f05464bdc35180e901da090409d83f88547092403686e106f23af41a691e1054603a4076824102760fea151c06d01be06741bc82490dc21f7c3df806d0382137c39e81d71d7a011c0478491034e0a14981806700ea068407682bd05462ed4a658bb2857b357c6b08aff285229b2151c22b045a3f8c7ee83cb1fa5070603680b5013a01b413282cd0af60de42f780df078101b637087df06f21efc124834d23b6099c0ea806d0a86033c981406d869a09241bc8e2100da034c306406da57601b4235409d84921b841a68379013a1f4c1988336827701bc03a8284813b0de412481c10e7a0d3437082bd066e04f492581c9058a133426d9539075a011475e817f01be069c0768285024e11c4902816d06f20d341c984b70d4604ec18b822b0139070607686e10ba200043ef826506f2092438285450aea037c14281c105463d4c90283fd1f7e069c0ce9511062f2da454b9575171d0a8e3828575054507061248379069a1c142f580df050a15d42a285630dc2174400087df0726099412a82b304e60704151c0e91b590706298838d1ea648141fd8fbf05461d8c92381c1062e4c9c138470586f21b842e8800104920d3471080451d7a023c2e2812f01be070a37ec23d04ea222a370c379069a0e4c370832f00760b2435d83330d6a1a7c34e86fd1112001413346fd865e00ec16486bb0d6a4de47ad861f1ebd1b9eaba8a108dc30cbc01d8ec68daf0a9c1d686b90076222410f82c88d9f13fc49c468b8d621d92334c5a1088648ea2e7c2510b9d197e4ce824281ef03dc372465788aa051424f4015803e006400a461d8126476a05cc35f09ea047c05c4467a642119a306c2490c19183e124921d0c1b0a148ef82e304cd170e39b91cd2911170608a879c8b5704dc3a2426384c2098c19b45898d9a131426686e523c20b9a2a8c2170f99108e2a782a70aa215142114587a78610a22c2c35d29ba4d9c90485e301e503de2cf92090b8a03da2b8c67f0f5d15be2e285a101e515a68d982d922750f1e28383c68ac313fc9104015802a54922acc0151c3d152e00a865e8a8700547714539802a5412289c0151ca9142e00a8eac89bb005432b44d9802a4c7a269c0150d9d132e00a933e8947005470140d7802a035a248c0151c71123600a8e2c88db0054739442f802a3c2a216c0150d15023e00a808e85cf0054173413d802a04f2215c0152951087e00a821e884700546dd441b802a36c21d3c01528c50ca600a921e84830054a0541e1802a4c6a0bac015256904be00a92a681ef005409740f3802a1582014c015005103161a688a2813f143433e86e080c7010c0f0405f85b203ca026c03b1d8a0adc7ca402f80be00bc34c80c4805f03dc031802f013e05d412080e31b464ed402683dd1e99013601d85ab047a0cbc194804c84833b541ee80e31b6505d607380f780c600bc04f822d00be16ac062803b06660ca419786990d3e0bb411e828501ee05d401d832f06420b241208b53060a2d9a0bac33306520a1401d832f06420b2435b8ea91dd2388c15b853116aa2d9459e8b6106d609f49fd40f786660ca4142803b0b5608f4197832105920bb411686f902ea0e9c7548ee9056e2d8421c80f6874f00ec19783210592090601d82d91d8a3e5471f82b704ee2cf20bac03b065e0c8416486b50d6e2d4c5ba8b7716e60d1430f80e480c7027c01785ab007608f4017822d00be03140ba86b7005e027c1168b930d6a2e4402f80c500760c84194832f09fa146c3d987b50ffa4734031866705da2da42108b8d0d3e12ac164841a80c71adc017809f045a2e4c27e851b0f661ff403183330652551436a94991685018e35b802f013e) (ReplayFast.packedGroup 6 0x3641e18f1289b7004c01281248683106419e834109b605f21a0c4190682136e39a91cb034a1d7c48f41a5834a113425592a50d0a21842628481093d0d0620c833d237e0f0c1a088c087871fc48e5875f123e0694430815d23790d063af891f29120694275886106820f0a20cc38d044d0d0620c950a85d71b3c1758341060a24a21a0c30512360d048df8b270e6e247c3da82ff0a36241427f81a510c10bae09686cf13a62494a5389bc825b0bac01084db06320d5437e838d0de204b237ec38d051a04b2235c63708d50be6378828c85d70bac37885092586008426d8355071a0a7c17c42eb8042136c1aa82eb06120b5c45642eb85d6008426d83550d9e0b5c184819f05fe216437e8896825b06d40db812d297a0a1a175c02109b60c640da801b004a06e417f82eb128d1bf6282836b067a06d40dc92330dfa0c643338f888dfb06d40dc81b305e20bb4098831903160b1c3a1810327c50bae175819f02a51b6ea6c818a8d9f1b6c01086cf0dc30d5426d46db909e0cfc0db884b05320a843678819101a116440384ff26fe20e405a91db060a207a367c81305360b5c40646c98e6e2d02360c4ff24ed0d460b683508c773fd486d815b2145133628384a70a6911ae08191ce88b306d40db838509390f0e41c8b41121d0d4635b838923c10d0631d845912350c5e27a87c085af545402681b5036e04b4071828505120e1ca5e422785ae089a17cc8bd05fe22ea113c905060a24d2112c4ff035b0d249bf412d825a22cc14f88e6825b0a4c14c88bc809b01341bb8319025a068416a412d809a0ddc45d83790526238a03dc3490bb210e4720405f84fa09e482c404d844e008403d83210d6a1adc2ad854d072617c4026822529460c5c45688af115213f42ec81ad202901362ad854d0d6a17c401781b5002606e434e86970b760bb417c81c5025a224c44b82b9009a038402f412d81d204b217cc8b711160be445d422780f60c840dc81b3044e0f0c1c94227a94601ec11283210d6a06e40d988ad03420b241638567101908960da81b3044a089c75d407b836e06e403d8353066e133400085d12ae101ee03d88c8862f06d40d986fc80f701ec18b81b7003606e41a08336862f0e4403d835101d206cc12d892c80f70c5c1a6951500f611aa18bc393036e06e41c88317066d0d46000835123c1127606a828488e743ac10c911486a30d341a8807b860e067403d830112090d46239846b06a20d3419c855b0a9a0e44a51849d0c6e00842dd85f10db61b0442586cf10651b06a5185bb0d924f2c36045c1a796230224ed4a3093a156c2a680210b7617c42e086db924a242c367c0ef0872468a364c9d3130a067421c86cf11011706009802503660494086855fa14e0adc842449d909e021c0ce81a71066201c42584391a3111ce0da81b3047611ae1a8880d069a224c0ce81a710b222a45a084ff0e6a472c93b807b112d1166086884284cb06d40dc930480f706d400d802503720ddc13281b5037201ea201c6f1122506960da81b90702053434282f4827b16ec35540218042069c0d186c9021a2452010c1a3034e1b240d181a7033e04f40128013024a00840d2830512ce256443487c509c61cd48e584030de203644b6863706ea4a94ab9895c880712d4201846b12ba15c43a6837512d9100e271844d08e50696010891b120e218449484e30f8a1cd48e5955d123e1274952413d804206d40d286f10d9204f44838861125224bc1b4850526120b5c0988137120a496c48f413da94e04f20d2c0250026049448a8021034a18f409e41a58a9a157c010845b0cca42aa010c021096a12bc25c81a50b82006c2aa83c50026157c01284590256139c35a81b30346148429781a7033e054c31d844701d2038c063809509c2100c36481670db6247c4838861089249ac28181370e6a391c3c446dba7d61ce418282b70f32510c4ae46c98e0a207a31dc10f0222207a2e0c90b034e0c144a64447888e170484983d9210d17061e783d32111111e7d08f9f07963e8a0d2c021096a111c48d4021834606940098025024a1b6c370870f0042111e0d3830512b1008637a84e7003618ec35a855b0042069c38a85070a6a1b242208637081a111c2e04715822a061400d802502a641dc09b830512b91c3e38781a48dc31bd427386e08e1f069c382c30510551b6e36d81a48dc3194c23a86c91f911b6e0cf8305034e21a226fc43d0a6911aea908934834b06940d181b50372137c34282ed1e5e11ac43044df920a0b541a982d688d71bd40d281a306320d8c382873523961b840da857124b624bc09893c6834b137c48d81b50036009448f819f10c21b6c23581a506c6054c16b85ab2832241236dc81f09be246c37a88610db61c1439a91cb1bbe24142b88303125d1c1640f84df12361ad40db81b9062e0cdc935890706ee1b8616a89048db70c6419c8353120e0da436d897d0e851b6e28181b50372377c0c58eff1209137e00980252892049426f46c98dea139c2ad854d0d924ffc22085f28ac7194c95244df8ca612d423b437b8a1a526a16ac02509b6006c16a8151033a0b5e17d82ff120d0b56012801309b6049418b81b5036e06e416a82d7066e0d8c17d82ff120e0de41bd837d11be218449781350a0a3cac838874705b2200c13c86da85af394416b8e4885ab0bec18b84db05aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6c34587a089871b6425c85070a6a13a426384cd0a0e26cc35884b902d20e741cd88170fe61e2426187350e9249dc40c8685093e04c49d089c50fae215240cc8270fae250240bc6d921fe089c406c95505fe24f2403c169073a0e6c261874903151b664d986f10fe6069c3788807101a068c42a836902d21b62409c087295d203640381a31059201e3588169073a0e6c1a587890eca1cd43f887430f8a2d0436192770c6e201c0ae93a103160da44b74807820605749d089310ef225223d0c7a10e9d20162e891f889bf139426f47f786d2150429f88010e86216c991818a8fe714144db47cb834e25ba3d7c5d711811e8e2eb86448db31ac41ce839b0ed6500c40186150db11d5e28486f10a691d3e1ce8399026e121a39ec34d255505661ac865502b116160bf94e5025511ce096938a872b0e54239456f8b3a008210dcffb043644f22adc55b22ce0f3c8c2455b87b60f548a545559b1e366454494a719ad0f0e8e587fd0785153615387568a970d2c720453989d6036488881030ff23e349a244bd8bc20082202d4130fee1fe425e87930a350ebe2d981c90e7a0ebc202824d0c960082285c0d50511037637980dc89bb1bc440b44d984661eba269c57b0b8e0082002c0050f95128e002874e885f00143d14039800a00e2216c0050add108e0028584814b0014052441b800a108a1d6c005075902ae00280aa874700141d1408d800a023220cc0050a950e9e00285388653001428542e7800a137216bc00509b1090600284d283c3001420c41b9800a128a06bc00501ad06de002842e836b001421641b3800a0b9a096c005083503ce00283a6809b00141944029800a0902012c00503c1008600280f280370014014401384c6077a002c8050fe606d40dc801305da0b5c02686f70009004e0da812d036609d43f9869d100a006c01283192a9a008440382d707020e0c1788153035206dc0d98461004206d409682750fe61a74107855b0aaa153400980250b7a1bec3e085f30fba4cac0954807871e1fca402c1b5025a06cc13a86970fe704b40da81b3042a088487847ed842a08847dc42d7825a0c241808934825b227c16b8255025915b633e8e08806b022c2b680348fcb022c01a47d9a89620bc8ce83db1fd1084e109913c8fa31ff48e585050fa2062a3e9d21728251f46a00885a8f9b1134253849e8f971374277832925491b4627886d08a8707542a142e58486010c11e42e185ca0b8419b400b80ae022c00547c9855a50ba3e3c6371d611f0e35481e70d5d1f061af95488f77004400681568f5f010c97c47a382de090419846d796ca282c5da8bb10c1f071c5a041a586fe51a4124828503fa183c3a881a506620cdc90e86d70ce60d3c5be830516b51e7627d8ba28f331cd43b1c15d02f51d765c2830516c906961bf946904920a140fe860f0ea209040b78337069e02d404980a5243a1b5c3a786730eba06943ae87630bae1c823b1c75d1db60c144fb475d97062dec4fd85d71db51d461bf86b90d6e487435d8249050a47ac097460f86fe0c6c15682af0482183a3a7c37f04920a140fe86b506ba1d3c120816f28ed1d3e1ae86b506fe092419892590c1d1b5e1aa86d68dcb143433e86eb070e1b923a5c0b11c091d161bf832b055e0702390c30516b11c6e05e8e370bda41349d4826a8e2b0e0c99742638076098a387c16d1e6513de1eb84f68e0b0c8c8d846fd807641f2266c4e30999154602985508ac713b42b143c7894e0f1a32bc50f0cad005600880148dc30ddc92a441589c61052070c04501c109fe1fa827e8d9f13c4ab54333864a0cca2b8c6f10ae1018e2bc806289b70c8444444cb8bca37da236c3e7221d11661ad94ec88330dfc26543af8aea3d72199c33308d90b5622684ab08e100e61a9837d007103de157863480731bbc07b803884cb1bac028422786fa1bcc14641a5860a2d8a096c4190ab615540da81b7037206cc113812d069e54e413385d10002069400283510c0e0ddc1c7826501be017e02f906f04ee44fa132c34f036e06cc471846105a906960db81b90d6e0df419b4005869e0012096c419036e06cc13295390e7a0d741ad81a5036609ac049953906b620ac1ae896711ea1cfc3fd81b70e7a04b48888637294e2564a8187b50042258c0098025024a1d7c4ae84ab08ed09961138419036e06cc4a982650632099c07482990542545444842658ba200040db81b904ca0d4635a94da84cb06cc0db8461000a0d54182812c844f089c20c81b5036e06cc132834f05d7136c0e14265836606dc230845910560d444b3826505d61cfc4a787fb016a533c460435186a206a2175c34b04ca1cfc3fd8dce84cb06dc0d988f51682024c8ec8906844f10640d981b708c2089c18486ce844f06cc0db846108b20e340da8013003600940dc94a32a2a021c01786e1044e04941d78265258e0d74175869302a6125423b46cf860a1b84449455d870e0cda26dc0df04cd11861ad846088330b5c445804d061222f21e1c88f1bad00162ad854d036e06cc13380052a7100d601a855c86a32fc401043418bfe3bba096c12d120d0696182812d85d604b4367838d03662494494841906821ecc3da91cb0ffa1cdc8e691bf1e26040c31b81a5123e13ecaae886107020f0c49783512a060d821e1c1b50372505433382ec8683106426d83410c6e) (q (ReplayFast.packedGroup 6 0x143c0798194801310fc003c4c9084d000e0ad883f013e121400181a1000e1acc16c8765073a0e5c27e851b0f6a1e5c23186370d66184408187a305b20bfc0cb88630eda219a003c6b305b21d941ce839b0d6613f4809830f0a361ed48e686c306261c642a0853f0a760c1417f93190c85000e04f84850d66056c00184c305b221f2001c83f0342027c24284fd0d66000c4b48487060a220c49582ff0a72250a001c09f090a13f441f815b0926040c4aa8003000e18444d38431081e0e5c237843907c5001e00384ef060a245a003c51f02061ed43cb89a7072e0e742324003820613f43598397073a0e6c00180070a2e1ecc3da87890f1e10742e894210f821a7c77e4003820613f400180078c22264c27783051221000e21984fd0d66121c2a08009000e000c29f851b091e1edc17f83090e6619c43f4871d0e5a01f40a081628927027c24284fd0d660e5c1ce83990736404c77e8ef31ca6124c0ae8e7e8c230e5c1ce86110a3513be22684ef0cc2048423c44a9894a12a49da44c3832e20fa1f1c98f134e4cac4bb409f907e056c04f89b309860f8c4d74485898626ba1f1c6ed032e21da16cc39d073605a427f9012813f0b6404f86eb090a268c4e7874906be0f8c4e292b9100d0f8e26189d509fe0e5c1ce851b0f6a1e5c23281030fb9027e16c809f13460f8c46d829f034225ba04fc2d90c62027c4cb83e3053e234204fc8e5013e5082318c6310342257a318c22712a9121637b86eb12dd0b661af84c3072e0e6c16c86eb13aa10dc31889c524e61744242841c8c630e5c1ce839b090a10742e887c10c6e118c990851e890b1e3c38b42d986be130ca1088e500a2174431b82d91d02027c43e89c909fe121216cc4c3072e0e741cd89d5138a118c21b86310f35027e323857b0a820e5c003853f073219f4146809f070e10b410f862f2292449c8a2866d0fd21d8416c821d25f91bb627f86ec819b0344066801a8ddb05a41cd839d0d62404a243c39d073605a4809415b907e065c0ad4485872e0e741cd8f1b1e2e404a0adc15b090a068409c813710f621ac4338305114a218a237c46f11e61b1c8b04485890a13ec1cc839d090e1c443db851a807313b401c450186be09920adc15b090b130c376887f032e21320adc4850a02116c23e84c3072e0e643818efd1de612ec1f58db50a360e5c1ce83990f661ed43cf8797090e056c2324765832e21aa381c5010d660e741cd9012890b1bb441f870313661d9444384c313aa13ec1ce83990f4612143af89310cce1ecc3cf8487026204e43c289488ecb130c1ce8399032e21fc27d87a30ebe218c3d9879f090e04c409c870d10cd12161ce8399090a1d3e901875e8e071c0c3a4c197110d1c0e3758e8110ed1bb61ce839b02d2140c09b874f0f4a1c443a4818b062a1e2a261c4c3034e2552235d1cd0e6e1f1423591108d17141c3e64645854e3bd2261c1a3033e1a2c37686450eae130a322c64509c613944c987cb10751bb622086ec8d1712bc25a87990f19130e34584c3005e0c1414f893111b60a6417f835512020eb44a4468b8faa068c322819f0d1621cc41d87030f961d944cb8993133e1bd4266468b8faa068c272881d0d161e6428384af0a6a1bd43f9881a8f331c0c4dd87cb0f311a2e40e87d503461fdc26686f5053e26cc3b282a105fe0a6434547f78e0626aa3f9c83f0ecb14140b486b3073a0e6c3c487650e6a49aa3eac6450882263a3b5c6f507c51bb632286ed10e51d9619f839b073a1acc0b4876b0ff21b0c1b587650e86150429d874d060a1fdc3ea86428fd705748df47a3872e0e74a09863d0fd51e6638188468f1b205c404476d86ae501a322c1a30eda103c3768645107e1f2c3818531060a1e3449087ab13751e3625389a68e07140c3a787032ab91916261876d107e191420786ed096a206a322c40f0bae19123b6c19f0eda068c404476d89861e343b6819f10311e3621a819f10dd1db61cb839b0f451bb63b6898f0f1a20fc4d986ed0dea1eac40a87f30f3120563598807860a24c23c6c78d107e206c28286ed0f962712376c3970dda45823c6c80702d20e5c1ce839b1366139c31286ed08623c6c3c4878d053e10742e8920906ba232a403c80713ae21443598798900f05a42618397073a0e6c2738807106a215421a86b30f121e3420e85d10bb620541ae9436900f1e6435989c50986262421a833d06d20a7c46d82991202201c8e5818d0182128c4a482f717e224c2403c39707361cd43c6817d27d610740498ed712611e6619e836902d20e741cd87890f32201a3b6c33f09860e5c1cd881f106a20ec6e785d7086a1db240fc4c30c8a175c4c7464592ee263c1cb839b086a191240cc8191105130e261881d833e21da40dc8510f96270240ccbf1060a218a40bc87b0f970e5c1ce86d9821e18e49354539854e3cba274c5390c6e376c26485d1093249ea261c6d909d2130c25c84430c4a1f2a36cc4c309721b64407c4430c491b661b4844309d2130c27384b90db21d344e785070f431bd429a46d989d2068c42a84c30e861cdc93589c50dea1eac498810d237d1a2e40a881b101e530c41344e98972130c274844309ce14d428381a70346208c345882d060a2082345c50506ea1acc0b4839d07361e244038735026e2d0449044e98dea130e22184c3136626ac2818169073a) (ReplayFast.packedGroup 6 0x1c3465142f582820a5428e87b32396337c93b8af0813313fc28e87b50e6e1ecc8e5841324ba02641868f81031604cc001414f9082228a08ec16b07061a3428687290d6e0a9c857811d022e1d4c0ba85a3029e0bd245bc9e516822b42451c141052a14743d991cb19be49dc88f84f51b361b7e17d8ad0852b13fc578426f91f22d045e74141916e228c0a0826f052a0c1417f8c350a72311a14acd6b1ad213f414a82910a3a2e5460487b5239a538c78983050ba218dc1f28cb684df0504451826f0a1f0a7c604426f828222dc4518197114a143c0b68a711ad20c143848cb71ac60d54226867d122615b432d84ab0936168436f930d04de11da0a0c8a3116e065c0a0483f85fe30ba0a0c141107e231c14888b8907f05044648c7d18f628b427e8709107e1472464c8c914fe2a0427e82950a3a28043da91cd29c63c4c18285d10c6e0f9451e48c9860a2324384883f0a3a13f4665853911970bfc680483f860a1ed48e694e305fe1744aac8cc3107e3252464ccc90a720bfc67f48c7978631ec3b98a2c82830a6463d8a2d0e1231d40a088bf85fe312245ec2ff14a522ee17f8a24916f065c45b48b986e6306a45bc83511460a645168c7d09fa14743da8737237e49ac081856318e922be45788b3a4d62d0461c48b185fe2952457c3051445228e0cb88a31a4222b652d8d330696373c38487f91a5a1c4c25587c51682040ca328ca2915712aca3248a9aaca298a452c389015a028406f807c9147316441a889f86e634d244bc10f1949224e66f82fb19451f4e6998d2d0fa6328a448c5d71859078e0f48d7c829b470c32c8020808f078c0248047062d05060a6868d02811d8e8e68762911f010c02083ab1ecd22361a5937e842b08ac10a4763a7e21d8a15dc5ff057508be2ff886c844708bc11191208c0f05d413341cd8b8a165c30340bb849a3a62054c249017609240e681f3037252fc05440a5838607f4052488b80d64892444c5752849221e26292f2910b3f1c3bf83fe9107102c04847c9a61a1f22440c50d0e5121fe585957519f120b65db87e714151f2641686088453051c3e4421da8e609b2109c213043a08a487842138426448243ec249069e4fd48fc487ba2221afc2eb8a7890f3470c40648778a8a413a43ac37904920d3c8fc8863078217ba439c16f247d21be9e9826a90d7072473591da90d343a495e84a0842b08547e5486795460dcc5474865898e20749f3849a90c709b42be826690c31c74404485f83fa053c92d485da44e0b1490d4859889a12ac8054857886e0dca309c6130a35214e32a88530ecd2156153868506fe4e2c1658853a75e49fa428d2db24fd213e3cc85be909b113424d807325d1212e4048e1a908f18dc1f24845821e35ca20cc4f10831210e9958567270d210628686eb258520fe22684ab28d520ee0868aba907333646c893eb151520d63758912906732b446c8a64905f2b44579840515f120960b792d0846319f441240a9846202a400d482d849a09b22aec6b704921572415d2eb2265209e136826b009205d236fc6b70dbe3b3c19b82490c1120962508e09276a0ea2410c14f028e006a3e7c7cf05e9207e7358266903b131c9aa426f865609ba17ac2a705e920262f585e5004108c6404801a843708c410d481b8caa413240cc6910595205e01d9046902b3f8c27b89bf228120362d885b700411fbe17f83051939101608884048ab7156c3f7480982ea4152403c26704d615d49e847f78392476c13586c71cd504ae00c800d02551fce2cb82888fd305ac124858501f20d423eac43d09660fe23e6c35d00a112a625482848f9706ccab747c3855a006a3d2c6eb26ce43d433a86268f471bac9b3842329ba06e433d956e8f371bac21146758cea06e23ccc5e90bc600823c6c6551b6d169e2d3868e8f170d0c0be47898a924a720c0c6a90f860604357477783d2286a3b6c4ff161d1d9628e91ff0f591d8e39b91c6846308c49c947618bae17646064749887a12cc6ed472d85fe2fa238ec6b924b1002e1b58369163d000e001800a8e2f000c3bb471184960b5a31ec63d250d1c0e93b8a4e8ddb0db409a810f26111ac6272843d09721d5a34fc52f1fe919de299852f22c1035e184830516bd029e75b8357054e501c9be80150652035c053466d9d7a1f7c0ab4643868a4dfa318c7930a3d18463c08d0a8a83293c5a08c968a7f04c43338553187514eea2287b289df154caad86e08987159c16444a981fa01c40ab44938a961854aa34485854e54f2229c05701860e7639b91cd00060d2c3e2817d1b9e03d4019937a87370d3415387e700dd0e6632a86f72af50e5e3338552862b260c46242d9864a3baa037c7431002216c9d086670262154a001c493136e000c4d38453062a2552001c2d900060dec0a683151019000e03789b30d62000c2428167073a0e6c80984a9090901be16c839707321bac31389130cf601bc8a544a989f626aa16cc2d910ed056e0ad8020862b0b640ce887685b3121427f800305b2146c18a83110f6a543c39b876289271214001839d07361acc0b384fd2025121e32d932a88df196c3bc406fa432499c03783a888c71a0433b802088a71f2c001441d849e0b5a1f1c3b726190c4e1a986ef0d990c3e9d782d682b7114c73341419c12113428883a90952127a079c35b11d9027e21f927a80fb))) (q (ReplayFast.packedGroup 6 0x53e27f88c5029e0da427f88db01321ecc8e591bd031a0c1409880c111ee1a14a1e935b0fa70a7c1848b28829f13fc462809911b6053c3e181ad10821a143e98d348fd307c4043948a8fa71ecc8e593a1026250f45fa829d16f91f0e3e1835f0d6a0dfc0b580b10fbe1fa418b47c386fe05ac12484a306a2230c06780d30f85053e27f88db035a0264462891b0f6a473427f816b029e240c0db87d2923713fc95c891a92430d6c12480b1118611848ef886327e617bc2e294c0923734cc3218ca2920734cc0f48bf491ef0dfc0b5835b049202c444c871d10c6070246dc1ad223d234652d87af1a6505060a08a64909f23e45ff926b184106b60d081ac8a972d0447c8bdc835b089c0d6809906f2152c4278b2513e21bdc21b88cf11a1213e2a58379124a1b2627e83790d921bdc46788c50f6a1cdc47b46c99236231403687b50d922b6a2a5c2270a96248427f8379109e1bdca7488cf120a2312427c315118a30b43da806d0e6e2d0466c454b86f2152c46d832b109e53a448f484f89fe23143d991cb1dd649dc529454b89fe089c1bc89030dee233c2a594b50492213c462490389fe0de42a591cb296a49dc19582491dd6240a2a5c4ff0a95249612e89ee92432a2ca7488f2923f55d4526484f8f6a544c427491d8f661ed48e5873724ee22ea48dc315156d240e18a8bec857b2d0447c8aa6835b026411382bd035a27c427e843726fe4054473806d13b906b611384ff1206152c8e59277123651140d68a20923706b4508490389fe089c1bc824900da236c3218a4491b713fca5a854b8f66231215ec2270d7a1dcc15e8903157213f421b88db0a95240e15e82270d7a01b444684fd12064f2c56e42bd86960af248ccb4111f22f7a48bc13506da1b6a482c7b30f6a472c39b927716823272427c7b30f6a472c39b927716822f7c4828bcc8d03066453c44a59046131426391c30caa539c1a9884f119e1a0419186a710a6166c2524915810608fa488ca3b05f6292a2b0c4330ac124365a08bd28267146c90080608133243404c8133121f089c6b5490d81320aec636490b986a2d045154909960255d46784901834229e204cc43701311e463c893d6902f2c943d68ab88133026440b8133033a2b0a04cc133034204cc113881701320674480851d120f13f458a49018f6a47341b988f0902f205c27f851d0f6a04cc8e68099120123ee47d84ff24ee1ebc512490198f61ebc0d08a2c902f04cc11380991202205a482c37721660c6c77548f795aa2d044f44817902e06841a6851f0f6a0dcc47b481783420dcc4799575102d240e59294ab15b9240609986852a4604c42a984ff0132089c1b98d8b0c86332a47fc1a113e123eeaba8c5091ef23dcaba8d1291ef23cc39b87632aea22ea479d57514a9239e1a588e691b3236461f48f193e21ebc59248ef80e20542338c6710fd51c5e38b827d04f2415a476c5a31d5d23ae55087af13b523a6331812326d5239e1a289e091c7020c07848df95b623644f748db8bae176c55b48d593e2234646c8adc9177295447c8bee902f236464e47eb957223e44f8467189fa0dcc552831513bd18a65668bcb146a13fc18a4099886e19c409986290342539c3f594e909fa14743d991cb06e6205c04c8ac2902f2b147958c4a8fd71bdc58a8a812aea2364680894519951f8614b8866813328b447b80988e7b314caba8acc8e2f44dc13b90668ce3089c0994629833a04ca2bec15d003900262758008802715f400942c18582205a2eec3770e7917561248672813b0dfc04e441b86fe106a2e1c34b0b8516263758588811f0c9c04743ad86aa0eb22c5c30505fe32421b3c36706d60da456642a585fe324a099c133054a0a646364133886e04ca1bdcaf92aea3392152c133029f10dc690414191f22ffa099c141029e0dec46a88db0fd622ec468954709fe14743da91cd026631c430a94e282674fa4aa3858b0d660da427f851d0f66472c0c58133060a49dc3da91cd02d211f463d833f29c63c4c2ea85dd0c5219c43f082a50e2e06bc3b448d189fe147418287b3239649dc3da91cd18e6314c6208c8d054e1d947898bcb0c6e0c245988b5091772b045668acb09fa14743b287b5154a473405894e3060a174455d83091e0e2a3a3f5c8d109fe0da428e87b30f6a472c39b91cd03160c143f58a331456288c45d87651e260a9c1848a0d0c6e2cc44fa48d195822b3456589df09fa1d94182851d154a2aec46887b491b723541bd88db11be0c1461b48df89fe14743d991cb24ee237c14f8bc291bf31243c688dd86122d1a46dc37b02822b0a46ac37b18b123461aa873724d646fc17f81030ec62baca03865b162d0dee14c837a918f2a2c5058a2114aa291478981c9054e0d5490a48b986122a8a44fca0b14421e3452a437b913e053e0a788c709fe0da41bd88b90a3a1ecc3da91cb239a062c0988781060a2344623870d1869234618288a1119b31443868c3e86f7053c463836909fe14743d987b523961cdc0c581310f020c1445c884106f630bc62592e324d62892464c0f50005231e0a08ac311730a640a748a385fe2baa17ac2ff15c9053e0a0814f05ea315c55f84ff0a3a1ecc8e59277188613fc630937f0c860c34618818b02621c32394cce50f5a2f8217ac14f02820a5428e87b323960bd45788371031634840988d330c86) (q (ReplayFast.packedGroup 6 0x1edc39987b50f1e1ecc3cf91cb0a1e2bec4ca81372aea2d241b1830d19ce03049bf88f71a8e2ffc27a835f0bb6079c08181830126107c14e84c1170a122433394f883cf04dc0b18079053a2e140f8948b0312090c0f38d1e88bf0c5404c86710d92065c27e843708be242428b8adf0fc343b43d9445f95ea117c67046c98ce20c5404c81970d922424578473d83fa01fc11d46c9886e13f457a837524d223141b98f811b42199c3d98c5d018217ec8e58edf27422fe4098948d053a2dfa338c1a1062914ee3d68c848733313493b8ac6862b026428a853b073251645328d4103521d7c21b83150f6a24e45ff8737239a32b43d78d470a7e1954673862906022e12314c1c910d620a4166453f8d6a0d540b68381054e379c767824b0caa3b2c9d7812d05ae4e2a1ccc099033a558c29f839913e22654479830d26fe53a45454399833a558c28d87b50e6e18a41cc867100da24743f546718f6a1cdc5a0890515b90e660ce95630a7e146c3da91cd0e6e1cf415f843711aa1fac478839903921f82314d5630a361ed439b8b4111f2473431482730f5e53a44a44629aac614fc28d87b50e6e10dc3648629057e19c2364d5630a7e146c3da91cd0f5e1cdc5a088f9069e1b245668c4112922654186925d02f6320c0818661280d1b26ab1851b0f6a473415f94e911e114feab18b1f150e23143d987b52396473493b87af1a1a53a46cb453b8132145427e853b035214fc28d87b30ffa108466f8a5b09fa146c3da91cd0e6e05b447c8b410d9203543d78bf5094606dc65546c9886e0dcc62c453f89fa297c21b88c506e60c543da8c5d17f247341c280d50f5e487469f85fb094623f4670453b89fa067429d89090a361ecc3da87fd239a108429f8937086e0dcc3d786c9157914fe48489e909fa146c3da91cd12121ebc36484fd0a361ed48e689090f5e10dc1b994e9159514ee0ce84fd0a7627ac21b88c506e61ecc51791cb24ee5114527453b833a13f4446819d09fa14fc46283150f6a14ec559873700da250a29fc4fd086e23141b987b30f6a2b1c8e5873724d24e845a0853e92933364646806d1859239e4738dce911b223435e894913d610dc1b986c9158d252628d87b30ffa0dd4aba94512856293c06085fb086e0dcc18a8c4d25762fa2446c51b0f6a4734446957512912236685888d149d25264f587af1639251e4f5894396822b5a4a0cd330f5a2fd249fcad129c22bca040c08101e124de484842113c524261ba89948a1f2bec63182bf1a810cd627d8d84857f0dc44ca409b836e0cd41d64099926e143c04d8099057e242417f829f17c524263728908921b0c145694909860a0a7c5e9485f860a32da390c3090e411e461b5836916151b96342837f02d60d5c20d82a723864d6c42f929f0042051c0f092bf26da006c164824f05810afe04c850f057e1b9472c860112610afe04c82490a1e02c449b879101360afc3e18908857f092405885150df6242412480b106b609b449885c50a9e236c01d816b06fe1a143ef94c1066e248415f86a70d5212c49a84909860a0c2417f8c9323b62daa1b2c36506d22b8a17bd57519b90a9615282f719e1143e49b890901320e1406a92a302960514945809b060a2434287457d89fe0da428d857d2a1d24f635a837f04920d741d68873024924de3c8809b1a4124d65a08ca0924f29646958bf31a4613f4099490f85fe33e2486c24900524c0c8ed82a492131e4488f48cb8dee208a3c8c19d0f2122b604e8b2e8f23026c48781a101362c0404c809b14e21e4448448338e863bbc1a591cd28191e46a748d69288a50a43f8876f18111d968ff81e88eb7040c33087788e77324c5a08a4a8ac7279c5a08ad2823f243450a409b886e026c08f809901aa4a2c0cb8563106a1cec17f876517c91cee06a83a90296065c94583850492229498191db05fe33fc5268c95279622822b1c11f032e06742b1809a8b1728e43d78caa8ac720d44564433839e09120a0c4fd1a69026e21b8099023e026c0a0819701aa4a2c3ad80d5032e4a2c27e851d0f6a1cdc2c5843305fe0a7c5084433a4d646fc47c810305fe158c5f34141870a0354951814b028a4a2c124921d00524c0c2fd91db0866035494588ca813710dc04c811f1066065c0ce892714ca2ffc0a085db062a026c3c8873a924f026408f8833032e067427e851d0f6a1cdc49388f914b5249e0ce8bf490670e1406a92a3029605140cb819d2516092490e8029260617ec8ed84372516249c419476599fe1dcc526475b85fe1d6c45d458b89fa551c28e85fb0f6a0e8439b832b063a0c1417f858b0eca23e4529458b94222fb43f38bcc8867551c218843301e2021c2c54933810e03c2493c4fd11fa14745238927191d06b617f8a10831307c4a1e82ed02620624382414f86fe4aaa08fc11f035a053c17a493186b602c48ef89290bdd24be14f8aa6925b2b6c18481c9154124ae17f829f155124a61ad82490162218a46dc24908c106b60d684370a3d06b60a788db01321ed48e6811f11420c243428b130f860a7c546809d0359249604e93b2835b0c14553411f829e06b45784119823e046448dc0cf01a6006a0a7c4ff118a053c27f88db01321ecc8e5927712360a7c182830917ca13fc3d991cb24ee09240588c9523b62db248dc14f035a13fc3d991cb24ee337a481d1db16e9) (ReplayFast.packedGroup 6 0x14ee091811b05ae03341d445178d6e0d546f3824b07060a9c0b68ecf03ae07540da82d71c121f3c1d4450f944e0afc4f244c198c20afc57c441394be0c540ac8d3e862b10dc3d786310ff10a6e1aa856a827b04f414d81a1062a13ec28d87b323960e663e188f71242030406a8b49105d0c5604c8ca70f8634fc49084051a6d0a6e09e809907be34bc27d851b0f6a1cdc3d991cb0536030406a8b49116d0a6e8e687370946081a09ec00b01320e640d08197027a19fc1ad80b105361bac27a82650f360c5c961925f0256168ca7e429b85360c521ccc00b073213ec28d87b50e6e47341ef8411291e081a208c4fb0a361ed439b88b7062a0afc5a08a2687bf00dc00543998016026409e431595a20afc618429b89f6146c3da91cd05360afc3218c60853752ac57c42078b162d04a558a6283cf059c224925d0826043c103413d9a5e00de1a789ca802b29ec5a08cc4801700dc00a81e70132002c16984fb0a361ecc8e5955d032e0bfc576400b806e00540f38099062a04f41cc800b09f6146c3d987b523964734aae82a702d60dfc1ab929f032e205c27a81e12aa24e8c9d9400b854e309c0cb800b163e0a6c5d887bd0fd204c42b08d5c87330c541cc84fb0a361ecc8e5955d07bd0e666138291190d04f604c81e7002a00dc1cc813c87bf065c55c829115990c5618a84fb0a361ecc8e5955d08220f7a244c2a703920b1c9648b3088230c3c0cb88b887bf0c541ccc4fb0a361ecc8e5955d060a065c56e4315860a334c1cc830f816207248ed83ab04960ca403f81f7281100de00a81e7013200dc18782d30ebe1ed439b82ff11750c3e04c81e7002a00dc6c284fb0a361ecc3da91cb0e6e4734aae87eb062a28843d68291151628d435a83df054e0d646f3824f0612282c32a830f0f790f7e1828a44862b00540f38099006e361427d851b0f6a1cdc1c68919109e46fc081841f03ce13ec28d87b50e6e005447c91cd114230b201bc0370fde0b4c27d88b1062a146c3da873706120bfc32a862916ed0c5628d87b506120bfc1ef8d1285a70bfc6864037862a361427d82a705a609541848411113e146c3da8737006d104628d83090f6a47341598255118e146c3da873706aa46fc08182c7039220b21ccc30917610c5614c8d8509f6146c3d987b523961cdcaae8315082203542518d8509f6146c3da83991b16174c540441193e22d0456e4399853213ec28d87b50e6e0c543d991cb2aba145446a80d50baa0c2436b431598822d0451a413d860a334a00ac1e7062a005409e839908220a7c247866b1212065c554441183ce0a7c09e82a703ce005418a83990f061ed48e6848f0cce242415d848909ea10440cb8aa489130c24232809d11422ce2232c8a117910e66247866b0732107614f8be4875b0cac18e82ca87330a7c15387830f6a1cdc247866712120aec1cc86b506b2195441893af020646fc4ee8a0d0f0a10746f3439989fa287c9bf8c18862b00540f38099062a0a7c3964315827a079c04c8315027a079c04c82a710ae0e6424783ad0cce13d4208c09d0caa4eca1d6c7830f6a47342478667075a02741b987ad05362eba1d6c53b17890c5642b831487330a7c5e24315891e1e0c33387b50e6e0c5404e839914360a6c502439991f20dce1848b34806f46fc0818830802b04f40f38099002a00dc1b98909091e1e0c33587b30ffa0e64184851906aa065c0588abd152607243ed439986e6123c33587830f6a1cdc3d987fd06d64fec2fd890905760c241cc8249074224dc549833d0c3a05f21ccca25167e1954314437389fa0dcc0cb80b1075a1ecc8e587fd061214641cc824923b62dc4aba8a9c86e713f421b88c52a8e0dcc3d985fb0822472c01384650e0627aa232c57d05fe2b9a208c2ff189900de00a86b5027a079c04c8037121210440b587df032e0c2421b878d10cd10463c187b50e6e1ecc3fe82a706aa0c2428c86550f1a20c49d78103237e24f44fa43ad89fa231201bc6b510ae0c243c683ad169500560f38099002a0dac27e80371212123c9fd866b0bf60f8421b837315d6009c628403786d613f41f08d0b2aea10dc1b993fb163a32142fd8026802b04f415381e706aa02642088909091e199c01b80b1002a3b2c7bd886f06aa0acc01d892d1bce1c443c2403788ca1e0c3da91cd0e6e0dac9fd85fb12120a9c1aa82bb061212240e494c1058e00dc519448991d6009c5a7447f8ffa1462208c4fd1b060f8619f937e802b1e0c3da91cd091e199c00a43dfa39a0cfc78986c50c6e17441f2955913f100561aa833f1e261b1431b85d1280e00541368827064a1c9c038938a827b079c04c8489060a0c44247866b027a0dac9fd85fb091e199c184829f179a2ca421b837328762ee209ec48f0cd6242409e8197159e10dc1b987c3157504f609e833d147904f61b593fb0bf6123c3358309027a28dc4fb94c1086e0dcc511413d86d60c24247866b27f617ec3c187b90f0e1ed439b87b30ffa24248df817d02c213045ad8027027a215c459413d8cd6194c28c8c2f0bf6199ca60813d186610dc30c83e107be104423f946089832b3c548843706e6530441d448983ce0c1466484658f061ed422fd1cd11410c461828cc4840f11941888206883f19842a6413d896e04f218acbc511f228ba0f3c315032e026418a845f034251646a084370a2e)))) (q (q (ReplayFast.packedGroup 6 0x158c3b78ae305362ab222fc00b013229d46ba8b050afa117c692446589fa1cd439b873f0ffa1ed43fd942b281a147222fc34b10da03942ff8761285231ba1efccbb060a0f7a21bcc11052231c2209d44518dd0f861828cba87bf0684692438d860a28ea1bdc2ff19e90c56127801a862324d452c42bd833a3492101ca791212279a0acc34f2165014609c813715bd008e27f8916802b19ac2d5400b802a065c04c800b0046005402881590ebe1ecc3da91cb239a557410192e3060a24ba101c8a103070a7c55b415984061ecc3da91cb239a228413781590dd6239432386510372497c14f818284df0a7c612418395661e045f44159860a05649718bd9052230ea0accc2505223212028c015032e00541ad8023001602640588051062e13d497186eb0f9a040c3668637062213ec28d87b30f6a472c3cb955d28862c32028c15909f6146c3d991cb2aba1ed48e6879706120c1402883e111450146450805082b302c41ad876d118a1ecc3da91cb239a056415e893123be18042e894e304de1adc1c1867f11ee034c0c142bd914232120acc27302b10146550805115b509be3088b1c836b0a7c5524183a4ca1314124835b0162236c0678183009221cc00d405186b6014200ac1b5002a008c103c29f142d06d60da80150046002c04c86eb040e523c137875f0f6a1cdc47c8b4124d60bfc5e687ab17cd09be17f8cfa840f15f4587875f0f6a1cdc47c926b057a1eac55841b5802a008c04c81b5040e13ec50f8314836b0054011800b0132081c3af87b50e6e0bfc47c91cd053206d45f284650cde07c422f81e786122ce200ac0990016008c1c680150a2a079c27d851b0f6a1cdc37587cd053206a41c487a50a1e22ba112c38909520ea20f3c29903ce0e243d2850f060a30ea0f3ca7b0afa2c3a00ac02300161adc04c801509f6146c3d987b523961cdc8e6955d04de08941aa81e704920dec6f388bd049254ec04982ff0612240a1bdc24913de54ec184809323b623aa0f3c3df09f6146c3da87970e6e1ecc0f391bf02060c2414c8b4f02423202112c4fb0a361ecc8e5955d0f6a1cdc2098225086e0c241bd8a7f16822d8c260c0d50ba90dee1bd83df853228ca1bdc29911b109be27d83e0844b08941828a42844b1ed439b8b4105fe326a090c65b0f4d005635b812102da0e240ac824901aa0ea414280710cda360c00a91e91141056614c8c7682431db41f08120827b145ca814121963a15f4542405183920a9c24482c702422c5a011c13d001602640ac826f044a34bc0cb84fb0a361ed439b87b30f3e0f7c1ac837b11f2523c52381390dd60144313802314b90dee1ef835909f6146c3da87970e6e1ecc50981e704ca2fda112c00b044a0564971837a8823377c5f0437b84de447a112c26f02b204f40058099223e0d5c11284fb0a361ed48e6837b054e1c3433f866f031e01c496293590596027431b84c10bae1afa112caf517f2089469f426f82b22b84005415982b2065c005813d02b2068413784fb0a361ed43cb841109230d7c04c86eb00a22394a1086370ca217cc2e2925f02aa24fc4ca813706c6436c34a86e2882309bc09e815903420f7a1bdc37b0e521eb4aba8aaa87bf13ec28d87b5239a2502137c09902b206846974159827a002c04c8159033a0f7c69784fb0a361ed439b826f1472523c17d8a4682b314540ac81a887bf0f7c27d851b0f6a1cdc8e6826f11510f7e52f8bf90ee634fa0acc13d00161c8c04c800b02b213ec2098995061a146c3da8737239a06d418ad37f14fd06d62a58b4101d623020acc1590dde05641a9876d21660f7a0acc1b509fe23143da8737239a05643d78776840f30546c1877314f505662a58a84827b04f40ac8207062a065c04c80b102d6002c69784fb0a361ed48e692e306f610441248387125224c48ed84910a9e38c2208c4112aea175c35f86370a770c044358a94862b0564103800b0132447c1c4850f062a13ec28d87b5239a2342287c3550d6e1bac32a85bf26ce178c2c4431594be0c5469f420780160df41aa83930de6002a0acc13d001602640ac8207032e337caba86de8823310c15f8ade86a30bec66f42079a5e104427d8249070e146c3da8737239a143caba88b702da03541d48285040e01c43bd8350882334bc27d84110a361ecc3da879f0e6e47342878139040e1bac3e686270cce475417d8ca48a1f323c5a08a4682b304f40ac81a10a1e002c391819d09f6146c3da87370f66472c20989952aea2d2418680c110ea024c0be937f14a5143e04c819d0eda06841efc8c50f661ed48e587370a8249dc4a34159834204f40058723013205641ef819d082713ec28d87b5239a10dc47388de87bf13ec28d87b5239a1ecc8e582bf11f505660d0819d02b2080e3b688c4836b27ac56b93cb11ce2c720acc7b50e6e005209ec00b0d6e145409e82a702b201b43ef870f02d606a20acc13d02b20c3c00583830d6e0d54153816b066e092c0da870d0cde0b1c7578203065106d618780b107061adc1aa82a702d60cdc1258ecf03ae06d49c592551d5e080c2d183291d561ba20acc3df027a002c04c84130016056427d851b0f6a47343d982a706aa1adc2878de70a2e092c29d856114c6175c90a86be8ac31e5c39b81e70a9a34ea29dc2a70a760b1a2a6d1cd0e6e37fa287c4c10f5e143a28bc1c90a2d) (q (ReplayFast.packedGroup 6 0xcac16c436f8706534a1b2c38324aa4e2c47686e883af075c26192be86270a8414c8b4c86232fac0d8c293189d06be0d781b10ed10c362ff870085ef0dfc0f8812d29890b3e2718474857b07248ed886b0ace0eaa152c3c30e690a6e9ae828884c710042cd83f8833315e4167412182d60d6c2ae40a58de250fa01cc67d09b9008e098868a8017007401180a525c6048401e8023014a0d6400e800b084213ec01c81390dd6099431386670ebe1ecc3cf91d505fe348a01cc421007a008c0528359007200740058cdd14960cf43af87b50e6e49741328cf2824300f488f40a58072002c04c803d0332065c09080a506ca0bfc4ca8ae28333108401e800b0332098c17f8d2884c71d7c3da91cd0e6e008c00582ff14b223d446080930ba20dbc783830116f506660058039007a10843af87b5239a1cdc0118cf719ba292c78991bf0c6e040c18482cd16d607243b78be2807b008c570801c804700e400580990046065c0ce8199007a0a94650403d8c1e0c1452c4023804600e40058263007202640aa801d00161454375803d03c606a4a73812920f603ac48840238046065c011803900160a6c3af87b50e6e067418882ff0e750a6e04c800b0072008c67a82ff0579008e01180390016098e0d082a50149078e09c813715c5029617b8aee807b33d417d8cba804700e4005809900461d7c3da87370ac655d439d40239aea33d453a8b05004632ea01cc03d032e00e201ec1e30072007497180a503c600e40b5801d0d6e002c04c803d160a2bbc584875f0f6a47340f48299155a1f7c560403d814a078c00e800b01321c34098803d132a0da4690403d807a34920f1c00b014a117c04c800b003a00e413180a503321d7c3da87970f66472c27a955d03c61e8c24842638132002c01c83df03421d7c3d987b52396473413181e905362b4c5778aad12f20a64581892115810a6e3af87b5239a1ecc8e58039001655740f1839906dd06661f08d24814b068401cc01d014a523c01c413d81d628ec0888a7281d704340878cb88073029428a80390352007437789448073029400e800b007228ec1828a5906a61bbc85940398016026401c80eb0ebe1ecc3da91cb0e6e2d040cc40eb9a4a15f45824039814a00741c186b70016026437783531aca1d7c3d987b523961cdc2b18b41132a0afc5a4830d1216030492e8cb9007213b426a83132836193432e84a30e8a0edc24640a5803a1adc0058099014a35943af87b30f6a472c8e680eb14ee2964aae89e702da0e340f48299142a1f7c51540eb8132002c00e80a51aca1d7c14d80eb027a34a41848b9d0cfe047c04e8436827b1ed48e6813d06de1ed48e6876f05320c2433f88ad17810dbe0f48bf281d70a6c04c800b014a35943af87b50e6e2d048e68ca1197e538c07582990612242c2608b588537029488f42639612557469441e3aaba0afc62b4199994255742b1411f8cfe382433785a3054e05b41c186b70ea502960ce8099001635943af87b5239a029408f8a7713ce07a415f8a1500da28aa08fc2a7069a1d7c3da873700161f9c5848995061a05ec92e810308de35c2052c099001635943af87b5239a1cdc2b18995057e0c3448580a5168205f465f809303d21b14402811e814b00740058a7703d200dc50a401d801600740528d2b121e0074005819914f202646bb80a51a56065c0f141998016007404c8d77014a0664695875f067a1ed439b817b1682040c422841f1981078e58587911329066669584fb0a361ecc3da91cb239a55740f182ff05320c245858c1319f231cc2608b9e814b002c00e80a5033a21fa052c09900160074052819916161a0400e800b013202940cc8b0b02da0d4c35a83771aee1d7c3da8737168233041538de704c635cc030853f182506666bb89010ebe26543da830d0e6e49745a0817b1ae61d6c66040a58132002c00e8d771afa1d7c3da8737239a078c60980a51616066453c887b0f8a2d0431b81030ef23302052c34f0ebe1ed48e687b3239604dc3a682bf2a3a0c3463980c10d8a17448f384db014a29e200ec29b003a002c04c81210406002c678420386de19ac38c412186f6349200ec29b003a04840cb800b1a420dac1018909091e4fec33385ff15820c2404e8a988407002c42f412180160a6c00e80991a4a04840cb8b0482430dac0058099060a32ec436950f091e17fc098866726b631ba00ec4210536048435a800b003a05b41c0820306b20a9c6f3853f04c6249c4298849091d080e005875f0f6a1cdc42f8310803b15044188103040624243af801d15dd152e1c68a588a83242422fc90d15dd108600580991ac9098e9cf86610b920b2413192308537067400580990536108400589090ebe1f84571442189fa2c1467a944f24ed0a6ea7481218536065c04c800b0536117c3af87b30ffa10843da91cd0e6e152c090854d0a823372090ca771a5249ac5a091bf053e0c246b88cbf020630440908b9c8a9b473439b816d0a3207a42a08a590622315c5f982a70fbe0d5401d854c8a97067414d445f833a34941828299053e32ec6378c0d01360dea14dc00b0536117c484875f16121ed48e681a115de15061b594e30a2f18549fd445f80160264582845f1a4a0a6414f82ff18de0a846068cf529862e6222fc1a10537002c22f820312121d7c58487b30f6a1ff439b91cd0842) (ReplayFast.packedGroup 6 0xaec243c09913e2121c58c84eb0b86241c94a44878fae1c2439f84310ff607a44608ab90ba24c72240c2bb1649047608e803d053234ba08ec03d053204721cec2bb1b150d9e4ee81e913dd047604c806b007a0474578433f84be284a099cbfd1a7604cc531411d823a08bc69a430d901a1aaa08ec7750da613fc19f830d06aa34cc696861314b604743ee433f8a1a19f4243844d0956213424d924324ad0c3627f8d3317ea097e3b2851a818717641a4830c80af0dc427f950f28a2146c02b80c30f6a47343b7839c83ef10e457e411daaea0d5c69a811d19bd05d614c8293155500f661b806b02ea00f41b18ae11586068463d84ff0a3607dc3da87b3069a0ddc153856b1dd628d20fbc4ff0a361ed4aba834d0a8213fcaba851b0ada2eec97287b482eb01ac88f800b00d605d40fb833f2aea0d9c240825f061e237462c448198c23144184830f169d0d9e27f851b0f6a47341b385ab29c607a430a86212a8e2f2a1b3cc61053e2f2219fcabf15962b3419f83670a2e03920fbc3570fba045c2798eb71036208caa881b509fe206caba851b0f66162c153837b03ee318c14f8bca83ef0dd40fb41b5836a2afa0bac00b1d6e0d5c0b5806b0eea1f7408b8ac309fe55d428d87b30f6a472c8e6848104be1c34857866f026201c48de81750b5707a45de425f89fe146c3da91cd2aea310c12f94e306123c4c2e88847167d120663084811199162e12f8c428adb277caba8a248a831d8c51244c3868e0c7a1f1c0b50bda3c1c38d4261853e283212fc29f17750336130825f085101ae066806b033a31621b1c4f111950c4631b939880d7067403580cd19450b460b0815f20f508c613a911d1f8d047e7db815d1f5501ae2c580cd00d503465318a1314be07a48ff875e80d7034400580b50986047c03582d1033a065c1068629033a0c4411887b5239a1cdc32d87c50b562302188c5110d6e05b42b6867d0a810b460cb819d01a201ac08f84c305a2083411887b50e6e34cc3eb8d2c841b291c18089fa80d7047c106806a85a30344261800b032e067452d8d331a5a1c243eb84390e7e345c3fd93f1062108c63af8d2e81a3065c005819d0a220f8c11885390e1a19bc068836f0c22050c697819103f20e8c1b186090cb61734168905505ad08c60ce83e3046234bc0cb800b06c634cc32d8197033a296c3af85cf0f690d8e27d875f0f6a47346998a5b0c2607a45fb423187c60834005856d06c60c443138631075208c4071865e8c6315b40a581450746443430e867d0a223b9c121899d093518a667283011705189e0ce829716f918760778428875f0744a8d406b839208f4035862f075d184633f83648ba7018461645cfa39a1cdc1a588f50f8a1b1404985ab820616aa2c5c0cd0576162a2dfc4eb0b864a522c5c19d1a6916265938c20819b0a640668c368a7b144435b816d089a493c203867d0ada12ac30485a10935034606893c4819b002c14c80cd032e28b2066c2990b161624066853d0b7d0336288865b117e1c34337867f06de14fc0a485a306ca0e8c30482d10b9a033416b45bf8ebe31da2c4c5bf0b1214f63da87370a7a46fa2dfc33d0cb622fc2c487b50e6e47340be91bf0126040c4188c7b29c616ae2e893988b170a6429c88be8b131e0c63e456789fa2a021f1c3590caa1bac36590f525ba0f8a2b1c75f14f5158621f84b727d9153621f84e8819b033482a43118cfa10fc25886570a9a0ea40a583108a9b10fc06883108a83493c24384ab109a4434994453f8286414a287c7930ebe3612281c84b004113d632d8451023654fc9a7433b8676285a26ac29f17a9130e1c4850e8983196c98544a589e2208a251c4eb0b85117e9c691f285cb07c41bf867f0d1253e4a1e943b05da06e406780d301fa16e4172801a850f0ccc1434363a61a15148f942d9896e49ec203842926f20022035d0f50d2e3822015c06b24a600aa0fdd5691fc106c699d8e950cc9005600a819d03f5005616c81b103f601b40d881fb0342117c16c84c10f56128c25289fd119e0d8c2618301153e2ed45d480151759130e627829716e5128e1ae81c9072655ec92083250c9e476c251879889831bdc0fd44a381d24724a0441fb88be3c8c16c81b10caa1e9c598886b055202c405681270f564e7c33087f7166200a4155807f0f3207eca04445fa9d2128a189c31308bd128e0d882d90f1a34c41848ba488bf317c14b8b8085b30b6466394e908bd0e66006812485b30e6469841f7a3960b643e88dd703ee03041d19055003511d619692768787033ca2f40b7863602da188c3a3085106c60d8819d0785097625b80088363305c1e181b106f209720d8c1b105262b220d8c3c303620c441bc86f7119d0c460d8847509460f0ca7386f71136208c27884c306223cac3a1873709820a4c51844c38526322a0d8c3c306a606c41bc949e8363128c66382fb0361130603088f91add128ea7483c289231a140f894f901c608ea23ac72307870f0c698445f85f633f221bd1ed074110862d98020883f10fc499425181aa07c433994f90a1609448f844198caa0a9c096892487c3140c6c04241870e1bac78783e104820c6c20c81b90b9e008220cc6eb0c8e49b21f0c54f0c061f2a1efc5e708310f0e14f8c1687330c14663404786be13d4a118046871b0cac1c0c2ab03810dee36392b085b3))) (q (ReplayFast.packedGroup 6 0x1a9c25d8667010e107c2da82430126028c34781f3003609140ca863309f2040c28d87b50e6e05e4068848f11610916049843f0566015c06a8385026218a419c831d07f60e841d885fb048a13ec3a7848a848b091427e82d328b1091628d87b30f6a1ff439b86d52aad08ce0ec84a50cb2192c2b4823303ea0ccc34780210d5a12ec04381f30d76107c12280a30586144a119d585048501f606a83852546052c0a2807d04270e8c24041d9810610ca093c197024d050e14482850b2e0cca08fc2d1023d049e15980570b26018425282b300ae0e1406a81270286065495184c503b2055c11981ef86560c740dd41d98566015c06a838500c2049c0a1819509f21314951819d094a145435786a709760f8c28d87b50426481429d4143828607bc3dd927f03b107be06a8385029605141d1848100fa4c0c0efc32b063a4eba0a1c6af0d4e12541f187bb0285049e159805701aa01841c2827303be1a4c350818503de065426284d1024e3dda0f7c1ef00e211ea0f7c1ef01d24bec65a41df8566015c06a838503be065427c84c5254619643258061033a129428a851b0f6a084c902853b0976169c35642138566015c142832b063a084c15541df8566015c32c80d5070a0a3c038820b0b460c543dd925103be0eac14543158566015c14780710416168c06a8385062a0c74145431580c2129414780710416153c9bc81450746187488586ad09624814159805701aa06741c2931501e20cac218851f0f6a156c18a8a4905fe295a18ac73729e21f9c92e8d5885571cdc5008ba129e24972147c2b300ae03541c282ab051e173a155c2b3264a015a147c2b300ae0e1406a814502960e8c32c8061033a12941598057262a15a4195861d042603c45008ba1086253c44bf851e84670a3c213820b001a49240ecd2f1059906eea948e6282af165ca7d93db2106181435483ef2375050e93f87a880c305b415980570a2a03540cb819d0b260184153853908364df40ab85110e1a19bc33f836f028607c4300871507460784857905506720b5c0dd80f10b0e3d2a0ddc7750a2a10c421f84bb0d5616f49c781030a3e1ed439b817b01a20c245004157854e164c37d835909e25544128837a80c3055c159805701aa01841d487750b26065c1c28569078217c49a683b5062a39ac98a41578566015c0308deb01aa0ea40cb851503b206ec34b869d0b6616e411980210556470c73387bb02ae03ec9fb82ca837703541d48315036638240dc864b2386115c355815727ee06ea18acf031b7e010493f41d98566015c06a80610752164c0cb8385262a0c740ec832b0d3a4ebc9d841d98566015c1c280d500c20ea498a831d032e164c2e78deb07520e148e18e590296051430181b9062a05340ec44278b624f6c2ce828e824f03bc40540618566015c28a819d0df613c431885ab070a55442f380d5071a178432a83590b26065c1bd876710a60b249d7812700c208ce34b85b308ae0082030c0d50c86145425d8385032a13440ce81970d56199ca5c850b046654d403080ed1a9a435486c8617219d018621384310a2a12ec28f95350f661ed444e87fd0e6e018409c86112a9e33ba321c43f0b76021c1fd46318566015c1c28515033a1bec1ac84f12aa2179c06a838d032e214c95141bb870a05b435b8225066e0ea44e184bb2a7e0a040dd948a8703077c1bd8e6b070118a625492510595189e981831506564eba0a4c14929050c5618a93028c2304e466d4609a9e6434a0a4c1f10ce605240a1824f0ba6006a112c32b054e08922e9c1cf27560eaa2dac1f50b6a090a2e7c7bb276212a619584a88b870d349ef45ab81aa0e149ae850b050a47b48f585a10665164e06a838502da09241aa8027016a3884306456987824de229dc43f09a2221c21380e907820ed41fd41efa0d640dc8d9913b0ad2022c02c859325be07ba28cc24906aa5212030cd5514d601846024481849e41521f8c44d27390f8e2a485450d1d02f61f88fb080af015c01e82bf017a01ac01e805707c61464153800b06c60d3423e875f09021ecc3da87e70ffa14ec2d58f3713e116ae1538ecb06ee0d340b58e371d9e04b4277453b8ebe1ed48e682bb03d22ae228cc34d13950f8e00580bd00d600f402b836315c212243af87b5239a0d341f182bb03d22ae46e9876313e11226575820316490f8e24082bb16322c9c47f439793de2c5c0308ab6862307a4558417d86ae1f7205ec057007a01ac28c83e30532002c05e82bf0ebe2be44f287b5164e0d2c39b91cd15e605ec0be86c50d86040c04981938ba20c4205ec00b06aa11f43a580bd1c6e040c15f875f15e60e5c3da8797288618dc29d84890e1a19bc3088071032514ee29d8ade87c71464035851503520f8c005458b8872347228cc057007a0afc01e806b02e90e5e15d8afa823b543c0988d972aea1c641cb8d0a80af00f408e80570b1616ac1a681a115c229ec6c2851910021d8c6c145ab86c6002a2c5c03d00ae0a4c60a456d9516288403d8a6e8a2f36442e98a8a80af047428b80570079026627f851b0f6a1cdcaba8d0717da018452940578342089c02b8098873b11940bd405789fe146c3d987b500ae0d341bb82a71dd61f9c5404099873a0d8c04c4057aaea24ec02b8a4c8427086c10988d7272915062ff8b148a2f047401e806b044e02641b184810342) (q (ReplayFast.packedGroup 6 0x11640408329030212ec06991c308c6140c35382010fe502be159805700f6145403680ae822f4fec38c945108d2543a040c0a302fa02cc19480d30101033e1848a08815f00d40d4407b8016046c0678515006a01ec0be811d029655d408b8eb706ae05ac05782b300ae053c1bf82a7253e078405382c9049e006c0fe94170cde49540988eb50df6199c09681bd04364b4c0e88b3b053e2e120a7c4ff0a361ecc3da91cb239a07a45f4955d17c1052e08e807b019e05f408b811b1d6e0d5c0b580af029600d415980570a2a0dfc153929f03c2029c164824f003607f4a0b866f24aa04c475a86fb0cce04b40de821b25a607445db414baaea053c672411d8566015c03d811b019e1b940a5411b806a01ec067817d020620dc1ab816b0566015c08d811d028e146c3da8797239a07a41888ab315560bfca218309155218dc546837f054e027494f82c903a204b208ec0350566015c37282f515e1046e01a80cf015e060c57c40cf834201ee01a851503520acc02b8061069a02bc067807b023604740ab8c27185a28843af95750f6a15ac5f7415786ea055c4848a1b0266040c237957517d1055e4ca8c24823b13fc08e8909185a1624510411d984a286c3098c1c823701ec06784ff015e046c08e815703d2143c3fc41579516365c3af95750f6a055c689411d84be365c0e38516823701ec06780af03220dd44ca811c81335114065407b819e13fc057807b013230b451086130b7e308204cc4ff0566015c1bc8099054e3bac0654099815e0264260810302361b9c099c34b0739046eaba8bec8133026437384ff0c262f9c09a86c1106614b203dd1c3019e0acc02b80af00f6046c27f81330cb64cac260856d02065154aa9413389fe097c04c407ba3860acc02b807b0237106c34281ab00421aec08d407b89fe02bc0bc865b26561304081813300f60d24232817b14d104ce0ca8735026506568e586c119fd05e60c88098819f0d34057803502f2033c0ca8ab313ba2adc242875e832b558c12f8b1d13de2c943af81950f6a055e23787370985033e0bc82a7069a02bc01a82b300ae055c34284fd013a06ac0678e6313ba2adc32d8613156106ae34282a7069a1964a9488550956495a0bcc035015e05e4ab181ab04be2acc5548203157106ae2448b1c832b51541cb8191869217640724179806a02bc0ab84fd02f2277455b86130b7e2ac20bcc4fd019f02bc01a80cf0cb64cac260810303ee147480a87b513de1cdcaa94157806a02bc2438b24819f27a45898613161902be00584f1015e0acc02b83590caa1b442f0841906c6052c067414f86d2265414f8be88297052c17f841c829755d466f40cf806a24ac5784081887e0202051c24f019e102405180908293034c1c6414789f61db2099c4ff2aa655d4529807b1491046e1538379069a1b842a981ff03fa051c24683a3012902be2a2854707bd029e153814f00760b2201ac00b0566015c2c9803480fb0dac9fd4035806a002a027c4fd066900d61598057006a01f40cb819d01aa196c1c28515015e013c0a480a70752089470c8133023643d472d81b9075e3c0c9fb925082370e1432d80d5015e13ac0a5801b08a2046c23c414ba7ee38cc1d781b90dba498a099c2b300ae4c5418e81ef2a86189c1658f6f00e2040c7e38a010f3a53c4091d45502f5029e1c2865b01aa02bc0a4804f00fa13ac0ce86fb0246029c19582a909520a140ca81f309a2006c1d18090814f0e1432d80d5015e052403e80a7023637cc16682cb063a0a1414591130295029e06a80a727ee04ca053c38502da4a7c16582c90582093c00d807f014d052606a82a70a7e4df4099c2130035048e09183a106560c740a4412382ae052a027c3850cb60354057816d0d6a0d643d5939f04ca1b3c099838d07020cdc127801b00fe38cc027922e815f13ac09188e903be02bc23c844f038101f625583f100f9052e84186a68293398c0dd83e31c7904ce15484f4815f048c9839398814f38cc027860480c31bcc2e1404f83ea16cc12140358016018401a82b300ae03541d483851cb643d40dc8f4312261eec0cb927f1e06164c1129315063a4ec201ac2b300ae00d4153804f0f7a06440a4404f80c21454159805702da00d4053819d083614e40db84a50266013c05784bb0b7a19640c040af81aa14e40b681b7087e052c0d580d501e255f405780a30d360b5c9ad414b9c522384078404f80c21294159805702da00d40db8539014e14541c2819d0266106c153937d2432035437e8221029612ec0c0862b0cb215a424682c32b0a013a0a5c43f0296031c027414b887e0fec0a2c0e90b0d04ce3ce8ba11402146ca78897e814f0a9c1c2816d06ae029c093d29f03c1034635082cc809f088c7e140358566015c2c981970566015c03081270a2a03442dd85b3006a12ec02786a90d1e04cc11a8e6b086d04ce8f6850a809f14542dd84bb0b720acc02b80d500c2083c252840f070a192c2b481430b5606fc11a8725223246b40279160806b16e42d982b300ae035403084a50b86083c207838523864a8c0a5814500fa0ccc1d181cf11c60e840e084310bf6147c01a87b50d421cdc166810302f205040994179aa8e46fc458413382661f1419f4035a23241ac8d6903704b600d2068c1270566015c28a80610b860354252838502da076403e82330d5e) (ReplayFast.packedGroup 6 0x2e4023803501a501ae01a8111000a007405984f3007a065c035804d06fe174408a81178172011c01a87830f6a4734a718adb2aea326a08ac0b9006a00143f7411182220a7c05c4111800a007401e81f3008e00d45ea40d3800a0a7c5ef40b9806a06846518047860a06840888047068a13f4002801d007a146c07287b50ba247343618637017202cc12e8121009a40545fa40b98ba2011c2028005003a00f42ec80b317ee01361ad91de808f0d440cb80d3000a007401e80471a6602cc051835f01721b3c18b865324e601342f0812d21ca008469784ab10420ef49984047807a0dfc0698005003a13cc01a806b022a2be457a8047092204aa08ac11106ea00f408b81f1060e2df2069c11105f6034c0cb890915bd034e0cb80d30222001400e84f3006a00f405180b30326045457c8047062e013439e812b860e2a5208ac005003a02cc37f81150296162a08ac0b30ca6097409040d3832e34b423e8111006a001400e803d01a6242431b8af90f820d7c2f385e10fba0c1c096812b152a4b14a1e4111800a068469a40f386fe0622035c8db0076060202bc4b7061900f6088803d00d60c1462c803d033a03cc01e806b00ae06cc1828a5a8223067401e40d38222034a079c03d033a03ca02bc197007b001408a8057007a2b3427e82030232277a101c11500ae00f40d08305157d06ce5a0847f0e69015e15d8056823351545a04057800a02bc08a8057000a2b7428d87b50e6e2d0418289f103422bea08ac115007a04640d2c3430349046608a8a2d034200f41828c58822b0aec08a805702320d2c0a381a5821a048a08cc00502322a020a3c0051995045615d8147000a04546c580050afa539c69a411580ae00146bf81151995051e15d8147000a2a020a3c22f02330684079c057000a03cc0028d3481e70c146654005806a046400284d501e604640a38005034a0bfc64a41a581aa05ee18481a4828f03cc0028147023205ec18482ff15220b94567417b8afa28f20a3c00501e6002c05484d5023300140a38ca281530e1c35b84f301520602079c0f3000a0a6401e40f3800a051c02b8ca2800b0c140058147000a03cc1208d33080a34b4275810d01b218dc30782d51a5d03ce002860f0016051c0798119040614f4697411981e604640028b410e6e1ed4307800b028e0a54697851d1086048208cc0f3080a051c69640f3800a183c07981471a6620d46974005860a00140a38a5a81e705ec002c305000902a61c384f301660d6c07988c311b609248ef811927e60a14054941083030d6c079824910e60602069c75f0892119a002c00b01a606cc33e850d02d61adc226924f0956126c2038409109a001402685a12a2e1f720d9c1470366080e2028d2c8367051c69980d30566051c420889281a7065c069414b887e0b62069c14b028e06cc69781470ebe1ecc3da91cb239a080c0f481471556034c17283071655080e3af87b5239a07a455582bf177906ce0a581471a5e051c00580b3068a0d6c3af87b5239a1b142e891df15e20afc62c414b829614040a38d328297051c0d9814b0a361ed48e68d33282634b20d9c00b028e1bac12081b31a5d064e079811911ed05ee88f81478ee21c8c01a81a1044e080c112817b0ebe051c3da8ec1141d05ee01a8cc4828f06740058227028e080c01a82250c260d2c3af87b50e6e473447a817b03d21b1436180930206064c5eb4225840600d46644203844e06841018345080a08c42b1822700160684112819d0f661ed48e591cd03d21b0c1b38a190c6e1b042758a111d7227443f181fd258a133c23c42318c1e2d0439f87fb03d23052101c1a1044a080c3078230846709241a791f906622182112c72300ae0894035803d044e08cc66282bf0ebe1ed48e681e90ee22a9a119cadb057e3342112c1a1044a08cc1138a7a846708cc5a0873f0ff608943b782270ee23052119c2250463089c6c14225833a1d7c0d0860f044a1bcc3da91cd03d208c44ef8a0d2aea056451242318f6a473430782bf0ee20d9a112c60f034229fa111c7370f15054e03281528427038c063420384060b941838a0084070bec52942018636559a0fbc89703eb04340888a5c8367015c23e88931d020d7c3ee850102564b14a1085e111ca15ec0d9864724be10ac178409f813e12dc20382e7099107ce05a85ed06ba477a0f7c43f1025078630781e10c1e242418289e483c30c1453241df860a291a0ecc51106dd073e1508b94838f17fc69a40818af202020dec20f046106ee01f861c8357152417b4195815a14620c8c4ff07c1060e01e8c3c80af0acc02b40a9850602a20c0c585025105f6107888482f313144324115868604520abc5411585045608a8122829f053c12d9010829f0c2c88b412389fe048a0a5c4fb09fe2bd20a4c5d91af903d627f851b057603d2090c4391a2d03d63d991cb27421ed439b83472aa6160404b80f5239605a4001c6b306ea06bc001411d8532098208dc8911825034e2088bf880074e840018dd6815f13fc4834081846a050a03dc6b7070e3af41aa80b501020cc42ae403580f600d435b82b300ae0e1c75e800b015e0484040c355049202d4051851904da218c0a4801a806b1454159805700f601b400580350352374c03d800b0566015c1aa8249016a09b42f2886323b6028c28a806d10361bec05784f31c6e))))) (q (q (q (ReplayFast.packedGroup 6 0x59e0ea886e8067059c2eb803286bf0a2c59c8bf11651079e1af837317e230940f3819f156d079e1b98bf105322f2409f8bed0c8a079a1b9c01505850d7e1b98251032e0dcc128835f03460b021afc37304a20a64150835f03460f84322828a86bf068c1af813f05a10dce232846906e6119c557437395660a645e2864506e511a639682ff1552119e09b955d1dde1d0c30a958c88cb067c05c4251835a27740cf8250835b09440d681a7142506b60d68a2108ca0a6417f8a0d1422191418489f288cb0c1450741ad84a2142437892c3035904161bc834d054e049c16440978af60b22001c76f1db615fc3f88097020a000a16ec54505b9116622c907902c23ed222cc15f02ba3ea20a4c52f0179046e08d85db02911146197803b058d026600a81a10132069419c85d100da170418f444f8d5643942dc8420887707a417d81b2887302d415e41d184be0a7c145415b83a2056a111d53504863f1c1114437857e10ce17f82d0835f0d5419b85130a8602b420e418d8bae15fa019c34b0f5e15fc76d87f10066472c0d7818b11920632213c87726a1108e0d283390f5e0cd2057c193015e045220ec31b210102a61df87ff223501ee03d80a8800b0014a4e4313800a0c4a00ac0050029106e0028554883300146844411800a537a202c005181d0fc60028f2287df001490743e3800a234a1f0c005178d0f7e0028ac8877b001464443b5800a10ea1d8c0051acd0ebe0028c4e8757001452843a1800a32621cec00519d90e5e0028ce2871b00146874381800a34421bdc0051aad0dbe0028d0486cf001469c4363800a31fa1afc00518450d660028d5a86a3001458d4345800a364a1a1c0051b290cfe0028afe867300144f64335800a2c1a194c00515d10c7e0028ad8862f001457b4315800a350a188c0051a4d0c360028d1a8617001449142fd800a2f6a17bc00519790bd60028ccc85cf001466742d9800a32a216ac00519a90b4e0028cd685a300145f542c3800a30a2160c00515690afe0028bfa8577001460f42b3800a229a155c00517590a560028b60851f00145a6428b800a2cda132c005153d09860028b7284bf00145c0425d800a2eca128c0051439093e0028a60848b00145444241800a2902118c005176908be0028a06844b00145cd4223800a2e3a101c0051b0d07ee0028a7c83d3001467e41e1800a2e920efc00518f1072e0028c5e8367001466341a5800a2c820c9c0051abd06260028d44830300145914173800a35ea0a3c0051b3105060028c8a82670014615412b800a3582091c0051a9d04860028980823300146a54115800a32ca089c00518d104460028c0680470dd4282846b10021d0c42d818b0cce008a075c7e902265304088835b069e0c6c12491db0baa07c41bf93b50232048408a80f704d61ef4176869b0d2608e42fc847700ee048c0758446822b04540f8824281d703ac2a541239a2a0c146574121a982044c0e5826b03e2403c2ba89148233039c2ea4117a11242741e69092822b038c2ea411381be1752088c24929ae477a085c663054e07441d782cd06720c7a07bc575201d03d627387a081e71ae435d802081cb068c07a85b701ca069c07b80f30612316207bc29701ed041e67882fd1a4103de07a81a701e716ec5be8ba701e6280207ac4b9101d03ce2dd80f481cb1bc407280f281eb1af42b886b102e612e4221875709c60bfc5b58b6f13f22dd43d791e924d500f6273803c81e70e1c9db40e58cea50ca069c579047216f2065c00516362c8c79b8ac88173001460b40b3800a2c42057c00514da529c6ab407d89ca17f2035c1fb00d6462c1ec915680d70f74aa0404f800a52b2026c0051a61011e33c80f6807b1bd421140358bb2175c5f9401d800a3622005c5ff18b1001601a804f033a013427e801d0016011c0028ca28017013c0ce8005199200f400581f300d6001414f8ca280d700145ea404f800a2b54026804f003a13f41a58167007a09cc09984650216041447a80030195013e026804f003a001407a8bd4809f002c002803d03e63322026c005028d011e249861b00f9007600e8a3d000b001427e8119009e011c026801d033a27a2026c2fb003a077a002c047000a01345a087370f6a146c182806b033a02ba035c0050281013e023804f00d613fc0b4803d04e60d0c091851b0226041c3d987b50006088a035c01d123d013e02381a5009b007400282fb14a9011e02384fd02320132001d1cb00050136023804d009e01ac0ce84fd0016007401e89ef068a039428d85d10f6a47341b38099816a47e2035c047007a13f404c404f860a007452d404da9d2013401e806b12ea013a035c01d223d013e00e830514bd0136a74803d003a0014026830504a20c1c4fd404d803a00140f04047808e0d0c01e80051682043439b81230f6a146c026897516290136002804e808f007401e8005008e2a2c0268a8712ea159c4f8851b0f661a148e580f3060e282a026c345000a0074005803d0ebe1ed48e686c503d2174451080b523f229940f0830904a2282a023c005003a0c14a748a64803b007405c8047006a135200ec0d3022201ac002801d016600f42798197032601342e8811681a7034c0358005003a13cc01e8193022901ae01a804700d602e401e812106d6123c9fd86670bf60bfc3e9943b053e2f32090c06b01a7) (q (ReplayFast.packedGroup 6 0xb604e81a70366069c00a819d005a012c057943b014e2d0439a873f0ff61dbc160944501ba04ca057c1a7002a4aec1a780df23be1744086857f0405012e0d3802d2876068402540a7860e0972025c307045d00b61bf81a1013a023c025802d072606740d3831b06a60bb417781f1014e02ba093c2c304a20b0417e8133246a0dd436d40af826221c412e828b045e0a541328b41021a1cd439f91cb0ff64e8411890ff031e4b142ec81db250e18dc22f855e814f02740d380a3860e06ca04ac2c11dde04ca016c08f00960e44016405780ae55fc5ce40578bb2175c597404b86fe4fe2016c1a7002a023c0d0809d00ae0044016804b0366028c0f883070129028e0d38015013a0dfc0d081b3011e0a1407380e30146090c11d869d0b2e0124a4586a324de07ec23b810d088e02ba051c5f5012a3f1c9e484051f81025612e828b045e1dcc112408f85021c9a025c05700220e8c04a802d013a0dfc02582850ce607fc04781dd0a8e049a047c67306fe0a1438e81a7002a068404e808f01de01040dd808529f6087c017808d255a0b8405785ad0442414485b408f834e0054078843f011a3efc37993da811b0974145822f29fe0a52025c05700220e8c01681a7002a068404e80e701c60a0c046842904761744a7d81bd00960974139822e811b4b3c12194fb085100b60d38015033a17ec1bf81a1013a092421780290e3a477c13388630c1a1744171808d201e030404c936303f600b40a3405786fe068404e808f06560abc15681250036246c05182850e0a19cc0ff80a700ae00a443e4057834e00540d9819701d2022409780910816015a0cbc5f5080a1162097c015025d015e1618251294e015c15d412f860e09741178773060e0892053c1a7002a1a749af821f04d2029c07480910816049e3798604814f3efc22c825d0516177c112408f811e069c00a819d0bf60dfc0d0809d05da0bbc0f88283050204c42fc83370e3a1adc01d8751020a0ae431b869d014e03a47df822f021a07d2082c31f1dde0b4a053c637043e07141618251279a0bf204ec37f00da0d3415381a1128a069c00a81270206065c3708553013a07f40828281014e18dc9d4869d03ea3efc0748041012a49fc94f871d0cc604ba082c1970dc207f40ce812709de154c153834d06fe0f0c4108641009202540824197834e00544a2819d034201b40ec82e9032e0b0c12882c107361bcc09940a783e207f415382c91802029a0ecc127034e06744a2837f21f21a149628eb500e61a6434b81d8824f0d344a282a710320d3415382cb23a60dfc37081fd04a6049a0fac25d01b208ba0ecc3fd0445065e0cb82a70aa6069c0ce81a1069a076419c85d90afe040c40c41d9854e154c0d381a1069a1bcc40c810303b23b0403741d9890209120cbc553034e00540ce81a5032e1bcc0a341978cce0dd442d88030d0a1d1c3a6834482f707dc0fa8a3882db42d40af8fbc82970b6417d83968217529c17d83aa81ab179c25e405b860a0bfc1d04027804e0674237402d8b820b4a013c489005a067402d8027086e04cc4ba81e708fd009e02d8489070a05b4013824923d647b424e842b09b60ec43ef8305036500b614f8197033a093c0c285d904aa06743b9876f1db60c443fc80930e2600b43eb8366805b016c00a814b0059016e06a84890216122c0bd805b086505ee085848902f60c141d0417b85fe1222085c19703f603541d48015033a076428881970d6e0e140b6817b02160d8438283370e2a4b0a085c0d50752061424481d902f6042c05182d7091a122c184828a891b07c42e9867289170a7c244410b802a1014460857f0ff2043c0868713061206cc14f82bb051607c4085808c82f703540bd8489833a0132243c30705b10c361a5830d0065121628384af01e9114e2ff942d1dde4d8c229880080671414359803288cf17ac96643c783960bfc1d7439d81ca4f9426e407d888201f21c4c3eb23c50c560c792e0838f071c40a84f7130d0c36282950085ef3e7c7d183d71f4d041e0f1813516090176083805c838f20540e383d907963f720e3cfd307a64512005c00b038e318a15fc4e30a1200e433e8757109a19a41e34273820615fa0eac29903a30c140c141c183a20a8414e82be830b0054101405b87520e2435b816d04921efc98a91db114a12a2027c2fb05a100b60ce846f002a1bec186811104e60e1406a846723d647b42428249050a0704975802d088a07548d1861f233a4f6c07586fb00b6013c18a405b888a07548d182f70bae0c42016c2550222061420780b523fa1364889839d20da461481c8ffb00b600b217bc44503aa468c2eb830505ed12161868015032e080c0fd8485053e11fa242c2d929fe0afa240c5d90afd119e186802708ce11fe17e8305057d11ee14f80b888f3013418481e0861b0674186846e88d711ac1f08299057d11be026829903bd11ae149829f03950c36186802708d10c3600a81110df60e1406a91eb23da0c34234c0b908cf0a7c0264465853a0782225c04d07630bfc0f4402d805a112c04590b10e3d0e7630f91870c3e0f547fe430d84920d540e0860d050a09a407680e922261f620a1c23702850a5e14b82930515075621a83b08223067c0b6802f08ca044c0ea8111033a0c341ce87df060a04520eac29f03a90e7617f839c88cb0a640eac19d0619) (ReplayFast.packedGroup 6 0x106a085c01504f2042c13ec2fb071909e61b782fb05e909ce7f481db22e509a618c932484bf0ad484f4253826a2c320d7c1af16ce0bec5aa424f863e377c1d0424984861ffc08c4245807a21da119c0ef04e107fe3ca81fe82ff05fc924422f883206560ca827d04ee42fa0cad04104f24112009c2a706aa0cc41248195265a0dfc0098266844f1c1c70a920a84474bd411182ca844b0f1408c422381f6399a10fc29307c604cc22982c0843b0d0c0c094270281084e8bd9191038a45720ffc3c9076907f61e483b2805b0f6c01641f787b200b20fac3d7005907ce1ea802c83c70f4c01641dd87a200b20edc3cf005907661e6802c838b0f2c01641bb87ba00b20dac355103d056e91c815a836303bc109415789da055a0d5c557035505e6190845081932fc400a40a581e61562047c309060a0bfc5a94039807a17ca00cc019073100be0bc81a302f212bc378850d005e032429a402f836a05e425782bf011e04a417c8327014a00e4378850d0cfa14a4077933b1d2a06c435285970042172c01784970c7506d60bc82f9063200e425786f109ce189490493fd0ca200f42209310819305e401c84af0a1a19f4263881d093601cc064910c805f143435b8179095e19f49948825094200e405286f1005e100c2b8808f03621a9407290b9033f1c94016402f805e05e2064c1790de219f407280c882f3023c113805b02f20b940cf417982f2023c0e8829902f1067e113808f0339066e8e5923524ee0b420ccc76f017105e6113804c811f05e41138027035205e4113808f089505e6286867d0de215c425784030332066c0bc8534833719f437884af03321ab407280390b2e0be418c83232a5216f435482c50cb6100c0528571034603bc428924910d208ea0ccc67d0de212bc17c8323063200e40cd86ad01ca165c2de86590331066e33e86f1095e0be419183190d5a0b1c0728239032f00b405e93970e4905d60ba81b482931c9c92a82ed06360872054c6f5002900f605480ef0079006e041807f003500f600a94050079012e48d8288807b0054054852300960054054835d0d0e0054054853300960054054835d0882065c01e81a30d6a48242e885e3033e00040cd814917e204a20cdc62d081a005c9294149835a052201ec015015214bc00a80a9088600b4025835d0a6648242f185e9007a118c356859b0e49065e00a852f015100460088019011100a601486068327071453241578c9a37ea08bc157026e066a06dc01f0032036a05ec1ad017901ae0358401005902a600a8bf10dea1f340d181290ed6012c1ae9209090a4ffc01e80a9034e045c2cd86930b6216740cf802d032651bc074821304ce1c9c0aa805d0442065a0c9c17b088d045e0d18129022e4d742d286ad097200b48f181930375045e0948117005a12e41fb40a9802a2fc437a85b301521ab42d2812907ee045c01640a9890a2fc437a84b9025200b408b91e3015105ee0bd82a1073d071e21a802c838b043c69e4117822e04f421a883c835b05740af8fa483273f1c1cf418f804e06a20add35d25ce0a120a5c14b0359053614a891704c1028e4fe80a282970dc436d413f85a604341b68135065a4c22097c12f201a0964813412f84ae096c882412b833e009a090c3ff2a2200b202dc05b029504661fd81c700590456a9a802c82270e940164111871e0e4419b402f894e0afa016c02d005e345a016c1a70226044419f802d19d20db400a819303b629a4379812b061a1414795813f02321bb43a1835909460dea089c111067e00b4674836d026a00540c9812103b629a4097812b0186141408986db06f20452097c111067e00b4674836d03b629a41be828d06b255cc08ac8cf022900b60ed8a69002a064c088833f024200b40898371018604ac09790ff06b255cc3a685af022904be0ed8a690242044419f8015032600b408980c30de604aa091c44d26c100be091802f1aa5048e0a68122805f04bc0ad802f03b2530c1508b88805f063c0ec8299005e0dac0918c650066071463541d982222bf2017c29f031e00bc0888c0315fa02d417f8331053233a463381f30fbe07646a893e11961063e0c7812283b7068c09141d990021d0ca15885b1bae4e842fd80c105b648741bf8ce8838b0c145f88cb0837b131c7e441bb85ee06ec84483dd211906ee1ed83d92139065e1cf819703722a4c09c8a9c837304dc09a8b70835f0c1c1808c8e832f254483a4117832e045a0cec19d0612121a0cec25f060a0a520cbc197212e0f2c846419787a20f5c843418f834629a20adc2ff19d1053617f857119d104be14f8c02820f4fac8f4863c8187030c22940df885e06ba06ec38703720a1a047c35702d60a9c1c190af0d1a220439382ef0b46023c2e68071041205340ad82c8815f041c0f18cf4813b069c016c09d033a02bc06e802d0cce19fc34280df05ce0b4c824830281bf0684183822f046218fc15540dd863e0c1c13240af833a068406e8015013a07c405780df06720c7ca7f82c081bf037c0f88379034200b404e9439048a0b4c0868b410e6a1ce433c86830d0a472c3998343169204dc0608163050a01e4a48833281bf07c475c40dd802a00b406e825d033a0694a1c867f028d037600a809d060e0b52057c02d06f20d3c12481c323de037c2cf91f910c608cc80740a784920baa025c4e70029))) (q (ReplayFast.packedGroup 6 0xa041548755217220043a18005094209e2041c02b01d20204041834f21660ddc34b872724aa018c1334083810200ac071807b004e06a447b831280f7009c0158083020a00bc0aa80810ee216cc07180e9035201ec1ad87c9045d020e01582390b720204041844b069e06840fd80e9014e0a0415e828e8107009c096846103520d3c0e94081805623840138081010602ac06e8105027e0684859809d06ee251418d80b705da04c42fc8295000a182c3498c9f224904fe06e813f06fe11aa09fc02b010203742dc833308d6038c0a141058cfe0e0c017814905e1037622580ab0056238407181a104d20374a66834d0875037608280dd0c6e55ea06ec1fb0502041406c8103018902ae09f81a10056020434b813f029a1a7403f85b30b72009c00a86fb005e10640aa846b01ba115c055838702c21a5c34e86a3002a1e2431a8ee705c1058601580810d2e04fc0a680150df605ac2d985b906360cac0b08e2100b5058606e846a829b009c00a82f103421bec1c1802f02930bb41568152827f1a5c04085b3005616e409f8727031e0ddc1768333055a008400d80e301d2220a09fc02b0d461a5c0fd88e10d3a019409f8027002a0a0c0a4814d034a036c160414d850607ec00a814d06e60cf414f8d3307de0de40b08146829b00ac47086970d461a7403281fb027e0a0c0a480db029a15fc081810d059a0bf20a6c283004e185404a86f30351052613d90ac827f07ec013832905a20ce414f839705061bcc1bc816107010196013806524460b3423b810a810302040fd81c1005604fc35186f3029208840f04149805623840a486210465052614b81fb005623840138015222e15d416e94fb0be216f42e483f3286209c419e83df0282186c408413f91c20054077813f04e2188430d912329f6449209fc0150442097414580db84ae096476d408183420702015c0db0056070401580db01020c4a058c62f24bd020606d8027035204fc1bf807b060e4b548f7402b81b6009c0d4813f0b7202041ad80b1025a09b4015807b067500ae04080db004e06a4058835b027e16e4096826d281216cc2dd801500561bec0e681d503960c5c0c483410bfe057c7ff40e783aa0132015c027005e19fc34482f1101200ac22280f08103036c235813f047616cc2dd80db002a0dfc0d582e501021bec073926f04e504fe06d844a8267438435190d680f70054183807b0f6224a480740db804e005406d8149013a0a0c0ff8133028e00bc3798155119e43047db82b3042e0972099c0db029202740d081fb050607fc0c08027029a0e0409f86a30d3a0e4417d82d300da04cc2ec857f02060eb416580bd11160a1209fc8cf027d053604e8027005e1bcc0518155119e0644159814c8303009c0c0802f0de6028c0aa88cf056609920ffc1a103f605840ccc0270165058600a8f6127421d0c8e68199040505260d081fb043e3ae40b0869705e204c413082f90dc20a5439380db05da0e4434e86a3021a15fc2e881ff02924f220ffc32f03f607fc0228214852b009c18f82d30682060a130c027002a0cfc0d24215821a15fc2e8862104da03b484d41ff83f607fc19e847704620d8ca53818282c33ae400a894502b2085404681ff000a182c85481611ffd087e06d8027043e00bc379841902aa233c8608fb7042e0acc14a82fb04c10ace379877103fe047a10fc1a103f6009c14082b3043e0d0a17cc23b0456030a159c28103f60a0c14782810eaa1d0c01380b327420072147c1fb004e0a0c17c82430a0a0d0419b81828187009c13282b301860a3a082c005004e0ce414182fb0209036e0d081fb004e0de41be8377071e0a0406d823106870f7c0a083af07c23cac3a0876e846307ec013821e8187030c1184281804e00540d28281067f051c1a083bc81b7085406d828f075e502417d818281b7009c002860b00be036c954828321c50cf600a837305260ef219dd2d529810ce61688293075d08ae11587ec866f1b6c48b8371075d0cce33c94c484f3009c20c821d27420ca49a38350820f07ec00a8d3306ce041c16c412587ca174413c40ad911e02b40784049860a009c18f404590e6049402480450839090e16982fb070107fe11d8243009250d20fec1ff03f90c9e22486d885733fd433b802d235109ce15c827286470dd41864321887a13941fa853501d213449084311834207ea183c12b113206a2181c28f060e060a096c24d025a1c9a17cc32905f60c7a117c22f078d00ce1ba8032835f3b2c052408f811e06ba17bcb2f02262cca17ad18d22b207148bb4053842e014c9d6855085d70bac17a9181038a465a17ac1f503b245c2175d163228e07748a8427384e64552174c615235d076e34f867703b645fa134c26927bd0b9e8a68fe103b645b2171d2eb1f890b8620290d6826b2bd409a8ce085af3b7c12842c783ce309a157c2af1ad2176c60c42c58cc211c215fd0d103ee431a15dc6f529250ae615c81c503c63f5a15ccfdf03ee452a15acfed22b200b48d242af8bb2175c604420d841a0c2417f89f88557071c6904035806a34ca146c33d06750a1e4a281a883af0d540eb4283804e02cc09a81e88503069409a838c84f3126415e424f80da009c00a81a5071a0ef409a87710682051a120cf1f11dd042e00a827902160b541d082410fae1cd401391cb063e093c79582e7005e) (q (ReplayFast.packedGroup 6 0x28e25680028143138c001409d8972000a04cc4430005025e2208002812b10f4001408d8de2000a041c6f90005020629a800280ff14cc00140718a4e000a037c525000501b6291800280cb1394001406380be4d42030c0030a660ae202fc245076d016e2908002809b4b9c14d4049834e000a022c58d03f900de2c88002805700ac01b8fe703ea3fe201bc02d03ee466a015d1651faa06ec8a94027804e17c2014c1a30005009e2ba857b0d5500762988002802b14bc001400f800614bc34d84b9044900163ea8003803a06840fd8029003a00140018027002a003c18f80992796108a007c01d005202740028015001e09f416a400f803a00a404e800f000a000ca1482428053077c0c28199003a06840fd800f000a000c12a8029003a06840fd800f16821cd43fe808080530c2c22982d2803b013400280e7000a0124007801d0896001400194c30339003e001800f006e01341828003001e00dc00282d90532067417281d0801f000c3b8844a800b00140228313000600ac0e48dad01d200a2002c005008a000c015800f128a0a9c1bb938b02ca1a6434886790d062cc40d78f590efe0cc40768120801f2b840d0805b03f500165708045000604c40d0826103f61d54400874300be016c002800f00060d5400a82a71042075c320816680bf009c06593a1043900a6002800306aa0054135841d012e21ba002c00f008a000c1aa802b016a00148ed81c9064a00a46d681a10726006c0fd886b1e3e10e43488553299a0a02014c0050006009c00a802908961bec18782868053000c01380b5000a003c01580291b5a00bc447807f02aa0e9c0d4402980060c3c0c74005808a0c4c0138005026206840fd802902aa00bc02dc0450006009c14087550e8602cc23a81e8805301140018355004e272c1308755016601bc00e40058342000c014832b064a09344678ecb0de611cc00240298342000c05a833106aa099c01d85dd299a0016022860b000a01140fd802b05020a0c061822d21b9003e022800306aa00ac013800f002e007c0b8824b014200a48ed803b00b617740d0820502a207ec02f860b000a0a0414180c3217e086486e405f80b6000c1aa94cc80b7000c12580a123b6018a027c0e31f8d0116001806d00be000e234806500b60114001802b004e005404e837900e21bcca66802f00c20c7420c8155009e056c87090df219a17d431181ef21a607640f980ef1fad01c60cc805b050607ec0228015065a10440c58743239a2304101406588ca02e202dc1a108d1011600a80450405013e001847b020e0274085400388f6013405c8027002a013c1ef83bd0bb2016c0a08311069217640b4800280b700541de837d0de6068446781fb0b82060a027c293017101162ec80b88057016c0d0802b00e206ca015c083008a0a0c0fd805b002a04340278b410afe1cd439f87fb0bae472c01593a1080a1dc40b9404f808a005413e402b83f60434022802b00ca08d42bf876f0ba247f4027408383f601c40158065046a009c00a81a5063e2d04086873f0afe1fec2e885d9084647f4160405b808a016c038c0450896011403281a100e207ec12782bd024a024c3e3407180e2040c02281a103f6009c041857f0f8a176439a819b0581020e0158065046a0d34041957b2a9a01c40818027008a09041b9833d034207ec1a38045002a0e3401381a50056019411a8237299a1a8c0a3816d048e095c39a8176810701c408181a103f618dc06c869d0b860cf2038c02b00ca08d40138045069a090411b807b01890116032802b008a01c411a82a7069a0b2434e894480e30114032802b03e2009c0388287061e11aa038c045054e00ac03282350d3a47040c74045808a019401581f101cd011603281a106ee00ac0f8859d0b7203cc11b801500e21a8c34b86f3010609841de8293026206b4161820105de0cac022408380ca06840fd802701060c7c08680710d2e1a74351802b046a529c2bf8391161a17642eb844f05820cd405d84ca810701940d080710de600ac0f881df03f6019401582350462540c4008081a85a0072038c071026201940d0802702b207ec01581f1046a0cf404087e3016213e404182c107c2052c17e40838bb2036c8914081867a07ec0158065046a009c00a860b000a049c06d912480e30194859802b03e22744100860b000a1a6c8d740658056167423c8065013a56041048eaf034201c400c811f0b3a3abcac0807a80e3251434b855280cb11e4015859d004e06fc9ec8e25240a082c1bc800d00e2019497881a10106020446786a30d2e1bcc250841902da04cc30a82590129020e00a8575078217c2040c02b0b3a082c0328071037e11e401380150032023403d829d0506028c093407b8d4602f2032c02b0b3a082c0068e2527b211e400a834f00da4aec43e9475016a03da031c3130382017e04d844a805701ec04183f10342020401580e303860d3c04180e900f6017c1358267064a0e4c37986a30d3a07340da806506060a0c0ca405f834207ec040802b01c6070c1a7808301d22224198807b00c6010c02f832b064a093446786f30d3a1a5c14082230186029440682830b2e4b840ca8301075d017e015808101c6070c1a780e904da029c1c9837d039a017c0ef40a7810200ac074927500c600ec0d081fb01c6070c0418331004e1bcc35186970222) (ReplayFast.packedGroup 6 0x1a8c34d86a1006a0124052813514be349457a80c5040235040888375061a34fa031c137161a279457784490fae044c31c405b813a005404440398156032405b8128806b027400a801d04e602940958155018a01c402d801d002a04c4024809d01c605440a98eb502de03fc07e8063019205e4781877d09c200e411c806705d6046c01a829f03cd00e60bc84e11e060344166823d0c9607e401084d30b9600e2031c0e90052007404e806300ee08e403c4077802a01da03cc079018a012404e80ab0d421a6c11b94f905da1c9c041831904ce058c08881750e5e1cc415591cb0e6e04749d087c51071018e074807100b6005404e806304720282031c01d002a018a050c0a5018e0124350869b046e00940a594f905da1c9c2e5831904ce1c5c651829f17710266052809d2ad9025e1518f9f03ea3e9a015c02d05e200ac0dc82db1525024609e90cc8117029c05d40818162028c0404089803a01dc031407fa47a01fc03bc01d00ee07140fa918480ff48f400e806381ce018c8ce402d81220afc01681bb218501de073914b03ba459a036c15d210d019e2e385f680c707648b94061801a092202cc0290251006e00685b90242135c204840700360404158842080af0d2c777942b02ba529201fc0730179005e01f8017001a015c071927500cd015e00b800d00ae416c83281f71f39015e01f800d270a053201fc00d00d6005c295800d00d6005c071906903ea416a00bc017001a01b40a3806900c200fc02b80430112083c02c80fb0116163c88691a703ea456a02cc0e9002d015e01f806100da09dc00b805903ca015c1ca80770b0607ac3ac924700c603a407d406380c652dc8ab4077801a01b400b91d1028d01b600b9275002e01b4069803f00ee43dc8a182110b2a4ddc3854077801a005c03680d300c200fc0e281430422018c29b406d80c2166c2cb861b22f207148ad4061807e0794060827700ee01842cb828900d9018603b800d229a005c01f80d304e201fc030916c80ff01dc93a801680ef003400b814723a200348c585a10c32463a036c00d0b6611745a34061884a4ee200bc0c100c20034035814d01e201b400b817f248501b6006806b2ada0532030c0bd001a01ac9cb814c807f003401f882b007e01840fa806d25d644e2036c03f00c207dc93a82e280c715cc12b815a80c300fc9759128807f00340a3814d00fe01b489491130b3a08dc03090f70b7a4d44024803f111210a417a8077029e018c5f982a1021101b603f800d029a051c0e2912d2226167411b80610b7a4d44024803f008215dc444842900ee04bc036407f801a05340a3914d2266444c2ce823700c2050c2de9351009200fc020952b0aee2224214807700db11dc17b82a117e5019e82d905f038a4192031d02b203a0714811406180ce4d2a02bc1612229005e065869d0185003604c800d002a01b400b8057248a55b406186931099015e077807f002a02640cf4017822a00a4077806d002a003405080ed012e0264975806124fa07b4886844d002e0494914801909c2546416280010662520411f805680c301b403f8015001a028404b809902d200e4000805f24760efc00b8123089a511c35a84e0807305ac0b4816c801b00a404c800d00724924886813280730264030801500fe03bc0cb400d80c2026404b813f01da0594006805f00c600e401085c9002a03bc01481670252065a0b3c0c923b617d201cc0970071059603f801505d246b2030c015022a059c0b2806100fe05aa030c09908da01820b5c1692369059e04b805f02cd059604c8097027e05c4006805f02e6059430c816a82e7025c807803d262105c604c861f01de005415a416d8c3246e209fc13f0a8a059a0b5d16b03b246220b4c61f0c2a46da09fc07f01da15d42bb8889027e05a4024857500fe02642dc80ed111215e404b912322d240ec12b82f7054254b45f94169812e0aba0b3c165022b026400a811482cb02648e8801500c1045607781148267005403f80ef026500e62ab8039279d05660898ae2827b43240e290d281233ebc7d681f51f65020e0e3813c801b007403f806f001a05642ba86970106126c9948455029a02a421385ef0b9203a407180910035020e00e800d00fe053400681590d2e01fc00e808d0152020c34e8d79084e17d41098239046e03a407181b1100e21ac20e8289056e0c641768ca3053220fa0b0c1f521ed056e20b87e481f740740fa9032801b003403f801d00d6017c8e8400d80de007434e869724ea55b40619243272e003405e849f005203ea0acc07f003a051a0a8c12b06290536173814d1fa207147ed414d85ce078c0fb914282970adc12f41238162048a0a4c44d0249048e0508122828f051c8a6914303ba455a0a3c14722da07648c54147838a07d48ba414384e2071488040038642000a0a0c749000504fe81f80028267076c001412d8576000a093c227000504963fa80028243482c001411f859e000a088d3fd0005042e26f8002820f06f40014105890a000a07bc39d000503d6233800281cb039400140f381ea000a011c023000501f603e800281cf159400140dd8d62000a06dc757000503669db80028197133400140c58ae2000a061c415000502ee8778002817355e400140b7a8da000a059d211000502c62838002815712d400140a78966000a052c4af0005)))) (q (q (ReplayFast.packedGroup 6 0x3423b80070206024c05a828d02ee0942002c02d014e00c4032800d0016001c074806b0aea0012005c02d006204ac2bd8005010e2a84324800a800b00b4053803102560034002826300d604ec07880b5156e47cc148804d159500fe01680a7005204ac2a6803f05320bfc18489df13c61fa44ed403f805a029c2a680310ba200a4aae829f0e8609448e680b5252618dc0044037803a00c42e8812b161a55743a191cd006e230402340378612013a00ec04b007e00dc020801d1b1a470c005804f80862eaa00ec01d0cb601940068007018602d4137404b8152010601b803f01920194006802d0102363432d808a806f00b402080a7009601bc028804f018611343488037093e0ee4070809e80a3012c01680a7001a158423b80e90d3a01aa027c02d014e00a4006801928ae00b404380d6809700b4053806500520034001808100a20064a2b4041860a330a01fc0310ba200fc0258041008e0124014857f008605ea020c029005a003405384e900820c1451f4041805a029c1b480310ba200a400680b100820524061844d0c6e1a44949849f0fe204c42fc80e12396061c042872a809700a4095802d161a029c2a6830513c100fe0328029025600b401f8b0d014e153442c89ea807f00b40328029001a00fc05384e90612012c42c8a04809707bc016403f807e011e01483090086280a01fc369005a00c42e88edb0afe230404987f1054205748e581870182107c5d04031801e00c201cc043053e0d7a01ac29f0612010c5998b3b021e015c30a857e8063019400691bb005a12fc074803500d621e4006802d097e03a40358031004a02e4a2b817f00e601ea01ac031001a00b425f80e9004a00a409480350072011c01f9456808f00b41dd8229074500e6024808e806b003401684bf01d247da018c00d005a12fc074806b01721a740a04017832615fc5324003801e000c006800f0061000e00b8003010e01248b080350072105c0274039801a465201ac0e9206d00c601883f7005900c601683e707da465431191a8805700ac00690d28057432402580390c42438403284310062438c01592d48063012c01c805500063edc0188041006a014c02390cc80ab012c21881f7012249d47db403580aa00d401c4051814e041c90d4039802a00e40749009082e005c0438049009f073c6904039802a10c4027803924ea0242027c3f50097188c86f4047a6ba4302021c00f002e021c2dd8042808b0c8c6564043801a01aa00fc00d001e005c072801e808302c4051810a804301cc962400b805a0084007800b16b900d6207804480430034016800b006a008201dc0dd005900d6016800d01d200d4090402780a204d2010c00f07ed002e01680210076002c01385a904e9009e0168021097e00ec00580d5101202cc20384bf012a083c0078e0d04ea48143428026807702cc01ac40710190086016802101d200d4016802101d202540354021805a0fa42cd927500160254032820f0b6e00848dd85c90b8a00ec03a877f05be264201dd2750455002e107802d00160254032859b0af2008420391bb1c2a0482005c03b005a02541078049008e04ac027803d0052012c0be806900860104066931d27e6135c268840901be1744404885d02161694107877f00b20bc41b281310612002c6998a5b0afe064c0878eef16190166046838a809f0514035404b805a025405a842901ea202421685a9009e0a22023c02d07d600d6051935d0069010604a8126806b007410d402d801e005a015c00f01b500961fc814c803f1ab433d8e0c8037276c5508a990ee62a3200ac00f1eed0046079800f802a029404e801f2ada1a8c008812b001e0c54139400f803e1a8c00880a5013a55b4139800f003e04ac052815301d203fc07e8121080e0092008c09d003e00ac05286a30d361a840078049015600a4095802d024210a426b84070aea038c01a81bf0036032473380210be216cc2cb80ad002203dc02588b52ada02440ae81172151006e02c801b011d00d617880470add00b6074802b814a027400f956d0d4609ca00fc09d014a007c055807f005a04643ff815d02be025c014812b24922634015401f814a0e2404e8088801f005402d801f0052003a00fc05b00c60274052801f0ffe0104095802a801f018c01a801f013a029405582f30b4a003c924815f02ba025a015c0611f8e00aa02dc09d014a016a031c01f013a48f202dd56d003d010600f80a5071100e686981f521bd00d604e80a5003e02641c480150059007e04e8035002a016c351809100b61a8c34d86a1002a00d404e80a50156018c014806d0256019c1398071025200e49249343008222d411c85b3003e05bc07c84572a9a06bc06c85f5017e0b1c8b4825b203d01c60ae909080cf1a8c34d809d015604dc09c8067161a0c9c4f182f104fe09ca036c12b014a01c4014806300b61a8c34d86a1002a00d404e80ab00ee03141788201022201b403c811314ea35dc9358735054a104a03ccd6d150636342cc827304fe182203bc0af0226094c6814071813a02ac09b813900e204ac0ac8b0c80e304dc031805b0d36005401a82f1025601b6351809d01562c34089830904e608dc54c406780ce120c036406782ba423a031c0290256016c351869b0d4200d4024809d0156019c09b8051161a2794100810f0222018c57c406780b6) (q (ReplayFast.packedGroup 4 0x2bc4007812b000e2c34004810f0052002c00880a9019204a4851400b8256001c586800924d61cfc3fd830900150046095830900862a82005c009025600143d7804315310026095804900522794103812b005200f402489e5000a0c2417f829913b6278c07589de800f04ac01489e9005a029c0028029001a001c096810501920044054865300be133c001811f0032486401240078256001c002802900120c24021801a801304ac589812b000e0014580812b005a0634086830905fe0a64004800b159e1fa4548400b8256010c04d8a92801304ac0218a8e800f01240958af0800b002c0028049000e34cc01885d1001215fc0878d2c8013001402480071a66002c01680a70a99001e007800700520022005c005009200a452d4005801600c42e88049005204ac184803b00860014504820d1416276ca718895053e1fc416b89f4800b010c01d82ff060a0c24005800500621744095810f24d615fc39a8aa1176e2dd401c8edf054a31ea005c00508b600a40078009819202a409480031969001600286bd007a0a7c182830900860d7a003c031005a0034053815701aa098c00180e90d8e0022002c01d006e00fc23e80052aba0a7c18287430e6e0c24003800b00fa135c01680a700ca07bc8058b6280170c1432d8bdc800f00b405380650052) (ReplayFast.packedGroup 3 0x112007c007000a01241918d20801701246974009809204ac01780c5011a009c0aa802a8007000c00681050012010c17f830506120a6414f800e8013010c17f8309000600bc00580130532002404d80108027001c14f8309000600d40118b3a8023001c0028b6b00662dda005c0050612001c024875d06461c82004c007000a2d441918b448007001c00280490012000c0548309060a0bfc021800b053e55743a18737239a0a6400788f51142024c390805d165e004c5a2400f96c62ce45ba809b169d002e003800517622e645d782990065000e0018015001e000c095800d196a00840124009811a007a003c12b0092))) (q (ReplayFast.packedGroup 2 0x1c14f8251007a010c0674007800600a400382a100862812003c003000e0014014955d0e860c248e68043114227fa001c0090016000c00380050092348469a8375064655cc69980c91945002e005800980060022005c003001a002c0828003000e001402480291a66003c69585d7031a005c081810d1156) (q (ReplayFast.packedGroup 1 0xa4001800500020c2402189fe8003001c14c802900060bfc2eb829f060a000451e8a2d149a06dc1284007805200340038105000629fa003c0030052) (ReplayFast.packedGroup 0 0xc014804914b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38935 : (runProg 6 (evenMask 217) (s38935,get4 s38935 0) p38935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h39 h44 h46 h56 h64 h72 h76 h80 h88 h98 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38935 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,Z6901,(R u1 Z5 1)⟩,⟨Z981,(R (R Z5080 u39 39) u103 103),Z981,Z981⟩,⟨(R Z1870 u98 98),Z5464,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2828,Z6072,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z174 72),Z4246,(R Z7208 u44 44),(R u72 Z174 72)⟩,⟨Z1187,(R (R Z5171 u39 39) u103 103),Z1187,Z1187⟩,⟨Z2206,Z5570,Z2206,Z2206⟩,⟨(R u124 Z3033 124),(R Z6254 u98 98),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z455,Z4419,(R Z7532 u44 44),Z455⟩,⟨(R u28 (R u12 Z1421 12) 28),(R (R Z5277 u39 39) u103 103),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u45 Z2394 45),(R (R Z5686 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3319,(R (R Z6544 u44 44) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z714,Z4569,Z7782,Z714⟩,⟨(R u93 Z1591 93),Z5368,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2574 u98 98),(R (R Z5823 u39 39) u103 103),(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3647,Z6674,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4139,Z7001,(R u65 Z29 65)⟩,⟨(R u28 (R u24 Z1000 24) 28),Z5101,(R u28 (R u24 Z1000 24) 28),(R u28 (R u24 Z1000 24) 28)⟩,⟨(R Z1950 u46 46),Z5493,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6118,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4284 u39 39) u103 103),(R Z7271 u64 64),(R u72 Z276 72)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5206,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2239,Z5599,Z2239,Z2239⟩,⟨(R u124 Z3092 124),Z6288,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z504,Z4447,(R Z7556 u64 64),Z504⟩,⟨(R u93 Z1488 93),Z5305,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2468 80),(R (R Z5717 u39 39) u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3373,Z6572,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4616,Z7809,(R u80 (R u72 Z817 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5390 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),Z5958,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3718,Z6755,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4160 u39 39) u103 103),Z7055,(R u65 Z63 65)⟩,⟨(R Z1039 u92 92),Z5122,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u72 Z2071 72),Z5520,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2969 u60 60),(R Z6166 u64 64),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z300,Z4332,(R Z7331 u64 64),Z300⟩,⟨Z1350,Z5226,Z1350,Z1350⟩,⟨(R u45 Z2306 45),Z5624,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3180 u64 64),Z6386,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z538,Z4487,(R Z7733 u98 98),Z538⟩,⟨(R u29 Z1505 29),Z5329,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2502 49),Z5742,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3460,(R Z6604 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z905,Z4667,Z905,Z905⟩,⟨(R Z1813 u103 103),Z5422,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2682 49),Z6000,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3767,Z6801,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4202,Z7139,(R u1 Z104 1)⟩,⟨Z1128,Z5143,Z1128,Z1128⟩,⟨Z2156,Z5540,Z2156,Z2156⟩,⟨Z2991,(R Z6208 u44 44),Z2991,Z2991⟩⟩,⟨⟨(R u72 Z383 72),Z4372,(R Z7391 u64 64),(R u72 Z383 72)⟩,⟨Z1400,Z5248,Z1400,Z1400⟩,⟨(R u109 Z2328 109),Z5657,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3258,Z6432,Z3258,Z3258⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4532,(R (R (R Z7753 u44 44) u64 64) u98 98),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1552,Z5347,Z1552,Z1552⟩,⟨(R u113 Z2521 113),Z5782,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3506,(R Z6638 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z933,Z5060,Z933,Z933⟩,⟨(R Z1844 u44 44),Z5443,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2768,(R Z6028 u64 64),Z2768,Z2768⟩,⟨Z3852,(R Z6856 u44 44),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4123,(R Z6931 u64 64),(R u1 Z16 1)⟩,⟨Z985,Z5086,Z985,Z985⟩,⟨(R u109 Z1906 109),(R (R Z5473 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6082,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z191 u76 76),Z4252,(R Z7249 u98 98),(R Z191 u76 76)⟩,⟨(R Z1197 u88 88),Z5186,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2212 u44 44),Z5579,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3038,Z6262,Z3038,Z3038⟩⟩,⟨⟨Z466,Z4428,(R Z7539 u44 44),Z466⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5283,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2411 109),Z5693,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3326,(R Z6552 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R Z746 u16 16),Z4587,(R Z7793 u64 64),(R Z746 u16 16)⟩,⟨(R u93 Z1595 93),(R (R Z5374 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2579 49),(R (R Z5831 u39 39) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3661,Z6690,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4144,(R Z7008 u64 64),(R u65 Z34 65)⟩,⟨(R u28 Z1004 28),Z5105,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R Z1973 u98 98),Z5501,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u49 Z2895 49),Z6134,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z283,Z4294,(R Z7289 u64 64),Z283⟩,⟨(R u93 Z1286 93),Z5210,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2270,Z5603,Z2270,Z2270⟩,⟨(R u124 (R Z3101 u92 92) 124),Z6352,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R Z508 u76 76),Z4462,(R (R Z7590 u44 44) u98 98),(R Z508 u76 76)⟩,⟨(R u93 Z1492 93),Z5314,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2476 80),Z5723,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3384,Z6580,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4624 u39 39) u103 103),(R (R Z7822 u44 44) u64 64),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1734,Z5398,Z1734,Z1734⟩,⟨(R u113 Z2617 113),Z5966,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3735,Z6759,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4168,(R Z7085 u98 98),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),Z5128,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2084 45),(R (R Z5524 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2975 124),Z6172,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4338 u39 39) u103 103),(R (R Z7361 u64 64) u98 98),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1355 u92 92),Z5230,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2315 109),(R (R Z5630 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3205,(R Z6400 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z555,Z4511,(R Z7739 u98 98),Z555⟩,⟨(R u29 Z1509 29),Z5333,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),(R (R Z5753 u39 39) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3467,Z6612,Z3467,Z3467⟩⟩,⟨⟨Z920,Z4675,Z920,Z920⟩,⟨Z1818,Z5429,Z1818,Z1818⟩,⟨(R u113 Z2714 113),(R Z6004 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3794,Z6813,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4210,(R Z7152 u44 44),(R u65 Z118 65)⟩,⟨(R Z1143 u88 88),(R (R Z5149 u39 39) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2166,Z5546,Z2166,Z2166⟩,⟨Z3012,Z6216,Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4380,Z7493,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1406,Z5253,Z1406,Z1406⟩,⟨(R u109 Z2359 109),(R (R Z5664 u39 39) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3263,Z6440,Z3263,Z3263⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4547,(R (R Z7762 u64 64) u98 98),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z5353,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),(R (R Z5794 u39 39) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3589,(R Z6648 u44 44),Z3589,Z3589⟩⟩,⟨⟨Z958,(R (R Z5065 u39 39) u103 103),Z958,Z958⟩,⟨Z1852,Z5448,Z1852,Z1852⟩,⟨Z2778,Z6036,Z2778,Z2778⟩,⟨Z3857,(R Z6862 u64 64),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4128,(R Z6952 u44 44),(R u65 Z21 65)⟩,⟨(R u24 Z990 24),Z5090,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1931,Z5479,Z1931,Z1931⟩,⟨(R u56 Z2841 56),Z6090,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z244,Z4258,(R (R Z7256 u64 64) u98 98),Z244⟩,⟨(R u24 Z1203 24),Z5195,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2223,Z5588,Z2223,Z2223⟩,⟨(R u124 Z3079 124),Z6270,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u12 Z475 12),Z4435,Z7544,(R u12 Z475 12)⟩,⟨(R u29 Z1472 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2424 109),Z5701,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3333,(R Z6560 u98 98),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4592 u39 39) u103 103),(R Z7800 u44 44),(R u80 Z755 80)⟩,⟨(R u80 Z1648 80),Z5380,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2589 49),Z5852,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3675,(R Z6698 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4149,(R Z7015 u64 64),(R u1 Z39 1)⟩,⟨(R u28 Z1009 28),Z5110,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2030,Z5510,Z2030,Z2030⟩,⟨(R u113 Z2933 113),(R Z6142 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z287 72),Z4312,Z7311,(R u72 Z287 72)⟩,⟨(R u93 Z1299 93),Z5215,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u124 Z2276 124),(R (R Z5609 u39 39) u103 103),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6374 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z512,Z4467,(R Z7604 u64 64),Z512⟩,⟨(R u93 Z1496 93),(R (R Z5319 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2480 80),(R (R Z5727 u39 39) u103 103),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3433,Z6588,Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4632 u39 39) u103 103),(R (R Z7831 u44 44) u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z5407,Z1765,Z1765⟩,⟨(R u124 Z2662 124),Z5978,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3756,(R Z6772 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4183,Z7089,(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),Z5133,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2116 109),Z5530,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2983 124),Z6184,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u72 Z331 72),Z4347,Z7371,(R u72 Z331 72)⟩,⟨(R Z1359 u92 92),Z5236,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2319 109),Z5641,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,Z6416,Z3209,Z3209⟩⟩,⟨⟨(R Z559 u76 76),Z4520,(R Z7743 u98 98),(R Z559 u76 76)⟩,⟨(R u93 Z1529 93),Z5339,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2512 113),(R (R Z5766 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3493,Z6620,Z3493,Z3493⟩⟩,⟨⟨Z924,Z4692,Z924,Z924⟩,⟨Z1824,Z5433,Z1824,Z1824⟩,⟨Z2734,Z6012,Z2734,Z2734⟩,⟨Z3827,(R (R Z6841 u44 44) u98 98),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4216,Z7175,(R u65 Z128 65)⟩,⟨(R Z1147 u88 88),(R (R Z5157 u39 39) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2183 u98 98),Z5557,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z3023 u60 60),Z6224,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4384,(R Z7500 u64 64),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1410 u92 92),(R (R Z5260 u39 39) u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2363 109),(R (R Z5672 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3296 124),(R Z6448 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4552,Z7771,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),Z5357,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),Z5800,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3632,Z6656,Z3632,Z3632⟩⟩,⟨⟨Z967,Z5072,Z967,Z967⟩,⟨Z1862,Z5454,Z1862,Z1862⟩,⟨(R Z2782 u120 120),Z6048,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3873,(R Z6866 u44 44),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R Z6958 u64 64),(R u65 Z25 65)⟩,⟨(R u24 Z996 24),Z5095,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1940,(R (R Z5486 u39 39) u103 103),Z1940,Z1940⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6102,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z265,Z4276,(R Z7264 u64 64),Z265⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5199,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2235,Z5593,Z2235,Z2235⟩,⟨(R u124 Z3084 124),Z6278,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z492,(R (R Z4440 u39 39) u103 103),(R (R Z7551 u44 44) u64 64),Z492⟩,⟨(R u93 Z1484 93),Z5297,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5710,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3352,(R (R Z6566 u64 64) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z806 80),Z4600,Z7804,(R u80 Z806 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5384,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),Z5868,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3710,(R Z6712 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4154,(R Z7026 u64 64),(R u1 Z43 1)⟩,⟨Z1031,Z5116,Z1031,Z1031⟩,⟨(R u56 Z2047 56),Z5514,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2952,Z6154,Z2952,Z2952⟩⟩,⟨⟨Z291,Z4320,Z7318,Z291⟩,⟨(R u28 Z1323 28),Z5221,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u124 Z2285 124),Z5618,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6379,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z522 12),Z4476,(R Z7612 u44 44),(R u12 Z522 12)⟩,⟨Z1500,Z5325,Z1500,Z1500⟩,⟨(R u49 Z2492 49),Z5733,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3454,Z6596,Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4648 u39 39) u103 103),(R Z7845 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1799,Z5418,Z1799,Z1799⟩,⟨(R u124 Z2669 124),(R Z5992 u98 98),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3761,Z6793,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4190,(R Z7106 u64 64),(R u1 Z100 1)⟩,⟨(R u24 Z1108 24),Z5139,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2133,(R (R Z5534 u39 39) u103 103),Z2133,Z2133⟩,⟨(R u124 Z2987 124),Z6198,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z343,Z4364,(R Z7379 u44 44),Z343⟩,⟨(R u28 Z1369 28),Z5242,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2323 109),Z5652,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u64 64),(R Z6424 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z563 u76 76),Z4526,(R (R Z7749 u44 44) u98 98),(R Z563 u76 76)⟩,⟨(R u93 Z1533 93),Z5343,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2516 113),Z5772,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3500,(R Z6630 u44 44),Z3500,Z3500⟩⟩,⟨⟨Z929,Z4732,Z929,Z929⟩,⟨Z1831,Z5437,Z1831,Z1831⟩,⟨(R u56 Z2749 56),Z6020,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3847,Z6848,Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4224 u39 39) u103 103),Z7183,Z141⟩,⟨(R u24 Z1155 24),Z5164,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2187 u98 98),(R (R Z5561 u39 39) u103 103),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u124 Z3029 124),Z6238,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4390 u39 39) u103 103),(R Z7525 u98 98),(R u65 Z440 65)⟩,⟨(R u28 Z1415 28),Z5266,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2382,Z5679,Z2382,Z2382⟩,⟨(R u124 Z3309 124),(R Z6538 u98 98),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z4560 u39 39) u103 103),(R Z7778 u44 44),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1581 93),Z5363,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),Z5809,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3641,Z6664,Z3641,Z3641⟩⟩,⟨⟨Z971,Z5076,Z971,Z971⟩,⟨(R Z1866 u98 98),Z5458,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2786 u120 120),(R Z6064 u98 98),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3878,Z6872,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R Z6916 u64 64),(R u1 Z7 1)⟩,⟨Z982,Z5081,Z982,Z982⟩,⟨Z1871,(R (R Z5465 u39 39) u103 103),Z1871,Z1871⟩,⟨Z2831,(R Z6074 u44 44),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z179 72),Z4247,Z7209,(R u72 Z179 72)⟩,⟨Z1193,Z5172,Z1193,Z1193⟩,⟨Z2209,Z5571,Z2209,Z2209⟩,⟨(R u124 Z3034 124),(R Z6256 u98 98),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z459,Z4420,Z7533,Z459⟩,⟨(R u28 Z1424 28),Z5278,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u45 Z2395 45),Z5687,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3320,(R Z6546 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z722,Z4572,Z7785,Z722⟩,⟨(R u93 Z1592 93),Z5371,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2575,(R (R Z5826 u39 39) u103 103),Z2575,Z2575⟩,⟨Z3649,Z6676,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4140,(R Z7002 u44 44),(R u65 Z30 65)⟩,⟨(R u24 Z1001 24),Z5102,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1966,Z5494,Z1966,Z1966⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6120,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u72 Z277 72),Z4288,(R (R Z7277 u44 44) u64 64),(R u72 Z277 72)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5207,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2240,(R (R Z5600 u39 39) u103 103),Z2240,Z2240⟩,⟨(R u124 Z3095 124),(R Z6290 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z505,Z4449,(R Z7560 u64 64),Z505⟩,⟨(R u93 Z1489 93),Z5306,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2470 80),Z5718,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3375,(R Z6574 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4619,(R Z7811 u64 64),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5391 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),Z5960,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3719,Z6756,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4162,(R Z7061 u44 44),(R u65 Z64 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5125,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u72 Z2074 72),Z5521,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z2970 u60 60),(R Z6168 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z314,Z4333,(R Z7354 u98 98),Z314⟩,⟨Z1351,(R (R Z5227 u39 39) u103 103),Z1351,Z1351⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z5625 u39 39) u103 103),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6392,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z550,Z4507,(R (R Z7734 u44 44) u98 98),Z550⟩,⟨(R u29 Z1506 29),Z5330,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),Z5745,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,Z6606,Z3462,Z3462⟩⟩,⟨⟨Z906,Z4668,Z906,Z906⟩,⟨(R Z1814 u103 103),(R (R Z5423 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2687 49),(R Z6001 u44 44),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3773,(R Z6805 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4203,(R Z7144 u64 64),(R u65 Z115 65)⟩,⟨Z1139,Z5146,Z1139,Z1139⟩,⟨(R (R Z2157 u44 44) u46 46),Z5541,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2992,Z6210,Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4374,(R Z7394 u64 64),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1401,Z5249,Z1401,Z1401⟩,⟨(R u109 Z2356 109),Z5658,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3259,Z6434,Z3259,Z3259⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4534,(R Z7754 u98 98),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1553,Z5350,Z1553,Z1553⟩,⟨Z2522,(R (R Z5789 u39 39) u103 103),Z2522,Z2522⟩,⟨Z3546,(R Z6640 u44 44),Z3546,Z3546⟩⟩,⟨⟨Z934,Z5061,Z934,Z934⟩,⟨Z1849,Z5445,Z1849,Z1849⟩,⟨Z2769,Z6030,Z2769,Z2769⟩,⟨Z3854,Z6857,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4124,Z6946,(R u1 Z18 1)⟩,⟨Z986,Z5087,Z986,Z986⟩,⟨(R u109 Z1917 109),Z5474,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6084,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4254,(R (R Z7250 u44 44) u98 98),(R u1 Z195 1)⟩,⟨(R Z1198 u88 88),Z5192,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2214 u44 44),Z5580,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3043,Z6264,Z3043,Z3043⟩⟩,⟨⟨(R u12 Z470 12),Z4430,Z7540,(R u12 Z470 12)⟩,⟨(R (R u28 Z1435 28) u60 60),Z5284,(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u109 Z2412 109),Z5696,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3327,(R Z6554 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R Z747 u16 16),Z4588,(R Z7797 u44 44),(R Z747 u16 16)⟩,⟨Z1604,Z5375,Z1604,Z1604⟩,⟨(R u49 Z2586 49),(R (R Z5837 u39 39) u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3668,Z6692,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z35,Z4146,(R Z7009 u44 44),Z35⟩,⟨(R u28 (R u24 Z1006 24) 28),Z5106,(R u28 (R u24 Z1006 24) 28),(R u28 (R u24 Z1006 24) 28)⟩,⟨Z1974,Z5502,Z1974,Z1974⟩,⟨(R u113 Z2921 113),Z6136,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4296,(R Z7291 u64 64),(R u72 Z284 72)⟩,⟨(R u93 Z1287 93),Z5211,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u124 Z2271 124),Z5606,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z6362 u98 98),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4463,(R (R Z7596 u64 64) u98 98),(R Z509 u76 76)⟩,⟨(R u93 Z1493 93),Z5316,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2477 80),Z5724,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3385,Z6582,Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4627 u39 39) u103 103),(R Z7824 u44 44),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5401,Z1735,Z1735⟩,⟨Z2628,Z5968,Z2628,Z2628⟩,⟨Z3737,(R Z6763 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4170,Z7086,(R Z87 u98 98)⟩,⟨(R u93 Z1076 93),Z5129,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2090 45),Z5525,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2976 124),Z6178,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4339 u39 39) u103 103),(R Z7363 u44 44),(R (R Z325 u8 8) u39 39)⟩,⟨(R Z1356 u92 92),Z5233,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z5631 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3206,(R Z6410 u98 98),Z3206,Z3206⟩⟩,⟨⟨Z556,Z4512,(R (R Z7740 u64 64) u98 98),Z556⟩,⟨(R u29 Z1510 29),Z5334,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2509 113),Z5756,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3488,Z6614,Z3488,Z3488⟩⟩,⟨⟨Z921,Z4676,Z921,Z921⟩,⟨Z1819,Z5430,Z1819,Z1819⟩,⟨(R u113 Z2719 113),Z6006,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3799,(R Z6817 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4211,(R (R Z7157 u44 44) u64 64),(R u65 Z125 65)⟩,⟨(R Z1144 u88 88),Z5151,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2174,Z5549,Z2174,Z2174⟩,⟨Z3018,Z6218,Z3018,Z3018⟩⟩,⟨⟨(R u72 Z392 72),Z4381,(R Z7494 u44 44),(R u72 Z392 72)⟩,⟨(R Z1407 u92 92),Z5256,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2360 109),Z5666,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3291 124),Z6442,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4548,(R (R Z7765 u64 64) u98 98),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),Z5354,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2528 49),(R (R Z5795 u39 39) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3591,(R (R Z6650 u44 44) u64 64),Z3591,Z3591⟩⟩,⟨⟨Z959,Z5067,Z959,Z959⟩,⟨Z1853,Z5449,Z1853,Z1853⟩,⟨Z2779,Z6038,Z2779,Z2779⟩,⟨Z3861,(R Z6863 u44 44),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4130,Z6953,(R u65 Z22 65)⟩,⟨(R u28 Z991 28),Z5091,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1934,Z5480,Z1934,Z1934⟩,⟨(R u56 Z2843 56),Z6092,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z247,Z4262,Z7257,Z247⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5196,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2224,Z5589,Z2224,Z2224⟩,⟨(R u124 Z3080 124),Z6272,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z476,Z4436,(R Z7545 u64 64),Z476⟩,⟨(R u29 Z1475 29),(R (R Z5290 u39 39) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2433 u103 103),Z5707,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3337,(R Z6562 u98 98),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z757 80),Z4595,(R Z7801 u44 44),(R u80 Z757 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5381,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2590 49),Z5855,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3677,(R Z6700 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4150,(R Z7016 u44 44),(R u1 Z40 1)⟩,⟨Z1018,Z5113,Z1018,Z1018⟩,⟨Z2041,Z5511,Z2041,Z2041⟩,⟨(R u113 Z2934 113),Z6146,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z288 72),Z4314,Z7312,(R u72 Z288 72)⟩,⟨Z1307,Z5216,Z1307,Z1307⟩,⟨Z2279,Z5612,Z2279,Z2279⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6376 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z513 12),Z4468,(R Z7605 u44 44),(R u12 Z513 12)⟩,⟨(R u93 Z1497 93),Z5320,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2481 80),(R (R Z5730 u39 39) u103 103),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3434,Z6590,Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4643 u39 39) u103 103),(R (R Z7832 u44 44) u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1788 u39 39),Z5410,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2663 124),Z5980,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3758,Z6773,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4184,Z7091,(R u1 Z91 1)⟩,⟨Z1091,Z5136,Z1091,Z1091⟩,⟨(R u109 Z2121 109),Z5531,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2984 124),(R Z6193 u98 98),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4349,(R Z7376 u64 64),(R u72 Z332 72)⟩,⟨Z1360,Z5238,Z1360,Z1360⟩,⟨(R u109 Z2320 109),Z5642,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,Z6418,Z3211,Z3211⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4522 u39 39) u103 103),(R Z7746 u98 98),(R Z560 u76 76)⟩,⟨(R u93 Z1530 93),Z5340,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2513 113),(R (R Z5767 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3495,Z6622,Z3495,Z3495⟩⟩,⟨⟨Z925,Z4702,Z925,Z925⟩,⟨Z1825,Z5434,Z1825,Z1825⟩,⟨(R u56 Z2736 56),Z6014,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3830,(R Z6842 u98 98),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4219,(R Z7178 u98 98),(R u65 Z129 65)⟩,⟨Z1148,Z5158,Z1148,Z1148⟩,⟨(R Z2184 u98 98),Z5558,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3025,Z6226,Z3025,Z3025⟩⟩,⟨⟨Z406,Z4386,(R Z7522 u98 98),Z406⟩,⟨(R Z1411 u92 92),Z5261,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2364 109),Z5673,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3297 124),(R Z6533 u98 98),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z671,Z4553,(R Z7775 u64 64),Z671⟩,⟨(R u29 Z1568 29),Z5358,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),Z5801,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3633,Z6658,Z3633,Z3633⟩⟩,⟨⟨Z968,Z5073,Z968,Z968⟩,⟨Z1863,Z5455,Z1863,Z1863⟩,⟨(R Z2783 u120 120),Z6050,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3874,(R Z6867 u44 44),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4135,(R Z6993 u98 98),(R u65 Z26 65)⟩,⟨(R u28 Z997 28),Z5096,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1943,(R (R Z5487 u39 39) u103 103),Z1943,Z1943⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6106,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z267,Z4277,(R Z7265 u44 44),Z267⟩,⟨(R u24 Z1212 24),(R (R Z5200 u39 39) u103 103),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2236,Z5596,Z2236,Z2236⟩,⟨(R u124 Z3086 124),Z6280,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z495,Z4442,Z7553,Z495⟩,⟨(R u93 Z1485 93),Z5298,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5712,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3357,(R (R Z6567 u64 64) u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u80 Z807 80),Z4602,Z7806,(R u80 Z807 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5385,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),Z5875,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3712,Z6723,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4155,(R Z7030 u64 64),(R u1 Z44 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5118,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5515,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2963,Z6156,Z2963,Z2963⟩⟩,⟨⟨Z292,Z4322,(R Z7319 u64 64),Z292⟩,⟨Z1327,Z5222,Z1327,Z1327⟩,⟨(R Z2290 u76 76),Z5619,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6380,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z524,(R (R Z4481 u39 39) u103 103),(R (R Z7617 u44 44) u64 64),Z524⟩,⟨(R u29 Z1502 29),Z5326,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2493 49),Z5736,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3455,(R Z6598 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z883,Z4651,Z883,Z883⟩,⟨Z1800,Z5419,Z1800,Z1800⟩,⟨(R u124 Z2674 124),Z5994,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3762,Z6798,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4192,(R (R Z7130 u44 44) u98 98),(R u1 Z101 1)⟩,⟨(R u24 Z1111 24),(R (R Z5140 u39 39) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2136,Z5535,Z2136,Z2136⟩,⟨(R u124 Z2988 124),Z6202,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4367,(R (R Z7382 u44 44) u64 64),(R Z352 u103 103)⟩,⟨(R u28 Z1370 28),Z5245,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2324 109),Z5653,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3237,Z6426,Z3237,Z3237⟩⟩,⟨⟨(R u12 Z567 12),Z4528,(R (R Z7750 u44 44) u98 98),(R u12 Z567 12)⟩,⟨(R u93 Z1534 93),(R (R Z5344 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2517 113),Z5774,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3501,(R Z6632 u44 44),Z3501,Z3501⟩⟩,⟨⟨Z930,Z5057,Z930,Z930⟩,⟨Z1834,Z5438,Z1834,Z1834⟩,⟨(R u56 Z2750 56),Z6022,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3848,(R Z6849 u44 44),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4227,(R Z7187 u64 64),(R u12 Z161 12)⟩,⟨(R u24 Z1156 24),(R (R Z5166 u39 39) u103 103),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R Z2188 u98 98),(R (R Z5564 u39 39) u103 103),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u124 Z3030 124),Z6242,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4392 u39 39) u103 103),(R Z7529 u98 98),(R u65 Z441 65)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5267,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u45 Z2383 45),(R (R Z5681 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3314 u120 120),(R Z6540 u98 98),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4564,(R Z7779 u44 44),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1582 93),Z5364,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2553 113),Z5810,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3642,Z6666,Z3642,Z3642⟩⟩,⟨⟨Z972,Z5077,Z972,Z972⟩,⟨(R Z1867 u98 98),Z5459,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2787,Z6066,Z2787,Z2787⟩,⟨Z3879,(R Z6873 u64 64),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3942 u39 39) u103 103),Z6918,(R u1 Z8 1)⟩,⟨Z983,Z5082,Z983,Z983⟩,⟨(R Z1894 u39 39),Z5467,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6078,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z180 72),Z4248,Z7210,(R u72 Z180 72)⟩,⟨(R Z1195 u88 88),Z5181,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2210 u44 44),Z5575,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3035 124),Z6258,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u12 Z460 12),Z4422,Z7534,(R u12 Z460 12)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5279,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u45 Z2398 45),Z5688,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3321,(R Z6548 u98 98),Z3321,Z3321⟩⟩,⟨⟨Z724,Z4582,(R Z7786 u64 64),Z724⟩,⟨(R u93 Z1593 93),Z5372,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2577 49),(R (R Z5827 u39 39) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3651,Z6680,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4142,Z7003,(R u65 Z31 65)⟩,⟨(R u24 Z1002 24),Z5103,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1971 u98 98),Z5497,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6130 u98 98),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z281,Z4292,(R Z7282 u64 64),Z281⟩,⟨Z1278,Z5208,Z1278,Z1278⟩,⟨Z2241,Z5601,Z2241,Z2241⟩,⟨(R u124 Z3099 124),(R Z6292 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4450,(R Z7563 u64 64),(R Z506 u76 76)⟩,⟨(R u93 Z1490 93),Z5312,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2471 80),Z5719,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3378,(R Z6576 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u80 Z819 80),Z4620,(R Z7818 u44 44),(R u80 Z819 80)⟩,⟨Z1723,(R (R Z5392 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2615 113),Z5962,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3724,(R Z6757 u44 44),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4164,Z7064,(R u65 Z66 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5126,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5522,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2972 u60 60),Z6170,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z321 u8 8),Z4334,(R (R Z7355 u44 44) u98 98),(R Z321 u8 8)⟩,⟨Z1353,Z5228,Z1353,Z1353⟩,⟨(R u109 Z2313 109),(R (R Z5626 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6396,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z551,Z4508,(R Z7735 u98 98),Z551⟩,⟨(R u29 Z1507 29),Z5331,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),Z5746,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3463,Z6608,Z3463,Z3463⟩⟩,⟨⟨Z907,Z4671,Z907,Z907⟩,⟨Z1815,Z5425,Z1815,Z1815⟩,⟨(R u113 Z2708 113),(R Z6002 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3774,(R Z6811 u44 44),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4204,(R Z7145 u44 44),(R u65 Z116 65)⟩,⟨Z1140,Z5147,Z1140,Z1140⟩,⟨(R (R Z2158 u44 44) u46 46),Z5542,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2997,Z6212,Z2997,Z2997⟩⟩,⟨⟨(R u72 Z386 72),Z4376,(R Z7491 u98 98),(R u72 Z386 72)⟩,⟨Z1403,(R (R Z5250 u39 39) u103 103),Z1403,Z1403⟩,⟨(R u109 Z2357 109),Z5661,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3260,Z6436,Z3260,Z3260⟩⟩,⟨⟨Z618,Z4536,(R Z7757 u98 98),Z618⟩,⟨(R u29 Z1554 29),Z5351,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),(R (R Z5790 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3555,(R Z6644 u44 44),Z3555,Z3555⟩⟩,⟨⟨Z936,Z5062,Z936,Z936⟩,⟨Z1850,(R (R Z5446 u39 39) u103 103),Z1850,Z1850⟩,⟨Z2770,Z6032,Z2770,Z2770⟩,⟨Z3855,Z6858,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4126,Z6950,(R u65 Z19 65)⟩,⟨Z988,Z5088,Z988,Z988⟩,⟨(R Z1920 u103 103),Z5475,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6086,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4256,(R Z7251 u98 98),(R u1 Z207 1)⟩,⟨(R Z1199 u88 88),Z5193,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2219,Z5586,Z2219,Z2219⟩,⟨Z3044,(R Z6266 u44 44),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z471 12),Z4432,Z7542,(R u12 Z471 12)⟩,⟨(R u29 Z1468 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2420 109),Z5697,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3328,(R Z6556 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4590 u39 39) u103 103),(R Z7798 u44 44),(R Z748 u16 16)⟩,⟨Z1606,Z5376,Z1606,Z1606⟩,⟨(R u49 Z2587 49),Z5841,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3671,Z6694,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4147,Z7010,(R u1 Z36 1)⟩,⟨(R u28 (R u24 Z1007 24) 28),(R (R Z5107 u39 39) u103 103),(R u28 (R u24 Z1007 24) 28),(R u28 (R u24 Z1007 24) 28)⟩,⟨(R Z1975 u98 98),Z5508,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2927 113),Z6138,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4306,Z7307,(R u72 Z285 72)⟩,⟨(R u93 Z1292 93),Z5213,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2273,Z5607,Z2273,Z2273⟩,⟨(R u124 (R Z3103 u92 92) 124),Z6366,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z510,Z4464,(R Z7598 u44 44),Z510⟩,⟨(R u93 Z1494 93),Z5317,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2478,(R (R Z5725 u39 39) u103 103),Z2478,Z2478⟩,⟨Z3430,Z6584,Z3430,Z3430⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4628 u39 39) u103 103),(R (R Z7826 u44 44) u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z5403,Z1736,Z1736⟩,⟨(R u56 Z2647 56),Z5974,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3739,(R Z6769 u98 98),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,Z4171,Z7087,Z88⟩,⟨(R u93 Z1077 93),(R (R Z5130 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2110 109),Z5526,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2978,Z6180,Z2978,Z2978⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4340 u39 39) u103 103),(R Z7369 u64 64),(R u72 Z328 72)⟩,⟨(R Z1357 u92 92),Z5234,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2317 109),Z5633,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3207,(R Z6412 u98 98),Z3207,Z3207⟩⟩,⟨⟨Z557,Z4514,(R (R Z7741 u44 44) u98 98),Z557⟩,⟨(R u93 Z1527 93),Z5335,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),(R (R Z5762 u39 39) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3489,Z6616,Z3489,Z3489⟩⟩,⟨⟨Z922,Z4688,Z922,Z922⟩,⟨Z1821,Z5431,Z1821,Z1821⟩,⟨(R u113 Z2720 113),Z6008,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3800,(R Z6839 u98 98),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4212,(R Z7162 u64 64),(R u65 Z126 65)⟩,⟨(R Z1145 u88 88),Z5152,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2175,(R (R Z5551 u39 39) u103 103),Z2175,Z2175⟩,⟨(R Z3020 u60 60),Z6220,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4382,Z7495,(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1408 u92 92),Z5257,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2361 109),Z5667,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3293,Z6444,Z3293,Z3293⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4550,(R Z7769 u44 44),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z5355 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),Z5796,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3613,(R (R Z6652 u44 44) u64 64),Z3613,Z3613⟩⟩,⟨⟨Z960,Z5068,Z960,Z960⟩,⟨Z1854,Z5452,Z1854,Z1854⟩,⟨Z2780,Z6040,Z2780,Z2780⟩,⟨Z3866,(R Z6864 u44 44),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4131,Z6954,(R u65 Z23 65)⟩,⟨(R u28 (R u24 Z994 24) 28),Z5093,(R u28 (R u24 Z994 24) 28),(R u28 (R u24 Z994 24) 28)⟩,⟨Z1936,(R (R Z5482 u39 39) u103 103),Z1936,Z1936⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6098 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z255,Z4265,(R Z7258 u44 44),Z255⟩,⟨(R u24 Z1206 24),Z5197,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2225,(R (R Z5590 u39 39) u103 103),Z2225,Z2225⟩,⟨(R u124 Z3081 124),Z6274,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z478,(R (R Z4438 u39 39) u103 103),(R Z7546 u44 44),Z478⟩,⟨(R u29 Z1476 29),(R (R Z5291 u39 39) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2435,Z5708,Z2435,Z2435⟩,⟨Z3341,(R Z6564 u98 98),Z3341,Z3341⟩⟩,⟨⟨Z776,Z4596,(R (R Z7802 u44 44) u64 64),Z776⟩,⟨Z1659,(R (R Z5382 u39 39) u103 103),Z1659,Z1659⟩,⟨(R u49 Z2591 49),Z5856,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3689,Z6704,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4151,(R Z7017 u44 44),(R u1 Z41 1)⟩,⟨Z1019,Z5114,Z1019,Z1019⟩,⟨(R u56 Z2042 56),Z5512,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2942,Z6148,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z289 72),Z4316,(R Z7313 u44 44),(R u72 Z289 72)⟩,⟨(R u28 Z1321 28),Z5217,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u124 Z2280 124),Z5615,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6377,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z518 12),Z4470,Z7607,(R u12 Z518 12)⟩,⟨(R u93 Z1498 93),Z5321,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2482,(R (R Z5731 u39 39) u103 103),Z2482,Z2482⟩,⟨Z3451,Z6592,Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4644 u39 39) u103 103),(R Z7836 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,Z5411,Z1789,Z1789⟩,⟨Z2664,(R Z5989 u98 98),Z2664,Z2664⟩,⟨Z3759,Z6774,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4187,(R Z7094 u64 64),(R u1 Z92 1)⟩,⟨Z1095,Z5137,Z1095,Z1095⟩,⟨(R u109 Z2122 109),Z5532,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2985 124),(R Z6194 u98 98),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u72 Z334 72),Z4350,(R Z7377 u44 44),(R u72 Z334 72)⟩,⟨(R u28 Z1365 28),(R (R Z5239 u39 39) u103 103),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u109 Z2321 109),Z5645,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3232 u64 64),Z6420,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4523 u39 39) u103 103),(R (R Z7747 u64 64) u98 98),(R Z561 u76 76)⟩,⟨(R u93 Z1531 93),Z5341,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),Z5768,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3496,(R Z6626 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z926,Z4707,Z926,Z926⟩,⟨Z1828,(R (R Z5435 u39 39) u103 103),Z1828,Z1828⟩,⟨Z2742,Z6016,Z2742,Z2742⟩,⟨Z3842,(R Z6846 u98 98),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4220,Z7180,(R u65 Z130 65)⟩,⟨(R u24 Z1151 24),Z5159,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2185,(R (R Z5559 u39 39) u103 103),Z2185,Z2185⟩,⟨(R u124 Z3026 124),(R Z6230 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4388,(R Z7523 u98 98),(R u1 Z408 1)⟩,⟨Z1412,Z5262,Z1412,Z1412⟩,⟨(R u109 Z2365 109),Z5674,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3302 124),(R Z6534 u98 98),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z688,Z4556,(R Z7776 u44 44),Z688⟩,⟨(R u29 Z1569 29),Z5361,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2549 113),Z5805,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3635,Z6660,Z3635,Z3635⟩⟩,⟨⟨Z969,Z5074,Z969,Z969⟩,⟨Z1864,(R (R Z5456 u39 39) u103 103),Z1864,Z1864⟩,⟨(R Z2784 u120 120),Z6052,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3875,(R (R Z6868 u44 44) u64 64),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4136,(R (R Z6994 u44 44) u98 98),(R u65 Z27 65)⟩,⟨(R u28 Z998 28),Z5097,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R Z1945 u46 46),Z5488,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2852 56),Z6108,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z270 u8 8),Z4280,Z7266,(R Z270 u8 8)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5202,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2237,Z5597,Z2237,Z2237⟩,⟨(R u124 Z3089 124),Z6284,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z502,Z4444,Z7554,Z502⟩,⟨(R u93 Z1486 93),Z5301,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5715,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3359,(R (R Z6568 u64 64) u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4604,(R Z7807 u64 64),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5388,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),Z5954,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3715,(R Z6741 u44 44),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4156,Z7039,(R u1 Z45 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5119 u39 39) u103 103),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2067,Z5516,Z2067,Z2067⟩,⟨Z2965,Z6158,Z2965,Z2965⟩⟩,⟨⟨Z293,Z4326,(R Z7325 u44 44),Z293⟩,⟨Z1341,Z5223,Z1341,Z1341⟩,⟨(R u45 Z2302 45),Z5620,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3158,Z6382,Z3158,Z3158⟩⟩,⟨⟨Z525,(R (R Z4483 u39 39) u103 103),(R Z7622 u64 64),Z525⟩,⟨(R u29 Z1503 29),Z5327,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2494 49),Z5737,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3456,(R Z6600 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z894,Z4654,Z894,Z894⟩,⟨Z1811,Z5420,Z1811,Z1811⟩,⟨(R Z2677 u120 120),Z5996,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3763,(R Z6799 u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4196,(R (R Z7136 u64 64) u98 98),(R u1 Z102 1)⟩,⟨Z1114,Z5141,Z1114,Z1114⟩,⟨Z2144,Z5536,Z2144,Z2144⟩,⟨Z2989,Z6204,Z2989,Z2989⟩⟩,⟨⟨(R u72 Z380 72),Z4368,Z7384,(R u72 Z380 72)⟩,⟨Z1376,Z5246,Z1376,Z1376⟩,⟨(R u109 Z2325 109),Z5654,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3242,Z6428,Z3242,Z3242⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4530,(R (R Z7751 u44 44) u98 98),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1535 93),Z5345,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2518 113),Z5778,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3503,(R Z6634 u44 44),Z3503,Z3503⟩⟩,⟨⟨Z931,Z5058,Z931,Z931⟩,⟨Z1837,Z5441,Z1837,Z1837⟩,⟨Z2751,Z6024,Z2751,Z2751⟩,⟨Z3849,Z6850,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4231,Z7206,(R Z164 u8 8)⟩,⟨(R u24 Z1158 24),(R (R Z5167 u39 39) u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2189,(R (R Z5565 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u124 Z3031 124),Z6244,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4404,(R (R Z7530 u64 64) u98 98),(R u65 Z446 65)⟩,⟨(R u28 Z1418 28),(R (R Z5269 u39 39) u103 103),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u45 Z2385 45),(R (R Z5682 u39 39) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3317,(R (R Z6541 u44 44) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4565,(R Z7780 u44 44),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1583 93),(R (R Z5365 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2555 113),Z5816,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3644,Z6668,Z3644,Z3644⟩⟩,⟨⟨Z979,Z5078,Z979,Z979⟩,⟨(R Z1868 u98 98),Z5462,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u56 Z2789 56),Z6068,(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3880,(R Z6877 u64 64),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4122,(R Z6925 u44 44),(R u1 Z11 1)⟩,⟨Z984,Z5083,Z984,Z984⟩,⟨(R u109 Z1905 109),Z5468,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2835 u120 120),Z6080,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u72 Z186 72),Z4251,(R Z7248 u98 98),(R u72 Z186 72)⟩,⟨(R Z1196 u88 88),Z5182,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2211 u44 44),Z5576,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3037,Z6260,Z3037,Z3037⟩⟩,⟨⟨Z465,Z4426,(R Z7538 u64 64),Z465⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5280,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2409 109),Z5691,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3325,(R Z6550 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R Z745 u16 16),Z4584,(R Z7790 u64 64),(R Z745 u16 16)⟩,⟨(R u93 Z1594 93),Z5373,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2578 49),(R (R Z5830 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3656,(R Z6688 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4143,Z7004,(R u65 Z32 65)⟩,⟨(R u28 Z1003 28),Z5104,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z1972 u98 98),Z5498,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2893,(R Z6132 u98 98),Z2893,Z2893⟩⟩,⟨⟨Z282,Z4293,Z7284,Z282⟩,⟨(R u93 Z1281 93),Z5209,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2269,Z5602,Z2269,Z2269⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6350,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4452,(R Z7588 u98 98),(R Z507 u76 76)⟩,⟨(R u93 Z1491 93),Z5313,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2474 80),Z5720,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3382,Z6578,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4623 u39 39) u103 103),(R Z7819 u44 44),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1730,(R (R Z5395 u39 39) u103 103),Z1730,Z1730⟩,⟨(R u113 Z2616 113),Z5964,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3733,Z6758,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4167,Z7082,(R u65 Z67 65)⟩,⟨Z1042,Z5127,Z1042,Z1042⟩,⟨Z2083,Z5523,Z2083,Z2083⟩,⟨(R u124 Z2973 124),Z6171,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4336,(R Z7356 u98 98),(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1354 u92 92),Z5229,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2314 109),(R (R Z5627 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3195,(R Z6398 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z554,Z4510,(R Z7736 u98 98),Z554⟩,⟨(R u29 Z1508 29),(R (R Z5332 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),Z5752,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,Z6610,Z3465,Z3465⟩⟩,⟨⟨Z908,Z4672,Z908,Z908⟩,⟨(R Z1817 u103 103),Z5426,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2713 113),(R Z6003 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3793,Z6812,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4207,Z7148,(R u65 Z117 65)⟩,⟨(R Z1142 u88 88),Z5148,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5543 u39 39) u103 103),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2999,Z6214,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4378,Z7492,(R u80 (R u72 Z388 72) 80)⟩,⟨Z1404,Z5252,Z1404,Z1404⟩,⟨(R u109 Z2358 109),Z5662,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3261,Z6438,Z3261,Z3261⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4546,(R (R Z7758 u64 64) u98 98),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),Z5352,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),(R (R Z5791 u39 39) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3585,(R Z6646 u44 44),Z3585,Z3585⟩⟩,⟨⟨Z957,Z5064,Z957,Z957⟩,⟨Z1851,Z5447,Z1851,Z1851⟩,⟨Z2777,Z6034,Z2777,Z2777⟩,⟨Z3856,Z6861,Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4127,Z6951,(R u65 Z20 65)⟩,⟨Z989,Z5089,Z989,Z989⟩,⟨Z1924,Z5476,Z1924,Z1924⟩,⟨(R Z2839 u103 103),Z6088,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z221 65),Z4257,(R Z7255 u98 98),(R u65 Z221 65)⟩,⟨Z1200,Z5194,Z1200,Z1200⟩,⟨Z2222,Z5587,Z2222,Z2222⟩,⟨Z3051,(R Z6268 u44 44),Z3051,Z3051⟩⟩,⟨⟨(R u12 Z472 12),Z4434,Z7543,(R u12 Z472 12)⟩,⟨(R u29 Z1471 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2421 109),Z5700,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3331,(R Z6558 u98 98),Z3331,Z3331⟩⟩,⟨⟨Z750,(R (R Z4591 u39 39) u103 103),(R Z7799 u44 44),Z750⟩,⟨(R u80 Z1642 80),Z5377,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2588 49),Z5846,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3672,Z6696,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4148,Z7011,(R u1 Z38 1)⟩,⟨(R u24 Z1008 24),Z5109,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1976 u98 98),Z5509,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2928 113),Z6140,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4310,(R Z7310 u98 98),(R u72 Z286 72)⟩,⟨(R u93 Z1293 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u124 Z2274 124),Z5608,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z6368,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R Z511 u76 76),Z4466,Z7599,(R Z511 u76 76)⟩,⟨(R u93 Z1495 93),Z5318,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2479 80),(R (R Z5726 u39 39) u103 103),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3432,Z6586,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4631 u39 39) u103 103),(R (R Z7829 u44 44) u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,Z5406,Z1737,Z1737⟩,⟨(R Z2652 u60 60),Z5976,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3741,Z6771,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4182,(R Z7088 u44 44),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),Z5132,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2115 109),Z5527,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2979,Z6182,Z2979,Z2979⟩⟩,⟨⟨(R u72 Z329 72),Z4344,(R Z7370 u44 44),(R u72 Z329 72)⟩,⟨Z1358,Z5235,Z1358,Z1358⟩,⟨(R u109 Z2318 109),Z5638,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3208,Z6414,Z3208,Z3208⟩⟩,⟨⟨Z558,Z4518,(R Z7742 u98 98),Z558⟩,⟨(R u93 Z1528 93),Z5338,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),(R (R Z5763 u39 39) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3491,Z6618,Z3491,Z3491⟩⟩,⟨⟨Z923,Z4691,Z923,Z923⟩,⟨Z1822,Z5432,Z1822,Z1822⟩,⟨Z2731,Z6010,Z2731,Z2731⟩,⟨Z3823,(R Z6840 u98 98),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4215,(R Z7169 u64 64),(R u65 Z127 65)⟩,⟨Z1146,Z5156,Z1146,Z1146⟩,⟨Z2178,Z5553,Z2178,Z2178⟩,⟨(R Z3021 u60 60),Z6222,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4383,Z7496,(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1409 u92 92),Z5259,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2362 109),Z5671,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3294,(R Z6446 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4551,Z7770,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),Z5356,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),Z5797,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3620,Z6654,Z3620,Z3620⟩⟩,⟨⟨Z962,Z5071,Z962,Z962⟩,⟨Z1861,Z5453,Z1861,Z1861⟩,⟨(R Z2781 u120 120),Z6046,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3868,(R Z6865 u44 44),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4132,Z6957,(R u65 Z24 65)⟩,⟨(R u24 Z995 24),(R (R Z5094 u39 39) u103 103),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1937,(R (R Z5483 u39 39) u103 103),Z1937,Z1937⟩,⟨(R u56 Z2846 56),(R Z6100 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z264,Z4266,Z7259,Z264⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5198,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2230,Z5592,Z2230,Z2230⟩,⟨(R u124 Z3083 124),Z6276,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z491,(R (R Z4439 u39 39) u103 103),(R Z7547 u44 44),Z491⟩,⟨(R u29 Z1483 29),Z5296,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z5709 u39 39) u103 103),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3351,(R (R Z6565 u64 64) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4599,Z7803,(R u80 (R u72 Z805 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5383,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),Z5862,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3708,(R Z6708 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4152,(R (R Z7021 u44 44) u64 64),(R u1 Z42 1)⟩,⟨Z1025,Z5115,Z1025,Z1025⟩,⟨(R u56 Z2044 56),(R (R Z5513 u39 39) u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2946,Z6150,Z2946,Z2946⟩⟩,⟨⟨Z290,Z4318,Z7314,Z290⟩,⟨(R u28 Z1322 28),Z5220,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u124 Z2282 124),(R (R Z5617 u39 39) u103 103),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6378,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z519 12),Z4472,Z7608,(R u12 Z519 12)⟩,⟨(R u93 Z1499 93),Z5322,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),Z5732,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3452,Z6594,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4647 u39 39) u103 103),(R Z7839 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1791 u39 39),Z5417,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 Z2668 124),(R Z5990 u98 98),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3760,(R Z6778 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4188,Z7099,(R u1 Z99 1)⟩,⟨(R u24 Z1107 24),Z5138,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z2128 109),Z5533,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2986 124),(R Z6196 u98 98),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z340,Z4352,(R Z7378 u44 44),Z340⟩,⟨(R u28 Z1368 28),Z5241,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2322 109),Z5646,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),(R Z6422 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4524 u39 39) u103 103),(R (R Z7748 u44 44) u98 98),(R Z562 u76 76)⟩,⟨(R u93 Z1532 93),Z5342,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2515 113),Z5769,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3498,(R Z6628 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z927,Z4731,Z927,Z927⟩,⟨Z1830,Z5436,Z1830,Z1830⟩,⟨(R u56 Z2748 56),Z6018,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3843,(R (R Z6847 u64 64) u98 98),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4223 u39 39) u103 103),(R Z7181 u44 44),Z139⟩,⟨(R u24 Z1154 24),Z5163,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2186 u98 98),(R (R Z5560 u39 39) u103 103),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u124 Z3028 124),(R Z6232 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4389 u39 39) u103 103),(R (R Z7524 u44 44) u98 98),(R u65 Z434 65)⟩,⟨(R u28 Z1414 28),Z5263,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2381,Z5678,Z2381,Z2381⟩,⟨(R u124 Z3303 124),(R Z6536 u98 98),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4559 u39 39) u103 103),(R Z7777 u44 44),(R Z692 u16 16)⟩,⟨(R u93 Z1580 93),Z5362,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),Z5806,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3639,Z6662,Z3639,Z3639⟩⟩,⟨⟨Z970,Z5075,Z970,Z970⟩,⟨(R Z1865 u98 98),Z5457,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2785,(R Z6062 u98 98),Z2785,Z2785⟩,⟨Z3876,Z6869,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4138,(R (R Z7000 u64 64) u98 98),(R u65 Z28 65)⟩,⟨Z999,Z5100,Z999,Z999⟩,⟨(R Z1948 u46 46),Z5489,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6114,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4282 u39 39) u103 103),Z7269,(R u72 Z275 72)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5203,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2238,Z5598,Z2238,Z2238⟩,⟨(R u124 Z3090 124),Z6286,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z503,Z4446,Z7555,Z503⟩,⟨(R u93 Z1487 93),Z5302,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5716,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3372,Z6570,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4615,Z7808,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5389,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),Z5956,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3716,(R Z6754 u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4159 u39 39) u103 103),Z7054,(R u65 Z62 65)⟩,⟨(R Z1038 u88 88),Z5121,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u72 Z2069 72),Z5519,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2968 u60 60),Z6164,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z298,Z4328,Z7328,Z298⟩,⟨Z1342,Z5224,Z1342,Z1342⟩,⟨(R u45 Z2303 45),Z5623,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6384,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4484 u39 39) u103 103),(R Z7629 u64 64),Z531⟩,⟨(R u29 Z1504 29),Z5328,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2497 49),Z5741,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3458,(R Z6602 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z904,Z4656,Z904,Z904⟩,⟨(R Z1812 u103 103),Z5421,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2681,Z5998,Z2681,Z2681⟩,⟨Z3765,Z6800,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4200,(R Z7138 u44 44),(R u1 Z103 1)⟩,⟨Z1127,Z5142,Z1127,Z1127⟩,⟨Z2146,Z5537,Z2146,Z2146⟩,⟨Z2990,(R Z6206 u44 44),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4370,(R Z7387 u64 64),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1380,Z5247,Z1380,Z1380⟩,⟨(R u109 Z2326 109),(R (R Z5655 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3246,Z6430,Z3246,Z3246⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4531,(R (R Z7752 u44 44) u98 98),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1536 93),Z5346,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2519 113),Z5781,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3505,(R Z6636 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z932,Z5059,Z932,Z932⟩,⟨(R Z1843 u44 44),Z5442,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2754,(R Z6026 u64 64),Z2754,Z2754⟩,⟨Z3850,(R Z6855 u64 64),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4235,Z7207,(R u72 Z173 72)⟩,⟨Z1167,(R (R Z5170 u39 39) u103 103),Z1167,Z1167⟩,⟨Z2203,Z5567,Z2203,Z2203⟩,⟨(R u124 Z3032 124),(R Z6253 u98 98),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4416,Z7531,(R u65 Z447 65)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5272,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u45 Z2386 45),(R (R Z5685 u39 39) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3318,(R (R Z6542 u44 44) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z708 80),Z4568,(R (R Z7781 u44 44) u64 64),(R u80 Z708 80)⟩,⟨(R u93 Z1590 93),Z5367,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2557 113),(R (R Z5822 u39 39) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3645,(R Z6672 u64 64),Z3645,Z3645⟩⟩,⟨⟨Z980,Z5079,Z980,Z980⟩,⟨Z1869,Z5463,Z1869,Z1869⟩,⟨(R u56 Z2796 56),Z6070,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3881,(R Z6880 u64 64),Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38935 ok38935)
