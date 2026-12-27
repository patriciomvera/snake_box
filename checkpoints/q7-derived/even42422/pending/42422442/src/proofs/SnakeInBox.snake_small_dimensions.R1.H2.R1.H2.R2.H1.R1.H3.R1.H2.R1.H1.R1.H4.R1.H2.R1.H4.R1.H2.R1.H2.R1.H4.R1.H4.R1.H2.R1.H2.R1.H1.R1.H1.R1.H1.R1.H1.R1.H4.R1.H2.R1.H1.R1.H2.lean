import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s36994 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 1062963870799069198) (lf 57349)) (node (lf 10478164998020038606868) (lf 7822122127965194256400) (lf 1062968273274765400) (lf 10478164998020038606868)) (node (lf 1441187618913452080) (lf 954857684640301100) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990885) (lf 140754334023716) (lf 1990885) (lf 1990885))) (node (node (lf 40133852209159) (lf 878296495001272336) (lf 134151425392676) (lf 40133852209159)) (node (lf 15637717129) (lf 8264852997332330070040) (lf 15637717129) (lf 15637717129)) (node (lf 119311039013061) (lf 1135007169977696310) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943819) (lf 138002669551686) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671497359) (lf 86866653634590) (lf 134156257230956) (lf 10671497359)) (node (lf 31339638464533) (lf 86871887822876) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530389) (lf 85221278351368) (lf 119311307530389) (lf 119311307530389)) (node (lf 135805928259766) (lf 9076473698983914684424) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 7822230220957885309074) (lf 1135012667535679552) (lf 1153029269094957112) (lf 7822230220957885309074)) (node (lf 12953526425) (lf 7822230222052832739358) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 114359612375060) (lf 2056415) (lf 2056415)) (node (lf 3473693) (lf 9076842994153359736840) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3440993) (lf 135249863294996) (lf 1597587)) (node (lf 855771350710796430) (lf 9297933711458680799248) (lf 140753998839926) (lf 855771350710796430)) (node (lf 1663171) (lf 9298167914032467279916) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1107976778201088038) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370117) (lf 878296495538143256) (lf 15570108464) (lf 110511187370117)) (node (lf 59926672416811) (lf 810731501045317656) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663051) (lf 9298113881832055013440) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598572) (lf 138004548681836) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 79724123619464) (lf 864785690951942188) (lf 8781623046772594769956) (lf 79724123619464)) (node (lf 134702859460757) (lf 7084369465202851627036) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002017000365523092) (lf 698139315498287116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445872513899808129212) (lf 7305649318299359805448) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100615985504407) (lf 123158389325900) (lf 9076689904751377694788) (lf 100615985504407)) (node (lf 2056383) (lf 105563719991326) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 140754333909014) (lf 8389369933) (lf 8389369933)) (node (lf 3227943) (lf 107761535320076) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3375473) (lf 13959872534) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 109960827043856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 109963242962996) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 130852286480432) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143932939) (lf 734173611149213724) (lf 13960249412) (lf 42333143932939)) (node (lf 1062944631225090188) (lf 8265006119719660945432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197556239) (lf 116554004594764) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443662547) (lf 1130533264412213352) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 98961147322420) (lf 1153052357631524902) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 109961632350236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 1130533258238197772) (lf 53332287348821) (lf 53332287348821)) (node (lf 3219847) (lf 140746615554056) (lf 3219847) (lf 3219847))) (node (node (lf 48932092846103) (lf 14227767363) (lf 9076843027138708570180) (lf 48932092846103)) (node (lf 4094009373) (lf 1008893184392740894) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 1704091) (lf 6376054815) (lf 6376054815)) (node (lf 3375425) (lf 114358604922892) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617434119) (lf 3359103) (lf 936857584211116054) (lf 2617434119)) (node (lf 1499303) (lf 7084252369413516525592) (lf 1499303) (lf 1499303)) (node (lf 57729259986953) (lf 864791189785149494) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1130512371275055172) (lf 15638257831) (lf 15638257831))) (node (node (lf 774698310208405636) (lf 1008913529384468508) (lf 14497218648) (lf 774698310208405636)) (node (lf 4362477613) (lf 9298113859841822457880) (lf 4362477613) (lf 4362477613)) (node (lf 16309199059) (lf 1135023662652112980) (lf 16309199059) (lf 16309199059)) (node (lf 139104664330421) (lf 630578717843881992) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108257235091) (lf 1008913531129298998) (lf 127557308317744) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 1134992876326535196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866671256) (lf 828747553117241358) (lf 123159866671256) (lf 123159866671256)) (node (lf 3326217) (lf 9076689871766028861448) (lf 3326217) (lf 3326217))) (node (node (lf 828746454143238280) (lf 6641512492847125954576) (lf 8781623065464292442182) (lf 828746454143238280)) (node (lf 532543) (lf 819749695416352812) (lf 532543) (lf 532543)) (node (lf 123709890961617) (lf 2097179) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375433) (lf 1107999866938638348) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 6789077440436839301140) (lf 1138821)) (node (lf 846763051944411276) (lf 6641539514444890226704) (lf 140751985573976) (lf 846763051944411276)) (node (lf 1153027620231151800) (lf 1135001672419475500) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1130511269750145062) (lf 1990887) (lf 1990887))) (node (node (lf 9740205138888510980100) (lf 107212048007184) (lf 101166210285606) (lf 9740205138888510980100)) (node (lf 127554490237064) (lf 6715389545532692463640) (lf 127554490237064) (lf 127554490237064)) (node (lf 119310502109321) (lf 105558351380544) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742797) (lf 1130531063107223622) (lf 7315742797) (lf 7315742797))) (node (node (lf 1187857) (lf 107212987613214) (lf 17181818990) (lf 1187857)) (node (lf 93089501971846011145191444) (lf 774704902915325980) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007239381) (lf 1130512367248523272) (lf 134705007239381) (lf 134705007239381)) (node (lf 2072701) (lf 101164197019656) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 109964249645128) (lf 972891881070067768) (lf 1237015)) (node (lf 516147) (lf 7084369466302363254814) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 10403102742) (lf 1728667) (lf 1728667)) (node (lf 3408159) (lf 1153052355618258952) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 7969822183543728963604) (lf 1409359877)) (node (lf 1335331) (lf 810727102998806544) (lf 9003074076237361938520) (lf 1335331)) (node (lf 55531042086981) (lf 7822239241346715402292) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 107762541953072) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490069641) (lf 819738699561877528) (lf 16509747248) (lf 13490069641)) (node (lf 59926672416805) (lf 7084369463003828371480) (lf 59926672416805) (lf 59926672416805)) (node (lf 128656485138570) (lf 123158187999296) (lf 128656485138570) (lf 128656485138570)) (node (lf 909391) (lf 138005085552756) (lf 909391) (lf 909391))) (node (node (lf 114358941237384) (lf 954857684640227372) (lf 140748628820006) (lf 114358941237384)) (node (lf 9002857885867424759956) (lf 819740899860201500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 738675560435449868) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014103650366) (lf 936839991085285384) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 6715326495144419672198) (lf 138546787221571) (lf 1062963874422947908) (lf 6715326495144419672198)) (node (lf 1400987) (lf 900806792664645662) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 16845684774) (lf 16980386013) (lf 16980386013)) (node (lf 3178801) (lf 129751768203276) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3277173) (lf 130851950936086) (lf 11074183301)) (node (lf 11611185285) (lf 1134986279256686608) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821732469624815622) (lf 954862082686828596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 17181925424) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143932933) (lf 878300893853155356) (lf 130855037943876) (lf 42333143932933)) (node (lf 11476983951) (lf 900803494129762328) (lf 11476983951) (lf 11476983951)) (node (lf 12322920488879339946054) (lf 138546787303500) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16309182643) (lf 140754334580840) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190509587) (lf 1008905279020490804) (lf 891820483057057840) (lf 46731190509587)) (node (lf 105015777091751) (lf 1008892084881031196) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348761) (lf 1130537656284774412) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326211) (lf 936856483759947784) (lf 3326211) (lf 3326211))) (node (node (lf 48932092846089) (lf 1335382) (lf 1153051260133146692) (lf 48932092846089)) (node (lf 12953559213) (lf 9298167906335885885470) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 16846094424) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 140746883989516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 1062963871335940118) (lf 10134560903)) (node (lf 15503646887) (lf 702645110525100056) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745161) (lf 900819986804178998) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 1130522266879852612) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 1134992876326379548) (lf 16376266868) (lf 1171471)) (node (lf 1466419) (lf 123155503644696) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 16912449622) (lf 1744981) (lf 1744981)) (node (lf 1135041812513849524) (lf 6051198663690790535176) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 86321931657349) (lf 13087719478) (lf 135253889826864) (lf 86321931657349)) (node (lf 35737953558553) (lf 6715389548831227346974) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 972862741193359374) (lf 761931) (lf 761931)) (node (lf 3162383) (lf 1062963870396416008) (lf 3162383) (lf 3162383))) (node (node (lf 972878684850667656) (lf 684626313297985552) (lf 8707908146763358076998) (lf 972878684850667656)) (node (lf 12953575607) (lf 100067101294636) (lf 12953575607) (lf 12953575607)) (node (lf 1013431976714764496) (lf 90170355744804) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440973) (lf 82472901722126) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 101165002326036) (lf 1138823)) (node (lf 8117414155484147122316) (lf 86871082516496) (lf 140753059315816) (lf 8117414155484147122316)) (node (lf 140750441906360) (lf 1135001672419491884) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925315) (lf 138002669289510) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432583) (lf 10939924496) (lf 134151559610406) (lf 84122371432583)) (node (lf 1400875) (lf 774702704563159064) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 12885524544) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792429613) (lf 1098987171132375110) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 26939175837705) (lf 13087522846) (lf 9076545771971115532324) (lf 26939175837705)) (node (lf 101716973740181) (lf 9297933718055750565916) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771093) (lf 1130531058946473992) (lf 134704738771093) (lf 134704738771093)) (node (lf 14020088509751603462204) (lf 118756383326216) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 30238650327059) (lf 1135017070347386952) (lf 140751448506424) (lf 30238650327059)) (node (lf 1564861) (lf 8264961087021922041886) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 891797948437413910) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 81373255860236) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3260771) (lf 1062963871201722388) (lf 2483134469)) (node (lf 417827) (lf 819734302119346192) (lf 1153052360986968152) (lf 417827)) (node (lf 97926681115943859833552900) (lf 864790089602433076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 13959913520) (lf 15906709733) (lf 15906709733))) (node (node (lf 5033287691) (lf 83567984533528) (lf 13960151096) (lf 5033287691)) (node (lf 95119232770189) (lf 819738700836945944) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285601153092) (lf 13422411848) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449976881) (lf 1044953871208480856) (lf 7449976881) (lf 7449976881))) (node (node (lf 3422740499) (lf 11543273516) (lf 7969885243834116915238) (lf 3422740499)) (node (lf 1499191) (lf 864776895462899740) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 882790748511567884) (lf 65426781003799) (lf 65426781003799)) (node (lf 17249042624) (lf 891787497708060680) (lf 17249042624) (lf 17249042624))) (node (node (lf 819742003801809030) (lf 1335374) (lf 140751448604740) (lf 819742003801809030)) (node (lf 1548349) (lf 954849988058906654) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 16845832248) (lf 16980353181) (lf 16980353181)) (node (lf 3424565) (lf 17181016076) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3219847) (lf 936839992024809494) (lf 1105927)) (node (lf 99517413499013) (lf 9298113855443775946768) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035937878814244998) (lf 8265096207105371308084) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 114361558589496) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743115) (lf 85767007789084) (lf 13960265798) (lf 95117487743115)) (node (lf 16040583311) (lf 83568655695896) (lf 16040583311) (lf 16040583311)) (node (lf 123709085524113) (lf 116554004594766) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329169461) (lf 1108016360619688046) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46730922074117) (lf 13087703092) (lf 1062957271447273520) (lf 46730922074117)) (node (lf 135802102669463) (lf 85767678967836) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972287513) (lf 698139315632504846) (lf 48933972287513) (lf 48933972287513)) (node (lf 3482023) (lf 8781532959386884407304) (lf 3482023) (lf 3482023))) (node (node (lf 119307280507029) (lf 15033983072) (lf 1044949476047650886) (lf 119307280507029)) (node (lf 12685058205) (lf 810742496027377708) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457348696) (lf 16846258284) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293509) (lf 936857583540027404) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 107212852977692) (lf 9076897045045469675542) (lf 11208351879)) (node (lf 12416508069) (lf 6346391613663047041048) (lf 12416508069) (lf 12416508069)) (node (lf 128106595147973) (lf 12214435894) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621353597059760200) (lf 1130534361507938372) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9961376916589078724614) (lf 819744752982736926) (lf 129756868477016) (lf 9961376916589078724614)) (node (lf 12148170899) (lf 6715326497336932417564) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 698134917183275016) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986896983) (lf 936830095480487944) (lf 7986896983) (lf 7986896983))) (node (node (lf 117108257235077) (lf 105558351306816) (lf 140751984590896) (lf 117108257235077)) (node (lf 12416639157) (lf 774706003098042398) (lf 12416639157) (lf 12416639157)) (node (lf 12765570287955020955674) (lf 10403086356) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3490065) (lf 140751448113160) (lf 3490065) (lf 3490065))) (node (node (lf 253979) (lf 9297843639466133225488) (lf 8781713137456840015942) (lf 253979)) (node (lf 12819292319) (lf 7822284272944942678060) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214430691536) (lf 1130512369127571492) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3359055) (lf 130851414065166) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 118757188632596) (lf 1204363)) (node (lf 10551960982613777399830) (lf 774698305845559312) (lf 1108016364176457838) (lf 10551960982613777399830)) (node (lf 614467) (lf 1008900880974135340) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1130533259983028262) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490004103) (lf 1135014318145765392) (lf 13153894448) (lf 13490004103)) (node (lf 1400971) (lf 6715425574329711493144) (lf 1400971) (lf 1400971)) (node (lf 8560226109437932765320) (lf 1008911876090347584) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 138554371817700) (lf 118761215713368) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 79724190736521) (lf 810742501865848876) (lf 1153022670682914852) (lf 79724190736521)) (node (lf 103916265447573) (lf 7822230220953321111580) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834406084) (lf 1130538755527983112) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104127525053) (lf 134149546344456) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 84023517546404981246148614) (lf 116553870311491) (lf 7969885260326791331908) (lf 84023517546404981246148614)) (node (lf 2056381) (lf 864777995108745246) (lf 2056381) (lf 2056381)) (node (lf 6510321693) (lf 1071941933532561430) (lf 6510321693) (lf 6510321693)) (node (lf 3309861) (lf 90169349013516) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 1153055654958497812) (lf 4630814725)) (node (lf 1466531) (lf 864770298393133072) (lf 1153052362329145452) (lf 1466531)) (node (lf 954873085387358340) (lf 8265006135112823734324) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443613413) (lf 127553751547952) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 1008913529116033048) (lf 134152767569976) (lf 13624270987)) (node (lf 130303739076749) (lf 7379562404179991855128) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 138551887888456) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 202317522370608) (lf 1098997066737025112) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 12013723795) (lf 819754099167117364) (lf 1071971071664439334) (lf 12013723795)) (node (lf 65424767508519) (lf 8265006121918684200988) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 972862741059141644) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141304157438144) (lf 1062924286098276360) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 31337759301653) (lf 138551552344142) (lf 9076770969544670511172) (lf 31337759301653)) (node (lf 8389140541) (lf 86867190595614) (lf 8389140541) (lf 8389140541)) (node (lf 794719) (lf 13288128539) (lf 794719) (lf 794719)) (node (lf 3277113) (lf 1153011673955860492) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4764803079) (lf 3441021) (lf 140747555078166) (lf 4764803079)) (node (lf 1324087979878400006) (lf 5829873772398985314328) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 57729259987013) (lf 123157382692916) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 1071957876786708536) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293082253) (lf 107212853329948) (lf 130855172161606) (lf 95118293082253)) (node (lf 130854635782286) (lf 83568655712280) (lf 130854635782286) (lf 130854635782286)) (node (lf 123159329702032) (lf 138546787303502) (lf 123159329702032) (lf 123159329702032)) (node (lf 139104664576213) (lf 140754334679156) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46732801187861) (lf 100060793167926) (lf 972886377069330480) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 116558702215196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307448473) (lf 10403037198) (lf 119311307448473) (lf 119311307448473)) (node (lf 3178761) (lf 8560181037701221892104) (lf 3178761) (lf 3178761))) (node (node (lf 101715094446217) (lf 16912449603) (lf 1107999870830952518) (lf 101715094446217)) (node (lf 16980091037) (lf 98967589650476) (lf 16980091037) (lf 16980091037)) (node (lf 193520556802136) (lf 16846323828) (lf 193520556802136) (lf 193520556802136)) (node (lf 3227975) (lf 9002902897670079692812) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13356032135) (lf 878285499884830736) (lf 107763145932836) (lf 13356032135)) (node (lf 15637880999) (lf 7379409281792660979736) (lf 15637880999) (lf 15637880999)) (node (lf 114912455614601) (lf 12214452278) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 1130538759554515012) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365067) (lf 900806791725080606) (lf 129757942218856) (lf 87420906365067)) (node (lf 16308920467) (lf 711654508266242076) (lf 16308920467) (lf 16308920467)) (node (lf 102762089264516544363790356) (lf 16845438984) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805928259766) (lf 6124994647185017716744) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 117110136348821) (lf 1008913531800387648) (lf 140753863868464) (lf 117110136348821)) (node (lf 12416639129) (lf 7084360459103108497438) (lf 12416639129) (lf 12416639129)) (node (lf 2056413) (lf 1130494775867523092) (lf 2056413) (lf 2056413)) (node (lf 3424537) (lf 9076770936559321677832) (lf 3424537) (lf 3424537))) (node (node (lf 1269899) (lf 6715317483540607893520) (lf 9076870049835984470086) (lf 1269899)) (node (lf 11806208975238779568176) (lf 9298023798844391161900) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843843) (lf 1062939682415673380) (lf 843843) (lf 843843)) (node (lf 3391829) (lf 140747018207246) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 1153052356020912142) (lf 90119)) (node (lf 10478164998020038606860) (lf 85771570872336) (lf 1071975472529522776) (lf 10478164998020038606860)) (node (lf 141300197744825) (lf 94563771973676) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 91269867372582) (lf 1876163) (lf 1876163))) (node (node (lf 40133852274697) (lf 864780748316999696) (lf 135250937036836) (lf 40133852274697)) (node (lf 15637880969) (lf 86871619387416) (lf 15637880969) (lf 15637880969)) (node (lf 128107132035269) (lf 123157516910646) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 972886381565771846) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 107212987547678) (lf 135255768875116) (lf 10671480971)) (node (lf 64325255864357) (lf 9297870667660967264284) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 828747552714588168) (lf 134704470319301) (lf 134704470319301)) (node (lf 2072827) (lf 90169080578056) (lf 2072827) (lf 2072827))) (node (node (lf 7822230218758660702340) (lf 1135014321366990912) (lf 936857586492817464) (lf 7822230218758660702340)) (node (lf 864792845495992472) (lf 8264952079822667284510) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826971) (lf 1071941933398343700) (lf 1826971) (lf 1826971)) (node (lf 3490077) (lf 1153049057083326472) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 17181081620) (lf 7158066364012550996100)) (node (lf 999886538786652302) (lf 6715425569931664982032) (lf 8707908156658962727000) (lf 999886538786652302)) (node (lf 1728707) (lf 138550008840236) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 1130538757541249062) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490004101) (lf 810737553325326360) (lf 15838576688) (lf 13490004101)) (node (lf 24741897609229) (lf 8264952076524132401176) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 1008911876090413120) (lf 5302231115) (lf 5302231115)) (node (lf 138554371768492) (lf 130855843618926) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 936828446616682632) (lf 94568939356204) (lf 1153051257985663012) (lf 936828446616682632)) (node (lf 134702322458773) (lf 819740899189112860) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 698140415009931276) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9335178535360133824700) (lf 9002749773083725561864) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100615582834823) (lf 622659) (lf 1153030369411907652) (lf 100615582834823)) (node (lf 1466539) (lf 9298023791147809767454) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 11007123492) (lf 6241755165) (lf 6241755165)) (node (lf 3309863) (lf 108861046964236) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3408241) (lf 118757322850326) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 954842291477512208) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834058006599) (lf 98961281613876) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369543845) (lf 138004682096688) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957921293) (lf 711654507528044572) (lf 118760409858116) (lf 24740957921293)) (node (lf 1062952877763674252) (lf 105563317338136) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61029271330887) (lf 14227767372) (lf 61029271330887) (lf 61029271330887)) (node (lf 16443662515) (lf 1071984265065775208) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496403) (lf 107214463926324) (lf 114361557778480) (lf 15944596496403)) (node (lf 93696104730988573316399126) (lf 85767142080540) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106603593) (lf 1071941932861472780) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 936849886690082824) (lf 3227907) (lf 3227907))) (node (node (lf 31337759285257) (lf 14228676692) (lf 1153049061109858372) (lf 31337759285257)) (node (lf 8389107757) (lf 10603905054) (lf 8389107757) (lf 8389107757)) (node (lf 778319) (lf 2056400) (lf 778319) (lf 778319)) (node (lf 3408193) (lf 1062926485121531916) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764917767) (lf 3383707) (lf 9002902903167637831702) (lf 4764917767)) (node (lf 1368199) (lf 7379400274593406222360) (lf 1368199) (lf 1368199)) (node (lf 57730333745221) (lf 8265006136212335362102) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 114362363895876) (lf 16577847527) (lf 16577847527))) (node (node (lf 774704907479523466) (lf 10940022812) (lf 15570960488) (lf 774704907479523466)) (node (lf 3288702993) (lf 1008889885857857560) (lf 3288702993) (lf 3288702993)) (node (lf 14295916691) (lf 123159530176596) (lf 14295916691) (lf 14295916691)) (node (lf 134705544077493) (lf 936825697433911304) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99516339626131) (lf 12214255651) (lf 129756331606064) (lf 99516339626131)) (node (lf 1515577) (lf 123155772080156) (lf 1515577) (lf 1515577)) (node (lf 119311240331416) (lf 882790748645785614) (lf 119311240331416) (lf 119311240331416)) (node (lf 3178765) (lf 1153030365385375752) (lf 3178765) (lf 3178765))) (node (node (lf 972861642219094152) (lf 6715299469142098378768) (lf 9002983994349209714758) (lf 972861642219094152)) (node (lf 4228309023) (lf 7822239236948668891180) (lf 4228309023) (lf 4228309023)) (node (lf 141302345474265) (lf 2097307) (lf 141302345474265) (lf 141302345474265)) (node (lf 3244363) (lf 140751448145932) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 7969669061156398088212) (lf 1204357)) (node (lf 990878240020267148) (lf 6715326490739862650896) (lf 1062977069367787624) (lf 990878240020267148)) (node (lf 1153027620231151800) (lf 954857684640317484) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 891803996086911014) (lf 1892547) (lf 1892547))) (node (node (lf 9740205143286557491204) (lf 107212048023568) (lf 107763280150566) (lf 9740205143286557491204)) (node (lf 1044936279761125512) (lf 7084324427007554584600) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128106595131529) (lf 954868679756578880) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389501005) (lf 1130533262130511942) (lf 8389501005) (lf 8389501005))) (node (node (lf 9346855575561) (lf 1008893184392585246) (lf 135256305746036) (lf 9346855575561)) (node (lf 93091568025198314593337380) (lf 774704903049543708) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510599237781) (lf 114359612276744) (lf 121510599237781) (lf 121510599237781)) (node (lf 1711436585663037532) (lf 107761266884616) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 30238650343447) (lf 954873085252239432) (lf 1044949475108126776) (lf 30238650343447)) (node (lf 516139) (lf 7379517371482252951582) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 16845553686) (lf 2056395) (lf 2056395)) (node (lf 3473695) (lf 1153056753664835592) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 936856484565254164) (lf 2483101701)) (node (lf 303139) (lf 7822230214356251344912) (lf 1153051261475323992) (lf 303139)) (node (lf 46734412128261) (lf 8264961099116549947444) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 138001863180336) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490135177) (lf 864780748853870616) (lf 2097200) (lf 13490135177)) (node (lf 59926672416781) (lf 7379517368183718068248) (lf 59926672416781) (lf 59926672416781)) (node (lf 42336231399437) (lf 138551351017536) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927759) (lf 138005219770486) (lf 7449927759) (lf 7449927759))) (node (node (lf 114358941221000) (lf 954870334929666092) (lf 1153022670817132582) (lf 114358941221000)) (node (lf 9002839869819446395028) (lf 8264961085922410414108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254295) (lf 747682759690207244) (lf 65426915254295) (lf 65426915254295)) (node (lf 1720439936224313406) (lf 8781397851398063046664) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 711652314142883974) (lf 138551552344140) (lf 1071971073677705284) (lf 711652314142883974)) (node (lf 2056363) (lf 109961766567966) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 1269808) (lf 15101304989) (lf 15101304989)) (node (lf 3211569) (lf 130851279847436) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 135249997512726) (lf 13221666949)) (node (lf 15369347237) (lf 954842291477528592) (lf 15369347237) (lf 15369347237)) (node (lf 126457260597442) (lf 98961818501172) (lf 126457260597442) (lf 126457260597442)) (node (lf 7047274567) (lf 882806692436803640) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217805837) (lf 864776894858919964) (lf 134153572876356) (lf 42334217805837)) (node (lf 16040419471) (lf 109961363914776) (lf 16040419471) (lf 16040419471)) (node (lf 12322848423038629232654) (lf 15033172044) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9224480056519836713138) (lf 1130534364192292972) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496389) (lf 1008913530995081268) (lf 114362363183152) (lf 15944596496389)) (node (lf 105015777091735) (lf 10469605404) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106505241) (lf 1107970729880502284) (lf 48934106505241) (lf 48934106505241)) (node (lf 3350935) (lf 7969876220142187741192) (lf 3350935) (lf 3350935))) (node (node (lf 10330573028832560988180) (lf 704579) (lf 1153052359644790852) (lf 10330573028832560988180)) (node (lf 12953559197) (lf 138549069316126) (lf 12953559197) (lf 12953559197)) (node (lf 15034212510) (lf 15570526312) (lf 15034212510) (lf 15034212510)) (node (lf 3178821) (lf 7305793435686459179020) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 1098992668354969622) (lf 11208302727)) (node (lf 12282290311) (lf 8264843990133075312664) (lf 12282290311) (lf 12282290311)) (node (lf 12101460469257547055112) (lf 109963377180726) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577781927) (lf 1044942876092203076) (lf 16577781927) (lf 16577781927))) (node (node (lf 17043571204107) (lf 774708756708950046) (lf 16510484598) (lf 17043571204107)) (node (lf 3691421747) (lf 9298167903037351002136) (lf 3691421747) (lf 3691421747)) (node (lf 64327135158341) (lf 138553498501216) (lf 64327135158341) (lf 64327135158341)) (node (lf 1103514964915290292) (lf 6124985639985762959368) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516339658901) (lf 1135007169977540662) (lf 17181573168) (lf 99516339658901)) (node (lf 35737953542169) (lf 7084324430306089467934) (lf 35737953542169) (lf 35737953542169)) (node (lf 761883) (lf 1071941932995690510) (lf 761883) (lf 761883)) (node (lf 3244303) (lf 1071971069651173384) (lf 3244303) (lf 3244303))) (node (node (lf 972878684850651272) (lf 684626313432203280) (lf 8781695123058330501190) (lf 972878684850651272)) (node (lf 1581247) (lf 9297978762848117375020) (lf 1581247) (lf 1581247)) (node (lf 1153045214564942040) (lf 828752501791981604) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457357) (lf 108861181181966) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 107762072190996) (lf 1204359)) (node (lf 1302559) (lf 6641602564839673528336) (lf 1071986467645800556) (lf 1302559)) (node (lf 1597507) (lf 954857684774584364) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 972868789379727398) (lf 1925283) (lf 1925283))) (node (node (lf 9731907719) (lf 9664225296) (lf 135251071254566) (lf 9731907719)) (node (lf 1417387) (lf 8264916047727113371672) (lf 1417387) (lf 1417387)) (node (lf 128107668906121) (lf 1135012667535753280) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 1130537660177088582) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1224988445433233416) (lf 1134996726899245086) (lf 1153012775078117412) (lf 1224988445433233416)) (node (lf 134702591025331) (lf 7084360458003596869660) (lf 134702591025331) (lf 134702591025331)) (node (lf 134705007206597) (lf 1071941932593037320) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304224719085) (lf 127552476479496) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 47830836371475) (lf 10939383884) (lf 8707836081472738623544) (lf 47830836371475)) (node (lf 1548467) (lf 100066161770526) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 1130512368188047382) (lf 6510321749) (lf 6510321749)) (node (lf 3195173) (lf 7231790286609372577804) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 1107999867475509268) (lf 4630618117)) (node (lf 1351843) (lf 819734302253563920) (lf 9076897081329353392216) (lf 1351843)) (node (lf 125908377215173) (lf 864790089736650804) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 16846028848) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 107212584878104) (lf 118759604551736) (lf 9597722763)) (node (lf 130303739125901) (lf 8264961083723387158552) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249052438445024641036) (lf 116561655005256) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449944113) (lf 1130533263338471512) (lf 7449944113) (lf 7449944113))) (node (node (lf 10134659219) (lf 13087637548) (lf 8781541983078813581350) (lf 10134659219)) (node (lf 31339772796951) (lf 864776895597117468) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232641372183) (lf 891797947766325260) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304157438144) (lf 114358336487432) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 819742003734659206) (lf 639043) (lf 8560262135479863541828) (lf 819742003734659206)) (node (lf 4362575925) (lf 86867190579230) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 13153894427) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 7231862344203410636812) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 828744798566744086) (lf 1006706695)) (node (lf 125905692565637) (lf 9664380944) (lf 125905692565637) (lf 125905692565637)) (node (lf 126457193447558) (lf 116560312827956) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449927719) (lf 138002669436984) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049483) (lf 107212853313564) (lf 118760544075846) (lf 95118293049483)) (node (lf 104465014505614) (lf 1008889885857775640) (lf 104465014505614) (lf 104465014505614)) (node (lf 15034097864) (lf 14227767374) (lf 15034097864) (lf 15034097864)) (node (lf 13724936101522781667380) (lf 1130538762373087342) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 46732801155093) (lf 864791194952532022) (lf 1071964470836232240) (lf 46732801155093)) (node (lf 135801968418967) (lf 1008892084881047580) (lf 135801968418967) (lf 135801968418967)) (node (lf 12691760790363645214744) (lf 698140415144149006) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3514795) (lf 1153029265873731592) (lf 3514795) (lf 3514795))) (node (node (lf 101715094462601) (lf 1135030259721961539) (lf 1062963874557165638) (lf 101715094462601)) (node (lf 16980091061) (lf 810742496161595436) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348696) (lf 15973179502) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3342661) (lf 7969885229540465754124) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 116561319460899) (lf 91270471270436) (lf 13355835527)) (node (lf 11208532105) (lf 6641539518842936737816) (lf 11208532105) (lf 11208532105)) (node (lf 110514274869385) (lf 1135007169977614390) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 1098986071620747332) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961593089371192508422) (lf 819741998096760862) (lf 130856380121176) (lf 9961593089371192508422)) (node (lf 16308936883) (lf 7084261378811794538524) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 698139315229851656) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986798679) (lf 7969660047360073564168) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136316053) (lf 107215269249088) (lf 140753058463792) (lf 117110136316053)) (node (lf 101717107974297) (lf 8264916051025648255006) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827037) (lf 16845537300) (lf 1827037) (lf 1827037)) (node (lf 3522833) (lf 8560262102494514708488) (lf 3522833) (lf 3522833))) (node (node (lf 1286299) (lf 5829873768000938803216) (lf 9003074066341757288518) (lf 1286299)) (node (lf 1564831) (lf 864785692227010604) (lf 1564831) (lf 1564831)) (node (lf 843877) (lf 972867689868099620) (lf 843877) (lf 843877)) (node (lf 3408207) (lf 135249460641806) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 129752305074196) (lf 1335435)) (node (lf 10551960982613777399822) (lf 7822194185559232315408) (lf 140753461969006) (lf 10551960982613777399822)) (node (lf 680003) (lf 11543429164) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1071947981182058534) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432581) (lf 702645109250031640) (lf 13288128560) (lf 84122371432581)) (node (lf 1925291) (lf 7084360455804573614104) (lf 1925291) (lf 1925291)) (node (lf 8560262138234951729288) (lf 12885540928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1135037413930598572) (lf 138003206504536) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 114908697059469) (lf 810742495423397932) (lf 8707755005684329529380) (lf 114908697059469)) (node (lf 101716973625493) (lf 810733700605444124) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 140747891343368) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445872513900345131228) (lf 135249057988616) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 87421443301523) (lf 116561319460940) (lf 8560181070686570725444) (lf 87421443301523)) (node (lf 1564851) (lf 7822284265248361283614) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 1130534358420930582) (lf 6241820749) (lf 6241820749)) (node (lf 3326245) (lf 91268860657676) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3260777) (lf 10066722838) (lf 9463472261)) (node (lf 1351717) (lf 8265006115321614434320) (lf 1153055660864077932) (lf 1351717)) (node (lf 1026930679425286276) (lf 105565196386356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 138004279394352) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 10939990040) (lf 135252279214136) (lf 13624500363)) (node (lf 130304812884109) (lf 864774696439644184) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124504285601103884) (lf 5772001356) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 202317388120112) (lf 1130537661385048152) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 14161207443) (lf 864790095440904244) (lf 1107999868683468838) (lf 14161207443)) (node (lf 65424767508503) (lf 105563585773596) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 1130522263121756172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 1071931485487235080) (lf 3162371) (lf 3162371))) (node (node (lf 48929945346069) (lf 1008922871206674499) (lf 1153040265016705092) (lf 48929945346069)) (node (lf 4094074925) (lf 10603839518) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 13288824902) (lf 6510338079) (lf 6510338079)) (node (lf 3359035) (lf 9002758782482003574796) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543626759) (lf 3473789) (lf 7969822184643240591382) (lf 1543626759)) (node (lf 1324114369164140578) (lf 6346382606463792283672) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 40136939708425) (lf 138550545711156) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 1130538758749208632) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049477) (lf 954848888547205148) (lf 134153707094086) (lf 95118293049477)) (node (lf 130854635749518) (lf 10201186328) (lf 130854635749518) (lf 130854635749518)) (node (lf 123159329702032) (lf 15033172046) (lf 123159329702032) (lf 123159329702032)) (node (lf 139104664576181) (lf 140753998405750) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83418980840614172431630340) (lf 954863182198366262) (lf 1044943972181000240) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 9298113862040845713436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622395033) (lf 738675560569667598) (lf 123709622395033) (lf 123709622395033)) (node (lf 3211529) (lf 8707754990291166740488) (lf 3211529) (lf 3211529))) (node (node (lf 119307280490633) (lf 16913031292) (lf 140751448621126) (lf 119307280490633)) (node (lf 1564735) (lf 9297969755648862617644) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 16509747227) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260743) (lf 972891878117277708) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7305658333200028598407) (lf 878287698908119056) (lf 108862657576996) (lf 7305658333200028598407)) (node (lf 15637733513) (lf 711652309108768792) (lf 15637733513) (lf 15637733513)) (node (lf 128107668906183) (lf 116560447045686) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 140750642962500) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956875) (lf 89620801486878) (lf 130857453863016) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 7822131141761518780444) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 738675560167014408) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577872054) (lf 6789077433839769534472) (lf 16577872054) (lf 16577872054))) (node (node (lf 117110136283269) (lf 12886237248) (lf 140753998102576) (lf 117110136283269)) (node (lf 12953526453) (lf 7379508364282998194206) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 85222083657748) (lf 1810587) (lf 1810587)) (node (lf 3375389) (lf 1153040260990173192) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 7084252365015470014480) (lf 1153052359779008582) (lf 1286173)) (node (lf 1441187619047702584) (lf 900814488709169196) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 1071946881670430756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424597) (lf 1153022669206519822) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 1153056754067488782) (lf 77978150488493595035746308)) (node (lf 85837127663780156267462668) (lf 9297861653864642740240) (lf 1098997070293794904) (lf 85837127663780156267462668)) (node (lf 141300197728441) (lf 1008900880974053420) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 137999849750566) (lf 1876131) (lf 1876131))) (node (node (lf 9739988966106397196292) (lf 878307490117713936) (lf 17181212708) (lf 9739988966106397196292)) (node (lf 101166211170440) (lf 9297870665461944008728) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912455598217) (lf 138550679928886) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 1130522267014070342) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671480967) (lf 954849988058832926) (lf 17181802604) (lf 10671480967)) (node (lf 64325255864341) (lf 6641602571436743295004) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 882790748243132424) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056435) (lf 91268592222216) (lf 2056435) (lf 2056435))) (node (node (lf 7822230220957683957892) (lf 109956263641155) (lf 8707755016679445807160) (lf 7822230220957683957892)) (node (lf 516157) (lf 98966650126366) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 1098963531162615828) (lf 1728715) (lf 1728715)) (node (lf 3522845) (lf 9003074032256896827400) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3490145) (lf 1153011674492731412) (lf 1089541)) (node (lf 999903581552459926) (lf 7084360451406527102992) (lf 9076843038133824847960) (lf 999903581552459926)) (node (lf 1613893) (lf 819754093328646196) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 140748629696550) (lf 7852630117) (lf 7852630117))) (node (node (lf 10268844169) (lf 810731500307120152) (lf 15972810800) (lf 10268844169)) (node (lf 59926403964941) (lf 98966247473176) (lf 59926403964941) (lf 59926403964941)) (node (lf 5167996939) (lf 12885606464) (lf 5167996939) (lf 5167996939)) (node (lf 1957999) (lf 138004682899566) (lf 1957999) (lf 1957999))) (node (node (lf 936828446616682632) (lf 107213927055404) (lf 1153052357497307172) (lf 936828446616682632)) (node (lf 6936804533563976614036) (lf 819740899323330588) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106587159) (lf 10403020812) (lf 48934106587159) (lf 48934106587159)) (node (lf 210014640652382) (lf 747672308155727880) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 100615985488019) (lf 1597516) (lf 972891881875374148) (lf 100615985488019)) (node (lf 1466523) (lf 900806791993557022) (lf 1466523) (lf 1466523)) (node (lf 8389369885) (lf 16845668388) (lf 8389369885) (lf 8389369885)) (node (lf 3326247) (lf 13959790604) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 127553416003606) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 1008885487811264528) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630151028807) (lf 12080218164) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 134150821412912) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 774704902311346204) (lf 127556503011396) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 9298023787849274884120) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232104501263) (lf 1135023662652096588) (lf 52232104501263) (lf 52232104501263)) (node (lf 16577880275) (lf 1130534363923857512) (lf 16577880275) (lf 16577880275))) (node (node (lf 46730922074131) (lf 98961281417251) (lf 1107986671322202160) (lf 46730922074131)) (node (lf 101717107957927) (lf 954848888547278876) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 1130534357749841932) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260675) (lf 7969822176946659196936) (lf 3260675) (lf 3260675))) (node (node (lf 48929945329673) (lf 1135023662652096579) (lf 8781713136357328388164) (lf 48929945329673)) (node (lf 8389107741) (lf 1134993975838162974) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 14496235547) (lf 6375989279) (lf 6375989279)) (node (lf 3506497) (lf 1098955282677366796) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 972891878788366358) (lf 4765048839)) (node (lf 1892519) (lf 702645109854011416) (lf 1892519) (lf 1892519)) (node (lf 48933166948361) (lf 105565330604086) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 138002669535300) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907278172292) (lf 10469531676) (lf 15839395948) (lf 774704907278172292)) (node (lf 4362477585) (lf 10201251864) (lf 4362477585) (lf 4362477585)) (node (lf 16309182611) (lf 138552693194836) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513980628) (lf 5534689829625983565832) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108525670547) (lf 12215148598) (lf 130855843250224) (lf 117108525670547)) (node (lf 35737953558581) (lf 138548935098396) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866572952) (lf 891797947900542990) (lf 123159866572952) (lf 123159866572952)) (node (lf 3195149) (lf 972891877848842248) (lf 3195149) (lf 3195149))) (node (node (lf 972878684850667668) (lf 7084234350616960499728) (lf 9076770970644182138950) (lf 972878684850667668)) (node (lf 516151) (lf 819749695953223724) (lf 516151) (lf 516151)) (node (lf 141302345474257) (lf 2097403) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375437) (lf 8560262104693537964044) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 91269397528596) (lf 1335429)) (node (lf 990895282651873428) (lf 7084261372214724771856) (lf 1071984268622545000) (lf 990895282651873428)) (node (lf 140750441922748) (lf 94563771990060) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 1130512369261789222) (lf 1892515) (lf 1892515))) (node (node (lf 9740205143287027277830) (lf 954870333050617872) (lf 108862791794726) (lf 9740205143287027277830)) (node (lf 127555698213000) (lf 774702703892070424) (lf 127555698213000) (lf 127555698213000)) (node (lf 128107668971721) (lf 105558888251456) (lf 128107668971721) (lf 128107668971721)) (node (lf 8389500973) (lf 1071965573368102982) (lf 8389500973) (lf 8389500973))) (node (node (lf 26939175854093) (lf 10940039198) (lf 17181868148) (lf 26939175854093)) (node (lf 93091568025198314593337364) (lf 774704903586414620) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 138002669043720) (lf 134704738771141) (lf 134704738771141)) (node (lf 1711436585662906428) (lf 108860778528776) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 47830836387863) (lf 13422362691) (lf 1062963873617641528) (lf 47830836387863)) (node (lf 516123) (lf 819741998700740638) (lf 516123) (lf 516123)) (node (lf 1663131) (lf 738675561106538518) (lf 1663131) (lf 1663131)) (node (lf 3490079) (lf 9002650696090946486284) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3195235) (lf 936857584076898324) (lf 4630585349)) (node (lf 319523) (lf 98965710602256) (lf 9003083083436616695896) (lf 319523)) (node (lf 97926681079912863791333380) (lf 100067638165556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 108862053597232) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379382255801213173892) (lf 900803493190197272) (lf 107764488110136) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 819738700165857304) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625468997) (lf 109956397891656) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040935654) (lf 17181573275) (lf 16040935654) (lf 16040935654))) (node (node (lf 1204243) (lf 1008900880973979692) (lf 936856485773213734) (lf 1204243)) (node (lf 9002857884217955877012) (lf 100066027552796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426781003847) (lf 85221546786828) (lf 65426781003847) (lf 65426781003847)) (node (lf 141304224555201) (lf 9002758780282980319240) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 819742003801809042) (lf 116561319460942) (lf 1098992671441977412) (lf 819742003801809042)) (node (lf 2056347) (lf 9298059819944828796958) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 2056240) (lf 16980353237) (lf 16980353237)) (node (lf 3195187) (lf 134149814779916) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 17181098006) (lf 13221798021)) (node (lf 12148056197) (lf 9664315408) (lf 12148056197) (lf 12148056197)) (node (lf 109964519030918) (lf 12080234548) (lf 109964519030918) (lf 109964519030918)) (node (lf 7047274535) (lf 891813891691561016) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017446539126980612) (lf 900805692213452828) (lf 135253084520516) (lf 81000834017446539126980612)) (node (lf 12819161231) (lf 83568118824984) (lf 12819161231) (lf 12819161231)) (node (lf 12322920480632667160590) (lf 1135030259721961548) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2007157) (lf 1130537662727225452) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 12080930868) (lf 972885277557686320) (lf 29139004497941)) (node (lf 101717107859607) (lf 1134992876326453276) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 1130538755796418572) (lf 53332287332425) (lf 53332287332425)) (node (lf 3416479) (lf 8560172030501967134728) (lf 3416479) (lf 3416479))) (node (node (lf 84122774184073) (lf 1597526) (lf 1153055658179723332) (lf 84122774184073)) (node (lf 16980123837) (lf 6715425585324827770924) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 16846225512) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 7969876222341210996748) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 140751448227862) (lf 13355786375)) (node (lf 15503646887) (lf 85772107743256) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614661) (lf 100061330112566) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 1130533261996294212) (lf 15503777959) (lf 15503777959))) (node (node (lf 17043571204103) (lf 774706001822973982) (lf 2097360) (lf 17043571204103)) (node (lf 92487031301390908245950482) (lf 138548666662936) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 137998641618964) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041811574325428) (lf 6789068426640514777096) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117108525703317) (lf 105558217089088) (lf 1044953867785797680) (lf 117108525703317)) (node (lf 1405154423445291032) (lf 7379472335485979164702) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 778315) (lf 1130534357884059662) (lf 778315) (lf 778315)) (node (lf 3408145) (lf 1098992667415445512) (lf 3408145) (lf 3408145))) (node (node (lf 1269787) (lf 7822104113566684741648) (lf 9076843028238220197958) (lf 1269787)) (node (lf 12953575583) (lf 864785691555921964) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 882795697320525860) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490125) (lf 13959806990) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 108861583835156) (lf 1335431)) (node (lf 10551816850382935736334) (lf 6715389541134645952528) (lf 1099008065410072684) (lf 10551816850382935736334)) (node (lf 565315) (lf 116559775957036) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1044926383417786406) (lf 1990851) (lf 1990851))) (node (node (lf 10268778631) (lf 13087408144) (lf 17181229094) (lf 10268778631)) (node (lf 11611234443) (lf 94568200896536) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443769540) (lf 954868679756595264) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104127639725) (lf 1130538759688732742) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1225005488064806924) (lf 1134993975838007326) (lf 891802890870849572) (lf 1225005488064806924)) (node (lf 134702322573477) (lf 7379508363183486566428) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330671253) (lf 1098963530357309448) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304224653533) (lf 129751499767816) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 47830836371463) (lf 5235114051) (lf 1153051259327840312) (lf 47830836371463)) (node (lf 1548459) (lf 9297978755151535980574) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 114359612391446) (lf 6510321741) (lf 6510321741)) (node (lf 3227941) (lf 1153002877862707212) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 140751448211476) (lf 2483200005)) (node (lf 1368227) (lf 100065222246416) (lf 1153051262549065832) (lf 1368227)) (node (lf 117111478853765) (lf 7822284277342989189172) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 118757658394672) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 954870333587488792) (lf 127555697705016) (lf 11476770955)) (node (lf 103915460010125) (lf 100065759117336) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124496039062568972) (lf 13422477384) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315726385) (lf 1071975468972752984) (lf 7315726385) (lf 7315726385))) (node (node (lf 12013707411) (lf 1135001672419401772) (lf 972891879862108198) (lf 12013707411)) (node (lf 65424767508531) (lf 7822284264148849655836) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426780905495) (lf 1130512367516958732) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304157438144) (lf 972852292208689160) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1253401) (lf 1597518) (lf 8707836088069808390212) (lf 1253401)) (node (lf 4362575917) (lf 10603823134) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 13154607172) (lf 6510338135) (lf 6510338135)) (node (lf 3178809) (lf 7305649320498383061004) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 972859988790083606) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 123154966773776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 12080300084) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 1130531062167699512) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321394720901) (lf 89620667285532) (lf 127556637229126) (lf 86321394720901)) (node (lf 130854635782310) (lf 10201169944) (lf 130854635782310) (lf 130854635782310)) (node (lf 14027391120) (lf 123151745466446) (lf 14027391120) (lf 14027391120)) (node (lf 13724904574675183108148) (lf 140753461534830) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29139004465157) (lf 900819985864613942) (lf 140750642249776) (lf 29139004465157)) (node (lf 135801968320663) (lf 10469621788) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493385) (lf 1130485979371716622) (lf 123709622493385) (lf 123709622493385)) (node (lf 3547567) (lf 936857583271591944) (lf 3547567) (lf 3547567))) (node (node (lf 119307280507017) (lf 1135030264486920288) (lf 1071971073811923014) (lf 119307280507017)) (node (lf 12684992669) (lf 7822230229749414133804) (lf 12684992669) (lf 12684992669)) (node (lf 193520556818524) (lf 16846274670) (lf 193520556818524) (lf 193520556818524)) (node (lf 3162439) (lf 8560181039900245147660) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 1597475) (lf 11006246948) (lf 11208417415)) (node (lf 15637733541) (lf 6715326495137909162008) (lf 15637733541) (lf 15637733541)) (node (lf 119311039013063) (lf 100061330128950) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638241481) (lf 1130537660042870852) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961593097067841052682) (lf 864780749256523806) (lf 135254426697816) (lf 9961593097067841052682)) (node (lf 12282388627) (lf 7379409283991684235292) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 1130484879457419272) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 8707529810309797806088) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 107215269314624) (lf 140753326932016) (lf 99516339626117)) (node (lf 12953526455) (lf 94568603549726) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 738675560972320788) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 8707836055084459556872) (lf 3277077) (lf 3277077))) (node (node (lf 1302683) (lf 6346382602065745772560) (lf 1153051260267364422) (lf 1302683)) (node (lf 1581121) (lf 8265006130714777223212) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 1130522264732368932) (lf 942181) (lf 942181)) (node (lf 3457359) (lf 17181032462) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 130851816718356) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 8264916043329066860560) (lf 1108019662711341172) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 1135001672419557420) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1098969578946330662) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731907717) (lf 878287699444989976) (lf 1703984) (lf 9731907717)) (node (lf 1417261) (lf 7379508360984463310872) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 1135012667535769664) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130307833233580) (lf 127557308735592) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114908697059465) (lf 878300894926897196) (lf 8781541981979301953572) (lf 114908697059465)) (node (lf 134702591025317) (lf 98966515908636) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 140754333794312) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445872513900345131196) (lf 17180983304) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100615582834835) (lf 123156241842252) (lf 8707755023276515573828) (lf 100615582834835)) (node (lf 1564843) (lf 864777995645616158) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 1098963531296833558) (lf 8389369941) (lf 8389369941)) (node (lf 3162407) (lf 9395634188) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 101165136543766) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 105562780467216) (lf 1153056760509939822) (lf 10773132750418740527108)) (node (lf 8412670170696942895236) (lf 900818886755680308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 129752774836272) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 10201096216) (lf 17181376568) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 864774696573861912) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197556295) (lf 639052) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986913395) (lf 1130538760896692312) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161436819) (lf 900818886352986164) (lf 140751448358950) (lf 14161436819)) (node (lf 65424633258007) (lf 9298023790048298139676) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038389123694614) (lf 1044920335097200652) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3187075) (lf 1098953083654111240) (lf 3187075) (lf 3187075))) (node (node (lf 31337759301641) (lf 1008922877850550356) (lf 8707908145663846449220) (lf 31337759301641)) (node (lf 4094074909) (lf 116558836432926) (lf 4094074909) (lf 4094074909)) (node (lf 6376054863) (lf 16845946950) (lf 6376054863) (lf 6376054863)) (node (lf 3391803) (lf 1153012773467504652) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 3506557) (lf 9076626829067826954262) (lf 2617368583)) (node (lf 1324114368157466630) (lf 6641530511643681980440) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57730333745223) (lf 864791189114060854) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 140754334187576) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 954870333855924252) (lf 135253218738246) (lf 6346382602072256233604)) (node (lf 1071961176328683662) (lf 1134990677303214104) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1728595) (lf 16912449614) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 140754334695542) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86321931657363) (lf 107214598225974) (lf 1062958370958917680) (lf 86321931657363)) (node (lf 9076626847213796245654) (lf 1008892084881113116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866671304) (lf 747682759824424974) (lf 123159866671304) (lf 123159866671304)) (node (lf 3260681) (lf 8781541966586139164680) (lf 3260681) (lf 3260681))) (node (node (lf 119309428007061) (lf 5756068777307456864272) (lf 8560262136579375169606) (lf 119309428007061)) (node (lf 4362592311) (lf 7084369473998944649260) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490649) (lf 16510050422) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293511) (lf 1062963870664851468) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 774708755769425936) (lf 13959987236) (lf 1122313)) (node (lf 12416491657) (lf 711652309242986520) (lf 12416491657) (lf 12416491657)) (node (lf 119310502125705) (lf 1008906378532274230) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 140754334285892) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365063) (lf 86866519416862) (lf 135255500439656) (lf 87420906365063)) (node (lf 1482805) (lf 711654508803112988) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 747682759421771784) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805928259766) (lf 7305586267904576503816) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 6641530511650192507012) (lf 12885450816) (lf 936856486981173304) (lf 6641530511650192507012)) (node (lf 106115288703129) (lf 810734799445983262) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827027) (lf 882790749048438804) (lf 1827027) (lf 1827027)) (node (lf 3391773) (lf 8707908112678497615880) (lf 3391773) (lf 3391773))) (node (node (lf 10478020865789331144716) (lf 702640711807500304) (lf 9076897071433748742214) (lf 10478020865789331144716)) (node (lf 1441187619047702576) (lf 109962706092076) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892581) (lf 1098968479434702884) (lf 1892581) (lf 1892581)) (node (lf 3473749) (lf 936856484162600974) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 1106053) (lf 3490135) (lf 82473304375316) (lf 1106053)) (node (lf 103914386137229) (lf 6346391609265000529936) (lf 1108004269548552280) (lf 103914386137229)) (node (lf 106115624304824) (lf 11543347244) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 882796796832153638) (lf 1925351) (lf 1925351))) (node (node (lf 79791760533807327459983364) (lf 79169938022416) (lf 11140464678) (lf 79791760533807327459983364)) (node (lf 127555698213028) (lf 6641602569237720039448) (lf 127555698213028) (lf 127555698213028)) (node (lf 128107668906181) (lf 109964048269376) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 1044943975603830854) (lf 1941613) (lf 1941613))) (node (node (lf 711647915559436422) (lf 86867190505502) (lf 135255903092846) (lf 711647915559436422)) (node (lf 64324987297813) (lf 6715389547731715719196) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319253) (lf 891797947497889800) (lf 134704470319253) (lf 134704470319253)) (node (lf 2056427) (lf 9127198728) (lf 2056427) (lf 2056427))) (node (node (lf 7822230220957885309060) (lf 109964249628744) (lf 1153030368606601272) (lf 7822230220957885309060)) (node (lf 499739) (lf 9297969747952281223198) (lf 499739) (lf 499739)) (node (lf 2056403) (lf 140754333892628) (lf 2056403) (lf 2056403)) (node (lf 3359007) (lf 1153051256106614792) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3514795) (lf 140747420860436) (lf 872488965)) (node (lf 999903581552459918) (lf 810727102864588816) (lf 1153049062452035672) (lf 999903581552459918)) (node (lf 46734412161093) (lf 819754093462863924) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 140754334040102) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187435657) (lf 819744752580083736) (lf 16375513136) (lf 110511187435657)) (node (lf 26941055082509) (lf 9297969744653746339864) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 1135012667535835200) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 909419) (lf 134154378502260) (lf 909419) (lf 909419))) (node (node (lf 114358941237388) (lf 107213927071788) (lf 114360349753382) (lf 114358941237388)) (node (lf 9002857885867424759972) (lf 7822239228152575868956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254343) (lf 16845471756) (lf 65426915254343) (lf 65426915254343)) (node (lf 210014640521278) (lf 7305658325498614562824) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 100615985488007) (lf 138549404860492) (lf 1044949475913433156) (lf 100615985488007)) (node (lf 2056371) (lf 7822320294045380313118) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 11141341222) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 118756651761676) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 129752439291926) (lf 13221601413)) (node (lf 12148121765) (lf 9664299024) (lf 12148121765) (lf 12148121765)) (node (lf 98531217785703672605851654) (lf 1135006070465986612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 138005084799024) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217707533) (lf 878296495806578716) (lf 129755526299716) (lf 42334217707533)) (node (lf 1062952877763625100) (lf 7822320290746845429784) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028197523471) (lf 704588) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880243) (lf 1130538761970434152) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004465171) (lf 954870335466537012) (lf 140749836845104) (lf 29139004465171)) (node (lf 101717107957911) (lf 85767678951452) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348809) (lf 1098963530625744908) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293443) (lf 7305793433487435923464) (lf 3293443) (lf 3293443))) (node (node (lf 48932092846101) (lf 1135023667417153620) (lf 9003074065242245660740) (lf 48932092846101)) (node (lf 12953559221) (lf 123155906297886) (lf 12953559221) (lf 12953559221)) (node (lf 778271) (lf 14496784472) (lf 778271) (lf 778271)) (node (lf 3522881) (lf 1107962482066325516) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 1044949472826425366) (lf 9597689991)) (node (lf 12282290311) (lf 702645109988229144) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 9298023804341949300790) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 972885282054144068) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907479523460) (lf 13087506460) (lf 15973613678) (lf 774704907479523460)) (node (lf 1369129474381414416) (lf 1134990677303279640) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1089987672217763986) (lf 15033172054) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 1135041812513980596) (lf 81372987424776) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117110136283283) (lf 12214362166) (lf 134154378182704) (lf 117110136283283)) (node (lf 31339772813337) (lf 6641602572536254922782) (lf 31339772813337) (lf 31339772813337)) (node (lf 778333) (lf 114359612325902) (lf 778333) (lf 778333)) (node (lf 3244301) (lf 1044949471886901256) (lf 3244301) (lf 3244301))) (node (node (lf 7969822186296669536392) (lf 7379382255796850196496) (lf 1153040265150922822) (lf 7969822186296669536392)) (node (lf 516127) (lf 8264961094718503436332) (lf 516127) (lf 516127)) (node (lf 141302345441489) (lf 747687708499165220) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391821) (lf 1153040261258608652) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 9932505108) (lf 1597573)) (node (lf 990895282651873420) (lf 711647911062257680) (lf 1099005866386817128) (lf 990895282651873420)) (node (lf 140750441922744) (lf 11543363628) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 114360350629926) (lf 1990891) (lf 1990891))) (node (node (lf 9740205143287027277828) (lf 107212048089104) (lf 13960003622) (lf 9740205143287027277828)) (node (lf 127555698196616) (lf 774702704026288152) (lf 127555698196616) (lf 127555698196616)) (node (lf 119311039013001) (lf 1008911876090331200) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315497005) (lf 1130534361642156102) (lf 7315497005) (lf 7315497005))) (node (node (lf 26939175854089) (lf 10603749406) (lf 17181884534) (lf 26939175854089)) (node (lf 101716973740197) (lf 94568469331996) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 1130522262853320712) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711436585126035516) (lf 13959757832) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 47832447000599) (lf 13423370312) (lf 1071971072872398904) (lf 47832447000599)) (node (lf 11584834534455200006170) (lf 819741999371829278) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9224371956932425629850) (lf 1130504671606538262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522847) (lf 1152999579327774732) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3228003) (lf 1044949472692207636) (lf 1409392645)) (node (lf 352291) (lf 9297969740255699828752) (lf 9076870059731589120088) (lf 352291)) (node (lf 97926681115941660810297348) (lf 9297978767246163886132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 138001997414448) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 89620398833688) (lf 108863999754296) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 819738700300075032) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 13422395464) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976937) (lf 17181925584) (lf 7449976937) (lf 7449976937))) (node (node (lf 1543675923) (lf 11544059948) (lf 936857585284857894) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 9297978754052024352796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 828747552983023628) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249042656) (lf 882780298319101960) (lf 17249042656) (lf 17249042656))) (node (node (lf 819738705199775878) (lf 13086933070) (lf 1107999870696734788) (lf 819738705199775878)) (node (lf 9224227824150015983770) (lf 86866653708318) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 12349300792) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 135249326424076) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7305658333195195957270) (lf 7231862348606289805445)) (node (lf 15369412773) (lf 116557896908816) (lf 15369412773) (lf 15369412773)) (node (lf 1035937878814244998) (lf 954862082821095476) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 1130512370469748792) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321394720907) (lf 89620667269148) (lf 17181474884) (lf 86321394720907)) (node (lf 16040386703) (lf 954846689524023320) (lf 16040386703) (lf 16040386703)) (node (lf 12322920488879339945998) (lf 16912449612) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727329415253) (lf 1099009161364930670) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46731190542357) (lf 12080144436) (lf 1044942872669356080) (lf 46731190542357)) (node (lf 135802102669479) (lf 954848888547295260) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 140747891376140) (lf 53332287332377) (lf 53332287332377)) (node (lf 3449251) (lf 8707745983091911983112) (lf 3449251) (lf 3449251))) (node (node (lf 101715094462613) (lf 15033172035) (lf 972891882009591878) (lf 101715094462613)) (node (lf 12685058221) (lf 7084360466799689891884) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 15838961772) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260741) (lf 8560172032700990390284) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134610055) (lf 107212584542232) (lf 9002983967960930648086) (lf 10134610055)) (node (lf 15503515783) (lf 9297861658262689251352) (lf 15503515783) (lf 15503515783)) (node (lf 119310502125765) (lf 1008906378532192310) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 1071964473856475204) (lf 1908841) (lf 1908841))) (node (node (lf 43432789811215) (lf 810734798842003486) (lf 127557845188696) (lf 43432789811215)) (node (lf 12282405043) (lf 6346391615862070296604) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 2056219) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 7305577260705321746440) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190661) (lf 107215269232704) (lf 1108004263508508720) (lf 99516071190661)) (node (lf 106115288719541) (lf 774706002426953758) (lf 106115288719541) (lf 106115288719541)) (node (lf 680011) (lf 9932333076) (lf 680011) (lf 680011)) (node (lf 3457297) (lf 1107999866670202888) (lf 3457297) (lf 3457297))) (node (node (lf 237595) (lf 83572547584016) (lf 1153049061244076102) (lf 237595)) (node (lf 1564855) (lf 864785691690139692) (lf 1564855) (lf 1564855)) (node (lf 1153045214564909264) (lf 891802896575283236) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3539277) (lf 118756785979406) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 13959856148) (lf 1597575)) (node (lf 10551960965571011592206) (lf 7084324422609508073488) (lf 140753327751276) (lf 10551960965571011592206)) (node (lf 581699) (lf 9298113870836938735660) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1130531060959739942) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370119) (lf 1134986279256612880) (lf 12348489776) (lf 110511187370119)) (node (lf 15772000427) (lf 9297933715856727310360) (lf 15772000427) (lf 15772000427)) (node (lf 7969930299079227113608) (lf 105558888267840) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139104127590573) (lf 140754334302278) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225005488064790536) (lf 1135014319085289502) (lf 1098968476816900132) (lf 1225005488064790536)) (node (lf 134702322573461) (lf 810733700068573212) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 1130537656016338952) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224653501) (lf 130851011411976) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 47832447049751) (lf 13086867532) (lf 936857587298123844) (lf 47832447049751)) (node (lf 1548443) (lf 864777994974527518) (lf 1548443) (lf 1548443)) (node (lf 8389402717) (lf 138002669158422) (lf 8389402717) (lf 8389402717)) (node (lf 3260709) (lf 7969669056758351577100) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 1153051256911921172) (lf 4630683653)) (node (lf 1400995) (lf 9297978747454954586128) (lf 1153052362060709992) (lf 1400995)) (node (lf 1026937276696404162) (lf 864790090273521716) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638241445) (lf 138003205521456) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 107212584960024) (lf 129754720993336) (lf 13624254603)) (node (lf 130304812884133) (lf 9297978751853001097240) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124504285601153036) (lf 123158724870216) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 202317522370664) (lf 1130534362850115672) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 14161191059) (lf 1135014320024813612) (lf 1062963872409681958) (lf 14161191059)) (node (lf 31339772698647) (lf 864776896133988380) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 114359612309516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248813248) (lf 1044909887320358920) (lf 17248813248) (lf 17248813248))) (node (node (lf 13745439023113) (lf 138546787237955) (lf 8781623064364780814404) (lf 13745439023113)) (node (lf 4362575901) (lf 1134993975838081054) (lf 4362575901) (lf 4362575901)) (node (lf 6510338127) (lf 16845930564) (lf 6510338127) (lf 6510338127)) (node (lf 3211577) (lf 9002749775282748817420) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 1098960780235505686) (lf 2617319431)) (node (lf 1368103) (lf 138548129792016) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 1135006070466068532) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 1130533261190987832) (lf 7986798631) (lf 7986798631))) (node (node (lf 95117487743109) (lf 85767142006812) (lf 129755660517446) (lf 95117487743109)) (node (lf 130853293572238) (lf 1134990677303197720) (lf 130853293572238) (lf 130853293572238)) (node (lf 15034097808) (lf 704590) (lf 15034097808) (lf 15034097808)) (node (lf 13724936101521842143284) (lf 1130538762775740532) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 46731190509573) (lf 100060658950198) (lf 114362497417264) (lf 46731190509573)) (node (lf 7010591510958326464662) (lf 954848888681562140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493337) (lf 9529679886) (lf 123709622493337) (lf 123709622493337)) (node (lf 3383707) (lf 7969885227341442498568) (lf 3383707) (lf 3383707))) (node (node (lf 119309428007063) (lf 16912769148) (lf 1098992671576195142) (lf 119309428007063)) (node (lf 16980091053) (lf 810742496698466348) (lf 16980091053) (lf 16980091053)) (node (lf 193520556818520) (lf 16375832692) (lf 193520556818520) (lf 193520556818520)) (node (lf 3211591) (lf 8707754992490189996044) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355901063) (lf 1335363) (lf 101166076067876) (lf 13355901063)) (node (lf 12416508041) (lf 7084261376612771282968) (lf 12416508041) (lf 12416508041)) (node (lf 128107132035271) (lf 1008906378532208694) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541542600) (lf 1107993270875504708) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9961593097067841052678) (lf 864777994370547742) (lf 17181638744) (lf 9961593097067841052678)) (node (lf 16308953267) (lf 711654508132024348) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 10402988040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577872102) (lf 82472499068936) (lf 16577872102) (lf 16577872102))) (node (node (lf 117108525670533) (lf 1008911880586788928) (lf 140753461166128) (lf 117108525670533)) (node (lf 106115288719513) (lf 9297933719155262193694) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 747682760227078164) (lf 1810635) (lf 1810635)) (node (lf 3211543) (lf 8781623031379431981064) (lf 3211543) (lf 3211543))) (node (node (lf 1269907) (lf 6641530507245635469328) (lf 9003083073541012045894) (lf 1269907)) (node (lf 11806208975238779568176) (lf 105564659515436) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942183) (lf 1044925283906158628) (lf 942183) (lf 942183)) (node (lf 3375445) (lf 1153011674090078222) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 134150351650836) (lf 1335443)) (node (lf 122606218043535) (lf 94567664025616) (lf 140753864622196) (lf 122606218043535)) (node (lf 1630403) (lf 123156845821996) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1130537658029604902) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268778629) (lf 774702701744513048) (lf 14496235568) (lf 10268778629)) (node (lf 26941055131661) (lf 810731500911099928) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443753096) (lf 116561118134336) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 138554371817644) (lf 138004280246376) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 114908697043081) (lf 819749693805658147) (lf 9002902910864219226148) (lf 114908697043081)) (node (lf 134702591025301) (lf 9297969746852769595420) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 698136016963354636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445872513900345000124) (lf 6125057697579801018376) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 87421443301511) (lf 123151745384515) (lf 8781541999571487998020) (lf 87421443301511)) (node (lf 1564827) (lf 8265006123018195828766) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 1130538756467507222) (lf 6241820701) (lf 6241820701)) (node (lf 3211559) (lf 101164465455116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 108861718052886) (lf 11074084997)) (node (lf 10773348927599370608674) (lf 900799095412162576) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1026937276495052932) (lf 7822320306140008218676) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 138004547862576) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 13087473688) (lf 108864805060676) (lf 1155085)) (node (lf 1062952877763674276) (lf 7822284261949826400280) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 43435743043599) (lf 138546787237964) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 140754334449752) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 98966985867316) (lf 1153051258119880742) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 7822320292945868685340) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 1062934733606715404) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 1107960283043069960) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346057) (lf 14228414548) (lf 8781695121958818873412) (lf 48929945346057)) (node (lf 8389107765) (lf 9298113863140357341214) (lf 8389107765) (lf 8389107765)) (node (lf 778327) (lf 1703963) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 891789696731316236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3539325) (lf 936856484699471894) (lf 4764852231)) (node (lf 10847144912192639614982) (lf 6715317487938654404632) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964745) (lf 864791189248278582) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 891820488761327684) (lf 15638257863) (lf 15638257863))) (node (node (lf 702640716170477700) (lf 85767678877724) (lf 17181491270) (lf 702640716170477700)) (node (lf 35737416605713) (lf 116558433779736) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 14227783764) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461493) (lf 76974940848136) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516071190675) (lf 1008906378532118582) (lf 140750776483888) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 10469687324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627771322520) (lf 85221681004558) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3293449) (lf 9002902895471056437256) (lf 3293449) (lf 3293449))) (node (node (lf 119309428007049) (lf 6346364587667236257808) (lf 8707836089169320017990) (lf 119309428007049)) (node (lf 4362592287) (lf 819749695282135084) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 16846340214) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342663) (lf 1071971069919608844) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13745036271623) (lf 774698305241579536) (lf 129753378816036) (lf 13745036271623)) (node (lf 15637880997) (lf 711652309779857432) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147913) (lf 12214517814) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 114362498113606) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956871) (lf 107212987531294) (lf 17181769832) (lf 9731956871)) (node (lf 31339638579221) (lf 8264852999531353325596) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704738771155) (lf 1130494775062216712) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577773750) (lf 7969669054559328321544) (lf 16577773750) (lf 16577773750))) (node (node (lf 7822122132367603810436) (lf 13087801408) (lf 8707746009480191049784) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 810734799580200990) (lf 12416622745) (lf 12416622745)) (node (lf 1827019) (lf 891797948303196180) (lf 1827019) (lf 1827019)) (node (lf 3440925) (lf 8781695088973470040072) (lf 3440925) (lf 3440925))) (node (node (lf 10478164980977407000588) (lf 702640711941718032) (lf 1044953874765250648) (lf 10478164980977407000588)) (node (lf 1441187619047669808) (lf 94563235102764) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925349) (lf 1130537657895387172) (lf 1925349) (lf 1925349)) (node (lf 3359063) (lf 972891878251495438) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p36994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c2ff869ea77f168406393410d260abc42d87a7908e1e9a9dec20b02664a029ddc7310bdd4ee63258670a76f190c12a53b586aa0d4414353b38a0a163a53ac6bf0dcd089e1cb83910b92089a539ca7714e60d9453a53b187de0d5a9d7c13303554eb63f388570fe54eae0638b48a7530c5c0be4241845600c41568240a74f04cc0c153a582f20ca29d1c0b301c11bfe38187328df71bec30486fea7430b8c60f539fa2c645943579160a72b05949ca539d87d64baa2f8c6a9177517be2f885730bdd4e6e1a0939990ce1ece42687b2a72f107431f843f0b5e145c20053958b5e1002107c1f3041d4e4e2e485e8a72302cc06f538f83f207cc06f538d8166041a9c5c31102f94e2611b829500454db602c936ca70f49541c0817ca70b0ce412f538387d6101a9c0c659088f105c2234849882e0194224483f907e21229bfc2ef075d4df61cb83a905794dee11a86670c314de69398758a6ef04ec273537584fa0af29b9c0890f271e4c9b8c8510eb54dbe9398836a6db105c223936b81124da63ea884f0eb14d9e0098019020d4d9614982d2a6c713dc9b0c8590ff721343fd535f883a1224020843ca6bb186438286c50b1d4d6e243867690ab08ac96682448e9b21543a69359903e174a385c5970e1510b620a842c9f2700c401c8f92a6af213c3ea5355845609029a9c06901594d4632d8676a69b1c149a6534f8ece1e529a6c6c10b1d4d2e1808623006a090a3dac62108c619c23cec36d0f3a213c3da53499f4a04347f653478dc21c7a073c4a30b2a12ca071c0e30012039a93dc3f124f515a62b485d2a68b07c41f1818b04314d0e36e86d90c314d061e186930e1d49ae2ea856987fa12ee41288270f8908960fa8224896b12d42b484ba8e431684345926a882307bc2e984f30401061e381871f0e421afc31c8618830306040058186881f10441c8840e8e83012c21c473f800a1d0439f533f8d0212a299ec07725d14cee2ea93398e524cde92e881c8ef321343bc53358c6a10da843c0590222421c84d530f8c460902971c41f261d421e20f811100ae01449719086a66714442b045138a06144c2c7533185ee0eba997c2ef06b11ede98a87b6a65b00640d5532b87a60f5c12a5329a4922d2c0638b0ea64f04cc0d747b9907e1ee2226c41f08994c9620e8233009a008a991c4e90aa54c8631d8436a63f11c4988531d8c7610fa98dd3190ce135b614982bc9ad735b46b5858ea6334c5441c53178c86013421d47d190361f4298ac8510f25113623a844ca62711dc988c65f26114c3e23a8450a61b04d41d7479b80920c8c0c1474b8e961e6a05ec1f90179203641f880ca5a302e40834787a5a21e1a985c41f08994c2620f844ea60f199433682d4a5f7107c97d53058492008a3aac78f0baa1d544145303803206ca979d2f30f0d4c0635282d8a5ff132c3a8878aa4e318f434e47f5a4e21fd297ec67b0d594bee336844ea5f304e40d452f7826606a2926c5ab24994bd61ea820ca5e7218c40e52f182ee059401152ef82c205c401152ed8c1e1b9a975c29305b108362d7820ca5d319a4229c41f08a54b5696a85d4a5cf0e0495452e5883e4b8e3368452a5c30f2c206476790961d9a96fc3cd08194b3e0f992ce8fe3218c3f84775907e1dd296ec5a907a64b6e3818720a5b321443e647ff90c61ffa96bc771103d1d463a887f4a5ab49a440f52d38ffe4b464318852900f209c403474f8e9e200a961c1f325854b3e1e5820ea59b1f4440d8798a5970f2494f52c38b624b0a964c293252d4b1e3e6885110714b160fa81f9020d4b0e1ec820ea58319ec34d484190821ae295fc7b1109a216295ed0f90d6243ea95dc29305a94ae632e8676a56f18cc37386090ced4ad6304860f0d594ace2fe85ff0d594ac63c1885ca55f02fc343929e90c3198c37c484190c2218c42048458ea22112947c3c1251d4ab692e8852a557170c3548724a5530f2420352a78702101a952c37d24a54a8e1b083a305b94a8611b8239075d4a7e14982c2a4a31aa4928529d872a0b5294dc06f020d4a6694283fa8efb1f0c3b8c8570ef91d4e3e281150ea61dc294bc247079e0af294ac105044d1ebe42b87aea5271084211858e9087137c29d46bb90861aea948c2e507f94a3e2d2868d0e1d4a36177928b85260f3c1d7528983de169410052878282072a942d2690f854a0e1e8816b08014a06107820b07a2060a93fc5a50e1949f60b981eaa4f707d40d08224a4f318cc33b52778c7e10f293ac79124e7213c3ce482b81de49821fcc86d07f21f1e3aa87c68e7b1cf441585faa4e3211c434526f8266008a936c1f5044d49ae35c870f1087210c934c85710a9499e0f882e507be0ff410d92658f82498e4318786a4c317140f886a907ce1ca410d925f90d61e36413878ca4bb218c430525b817e0b0a92cc40724af0e4c1ac475790c221a43ab875110a61fd43878569099d49561bd9253878e101a928c3e10b861ca41fe924f90c2218c3e0524d87aa083a3c1c7530f051db608a877d10ae1db2925cfdd1f821ac47ef5249a492301c0628a1ea493030c0658a46a48f16dc2ea52458c1e17fc1ec85b108020834391816b0dd508360f9816d041910060f9820c87ff10041c283fea48707bc2cc83b7040149060f885bb07be08622ecc0ab03d5175e2ec85670bad48fe1b483dd07fd) (ReplayFast.packedGroup 6 0x3ce3a180f2a90f0f2c200548587da0882a41c3f10441505e19b9416a9031974a16476b85ea04fa3a1c76b0e8551fe1709250a8b3516422352778a2e49daa3ec06d261551c6020945d8c6a10ea6f8cdef1be2163a951c3ef25454cfe05b933ea8a70174a225417a7024fce9f993fca7bb18c433b42ff853e0bfc1c747a58f4a4e029edc63b08754f6621d8520a77f033c01153bda5664d429d4d2b528c14e2e4329269251d4d6e1f893478b9249b2987c65b25f91f7e2d5820a8f4b1f7c3d2825c882316642085295a526514a940c1f927b5491623093d890c707cc9de485783e64a02428c64d28b9202e032880a909f0f0c9df484d8e0e4912425c45d287d211e0299444906b015c12e483380ca505a418c41727b91f5603287d4905f04d49c54827826a4ea2412c22b261d206e3819346903318d49ad420183de080210ac1f10429086e0f8821a847f08ac11f42458456091211ec22b0479090e1158242840707bc101420583de08120fec1ef03f907fe0f781fe88631054218421d83e2087210cc1f10431085e0f8821684b308b412c4449882e112212dc22d04b5205e1f992948f93118ca38478f8f921e3a3c2c7c90f091dce3e487728f5b209c3d647ed904e20923dfc8270fd91d263df87488ec31efc3b0474790361d1a3eec81b0fb91fae42387ea8edf211c3b747b1909a1ec23a2c8570e890e3e42b838e8fcf215c3f347bd90c61ef2253c84b094d0bb642882ec8ecb21443b2473b909e1cea2fdc8350bf5205641985fa902720c42fd4811905e17ea2b8c8190ae1203e40985708fc720542b847bd901e15c23d6c8170ae11d164088570894f1f8c253438f8f7a0e3a176c7ad05d900163a280048e871d0c002473b8e7600123a3c74700091d263a48004a7d71c4c31c93eaa84b07cca12547b8cca112aa14c05f285151e62d59392a7fb01949fe541388be504a197c41f065d4ede11993b6848318a4120537788464dda9c0c06527013e4e01a8f92a67f108499f4741883a1d02a3bc3eb2551113603b844ca65708cc9955321883a4c8298ec41d26394cd620e9334a5c701dc971524d83e6493209fc1f7027d1b2e38286ca89531084254420983e60822105c1f3041508460f9821084ab08cc12a4439883a10e221fc41d087d1c7e381871e8e3b1c0c38e471b8e061c6a17dc23905f5139e21184e6844707d4111422183ea0882391c7030e4549fe1e2927e8877107421d4437883a10daa3ac66908a14c5e20e9316a8e70e8c1ce8358a8bf066c011545b81f2008a163c46328bd097e326822d28b6097a160c2c1072a0b1a9f0c46327c151c601b93e0a8df006406e546d80da51ae3329308a7ab107c9ea54698cf61a62a33c63b28414a361f7928ca8cb0bf40c147a58f7e1e92a31c345075d518633186f6a8bf00dc3da92c727c15176047945ba6de19c2a2cc73f0fad515e27b9455903e1fe642b87f8a7c3105431093e0a88f105ca235453a69a4ddc2c752e580f24b929d9c1370b1d145628a93b2885f105421754518c3e19c2a27c22d04bd51361e983aea897042c04454098c725022a24c029038a022aa23c5290891200e2b88803109a204aa22c64d04b9510e0398452a8830444044543f8c3e4ee2a1ec67d0b1d50ee33d94398e261a62a1bc7cd011550d69bc8084a867197c22a9308a86301dc9ff45018a02163a228c41f00ee1142a17c65f06bf107c1af533b8b724cea3b4c84f0ed14fee31a850f27f51eee43187bb071d503632f940c84bb08b412e542d8d7e1bda405c529101550ae318808ca853194426384469017105c32c94290fab0cdc9fe452383b600f4056447f8faa213c4058552889f107c32f847f089d147e28f85750a455076032941c887b107421e5429a7e61122a13c0f30fb31dac3ec54258b5e082aa11c39505a5508620e80470875507e18f85110dd50c6618c8311075d50769fc93f3011f08b4047541b863e0602a0cc347075d505e20b833f27ba4ff49f9d3f30fb9505620f8631008e11c421d540d8c6a5032a09c05927f1504636183aea81f1c4c398482d90a220b42fd5385845a015c047c6572709023633d869c80030234000808ea81b11c433b540b882a00b42175327839e4c9a9fdc41d27f54fa69f48698a8131afc38986e4a80f1dc43c4537185360eba3e6d3710f9950161038184a80700b49f35401845a195c19f825ea7ff197c20f847b089d4fee02593faa7fb08b432c825ea7f7121c21e53f9882e19542938448a7ef20f433853f5a5b21f5a9f9c81b0f454fc630e8670a7df19c49f6d357106d4fae34d93e98c1e1b929f3c4150c5613bc21753e58d5229329f1c07925f54f86278842ea7bf18fc286935ea4ef107493b53dd8caa14d422453db8086006405a938b075d4f669dc8059107a4f5e045875f90361d7a9eac66906bf01b4228435d86ba0e6c1af53d3807604649d1534b84564d2a3b5c84b0ed54f46005800703514f3e00381aa8897107c225432f80e6113a195c32f07260caa9e6c16d0b5e14729e5c4830c6a19da9e4c3b907660ed45ed41b1836240440e290b28363070c0e49018835b06c400981aca78f4434842830720454f167738f19060e3c0a9e1c3df0b7615a29e0d3c1203242cc0dc9042a7834f0480881c1200d4f060e381bb20791bb6099817c8dd3169c2aa85e88d471bb430086e88d3f)) (q (ReplayFast.packedGroup 6 0x58ce1ec871eac634cfc2c7421d87ce0872af2c5b12bc958362d8960cac5f0e541c895a984c656a2b16c64104a9583e2d8960e85b7098c14242d785b60e7416b562b82da5092afdc3d12bf54d062ca874d268158a626f87bcac4f09841ae5625a69a139ab11c16d0a3558862cd94e8ac3f0fbcb0ec2612c3751cc16a56198d1a0b84aec56178c6e0952b0ac2e10d1e5762b09c5ab250558464338726ac1f05acb06c3d9080157de2d495f6ac170fac16a5609817e0822b03c3eb254d58161e594a88eaf171c1f380ef0ead580e1b18406ac030f3496d55ff879a1cb420655d7a8ea4bec1ac4859abae2162afec3e70b8e1ca2091c0a502451d5e35487572b4d57ee0b58208ab2b0504aca55f987d64a92aafc3c12abe1b443c2885f2bcd545631c95150d3957de39692daabeb168438755f38d8a139aaf8c34d00ea4bdaaf7c3c70815087692f821ca60303a498055ed878e3bf2af5c26105a957a6320863d0e45579e34985a10e2157961ec92daabc74974ad355e18b424d02aefc3d9041957760a084f8abb7128c25b55d987c2210635485c31081575e3fd84faabab09ac9d855d38e8e2052ae8c3e10e4d569e2e195a6a9530fa4a5455cf877e1b4438655cd900e14eaae5c24705e20c92ae1c0d72b8557262e283e72b4d571e1238324ab8b198433b55c381a2008aae0c247050956fe1778328ab7b18ec21e55bba50a1c3aadcc5a90e3d56deaa784b0a7334e6439355b5894612c2ad9c5ab249a100402180d302ba008aad8c2eb061b0efc186870cab5f18fc21d55ad8b561002ad2c3d52b4956ae271813eab5303fc16955a78d521ca2ad2c5ab2a91568e1e285a50d0e1c3aad0c16b0651567e123959b2b3b1c4c15f559b848e0c9aaccc3c92ad9565e06c92c2ab2b1b34194559381b20822267c4a3099d56460388022ab1f0254147558d85660ebc17d953d8c0254f2ac5c4d50bdd56263f685ceab0f0c7c351484190821ca2ac2c5c924f5560e1e6956caab70fccaad558187ce1c9cabfd25f043555f6334844aaaf71fd42645579870251daabbc14d04014afe3038676861b4afc186557586f6103aab9c7290fea133a342c0bf253d02ee16180bb0d0a12a2ab8c17908011efe3df886a8f5b1eb4435556f8ff613daab6c3eb081955ae27f858eaad316aca4355678dea1c9aab2c57d0a31558ea7384b0aac35544259555f8776166c065955d82b20812aadc101268d55662ab95578b4e17aaaaac381081d554e08082d8aaa31fac3c04807900e21aaaa7c7bf10b95536254858eaa97216c3f584b6aa930364107554786ea101aaa2c2bd052e1a62aa1c51d0a32550602593daaa4b0124a92553f8c721b9ca9ec60f0d31494e1f4836f24a554ee1ba840eaa730624377835aaa6f098416955358b564b3a827c5ab041d3c9e03b930a9dfb0fa41bb840a8f1704543b7878a9df3413c77e806500c63be277ed04f1e4e018477e504f80aa015c02c904eaa6718bca685531839a4eba3bad4dd06061dd28e3c6330c6a471aa97c053021e0212a96c1c3299e1e4c00054b38266074402194b2a4df01bc937544d8dd61b94177944caa5753440889372aa531d7c0005527826a0bea3cdc5110f35549609b817caa4700ac08893732a0154860e490878116421c000551f80e651aaa1bd43727cd4f8601494490f9a4f82a8ec04502552ea627a8ba88fc71d443f1551b8c861204a1055198c9a19c2a8bc64d0f69545630786eaaa270f2c203551180a61d649399444847b0c0411e54f78c8653daa87c7a308aa1d7c044550d8c5a0c1c042950b8f26090aa32c62f28c9542609480e2aa0f1b0c17d540580865012a82c8010a6d540e0238438aa03188ca6854ff8c86013421f54fd8f860feaa7dc02d011553e630785ff0dd5512e0138053289553de026843c82b7056c12153f78ebe4fdaa7ac46d284153ce31094eca9e3143c3a054b98c5e52e2a77c6350906508293bc04b24ed53b6217842d0b3653ae26f94e9896e539e3f587e2a9cb18b4a6854d58c6a5352a71c65304b9538603c931ea9bb0c0ca6e54df8c5e10b2a6bc65f29ad537631682428f6f0bbc1ad47758f6e0db20adc77502b5536e27894b6a9b302249bc825ca9af11dc19754d588e210ea9b4c0532852021e9b480868ec71cec3b180cca9a707549a954d180620a9c9aa54cf806e0c0412154cd8ff6203aa63c03908b2531c12154cb85de0fbc1ad54c987d64952a63d31510724ee2a62c5a70a36530e2be85e8a98300e431794b9060252fe3e9874b048552f603294bb8cb20972a5cc4f1085d52de3179355259a10baa5ac3c9080e4d2e1ce82c288ff511c294847ea6374d2c311931a889f01b422747758eea1e5aa59c5110305519601c842f048613a4a3254b180ae5122a57c65900ca49cc12e54ad94a62954a55c541149d516e099945b275d142e27286c7027d14062858500a88f018ca2354a986ee101aa53c52d294b174c3a2881ea84f017ca139428a9470bbc19254a18a92294a07bc29b0c3103d63b480f7000603d2a4fc13f0045527628b843ea937181c34c549987da1032a4bc57d0a3552562d4871aa9271dc49215491872a083aa47c66508a552362d3851aa7df192c223862127dd522e3108670a91320dc9dc4c6982ce04fa5d4c62b085d2e2e5c58ba9031631a25c5c18f031a2e2a3a1c39106c1) (q (ReplayFast.packedGroup 6 0x348402586ec9c3b07e40fb93251a52188c35993b91a8634cc69b8d9d88da51aa67ec63b1c3a367467e4e1d83f207dc992863b0d6602346fd4d9d8c46540498c8ea699fb548c35980590d3a33f433d8e8c884b36ac21280029aef35dc33386631c4135de768866b1c3533f622986650cd23b42679c05908911096212875b0ebe4b6441e8e250f6910966798ecf0c42109496c88390d661ed49dc86450c9a114c6998e8d1c16512c1678d64884b00b431084250f9210bc9f384e91b5e36740889087011206d467e805703e63874a0d8d7699fb3674088808900b2421c0df81b503ee07e411a827119fa35fc0278eda99fb07cc0fa8cfc9b3b07cc6908d47063e06040da81cf011601546914cfdabe2060418f8d9c99e73b3c6788d0319e6193467e827119f654043cc87d11c4933ce019862103ee07cc33882c7107233cc96c9315085e4f9ca9984e91a2a33ec18f804903093b3e31081f703e63b3c33882c7107220f496c93150ebe3b546788cf3006654cc21793e719f613a468a804906460612767c6450c8e50243ad92fd1d9d502696c8e249db7107c0114ed5805a0724843966e9d9f344c6a1802d2a41389632686490c8e1914310866f2cf6389497e8d129c4b00b4a01842f09d2389497e8ece9c4b18e47128ed128763b6a712c6390d7e502476a8e252cfb19ec9bd567b8a7e59cc4c7567589e22372b39c41d083e126a043c087106159c631086231c5201346f44ea78c9219c271ec71307520e5c9f586a31bf3094415e4d858c763026240843a97ab0164491c1c901152066318848d0ced1d963c98084800736ac0018dce8ec311d4a354627815e04340664003872e0ea416186270ec2000c67b8765008236d41558e3c8f2b36ec22c8dca8ecb33c4020803f007a248c35a8d3d0eca1e54b3e8c068f2b196c24892788ecb34846948d31072e15ec1d285891a8e0cb42908df88007000c692447180b20b3c69586592d11000e00181258d6a372a001c11105561d843138025072e0ea416181f3074a1d9411d822b0c5253443c887990ebe302440c8003082e0164a95808508b6398c753804b065a36041838b0517a203040a1873a8007302431494d10f321d7c3c8822b0cb60444155807d004a0e5c1d482c30006115423880850f2a0494a8f8bd48f2b00940f98a1913ea21fcb3e80c100961cec0a18d8088e3014c6c240038c5253443cc875f0f2a1d9c08882ab2a56512c00180cd2cfa359c73f84712a3d20663b2862929a21e643af87610c4e009498988192a56512c02c80571cef35941678e0a9033302432d845517aa116c22f88192796399a40cc65b103239ec2f384d297ab0e5c15583a905862f5440c8e5f1c7b12bc6034bd59d2208ec1cb857b074a162474184651cbe012c1968d7f0a3a0c1c2798bd498133024155839707520b0c6034c098c520094604804b1c7a115424184712a56016473f4e3d8c5253443cc875f266a14346808d811d320714843952f08be36166b3951f1cfd340632d93ca981312bc31986290cb659f433b845508ee54ac02c8e5e8ecb1d8432d81110556189c012839707520b0c0fb857b0b1207e43b28d01264a012431b824d04fe302460384af2cfa392c7038d7d0386015c042875924e6023c73b86bf0dd619dc246851a981315ec1cb81f30b121c8c2908e3d17a22c246048c010da205646c24e3d895e392c7398d7d060a1a2c5ed4d0185560e5c1d482c3180e196c2578ded279641f23b2c76104ea0b3c71e81110556189c0128d5b20fa02bc680875b0eca03342578ded090659c2680c053004a0224680952eace301f409084d49c7b09d413c8dea9bf313d41838bd49a7f0d349e84d01838607240de8d751be6363402594311bda116c6f7498780ae538a3b0c6b11ba5189e6e7839707520b0c0fc81f70ec208cc011862704765a141cf967305a91d86b42839707520b0c0fb839f03f21d8449182d5046a24cc0114923924659c469f4923854e0aac6fc4761872e0ea41618e3d1a5a37a415681f703f2248c2578e311c52107401182350c0a59ec21d46279a5a38f41cb83a9058607dc0f981f904664c940118e29083e12bc31380331c5a249446980c311125a2c4c3842d01521f4c68087612ce95a2e22c845b1c720a046805689a58a0424a6c5687a6f20222b42c1f703f25a0401196838c16184435656818c1a184c356567f87be0fea491c1f703f2248c4928022acfb34dc2578e62acf7120c2428288acf30474962567788e611c414453f780b2192c31093f7011159d602c8088ace71074b3982ab124a12bc6f682750d6a39aab39cd2904ea1ad469e5671855234a2b37c1f903ea0004a978109020e347a40dc5ad07a6206ab36c0cb040559ae1308379051959a62a68a40accf18ec31c8518accb165c94c870eacc71c1c340858eacc31664abb565fa586010cb06565d8b7207bc2cc874484d309a4144565b85320b62b2cc5952bb51b7e36d86df0c31595e30485fd0dd5595624f84970cbe114ab29c5992c8159461f881a10441201626587511009593e1f881a7044159362cc96412c974b5c2e956498b6e591e2cc96410ee74b5c2ea41158bae04543b98828ac8b086cb21d2f30ba559061e080c3040558fe8d38f6708b64742b1ec6090c1618343759395004558ee13082d6ac73099c1ae56378cfa12a2b1ac0930251) (ReplayFast.packedGroup 6 0x37aa95fc3970af61a7c34e86390e3d3b5624594709da30714922415b8c5a0c1c0ad419183221d62741c1bd066e54bc9bc82589cf718fca044e4ba4ea4d5271ec3a9072e07cc0fc80df01c6011415f4df788b6111a3b4c04301b91cee0fb81f9046a01e401145f98c5e00e49b99354832308b43b4927304ba096407885f903221cea6f3c55b089536be2e3821a9a0b16941e2870e910b49941fd487d9c7211847164879a492280a405d2c728a11d9622f880a82f7000c6d58d25021a04446ac806719ed000e001817b1b8236ac692810d1bed000e0bd8de70152028c6d583a903ee0e5c0fc8003004608cc15e876510f9000e6e0817b1bce11e40018d47015602a424884551b560ea41cb81f310f221ec6928db51b9636ec3108885057a34140658880910b0e5c1cf827304fa369c2038daf00ca22141b4825e9a0b368c6da80390c5e3414a994df7acf235626f3c17b1bce370404e84d49bcf07dc0fc8de71bd7180c30280229bcf07e40fb8de700461844001869d02f637041d48397057a09cc1d4839f2cf20b4a6f3c00307520e5c11986131d05351e31d8041090a10ea685c4ef13851e563ca8db49a0b4b342164d038d66350a3b2c7651a4933c66f394531bed1d961538da2884b180c681417b87520e7c68282d519e2342c0bd8e7f00b2351c6d58ed11a6e109474e81f703f208d471e907d054e09e472887651bd6008c20e8e6308b64daa6f5c0591c96012c22d8e628ecb39446c08deb047b1d9411e4e4b854e0224a95875b0c5e4c54731823d1c9538f6678842504ea3a726a3c1f703f238949928d149a5718c49a8417b884a372c6958279286605ea698ce9908ca398a0bdccf11d5a39ec988847b0af64c7c0fc81f7083e34ac11a8023004a36ac0018589257e34bc6988d391daa1d6c96c93e71a8e1c4c71e953f02f6146a95fce7b262211ec98f8d2b19e236ac7318e511d323b543ad93152a6609d483e4ecf857a1a7a741c2bd0d3934ae6958e7b99e2342a6a7c08926f2538a695cd2b19e234da695cd2b2866353a725c04b1b0137ae6c081c31ca1357602b943529c5353e6d58cf11da234ac0018631083e0ea40fb839703f2353c33d869d057a08cc9824d4f804e383c02b80890eb249cca718ea29a5733c42128e9c99e310946788dca99fb34ac70d8e0b19fa357268ac027005a34c2678c397075233c415e8d0507520e7c68a4d29872e0e7c2034cfba5da1a6a678cd0507520e7c678827905a933c668283a9073e3454001857b072e353c0fc81f70c621a7430886130046009467d8cf11b5607cc1d28589009e0c9c95f848d0a3206040da8455091a37ac6948ded1be637f484387cd280537ae767848d08ee37ac725875b262a537473995331a8d353e0fc81f7000618c434e86110c26008c012869f19f633c46828dab07520e7c0fa8713257e11542468477269e0b5413a82791bd6041c22a81091c96353c6d14e4b8112000402c81c91d05353e6a7875b262a54cc73d4deb9a5e39347258deb00b24dae317952aa69f048495f848d0b06000c34f87130af617ac26b52bf8006346e31892bf0d3933ee318869d0c0e4f2a678cd0519e2000c6d58cfb0d3d03369a780cc99f70ea41cf8cfb1a2b09d416a4d038c221a7267dd2e319f60a9c13c8d1b1a0633ec1cb83a50e263454193830317b14b8e1d4839f05a93a3693a825c9ccf3a3422f845b1ccd3a3672f84651d05389601580271a5134162128d051b95344e02c936b2825341e32d86ac9a0b4c3c001442580060ea40fb839703f210946898e251a0a4c9415e8d1e9a0b1154a358d0508d2119c23093f69a0b341c22c8d049c4b342c2128d1308aa1184a358e7e9a27109422a8dab1c4a344c23084710cde4bea689cd131b5538962128dab1c4a344e3598d129c4b07e40fb93251b56119c709c6b31cdd10966d584250d66374a6cec05300aa35a49718d5288e31acc7464425884a37047098d9d19ee36ac2388111004e000c712876125fa19143338e0b00ae5a2404495111ac938962128e131b3a07e40fb93250cde3a0c712946aa837199435653f79cce1d8472f4d9d800619ec67b8dab084a370470984710222009c0fc81f7264a18f402c80890ebe20f46ce93b90c3e39cca1c8e7a9b3b33dc6d584251b82384c2388111004e4fda238c1f903ee4c946d580030d0e34e4698802d1db6350c3b08d9d08e234cc325805926d633ca76dc6b31b5511c601687611b3a11c46994e139b8236ac67b842500061a1c1d48397057a1acc7098d391a52350c01587611a66192c02c8d9d01121d649ab8cf308e234c468fc63b011911c602c864b03da4db404485bd0eb611c496c8d1f097e53ca709cdab0d66370467b84251c263b6c02c95231b45384e6d58e130ec2374a709ce131be54bee97d8288a813120498cc50d086d367608492c51b393b6e2c685830af616246f895230d66015c0298e771d19384ea9186b300ae014c75a8e13059e35a2768c1111a6d3b3e0888d249b3b043c0888d1e99fb02bc08684c7284d10966d581f703f2109467e8cf11a0a4c9467d95010d664c54689883903f207dc9928cfb0c464ee46838d9d1a1533f667e8db49c4b000c710c49b1c3b199497e4cfd9b56000c1d481f7072e07cc0fc9325057a33f469486230056387441c883d262a1d7c121966f05fa06d40df81c51a46)))) (q (q (ReplayFast.packedGroup 6 0x41f472894c11d31211e00393fe906b197c31887db88ee19da2c6c007286611c603e8dcf10fa11c422a94671b9611842338e5f0b1a001c02292fa8b1b107c6e781f303f21cec0728e07053a0ae43268ded106a00ac93a88248af708cc022802288e3372c43e807d1b9e07cc0fc8471083e15ec012802d005600a439d87db01ca34fc6f8457b88e221f42c688470af634b44238dcf083e110439d82cf008e010c0228d631cc638a46be8ded00a6043c9fb8089038a1d6ca8693151a6e39ca2bdc87d08e2163420f857b0e76011c7098e288af721f4238858d108e373c2bd8d3f1d461acc718457b9c52381c2bd80571c52358c0878d1f011134fe31d94f49a3f347c71448479b9e001c028807900e64e3c4238109284e022470395111ac5163623883a9073e163469f8d4f80e60b4a423ce31108e383a69fc58d10fa34b66968e0f00ae34fa696c3a9073e34b41694d3f8c9a34fa423cd67021e5a1c4234d3f87520e7cb4482d29a67043c0444d1f8eb249cca228e1a8af703a4359857a8b1b11c443e858d1b5634cc03c810f1a3d34ce20f873b008a010c03c82cf0f9234cc7188d3d821e359a699c10903e61d84071829d1a66014c08793e11c6934ce6ad94db1ad11f266bd810f1aa1163643e8471083e1cec021866d1b9e16346bd86b325fa360a2c6c471083e1cec43e804500f201f40f9858d0eb64b6498a8ba90f9234cc1678d3d20fa209414e95089a7b373c3b08df31d7234de4128639053a0232699c07907520e7c16c80e90af61acc699458d8cda01e4044800100a607142c682cf1a3f3b6c2bd458d80a636746b3457b8b1a160c2bd85891ad634b47514cf180ae369a3edcded1afa18f415c825506360a32238c87d1b9e11c433d8d1f1a6e0094016802b0052357c6e781f303f234f407282b920fa37b46ba863b087e361428b8df30fb637f4678936f109534de0f981f91a7e34dc08480de9a6f34fc6e781f303f2353c02c80890eb64c540728d37053a209469e4d3780b202243ac92730eb64c5496c8dcf0cf602fc0f9857b0b1207e4072829d0572209469b907d19e237b411a8667083a18ec21f8d850d321f6c9a1851c9a9f373c0f981f91cfe4e3c08d80e51aca0a7415c80531bde02243c988249a7f373c33d8d3f008a010c003829d01ae353c98a88251b45353e6a781f703ea1d6c044808b021e06d496281ab1aa206dc6a94d4f80b2015c0298e769a7f01140218047017e07cc0fa80e30212353c3ad80890002016402b8055036a397c6bf8def1c163644310952d1a7e39326a7cdcf262a353c6be8ded0c46090c34e83070c7239ca6a7d2d91b9e34dc6bf8ba91d2218e434e4d3783da0164325808926da1d649ab8e030891347e6e781f303f238b402c8d371a3e02243ad92d9262a353c0728047008659c47148d7b085e2ea42748e4527d64afa6a7cdcf053a0ae44128de89a3f07cc0fc8d1e9a6f01640f981f9021234dc01280de9a6f04240f981f901be042432580bf03da07cc02380452ce238a46f480e3053a20943c8879926ae1f442238449085a128c2de94f288e321f423881091a9e38b47208059271e009432580bf03da07cc02380451c5237a4071829d104a1e443cc93570fa234da6a7c1090b1a160c2bd8589021e1acc6b5938f000e4b1269bc4470892130c25e94f288e321f469b8d7708e2373c0f981f900b2192c9b680890eb61d6496c931526ae11243598dfb1a9e209414e80e49c0716f43108e03085937ee2de80bf03da011c0228e6f1bf61884a6f8e03894653b269ec1f303f234f406f80e5023637c615c907c9aef373c012802b0d66353a6afc58d03e6160c2bd858903f2340c6f84d4f83e607e46818dfa9a7b07cc0fc8d031ab534de971887d1b9e07cc0fc8d371abe347e0128d1e9a6f01c4699ce311a5b046c9624d1f805637a4681c2b901c921f60018d1f00e234cc43e8e1b1c0521f60018d1f00e234cc6e7937310fa34dc69e80271a0634b269ec00300a205eca384d37800601440bd8d3d1c2a3b0c0138d4e90fb000c003887d1a6e3ac47434d3788c2512a699d3730006001c6e78d371a6621f4735944b1d0d34ce68f800300e24dcc028817b1d3a35dc69995211c1535de0bd800300a24dcc68f807100de3a74692802701121d6493993571b1220c4a2286a51b9e35dc97e4e9dabe23a1a69bcd1f26e63a74001807100a234dc7438e0b2a66511269bc00300a205ec69b95f19a7a3854013865929b134de001805102f634daa99c00300a205ec3d1875f0112009c6924d379a6e383ca90c02728e35a1ca224e9d9d3a118473f544b88aa119c98b8e5ea88f1884216543b8cb220d29bec26300f5347e00183a9073e098c169487da6fa000c003887d1a3e1184758ce6b1d39347e74384671cbe347c2384e6b88c2117c22d8eb11b0a39aa71ccd5b285237ea6afc87d1c5a357c71c8e410c8e50d6263936ca84f11b49ed5373873e000c03983a900f20b4a70dce150d66386a6cac46d262d064603b80731ace365469b8e0f26e6009c0578190a6e7512c692536ba5aa1c3a991c66725f933f667e8e029b1b20fc36a47db8c7610746f98469046a16340fb85830af616240fc804b0e76008c6f880750c9636340df8529288e1f6c4069323087d4d3e39b871ea64b046400152eda71e000a966c0070076000a6f5c1f703f2) (ReplayFast.packedGroup 6 0x50be0af802297232acc63e818d172150a639c90aa8d970bcc36554158d1a3012a04c2f10045500e366832ca7ff098c08282d6a7ef011c24f53ef88024fbc10740f7a54203dc1d753ef808603829f4c20f0802010c9d1484f85be213a9f0c24705114d269a4909ca7bb107420f8494842b065c10a46fd8c0217f437e430f879e0c3a1fbd26507ed4f5e023843ea76f00640d75373a4ea090a362c6c50c314dbe26b90ec9abf357c945534389ae4272992c0ef0b8a086a97fcde325190c3e15f830f075d204e36a883f10254bee0bc82109bdf16bc6f752e3818e576a966c4e10a314afe3e383faa48b1564b11484f87725784427885f07161f1c1fe51c787e20eba843c18903c938961e88e249db7065c2e082188d771a2c35d8ec38d1657d2127c24f051d3ae614c8d649d6b1694b204eb1a51e169495896409d470a4c15f4e9d806a543269bc4591a6d3a0e02b8e829d330ee4b32492380ae248a5eac45f17a9344e22f8d129d2318bca634e8788b24fba73fc63f086d359e2da8d669cef187c753475d8c5a1d726fbc0591bed39ce07f96349cdf171cac04e6b87a25682733c3bd2aed398e01390869cbf0f3cacd4e5988d252c2728c039296d393602e825c85db08c417644a78832129a701c3c11c05372e2e38dca9b3b0f946ce4d51878a3542722c03929bd390631891c69c731674ae74e3588ca500a5d4c037175138c603495309c5b0f0caf34e2987aa5522712c5af2ae120c603188309c370fb49a3481783ea205a69fc3cb0419348e31e8d3e862f0c5c6914d038c7e340a70ac3cd2bed384e2d896329c1f01349db4e0bab924cdc9234e078b2a1752701c5a32cd937f62e485570bd537ee2d183fb0efa59b26f9d31728ce0af26f8c20f2cbe03826f7c401041e02cc9784ded84ce019c1444de982ee08426e5c3e70e4d371e1e285a50ee249a4100959524fd36ee1e981730dc20ca26d3c261276136762df95669b33167cb204d918b8e498c92e821906761c9a6a7c5a31a9d360e2dc85d29b030f54ad94d7f81b257ea69dc5b50b32174a69ccd3b1a72163a6bec39d07220afa6bdc3d1041935de2e0818d043135d62dd85d5267620743529263273a03a410d4d6b8ba635a699b87269acf15044214d6587de54da6b1c4a30b3615c26b0c1a107e20d5a6afc3a30726356612382be9aa70b5416c80b32b2135462d282029a9f03141014d4b848e0a3a6a1c6f5196934fe02282b904a934f631c967c9a6f00b431092450c9618849dc802d107220dc96c9357085e15146794d2f8b8a4bfc10b48058b7a137c40285389a5700ac31192449a4704d4a834d2180ae511268ad2d9262a5192681c04b2939122e245942e99fb00e4317842e99e301a409981cd035d21f60c6818f172515ee0fb81f90af5211e31c93e890331c4c2f3872e8fb734940858d588f4b011c072475d860e090a39dc63b28110cfe19f89648be70e04142458d80ce4c92261cdb51b8e115c6dd41ed815a077c143405180a233dc6e092cd07520e7c0f6800300d701ac03382d288e301943d241ed823e4e3a0c8c0390c5e4d52028cdcf00a211c443e866108aa4f72028cdcf08e218c402881910cbe1f6a028c051032307b46dd405180a216342388dcf083e1ceca0a819109864b140848cf11b6a107c0fc81f7004608cc0f980e5053a2062261c39f083e163439d83a905a5064620f858d0e760ea41cf8d4e80a307b42c6800302f6014400b8e7f0e7606420f6c1ed0986345471294ff08e2130c0f680270052348468a93fb1a7201640bd8e2504fe34bc0e480010eb24d5c9fc8d4b0cba1d7440692731b9e000c27485530a52348c037807525fa211a261c1ed0056368c6e7858d03e607e468141ed80b216342388dcf03e607e42f98d3703da1f249c7811b01ca042414e82b901121d649ab8e390bf2358ca148e6e83db34dc2f980591b56163423892e303da34f4044875926ae359ca148ea283db09d411a80bf03ee07e40fa8071271a008c084841d00b202243ac93570eb64b640f68ea31cc641f432894df0c5e4db422484a3098653b240cc5f91b4517ce6e78471261e206402c817b01121d649ab9273000636ac2388cfd108e01d469585f30ca2350ca9582751c7134ae02c80890eb24d5c9b684491a5636642948ea3091a3ad2695c4c71ace354c24685291ad133f6001807125c520666e784711a5601640bd80890eb249cc31888192b8a211e22094bb19f9206602c817b01121d64939800300e2374ca718da68f93120c9ed458d9b56001c00180450086011c01284711b9e163443e8d371032211c13c8d3f00b2357c3e481c31aa2022c6ad875926ae38e26a8ce6f1ac6043c9b447c9800e000c02180251b061f246a886512869357e72c8d611a6319446984d5b9a5a070c9eb87989a7f397c6bf8def1aca3934317810f2a59211e0038003108e07d49c648478236370240cc661000e000c0238e671032211a69bc47110fa198497e8dce90fb373c43e84709a63043ca1a487da61e4b8a3d2c6590f49211e731845b1cfd1636003800308e2373c2c6883527fe010c0238e631b02011c6988057008a0094423875b25b241f4a5c8e98908f512474c458d88e2001c98984710b1a369c4238279000e000c0238043008a21f2696c62f299d347e68f89e1029e27da68fc15902a6277243ece631b02)) (q (ReplayFast.packedGroup 6 0x21b495fd6d9257d5c761198235050d5c6e01d80dea54f0fb49534291829a0d9c1485719831e0552b8bc2f506b55c560a69288ae270fb4b81c3c908191da63b48c1eadb70d9462c5259a4c649746d795fd01d249623a9c75307fd1da65b187690186042407196db1f39496635282dc83fb05340fe476996c649641888c5905c60fac06183cd080e0f34381810907023e743b49703201d5c4635f86f8ae1f31bc63b970d8b46576ab85c3e906ea1022b84c65f0c315c1e1c9835aa80b010ca379404ae0b16b43755703829a2ba2b0dc3ef04c20dd4b81878d10d6372cafe86ef0d4a586ab81c37507ce171c6d7821901d20624940d2811ac95c0616a837925030e8c6d341cb83961dfa3b4d2810ed15b661e296d8a7370bd46d352e389c6138417d5259a5c633aa3a4c26107da49620aac3e50dea4e6c6ce4147828e05543a456ff8d4a1bbc39256fd95d20d9c64152e3a5c6307a67dc63919f54b8e5b18eb50f021fac66d92e319955bee13582d2adf30bd41d756f7a4c64974a8683a329d95b9631b82c0adb31dc49349289060a49faaf3c30724fd0a46733877b0efe1e143dd87b110be0a44af356cb877a167c0ac8200ad930f741fd52af878a16943b89269255d53b61f394ecac0700f40be55e786121c3c11d8687057d567eb5092b11d853b6e1f18edaaae317f437352af9aa24abc38754f387ca569a36bc13905f51b4e31986e68623567c18892532db6579a188d5712c06583c36b95712c0658342d886d307e607d41e987032b3e042418894f288170f4cb5b840aac07580cb64959f2db65b2ab01c37b2ae20f4c36983f32c065b24acf96e4a9e755c41e986d307e6101aa03cc8327571bd467346d38da65324ab894f32586567c9d58f9d2db20b945fa8b9f1672318c6479633280e380aa79d4c90da655c4b6486d7a8961cdcb5b90bc86230c441d782991be11b4eb7b94f28beb1b5c2fa86d2adef55c41e99606adeb0f84ad3566dadda59b407056f3800e05fab78c2d305b24deeb41937aaddf0b6416a807127195bb6008800701c136461f28d910ef55bae2e383e704315ba61e986e10b5a1c8a6d7c3e71b5d5b9e22a8e44a897512c65456e5a7563e7ab71d2f708015b861fd92652c655b7e1e39382adbb1a7c88256db85ca0b8c5fa56d995820b7c5494bc1831e062c5e056d78d4a03a416b56d580ea0b5aa96d52d0e515b4e11b823505a955feafe83e70b8e55fab68c06727195b3613282d68e571bd439553718e0e4dc2164c2c927611e2e077878b2d995b3e92e96cf0d4a57f2b67c3e303e2498c92e8daf067a03a43dd829105b1069e0d381a500455b361f19324867b0f942e38dcb067a0862acdc0432b355b2e9d58f9cad93567c08480e2ad6f5adc70953aba756307ab63c6870e394eae06193aaad8b0ed41fe53a58dc24e920e5c779039526864ce89a100455b0e2df86f51b3a151426f818f2b995b06429870eaa1b171c1f3926324ba54328e3c3f106b11e9e17791c6855f1e9c15756bf87c20ff2b5ec06f03515aee942927ead731e0c43556ab8312072aacfd59f2d560b94af356b7863e5832b5ac73710355ace3be83fa89b7136c87656ad8b3e5ab2ac0c3b72b015ac62d8960d063e1c8aab9c5c32ae55abe2cf83b72d5b053c10056abab3e32a2a79d4f3195157560d195d4ab3f0f3cab8837b080e0dec1e7839b073a567c20756a9887e53fc02382bcad4f0f3c128966eaa431bbc0c49520ad4b03140ff56a38afe034c05e56a1878a353ab4fc3c5251155c6ab88ca92d3b0decb4dc72f081d3c0637a818f1e015a665cf882b193154461f385c72a2257f2b4bc6a92211578e1f295e2ad2b11647aa525f87ce497a802c2ef06ad3e2e802917b021e3e2aa01c3c52805409e81381b720b15a4e4299691a4ba3672b47c6e5064d5a361d182bcad1700ec056568989ce163ab43c5c107ce36740cb9510ad0b43c487986af21dd59ee0a081e6acf3139cb31567180d206bab37c03b0579497e14982d3257603a4352925f1b5d59b600581aeaccb09b416a564188aa19c292fd25f2bf955c6ab88cea8e1b13cc386557185ca55c2945c3f3251558d606d82bc90871514421434183160d0297dc5af25f558ce2e39344ac470f741b483faa8074a2493f81412805573e0a095ceabef0a5c15f55f585e204cc19255f187460cb2acac3b90e191bfe37f8de4a9e753ccaca55e78e6e42aaacac2e52b29573e05f81fcab2b0f845b183b72b2a0ff2ad9d32501de1e2aa79c16b29e6583467555a1a892353aacdc24d06491db6062876cab2b1f0c3b89566ab230edc6a755818b3e080aabbd25118ed55c61dc925119b5559e5b18d4f199555260308e8caa73011c28d553780ce01bc0f1553383ae0892a98c3df264954b695f886caa43372ca88d25f043154366e59539043154263b882df0f860ff2a7ac239281153ce17287092851533e1f094cea9db57f49808daea9bf4ac46a854db8b224a0aa67c85310be531e6c892bea8bf067ca2f54bb833656aaa5cc5a50e1d52de0fb82f1251551c62d283c528e20802a19c105286552c689e906d066e4642a4ed5e12a9e4b8aa38d2b124fd1e9e3d38780a8cb058c0ba8022a897320c1b48ae8a8931df41fe53a587a24e92a22d26504354b8e2d0869325c503de1d18395075203daa1acae3032e2a02a19c1030045) (q (ReplayFast.packedGroup 6 0x42740878f0eaad7165c2cc859516995286a5089ee8a131424ab557738f9a248a5adc5970b32164c5ad577199222fdc7018b3aa85f010ca17576f846a0a12bb6c0e502555dae3b88e02aed3473c8ff84611ec95d9e31d93d6aecb0edc1da83b916215d8e7f697631f49527e0ec81d3293d5d8e0858f0eaec34bcc10c575f8b76590c10c575d818e030c57b544587be5112badc5b50ba55d06ba08ae50a822b7abaccfa502223c3aba1d74319495d5e30484e6aeab01bc0389004aea7165c2ca8bb6aea3165c2ca8cceae9f165c2ca8c92ae9b0f440f99409a54250241d7574b80da04a2ba4c7ed0ba959a6b348a4ea95b1734a56568f846608e430b86052d1d5d1e2dd83df2e8b1754979821a998b165c2ca859319895d0e2a08c9eac8b16ec1ef9644ae8315242a78cdeae7f16d429b53b780224edaafac2472be953b692e926305260fbca76573d8b5e38a2b9dce030efa5b12b9cc6150c061baaa96c0a5025152e61e2877124d23544a5c80bf2a595cde956870eac73068cb1c573582da08425e0c20d0dd52e465e08b90a58318c496052678772499a72ccd2126f23962b99c6410dcd356e0168d5aae63022c3c99354ae5f16bc107572d86ea0dec17d543580de06aa5e0cbc1286958d61249634ae57036c0b48208ae2b0d441c1570f8012001c08346c5a5261b142c7570b850e0a140558676ae0b0f7cad9424d86fe093404f8284aabb0ef4aae47afac1a05743d79650aabb167caae56f78b5a1462b4cc6fb22f54e6e0ce939a87f30fe46ce563386ee103aaf7c19702a952661bd95ee9bd316bc1ea80db1bd11cae1f2872aa7430fbcb7b535d829e408a7f1c0bf25850a8eac682a2999b012415e47afacbe50ca3c0c3b90e1d1c4631693548d874b0cb2f8df12746596a204cf351e6e117479843418cd24d72185c2eb06ce0d02174c3bf0e210a8e66694992d320ba4af28e1307b216c438187090622042415186952e1618e40f983eb05264a843c083af0d860c5c30c821104ca348c95d82d30cb63f8a151ce1307b25c141f5840906c60e041888c590d9a2f1c9d08c8315d20bac1f381f12c661e243d78c1f19b60eec3c5838f05460c2ab82c3d92e1552661748ccd293232a2b6dd60d2cbe060aa4cc3d92931333617496db199a5a62b7fd2691d8554861f7826107ce171c6d3952106b13336acc8cccadfb0f2cb8556e1a56651a2b6dcca9282b0f2ca4c4ccd8d3e4414610d415199a1a3c61054158d165052b68c2710579579e3528f8a93ab15642ec478193aa1e04acfc3d7075d563617290aa9ac309841bc8d60aaef5b643c45289abce4a22ab3c2bd0cf618f434c50a5a146429435790a0aa5b1a1c16055078d861b9a3d8c3c52b3d1da6021817c85d31da417487b106222f1c8b58c590622541c5e383e719520ecc1fd87c124c64c9466d550799525b6c64154b187ce5b828b5c26107de497a7f1c2bd2da20a227c5c26107de4aea724c3e12a59314623c80ac8f630ba43b487b107ae1cd4084936e92f30fcc4bbc60d0c261ab4b69494b85ca1c823d8c769052625dc15e824904664a7c1f981f505d21cdcab387b10e061a541d796ff06221e0414982bd049208cc08494332aee135c09c916b1fc6314408894b104fa3dc23d8c769052625dc94f83f312f20c443b482e90e6e0a4c4bb82bd049208ccab3894b07e607d4a1987b118a24aec430970f18b13146084827309ae45ac7f181111ee125de0fa83f30ed20a4c4bb8703075e4a8417483110e6e5c1434a86971a463924b7f81f507e61c0c1d781092722135ca838047008641f481a91b10e3e487c27a85ad18a139261f982612ace4aec01d86ad0cb60a224bbc2e90e660fcc0fa8769052625dcb7e8e491d4625e418887332b1939263b482e90e6607d41f989772dfa0a4c72492eb05a609cc95a88611f1655de188957718553e2e9d58f8a9c931da40848e48ae1f0ba439995772756443aabbcb2b18c60ef41729576adfb0fcc13092bb2566559c12494691d45559e14996fd2acd5bfe975896192c20b4ab7ec3f3052609846b282f525765a0ca1956f1876e53f6172925098a30c1c6284979a5d64c8c169496184ca1ab24a5c8e1129625e44ea8961077a0f84957836529f93926081824901bd25de950897705ca3922ac6c3f303ea04249c884d700160924757958d1d45559e1f981f51bca0eba3d8c70505f20eba3c0c61500420bea186c0190016037a174c2e906191dfe931925d29d90c365e3882b19b50ba61748b6286131b442ce815306190ba61888c59077a559c3b496ff079207d41f582930e060ebcb8a82e90ef649741e49607061253cc66d43098efe1ec43c087eb2dfa0ef46378ab3018a0534184823b1d461a1cb8755078d86541cb78800b27215c16751871d25b6092c3619704ae2b0f240fa83eb05261c0c1d792a104c20dd46b2874905ea4aec08181050cc65a0c97e802304923a8ab7fc31118b20f24b0397150ef64974b7f96fd2e2a1dfc3d887810fd60ef41498ae9029a336c64182eb061208ec75182bd0d0e02fcb95970d19995cae2d295db19955bfeb7f85c319b55c561de8d4f199a5c5456956ff87d609841ba87492dfe4aeab94c6a50e495c9e3979598aa8f0fa4aa3472b8b7e1caaad0c3b72b415c961df8ec2ae475b2c9588e38ae3f0f14b8f572186d65acc733571f90ca) (ReplayFast.packedGroup 6 0xe8416a4d1d9cfa116c68e4d55867225a2428c3990ca70e841a0c703080e1cc212dc27304fa194c12d83a707420d5c37d425b8ca60d0412d845504fa09cc1cc83a10e06366c4288d551af2364c74b85e7080e1cd26c9c4591b6d21461d383a106ae1c044288e851c9e38346c98e95066e14ac63f4d9b84b61154a3e4d978d663752329c25b08aa3c9c12d86530681363e22c8dbc9af33a0422c8e649aab00fc321843a90a3117471b86b51d351c06380845908ba39a2380ce8508c63982329cdbd08aa116498b8db686830a046e6425b85021c041a0825b1d110d0638082811c0a49cc13994bd1c2d096e140827304fa1c0420f8e0524e6395470b87070b160eb42c0857904664fc4762865304b6214419c83411d8d21467628e3b0c7a1ac476047019c0a49cc13e827307420e9c42883571c3e1934a298d790e0a363c6aa8db11b3e365c6c980650e02538c3318d9a9b2f19a46cb8479065d36c619c825a9af3018412e485184e609f46d6885110724b646d886450c9a35e47594db19c0a3a3c70f8db124e6513c19886fa9b6309f46d88e0524e6023c6ef4e1f84e636a26bcc3a7074209cc13e8ebd06b2107c38387050466386430c8e090c82387c5d48cf11af13af675e94749d1f3a3c99e82731b7a01946d44e8f84e609f47478ed71b514fc6383941a9daf36c419c8dde9d7b11e47084e8f84e63814939825b1b5138161398281106e3a3c71d8e050c9a19c49f886211c7e38ac6a38e329d1f0a04139827d106e21446e64e5b8bfa1bda70cc7070e0a08cc20e86430c31214601f87070e0a08cc428841f1c32190c30c86650d6a1acc76594271d49386620f87070e0a08cc70c86190c8a1994a458e578d6639c2729c6b31d95386631e86411ca6193435a8e189ca71ad4a288ecc90a33a3c7298eb31cae396ca2886b510a23a2c7308e932a2e3a1474b88191d012146a2886b510a239b473a87070d5a39f47328663103239e4a0e8e6890a30194a2886b50c42545c42893a922063af47558edd10323b5a72bc7070e061ad495986991cad3ace325864d1c19396e70697ff1c11394e01f87070e0a08cc20e86430c32198c72986b51c32351c7084e539d66394c35a8e5b283a3a2c6a38e809cb7440c6a38eaa9ca7396c753861d1ca53ace35a8e9b091210ea747ceb30d663a3a759c6b30d6a3b2cbff8e711a8e3a92729ce571a8e394a74dceb31a8e3a6ac03c6210c3e39d2c02c6591c9a49d40c85667879a599ac01c2a926a95f8e2d397e2b0031a2c9b54a498d1e1a3452457ff8c4211649dc56ad87960822333c65b0cce0a220e5c14f03965ab2bfec3df0b7649aabfdc3c30d1a4daabfcc0ef2e8d5cc63e187c50ee249a43f68411882249fa42ac5c907da08923d0c62f10a9091601a862d04891b5615497308bef17dc36a476782121352313ce4d0c4e1d9c3d0479d8f3a4ff2bfbcf712412117c8ed57f580ce02b2a20c02728815fce0158088afe3015c04448498cb22122bf7c30323595ecebd995d0afdb169c28c57eb8d522b72bf4cf2f08ae3cc2bf3c5bb0baa4cdc6e557e587965cba6b4c5b91ad1215642a8430ade7004cb79564bac9607fabf1c5190afa17aabf0c3cd0e395156a2a85d0afbf062c1f1975eaccf1cb438f543dacce1a64383943cae330bacb8c57dd85c25b12bedc3c929515f661dc82e10d1a56ecb6257d78b32280abeac65f0895216671c86d110b15f4e1de82009eaf3d5c233846122911d261ba8748ad4b168cb5252458b5e49125eac02b17a92fe61db8bf8842b0f8c10a539b86f24e6aa5dc161297537f62d38dfc8ebb00d43ae5661877a5982be8c077291d5f3e1d480510d0e0e5c16156d3805641f26bac3e71ae958f62fe963c9aa75b4c6a9545b80de516a9b5c59726d5575e03b95d6af9b10d46348022af870edcbe153398b724ce42e957cb8782080abe4c3db075d2fe61e08bf8af8f36745c457c58022001c0724d439a8631aabe1d6b304055f0695895e0af7f0f7c6bb525b9b8e35441d1925aaf7b004400380dcaec35d842ea57bb8cda1862bbac5bb0ee53fb640f85d49ee75dd47f64f57a29e116c8ad4f4ba3323d2c7ab8f72af733cdc79784591e615ede2c285770a395ed61e98722af675d244354d699ad21752bd8c4af21315ebe1cd8391064d5eb62dc83e124d55eae00c800b01c15ea62578fa4af4f04dc0bf579d84665e72bd2c5b10e455e8e1f0933a97f30f145fc52fb87a24bea634c4e318d15e8627181b2af3f119c8d247a783ea1e9a6fdc3c11bf54776a328400a3670edc1015199a33246cc22d91dcaf3b08dc15f4f5788b23d5a8ccc46108ce4662bcdc5950b26322abccc5970b26271abcbc3b92d7d5e563438050af2716542c98a42af230aa41538fdcaf1f4c5c21b87410c7e0caa6f8c5b1258602cc6f8578d8c6a10f2bc5c3d32d6132862cb859319410d0e1f28342a7331bd46524343a7320d0a670c3b7076a2c3a570d78b15c21524670578b8a9e150457357898b3216542c98b44af0f2ef42a08bc2af0b16542c9899aaf070f4c36f87229ad716e46b5417587a205d40238208aeb35d6484e578185e20e9c1799688aeff0f44a7a8329064e08cca3246e38a361474371843a93ab0dfc0b989d4aedf08ccbb7577d818a2bbabbdd59b01c95de65b88bc50d262eca634c2f118d15dde1ef83fcaeeb))))) (q (q (q (ReplayFast.packedGroup 6 0x41529fbc3ab04b60afa9f8c6110c161ab4268841f002e1084211801d27e6163c86f91090b92131c0838ff4a0ab44146e893f29b6b07cc47344c3883e1074261456d883e10742b69055098736d49fb93f1111a130a9fbc41f1b7a11648098dcca7e34fc4210842327e64fdca0dc5dd0bc6163a9fbc41f202638ca9f9c4210846177c2f2858ea7e336d420f90df08ae223487b53e7a4ea5372809c4551fcf182c30186769daf119cb4a4ebb8a7e174a759c3cf048e57c494b4ea59d765a7a749c2ef079e571a1c7d7c11c0508c617283fe845f08bc118838e9a731694adb8d048adb404c4e8856d111b3a946e08dc31d8e43b22b6c98f111a13448708d391d6607ec010800f131e223420f841d09a2125c053817f0ada005c74988b52726405c0dd81ab208134e6759856d1dae3a4c4e1488d9d6615b469c8ed71d26223276bd0e10bca43da69ccd391dad3f6e0778dae9daf3acc446c88d133534e600781fb003a037c2b68e931dae10842118d391fb6177c7f3488d8f622232759c98f20aa155475952c787e6089294cc3c705de0dbc6e3505593a2404e4d2856d2026207c3b892691aa212bc68250138b4a3b627abc0c52ac115b66da89d10ada269276ccebd0ba93b5e76b88948adb0f142d298011d861a2c2b695b69daf03144d24db59dae3a3c20e85df0bca36dc6da92929daf10748604ed38c16185437b4ec78bc617749494ec59d7a174a760c3e107f53af62db89b49d774ac46824eb3883a108c2d38eb30a361b3475bc14128e13ace20e84232fd93a962f38de30bce176c2f08de525253a56a6f8d049d2713bc27894709d1f10748674e8989ea10c236ac03b27ed18a631486d49d0345bc29a905486930d24a314e798cf619fc16c4e758bfa181c34e4e7180aa00ac0de808a9cdb074cb38408780aa021a734c3cb2ad9398684f8f11021e3fba72bcf572f7139561e1868d0b2e1c3a729c3cb1bdd391eac286fa9c6738cc8704e439c8640fc29590dc9c8714a4293904a9c7738ec80984ef203d38ee27984f1219538de28d95af0a3938d631498029c67438c22e90d09c5f169c2f44e2b881e101c1e6872e9c4700e42174e198b52599a706c4e929fd38261e292991a093816239947c9b3f1554a7f4d9b80de4e326cac11100ae53626aad3e31aa91ed69f392c70f69363e345868d180d258638383ab074225826c6c11f041d11fe0e0847e9a9b0cc467844bd897a1ef26a4c0590052070c045466b8e0a19ac1a786f89a8b1aa44d74ced91321a2c44448518bce1c0c397480b9b9a363c20e8db68ec31af46c6433980f21d820a3c1470bf5096e12d82330672202c31e866d04ea214471d8e3f0e0e1abc3568e4290a308cc19c880b0c7a19b43838ced10a134d635a8ea099db1ad435986ad1d95096e12d8dbc90171c1c382841f2f75096e12d8cf91016214619c82751b99202e19c880b04ca3862405c33904e23814405833904e234d467688511db133b602c87050e0619046a2832319da364c3ad92d90dca13a46d84ced9a6e00b4230864b00b2070c67697ff1d0e20e441b92d926ae36c4a238cf30b36137c27d84a30b7a53326a2c7050e065cca69ac80b1cea190419c8e2b0e0a1ad473686b31ce233beb41967c901736dc405846100b200b46d8944709d650fc41b883d0ebe0224230864b00b24d5c2238cf30b7a166c6778dad0222128c3de87e50d6a12da68cc7051a31202e230864b1015346633586f686730ce46d44cff9a4604aa19cc25b19f20ce47068d191b3e49cc41b8d3508c233fc6ca86b50f461d7c02b94410e0e1c0c6a28e771a92388c7664d459a32367c93988371a6a118402b833919fe365435986b50f461d7ca208d9b1a9a1bec33183711ca6348c6a24d4d8e0e1c0c8818e231a99366e38386ad1c9e3b4a6cad7ff1c5533fe68c8d3508c2367c93988370672383467f943f1c8d33fe19c8d191b3e1e8c3af9273106e34d42308e0d00ae510435a8cff109635247048d231d9933fe68c83392772187c75d8e0919fe3aa269acd9f24e620dc3cf92d91a320ce469a8d951c1a366c7158e371c6a391a6cdd8072a3211a423386b31b3536c631084672815365638287031c5e36c46ca4e2f8c9a590498b4d359a3234d470c8e2f09024c5a717ce331d02199470fc6b31d4934d668c8d351c663a0435986b51d4a38747504d35867238346cf9273106e1e8c3af80571a32193438387031c3e115423a8e2f28821ad469a8e8b1c4718f415c86a09c3f601c70f84670ce1387e7158e611aaa395a67fce0f009a0eac1cc8cfe9b2b187c7548d951d25383638287031b61382632187070e060c7412386a11d9936c618e97329b3f348468c4d5587560e84a8f82d29a330ce413f8dcc99ff546c6c282c286730ce412d828c8673346411986371c3e33fc70287070e0a0e841d38e190c320ce47068e4f06b2355474a421d8b8e087219cc33908b6393c6cf83a707420d646aa88511c4d367e71196831b623b4a688d3f310910ce638283390dee39e219cc3391c1133fe6cf8e0504b608cc688863719fe34661d583a10cb60b5267fc7070e0a186467f8d191c9f1c1437b4cff99fe0ce61d083a70dde0ce41ac89689c3f1c1c382841f2e11385e32f828c9c0b214472e4db18d5211c26cfc25b0cde0a326cdce851cd23adc3328e189b27119ca7d4d798756) (ReplayFast.packedGroup 6 0x438a6e9c599076e5ff238cc41d0e32433a46ec5990b2623726d0c4611e91363622184c89b0f1524b2197be9a3b4a0c10697389a1712ec1fd4cedaed6207a5d4c3d725b5250e05381289193250c48e8e031191271e2db85bb120526f62e892d72cc1266e2cc859511a5262e45f8549139926263738e250dc9260e251954a928f109c86048e187b21b9a463c69d2bc922e61ec8210916b16bc2904761878e1d82439c41d08461b842d6852090e3116c789486f8e6e0a8a418c37d081d1f3e29a906e8efb107421185ad0a3515b63be8200865b0cb40a2856d11cd1d86177836f06511c761dc96228adb16b42b689da82930bbc1b783e906ad05160a281491d1e13d44c58719883e437c809845921fd17d60a8814f019622820abd2d70bad0526010800f02fe408a0a2c7610042003c0bf814520460cb42d4853f0b22054438c88710bae207c3b88e030bea05240ab814f09ea21bc450883107ae5b1a2fac7190a7e175c40f87711c0611543848873116a24ac0a58143029a0f5c38e868710622ea42fa87ce90e30cb42d4871908aa1c2420e85d72362207c27a8ba90ee222d43e796610beb20fc2fa4719937a053c45c41519336053c4594145865a1d842d48021001e05fc2c8841d10e2237444e88e111a61c6438e8687204613d40a88145236220c620e841f2346115429f8413091a123c2eb91c31ea6207c32580590fce12c425184a528b11c66301800f003a4cac1eb871907a6231c07288c902a6409481b82ad1f291d8620e90cf0042003c0bf88310ec22372418c021001e05fc2b689c70ec313d4811432d865a378c949432d874e0e6412d89830ec20cb4418825b1c02107473e84231b0e14844a3483184b638040ee8e5d06062542196c32d03ba0c9a3b0c41d1cfa096c1cc83a70042003c3b084e909ea361c0c183270c2a182c37b8edd139a1bd41b889688ec3270c20e8e7d04b638043158399074e182c30a84230a4220c417e83271312115471186f70f9e1d8476e4989931e107c74b841d1cfa116468e82831d9120c6010800f02fa254412d8e01083a39f4315841f1d2e182c01080170c2a0c0c72e898908aa388c37b87cb1dba49cc9ab8655106236840d7834d0662389c032944e9313263c20f8e97083a0e6400b800f1a3a3abc6c680ac9307107473e84230a32342c75f44f1a1ee433c278902292eb207c9348e38916f16e4ae84899829e592a447c4af09ea0812445cdb513b51f6e3ed888b0c16180c20f841d113219da3edc8951312222c45b84910fb510862d487030842108c73647db911e2624308860b0d5a25d44c186110c161ab438187db0b52005c2108423003a163c96185c9020e33b478b8fab02163fc2676c6a911b2265c0628fb092eb1c0c3ed85a91116005c0078421084600749c780e101be163caf28e130b920acca4081071cc242ac1728974937303bc7f84975883e008400b96ef2b320fbc4ba81b31c851f6e00b800f27e64e3c3ed49898c22182c44786ad0b52222c301841f002e107400e8677092e09ec9c9810705ad260e00b800f25d925ce1db925092df50fc4ed491789a219da3edd2c50fb633da44cc4d10152125a447c6110c161ab44478db513721aa49f88dd2911f36d44dc86a9083e107445b84970c22182c3568603001e007434c89ab242646ac2578fdf111e02a406f488f8d1e24dca3c95a5122e2262445d1151312223ca7d86110c06107c20e849511161a64676896f13061a2c6e789730c22182c35686a924723b2c9f94ceda0aa0b941f08db5135626e425186a92bb255cc67680e923370fcc9a350559b6a2262736c1f52b5d222e4478989083a107c24a888b0d5239b2445c97311160b944cb888b0e06003c85593f303e64e3c69280c511b139b6308841d083e125430586ad0e06374a4c4c41f083a22dc2688494916f53ec308860b116e1c0c4c486ad0d5239b46e9d1091ba64fca736d4fb283922dea7d8db51321223e44788b7081d33b64c889ab09a2245c67649af8d161a3449249178d1626e448b895d89461aa4484c3e701de55ca45bc88f116e2424203839f07424fca484c39707324fca45bd4fb20a9223ea7d841f083a223c24a898e911f107c010841d222a126c268838106ea39b400b801d10aa041c37d9697116e2574484888f135e466c0778fe8ad2f107c45f887d22bb390c8214e819d02456288ad4fb131d3efe8ae9115055a3efab4ac6ad05ad4d961f59364a9f753ecb4b845d2d2a11543058603083a19dc8625697883a5a5420f90bead2b53ec22b8463083e404c86a56678b9216ac2f555f185520642ae3c2a9300956be2e4858eaac315cc20054fba9f6404c87754fbaac21074a7d5561883e434aa8dd0ef29f7116486154dfa29a116c8ac519b8316063c4845199a332117c234846523353d3622b845d1e991e8601c87a0a9b3107421196f6928f13d418389469eb3118c7ac548ba186434c22d8f10a8e316ec1f19760a8c7266c2a788b2a87f15b4473542787e649b26dacdb50c22182c20f888d21c2434435690e71da643ac2938d44a83b184430586ad13124f7635490e6a0ab4f744c74db5a0aa130c2b68db50c22182ca0e93f313121ab4b4b541da0aa130c4c493f18c22182ca0e50558ada36d4308860b20aa234c4cb85ab27e2507635686a91ba94156384856d1b6a184430186990d16)) (q (ReplayFast.packedGroup 6 0x207c3b8897f12de12ec92188c7028221ca007c53f12de0084007877d29b21b840be492b8b323b1225dc5991b0612ec2fc4927917e249c0a789c2924f2274a3c859924861dc440f8ec49207524c40f48ff82020fcc97548c982f221ca446c3b306d60fea405d683083e476c263921a8f2b0fccaa9471987724f0a00bc017131e1c644e887db0c16005c3018677083e10744058e270f2a17842ed92928e331734446801d0e6e1c62446c017131d17e61db8ec0828b22343ed401781523b4c46480170212107c20e85f911fe051424d48ff891a3abc87b48c9802e22ca463c01d117e25fc1b589508c2342c40e190168bf300741cfc73721d9051600e801708aa107c20e848d0e6e433c86f8f1d005a23fa00bc1450c16008400b86150fb613442fc8703084206ac37b86111d8e0e941cf835b287d184626885f9028a184430188c92b4a231a464c5a90c1618543ed86f70042005c21081ab083e107424c855508aa003c0bf88c90e3e5ce4875941d06ba0bbc13a83249193182c30a86f70c06107c007841d07260e44995835b283a43748668f1b210642ec81080591ab517e626890ed003a1cc20a2c01d1192051445984210e6105162fc8455083e0514876848d21be3c7420e88ff005a433a47fc05902121074044875b25b2158486784e91b6243fa0a2c8c90bf2180c30a84d10aaa172421085ed0dca16ac0a2921e919317e44649683221243b424690ff0d6642aa464c021002e06ac2fc841f083a23fc4e884d1093209e477c88c891ff0074469c5cd0e6d232622a8109091a09fc847907d1e1e5a0c20f97f30eb249cca5e94e321b117e622a967304f209fc2fc48b3803a1cda2fcc7db0212007444e8737083e107485590cf21be425478e908500ca0b842fc489d803a25fa196c73721ed0076459832d13a222744e385d5103a1fc400e968311a623fc9ce80e91192240a469c8b3065a27446ba801c916722cc00e832d13a216442cc85951c52234a48ec5352135227648e870311392476196801d11b31cbcb8948c98d52133a459c32d2d06135c9ee89b491430fa47f8489d87d600741e484072d06226414980210c2a5cb413c8125075d22661f592ba8beb036415e454f831651c2212c5b90ba905461e49546803b007419689d1135610940a8896f0b32153c40e881f24ba1dc42fa88a12cc224744398141124e08041c295a68beb0cb44e881510b3200744d584250a9e207c3b8896f0b320f0410081410efa14fc70188c902ae22ca2a7c32d1db227420a8c42511cd007621289ab065a27440a89463001e007407286110c061a74010817f083a153c2fa901b2cea431a2fac6110c061a742a7901b1f5217d4065892a8a9f22642a7868f1255226634788a082a30cb44e88ebd084a003c00e80e50c22180c34e88dd1356174440f877122ca054444c88a1113a380c45948998d5222620a8c021001e05fcb41841d1f56432480e84af02a2234a44cc8dd11b2265c4d68927019622628b2c56121e13fc61b787b6884b184430183cb084a3fc42d8869d0e465ce4b06831f2705458e1f595129fe30cb48b18933065a274421297991fe2207c9348e5513b5458e3979414926f0f9c6bb4425884a07cca1385af252626ac9678937065a008400b85cb07da52147158375035d45861ba8e2a9fcf270c2a089cc9a3b0ddc0d0887a935f50746b549ab924a5204aaa4925879a581a444c9db12a21b444e1487bae0e52a2212c87b084a439243dc87b11121a1cb4186b5273d21ee43d8fe691135a0c4d5920c90f71844301841f001e107400e869d10f6126405480e1124a222435789ab8d624582444d6831fbe45941558888924b5a0c909920b0d66458a444d683083a46ac007801d124a12bc05480e11fbd21ee43d841d083e125c140907d0c22180c34e9683001e007405480e1249624cc440c2ad054e458a43dc9ab09261844301869d135e003c00e80e12586003c00e80e10c22180c34e96832eb22224440887b0196492a4d5c32d28b226ac2d88d1c935726aca40c32d0e5d26ae30886030d3a26ac30886030d3a5f84b0085ad2aea5ce2a2cc00f003a0394a2c5479917e153c4e15459892604aaa13c32d07320e8438190558e5e103249bc00f003a046c070488b8e9a1c3a196c32d0e5a222a196d0550b5616a42d386030c2a1b943ed85732b32509c30886030d4224dc196923aa0ab4154445945907d257faa2cc60b0c2a1bdca1fd41d21d541564458e150d0e1c0c3ed85db20a9509e30586150dee1844301869b126e440cb19941d92d21bd44e648598b3a137c0a988589007200c42153f38796581a1fbc3f72f7d4fc68c5917d08b2460a45ac41d084605b445a538f87ca4cea0abc1572cc14bb61e492a6a58b0404a135291ae6e57f288ac395069a0b4a837c3df2fb941560289292935f24dc87249aba42e24de4d789370d1e26aa092c051024a36aa81bd0c12f524392464c6110c061a74b7488c8a04b4d9413b94769a3b184430183d92b2e583434e87231a3a4cca405c41f1015404e1c28ec2a0170f0415582029fe3271c2ea4f9584b60eac1cc82be9d97107c20e8eca9dbb4344870852920813b2e05584969d5f107c20e910f1e3a433c86f802d1a253a3e1ef83b7252139b60e1900a9cc30ee42b449bd8b3226f272ed7bf24ca59fa713c41f083a388e86090d108b2) (q (ReplayFast.packedGroup 6 0x3552725cfdb25e6491a713c5490ba537be1e585ab209e37bc2004e1f8b6a343a708c5491a7537fe05f92969beb59c400594d29bdf21546998e1a9bab0ee4add83fc9b6b0edc06195092f9536a62dc874d8b261d3471c44138526104a6d2c29325d6104e169929f08260af22b6c3b70ada17e26cbd263248136061f08d7987661694b904d558b924d1c00782249aa702940f54d4587c235aa69ec4d10bdd34d601580571c96513a699c0b30086003a697c391041d34562d485c907b21004827965f268e0894059800e9317262c33d86d90d411dde0298d3285db01cc9854199a8a64de4a97413182620ccc17687770331343e2c985d29a1b137c2da85389a1303bc2518d2e9a0f046c9d14bad808e5d9c21f8ba78c7e1c8a5bdc67d15eb02dc254400f801e49ba4edc00f1ca5274600797cc939b003c8ee49c7801e5dfa4e1c00f2f0526d600794f4935f003ca0449ad801e5d324d5c00f285d26960079464834f003c0d3499b801e517a3d7c00f0f5d265e007943281ef003c07b4991801e37ba4c7c00f1aa5262e0078d3c92ff003c6c0496f801e4bba36fc00f0dbd25a600792f092c3003cae14951801e516a499c00f2711061e00781868c33003c30c4023801e008a495d309124f181c2544911a626001ca6a48e78e5e0a8a2fbc61f0bee5142470c8e11e1a115c78548e188ca117c85f48dd885a5884217488b8b2e16e44454889808210e243ac133039a00f468a487386ca5b22428c7050af21c0c2c386e70d4618fc28d434186821a343458bd08683311c3478bda84bf37941d0825f06811c061b494b086830e641a0466b8c621a6a324cbad15ea2decb918ba684bf097c4398dcc84bf21cc12d864904be01f4144425f84be36b46aa8d9684bf379443a8dad04be19ac44488510e02351c35a8e8a911336b443a8de508ba2224428825b1bea0aa447048899bca21d446e888910a21c02470ce9b0e01237660d8443181d097e6d6864911c236f46d487050e06019465a86f504be31ac30d88dd06e21b9a470cddf1c9e1acc3318dd48c9309dc3248cf88cd7342422e88511a1d19266f2887527c61924234846110a23a12324cde510ea19ac428825b1b4a377c6de8dc90c46504c9f68ea6858f192416348dd84b6188c30f8dfe90eb21d46d648c98b4a5f0a45fd2f706e21bb243ac87510e622fc69a8e9e918f4f8c14448bf91121c1c381863b0d41222612d83ab07320af4a3393f690eb21cc6e688751c3e399438188bf1a1a222414e869e9113119c12d907d00721c1c38188250f224c5434c9273107218e46908ea91cee222245fc8c70e0e1c0c45f86050d31231e12d83ab07321c0c76748bf917e2584007803b074e161c08c80b3293e02b245fc06712c122ce12d8da4913b0b3c09448759d421ad443a48899d5619ac70848759d3e21ce13c87071a0e35e2405c11f2d151f6e1db85992eea080a3dbc36b1cb907fe0a781fe8efb0b9493546e5801e0b0c15f80b3260918561498d6507de0ebc6d3805100de1a1c1ad82be8c17003c1f7829305de4a34a5b81f92f9e566c01197552df515ee1d183950649108e00780d5277d107e81e8f09036e404220ed7b11f39104e007863d2cf90d6e007857b00050cb600593ce828b0dcca65400f86b6244444e814513a20d6c4e3832d2ba221ac3f689cd0bae003c0a289d10a8e263a196c9cd283a05144e8800f131e151c44e83e10bae207441494ed0f8e24cc1da83fb003b0d8c9d0400f828a2744007841d08460074bc292451335007644e814513a20d6c4e385d5103a497445b92630c2a490400e852b139900760a28413003a0cb2209c89d028a27441ad89c70c16175440e925d2f4614fc247848d0c2a351444e814513a259141f0975f00b607c445b864f003a1cdc1ad89c7083e104c20e86f1032614d42988875234647bc7b194a50d4e188401680b12ba518561ad89108c1722740a289d106b6003c765853f0c165914488460b803a051439b880b136912f629a90d289770b7cb62435b801e0d6c25d89d10aae1f6a25dc89d097a166437296830c1618541f084bb1ad60d8c37b941d07e2587225ec4bd11cd1b9625e86e511cd12f625e835a8dcb14fc0fd896f113a0d6c3be8141248626d4301c77b09874974b7a442187e206841b987b686b7130c21089d111ba003c372860307e249ec0d0857311ce274446e8603113a3f9c30586150dee007425d836306b61edc1c99739269d1b96261896e8c0722741f08fe7135d130e00784c32c1e1084b9c88b31c25130e210801d001e182c30186150dee1ccc372910f221a507444482ef06e639aa210c8731b6a1084261899090e721cc00748b58202594244ac7fb0fd121ce2ad87da897b389400786030c2a083447088b4804316fc26f85930b9e207492e87ff0e4e1c9429b838d0979003e007814513a1003e4c5801d001e25fa00bc3e10b72165c730400f801e005c4738895117e07cc43989db0e0600844e185931b0620a43e388c707660ed44a8893305ca48fc46448c7802e225445f887313b600844e185931b0620a43e38703001e239c0f983e10b7215a41fd82df118e0da449988c9a51a25a2439c3e10b725a0c2cb83b91b0615a441482df0f8e24cc38e8f8b12d1008600788e707c22324463895107660fec3e287ed1b0616544d2400f803a07ec493800f1256) (ReplayFast.packedGroup 6 0x8e41e78615102500364978891001a08cc11b85f511c5003644888cf0c26183411a8237001a0fbc35682d4801b00341b189c6801b184c30282370466003405f82c1057a0f5c34c400d846a08cc05282890a2e0edc1fd87c30ee2003446a8402801b003400a801f00365f0c30b8599134117d61ea85f4921b3aa4b3f48d58c1a181448b48c18d661abc6ea48b98c26181469240cd806203349aa46f985d657ba19fc891119e0cfa201c015003e029445c812b0366573c0f1433f9122100c1c8833f17820fbc48682350c26183435682d701d2181446a86f9118216c4acb89890d3a1cdc4d387228df30f6c1c88235046e08cc1db86171bf60fec05f87c1057a498c92e86f891ab23ec93089929183235493088c09783100c4bd48b98c1a181411a8233014a156c45c490d86c62622475c11905791be649f88ea867f2244467833e8c2f168cbe1433f846a4254486860d002a007c30b83ef0df206a4887833f209924364868891036a08d400a8233212a421405282891e3a015c01580851aba1d6488494af21be4c4c168812888071c0c5e095831122100c4c44bc19d9617ca448c90d1121269eb5889a70705292639b95e4939316e43b949b987d63b2a4d8c3bd1a9d26b618f8382934f181430b961317811db63b6959092f30fbc1b0490d92f25a0400a801b0212041c4d8890d1d5e26e24b2c5e7215521de1db85a30401204e45d836912c90c962e195d084535e54bce419586e229220a3c8e3076e183411486170dee26b41f0887713ae27242df8325028e22ec4d38d810bf2382471f87c10c4a497439495d10cf21bcc3788812828f16fc4eb85a510ee0f841db82292b0a2434b3f88851c1238fc2b697c30f8206240ca862524c64974753821b1b9657f44a680af0de61bc433c8146864b275c11a823906c60d741ac81891d8e0e441f88325121a2534abb8218864b08e41198324935b238c4d685f91d6b1f0492e8ed2935b08cc4eb89c912ca36741b486f510ca3b644d687711d6a24ba76cc3631176271c4484ed3939236744b24ea98f82498c92e893e9d4f08d411c823306e640141c88325864a05ccb4749898c1a5c74302976f015219da478ce2f0b4e55921c4cea91f523a9c1c44517919e23c21c4c5171f310c264c4838906113b3617583089d03165caca4e3fad760fea4d3c3b72d665aba49fcdaf2dae57f249cc1890a712466ba487c491e30f7c1ee88f0919f08d411b83f3137d22be46788af2cc224fa24ac4970506125245cc6770511229e2d888b886430c8449c895306d6229a2f9c3eb0be61c0c1cc840d0e5e24bc92a86050be61c0c309825f0d36269c30286170e061b9c2c085791d9a38fc48c855505c617a426888908dd3134437445f3801a08dc00a8239003617cc1e68413075e03940014dab9c863a026d1cda3055236aa2f9c92f0be6269e346868f134d3b3e76782ad0556445a767cfb705523f1248cc9d7123225324dfc10105a517ce02885f32541246636889be8be717cc1e583c71d9e08d4006823700365c7448c80dd02320b4a767c3cb078e003400f8405270e253430286170dce08cc9e345f387960f1c11a800d003e08cc14285f3270e238c45d894d0c2618140a6869b203517ce11a82330be52466309866b0c2e08cc7d490b720fe3aa4369891906064402765c23704720f24bce9795075d3b1e11a8015003e08e40d591c7035d2386470948a82ab06240aa4ec58a4e437a750c77124d25b6494490769baf184c30283d51a4b1a64bce49c7814a5dba4d6c5bf2ba252e443249899c724a14446493b9de240b422d902a8f3b07c42e2879c91570624b7548a38b361e7625194e88d430ef4b90432186420d9c1b288aa8643228c1b4893a860304243098605001a005411c823300361a8475083010d9a0c8419389c707a603747cc869b1f5224bc28bc2a91f390c864a683011d421a84084800d0466006c0708320882707cc38183d925410c867cc83031f3d0c061f784131d421a840848605046a003411b8617047208cc00d833106b20d5c4c480dd1a4e3e647cd8d251f3e513427483010a2214347c88fa11f2618bc69687910f3249cc3e893fd085e3e8c22a947486031a84084800d0036104c4c480dd1a4a08dc30b86051a4e0cc47508239046a0d641ab83af289a3e7c7cd82331f323e9c1908f910602071c45d85d903d64f543ce8fa2864313a419085170dda3e840e680390c5e3b7c23297732815262611a8ea104720d643028617135a1c0c4c449ad83e618140068237002a08e400d89ad075e0f6453a44139d421a84084800d046e005411c823300363eb46eb90b91bb2420406e8413138e429c1f783af040e407c180891905be24ea75ec73725b53a86084800d00361a841ba80e1125e25ec16f8f9c882707cc209410b82163c72350c92f1d421a82757c6a913611a8649786130c0a08cc3508ea89d43030c06380bf1d413aaea2283fe9d533a9c83f82a721453a9e15682ab20e93a8696188ce88270fa41e592a085ef0fbc14982d903e60f541d782f505ee104c06980db00453a7e04f824905093a6e32f9442949309849974a19949228643458a209d170b6467782d29d0b3d347a340df8022001c06f4e7787da57fa442c885043139ae1778373065139962ce87449cc31654bfe4e5d831a1524baf4e5387e604041104e4f87e6)))) (q (q (ReplayFast.packedGroup 6 0x115402681c90002154e3af8d03107a0ce6a28910a847b21d4018c04d009649dc885861f047a154c0188f1b262e420c01594dd262a20e42fb95bd22061abc88383392772437403c946a867311a423090f521ba0ce487545f7a62e420c11e804d24ee442c0188f1b0056537498a88390f2e20fc18184e90a1e17dc23490f48063154c018825784e6420a018c62921ea154c11e804d24ee442c30f8643009a49dc885830329ba08fc0188faf28ce095c8544643a62a20e44258e008c5353c40264337866e420a2a9c23d06c619bc98b8286847b013493b910b0c3e42ec11e9083046653dc274850f04fa09c487a90a91e36424c23495190d6620dc41d883d220e49cc406875f28a623547f98faf2a3e34cc6ae8e430aa508f685d804d066e424ca7882771e3600ac854823d009a43d430e904b00aa06fca9186290fa9187609981cf00ea0d340d7423d847609dc78d84611c0108ee19b9092809b01348544199a7c6424a026c04d104a08ec6eb404d83323fcc11e804d21ba43f48758d950d661994883404d9e3643ac11e90fd0476420c30e848b204200a4026823d21fa361476890f48c3b08f487e823b21061acc88386430c3e187488591030cf61a64389910e9b2b11b4197423b83323fcc11e81ed212643f4167823a833336540cc898b9e36209624290ea8333365422a8199210607b4849823d21fa408401a80530eee548c744875b1f5e440c98a863b2ece20943ae829d2216262c11d4e89847a38fe35a90fc9b2b0664841823d21fa38fc78d80530d6a440ca338faf2a4636543598461000e441ca3590dc9c7f01046ca4e01a7c643726cac6b527b6440a245c6b5220506668108643033200bc0148faf1e3643ac24294208333066478d90eb090a4c5a0ccc643009a08f487e9021021e06640e190bb04e2424ca2987a30ebe5fc422a843a83334c5c0cc887521b9066698b84550332424c08786b526d2440c9919106847b40846ca8ff3215208f486e848b1e3600a4a70909303da420c98f807720963a0c6d2423da152408487594ef09063ebc7009093262e08f48414e01890607b46ebd3172105369613f90ba9b2b365484190eb09064c5a6cad021066e424c85490eb29de535c7d7823d21b9344613c90ba847b0a9c01a827b1e36044402c82792176344411e4d4d825e056a688c1c9038643d49fd9020866f07b485442578552440a11dc6b3220d07b60f690dd04763c6c03690eb1122441c98986b321f908ee19b90fd04ae433401581ed21ba08ec451cff3106b535c875433784ae0cdc866425780ae07b486e825721fa20d4a719453220e3fcca8f887588da43aa41ac02b0f3e49cc98a8d112a0238d422a87d59f5e519c881425783da503486e423b83da437411d8e3522060cdc87e825721d50cde02b84671a99095e0f6883521b908ee02b87910f3249cc3af825d0eee191422a844a83db01940f6823b04ae3c6c22d845f21d6433487a94ef1f5e340488394e30d621e7c88193150e7653948854257847611540f6865900ca095c8668039050642ec12e879f262a38d40c894dd22060a748858e7524f1095e76a81ec847707b432c806504763c6c8758257219a351ca7791031f5e3a34120425783da08ec78d90eb0922110419b87d5050642ea11dc659005643ac11d8d951f5d08ee01581ed29de433431794af0eb21e443bb8e3526aa3fcc881829d1a0d07b687e88a321fa196411d825708aa118422c845d1e3643ac86690f510ea369402081ed2a02019c3c88ff324e639326d2d0fd0476095c7d788a308aa118422c845d1e36433487a8875007607b406f96ed2a0616bc1ea850f0801353668892731a41344601586230eb21e4404482e326a9228e31194af291121d632c811f023a3ebc7f982a700623934c02879f219a4c5476a882521f91f563ea90211a5a53043cc90f50fa233f427481d50ac51f5632c806510ea1e7c6a6944e866f4374141904b0c5e376c85d87d5282e0cdc3cf8d1125b24c54297853319fa3914af894d11145341e683811b0d3e597c0714da3a04221d441c4d5d838a06fc8108d33209534be2d084a30ae13496003930a9a2b0f64bd24d0d844608842b98d2e9a17143cbb34bc1805a1194a1b49cd8016001c0d74345869a0d1409f49c783ee2584be749b9852635924d3c3ef05260b4c135870307ae269c4b081f72df1269e1eb870307de0a4cbe793311b4915a61db85688a4b14943a249a1876e1f043e192630ee249040dd8200932740a40db8f44931314fc28e488191023f02103c207280925366d18050845308a46eb492f8a8234323dbc3b30f6d07fe2cf81fe922f07d49454913806e3a2247dc45f1e99235602b944091770d9cb8c48b988263452122c3070489085e2e3821681ef0e7407b489188f251b2409c25b1c0117d69db966c8a2f0f444e643a5874a5e02201c0312a550c2e1f1830a81ef0eac07b432187be12ea11cc4e30a3508de68585d284530f5c114823704720cfc00fc7032b3d0036006897b125e00564dc8703079222e2006c92f001a005200dc94d06d622ea00ac891046e08cc2fa88e3046a0edc00a890d119e08dc11c823300361c0c1eb979d057a23ec34380bf0b460144be497c280370edc11988cf122652e43e18ec0802b0d8c46783f5046a005400f82392ede02a412f801b064206ac9d8401b86c6) (q (ReplayFast.packedGroup 6 0x193600689da8c8700344e84517801a145a314c00d1385187600686c48c3300344d54613801a26920d3c00d034d1836006899a8c0b00343d745f7801a265a2f9c00d1321154e006896e898b003436f448b801a25a2216c00d12c1104e006897e867f00344a84187801a061a180c00d0c31008e0068022846b33f431794be80c30184a004233a8221c7a114c20904160e440a3c5730449006e01a8d4c802b0eccbd6400d802a006c30986050452051c34d8731046644148559085055200320a3c33f0825006e11485f2802b006c00a85f28037238c4bd8301046a051c2458703046600344a6801b07a60cfc950401b803600341db83fb1bf61f0c3b8842c8917122c0a3c97b028e0cfc4bb423586021834302823504665c2c1b1837912f6238c1db8eb507f5122e119873313ae42ac842800d054e0aa474a430189160c041f085f307ca254a180c5f306020f8444183e7119e23d2245c29d001911fe9a29265247d033605780cc885b22bc4ce44038b2e491a19cc5c501de499a19bc68b0b420f846ea431387e6007a11dc24b1d45042e7fa810b1f6107b61dc870081e709444da402d851a00fc143402780b602bc0794001804e43f400090cd005a119c78d90eb08b2437444891070d6642a2016c02d215106663258df680c75584112402d83da424c01390fd0d66441c167802721fa08ec87a806321d611d486e864b221e179c1898001219a066478d802d1bb63fcc3bb810f0eb61d649b692d926ae131425f8db1288e33cc2cd84df09ae53a405f81208627009c71f423b804e43f435991070916009c000819900c614fc71041ed8002433401390fd0c4254640cc8f1b0002433401390fd21d6018c11d90dd08ea43d40f690830466015c41b883d24e61d7ca298d9311aa3fcc6ae8fae847708ec01390fd0c9a066400090eb00c6110424d86b52206443c40c833884af0c4ca83419980c6009c87e8001219a066484990eb091e43d4a8b806321d611e486e8199212608eea5788368333009c87e80630332192c86e847921d5066685480630002433401390fd03321acc35a9107220643ac887867b091e43d43da910b0c7250e20ccc001219a00e412b4063833242a441e875f106e49cc11d90dd000243340318f1b005a009c87e87771fe60cbc3368d21212508ee00090cd00c63c6c01390fd1a6e5ffc87a883925b236c4274823a83330004866802721fa18849dc86710332437211ed3e30519066601390fd0c9a066211dc059107a1d7c6c981b50ac5087e389884680c742a401390fd04764374325821f21260004866827304ee420c85d80632ffe4c6c6d1406384e6420c8258063004e43f43258001219a1ad401c86211bb65ffc7438839106e4b6498a93571c8a33f4a8084490946137c2de88dc8477066410fc001219a009c87e821f1fe61884a299273106e546210fd0eb023a1352026c60f0d3900c60ea8df4804f013478d80270062424a026c02721260cdc6d280272126015c00090cd005a376c02690830476087c3cf87a325b21d7c3ee8923011643d40da81c3037a4084825813328621e6c86e910b10924e0431585bd085a502c251859b09d6200a11dc001219a00b4013909308b6119486e90f521d650c4a6b823b2095087e10f90dd047a412c03b931321d508f610f90dd004e424c00090cd005a43aca6b823ba1523a0c7f9421f804e52f4849404d8476009e00090cd0cc209ec13a82791e36420c85490bb005a009c22a845b08ca437487a90eb2862535c8258ff3037a54bc3ad931529ba49e48854027804e408400090cd04ea420c317827b1e3609e485d90a9046a013486e805908063ebc11e875b262a087c875423d8002433401687771ce211fa10fc001219a09d4841862f215209ec78d804d21ba01642018faf005a38d40c89103053a50ac68391071a623fca026c001219a09ec78d802d04f242ec8548275210601343ad92d9262a33f471a819129ba13a4881829d22164fac887404d8002433413d8f1b005a42a43bb88a2804f0004866827b1e3600b413c90bb215209d484181c31a5a1e643af952f1fe6009c41a90dc804f116c6a4400180023c6c01390fd009a09ec849404d804e43f40008f1b00630a0419b40278062262c000c00121fa08f4825802721ba01dc98f4027809a000487e8027210609fc85d8ddd009608f48258275212604cc9fd90f5039208cc6ef845f0aa63fcc0378d33001e3ebc05c8e630eb249cc9fe83310366087c28a94fe8aa7009c841800121fa013413a909327f643d422f827f21760724854943b021e54a43d1423d809a000487e93fb21ea009c841827f217608f486e876504ea424a11ec04d000243f402594d4804f08ec026800121fa4fec87a804b29aa4374681910b1a2218b40158bd50606542a000c04d0062009c849823d21ba43ac24090f50002420c69581c9037e42ec30e904a8003009c0009092804f009c3af883d006211540268d032216187ca8c4027866e00c422a90a911aa3ebc02680270636348c88186b52151009e013866f00fa0a3223fd04b1a663fca013c0010cde01f41474001a15208f486e80590c9608d40188455009a09c485d80011f5e009c08885530111000686e864b00621154000904b0bee43d4706847e8bef0134685848a800301346998ff3021e000487a850f29fd000686e864b0062) (ReplayFast.packedGroup 6 0x2fc25987e726b1132ea2a84f8896311bc2af446b83f6273a1edc4150836106444a41fb87b6202420a841b139616fc25881ef0b3e241c3fb81fb08d6150c65a88f709f213dc0c486f502820564366885511e61d84477446b8b7e235440083db1012132c47c8855031232d44bf854512aa561445641fb939616fc40484b10b3e07bc46a8789120e1dec45283db09960f9c6bb81fb115a3b6cb6589552bda24f20fdc4b107ce272c2df88090b3e07bc46a87891aee241c3fb87e103f60f6c20a841b082e150c2358cb511ee13e403e8189032e1bbc0a08159113607841be894e896322a44e585bf114a0f6c40484cb11be23a4258898511a2150c2d586c5114223f44a888b0896322a44e585bf07b6202426584150836254c0f884b10fca1fa43ff87fb118616ac362948711f205042a184f891870f6c40484cb0836105c46688c30a8624e442a44b1914a0f6c20a8419096212cc34980bf2a6a2314b8988c292a722a44e588a507b6105420c89070fca12c425986870d2602fca9a88c507924d2cb8148e987b6105420c89a911d254d436280bf122a12cc0f889070fc9237e4e585bf07b6202427484cb082a106c20c8e150d0e4c8446f8543130a36ccab148df87b638643668e150d0e16fc40484150836105c20c84f70fee1ff43ff89070fd614e40f884b10312215447e48a99012166c45283db1cd22342452c9cb114a23941ed872d101207bc2cf8977120e259c42989d912a64a3cbed8930914b0f6c0fd85ab0d8a521c0a089cb07b6237c40488a50b3a132c20a841b08322634487854303e2235a452c3db0e5a2762450c3db1012105420d8417290e0f2c0a08efd09f21fdc3ff89070a6e07c437a88f291370f6c404889b1152056445088a4920f106c20c85bf0f7923de20d8417136520264e583db120e23dc4c088df1382132c69f898d13ae243c40488bc920f260447248f7930223dc1ed48df8b7e171c46f86c5120d26064d3898107b62154ac281891396259c2df897f0e9e219c6ce498187b6254e0f784cb131a272c45e89db0b7e254c48788551cee06244ec85a5130132d62df8980912b166c259889509f11c6e9908e7b0e3530fe4cc8d3f11612f562d4872d0bd50f6e1ed897c9303106c20b898087b70f6c4d145718ae22cfe2958dca962b097c2c74a9d88964c2c2fe80070875276e4e589d78a9622f2372c3d5249a034c20080db0dc9274620a841b1c721b449b149b391aa54124d2c5ff0951262e198898a91b71bec00048d7a99a13e21edc3db07be26ca449c04100da02b21edc89307b60f8446d88d687b7269448788b907b626ce46d89b2934b276420a84190d1616841dc95b71d8525de20d84190b7e1eb46ce48938b4607bc44983e11202106c20c89769127269444949778b8625da449d55b1125271e692843893870b94ad049ab8b521cc24cbc6a91c91132e4d984cb07c2236a4c5c6fb0dea000246dd5a70fea236a265c4cb1126556c4d3498191aa200429c4971abc21a4c42d87eb097123de36288e491b7170c20b84190d521322266c5c90b5617b2265c997099616a4266872d1c2a1a1c73b88fd1202170c46d81ef1315236e47b85c3082a105c20c88db0d52166c4e348f78b86105420b8419259e02fc35489c30969236e4cb88c311b61724465c5550bd513364cb8417083225b44b888f70b861aa426487f30ea221a426685a3119622e41ed95a6899b1f9c20a841911aa12cc0f780bf2586232a265c415082e1064265898112da27444b844cb8836105c20c89ab099623f44d486c50b861aa446884c903de16943f144cb882a105c20c89d71c36133407485a3018a12cc3f287f10b86132a4ebc415082e106448a89d18b421a2c35485c3138f12c44e1d3ad0991133635484cc9357105420c89b7132a240434586c51a72235a4d3c997121d133620a841708321b1470d88e901d2168434584cd275a12c24d2c415083256442d18f56933b1a1c68a499b8d5255ca4cbc9b30b8e105c20c95c90d5255ea4c8d4e70965262e20d84190b460314a7449518b8207c420d84190a8a39944a8497f8836105c37a853c8ae307c420d84190ae21e3c10c4951900225424bdc2e50b421a2c6ea49778f5a569a4b7c0a703cd25a63458d0492c316844d149538b8220264a888090f1e24da407d56f101d254620d8417031a14e24a6c3c726fd248e8138f4091eb0fbc13082d5121a0e8c1b1952091c7206446ed2d7136110962d0842491ab106420d87448d870f642d886c2919f0f5406c929e915f42b485a8459215d228e451836706d230ea451caa506ca2b0a441ccb50a9a337a440c5a90e4521d621194910179212ebc8888090930574211484798b2338c3688cea907f019422b93f927ea33f241dc5c9034e089211ac039046920d61f48da72c4e09841d186ef2e520b52412c1a12ca2078407c80fd0aa50a961c582a50542512410148198b2a1092406c3d91be1200e1da97ac8fbb0b846e947d5804605f40c180d32e5d1ed686c852721e51ebe3e287ed0b72165c2ea47a3ab2e39d4af2479b82020b5a3cbc7970f36298c0ac8ac68f3705340a98b3e8f2f2c5454e814f187d1dde02e8258801b00344d34765801a271a380c00d1a651b960068e4e8dbf00346aa42f7801a0bda362c00d1bdd182e006860a8ce300343724423801a108a007c00d001d))) (q (ReplayFast.packedGroup 6 0x2256674872f2b32225460d47d5879616bc9ca8de908021f542fb826326c92296352938e912f0efcc0048958b725fea3edc7db1ba60434ba3488787960fac82a487f98360e3c663483b815659aa407c3f3233608940cd85f6901316ac827840100860fc441d80b3268d2016b06870125851ff634995e12a9e59623fbc3e906ea544a3f0c56121ed1ebe1498f8b1aca1a9407484ce8ec704e43b146178b2e185a3b1c075035d1d8635897a28c9b1aa4bd145d18ee249a42e84617a5aa57822e8c0e7078a1694b4f82031d8604bc0178762867b0f9c0f8926324ba0cf43dd45718f125baa2b5c2ef06e254822b3c5a50ef6214c8058d048abf207470344f78e5a5662205c72d0815132e3d7979688d733b4703441b8b460f9c30b8d91236510662ac896e81cf11ac2dc80e70b32106c20c965d1fd907ee1db81970b822212073c1fb01ce273a20bc5bf1c910f6e1ea80d90421039e47280e707b613da20ac4171cfe105445344b38c6618c468a43db81ce12cc4ec89cb0a920f6a25cc047272d12ce2cb80e70b72272c2a48541097212cc2af8c3f099612c44b6455f8b2e272c25c84f725ea58ac05f88d1126113de4e585411381132e4cc88fd110e08a6106962b07260e4406a80cf045112e62a488bc8967106c20c81f10f5a0f9c2b844b187720f842dc85970ef911be1ea959281cf039c4e54417809649dcade8d14882b5d9c68a43dbabbe22f20a4c5b72681039e472846b0292039c20b83db2c1a16d420a841b028205b427b84cb13310f6e0a480e7082e58340a0816d258602fc1ed89c0882f12e44b0846f082e11ac2da84b1110e105420c85cf2682207c259887e896316d44b08415083212c44b685cf2682207c49084b38fce0f54b0484b2896316d420d8419077252941c6877c882f11ac23796ad1a7e12e44b0855f12c212c42da841b0832105c3f088fc882f521c2b9841708321d841f6926d031203a44028994896316d425896ac8abf16d405f84150836105c20c899909661f943ff87bd0a7207c40c4864c88df12e40b5816d03f6157c0b6816912c2105420d8417083216d4a528dc51b6611bc6dc455f915226ea25cc1fb082a106c44b89a913a616d42ca84b9028205b426589c4897307ec4e985950b6a105420c84b90ba2207c3f384b3018e24d41ea8208897307ec4e985950b6a12c620a84190abd039e0a481fb01ce577c97a820d2c560e4c1c880d5019e08a42588961135216544e944b1817e07ec20a841b083212c44e9899f121624b40f885c10d261ef43f284b8896316d440484b08a6f06740d184228963233448a4229a976230c306822081cf052445882292c1a597c0ae84f70a6e12c4b0692c3028202fc20a841b082e13e43fb87fd0ffe1facb9f856711fa039c4804567ac1a057496180bf2cbe105446286f512ae039c4ac4537ac1a05740a0965f03f6105420d84171376242c27c88c50fee257c3ff85bf0dea14da27bc1fb114a26ec2cd899e845307ec11485910ace15ac6629283101e274a114c1fb082a106c20b8229028205a40ae84f7122a274c4e288c509f225ac3fb87ff0dea5cfa27bc22902ba05a40a084150836106427b84f90fee1ff43ff87eb11ae02fc06c88d511fa225447648d782d607ec46b88a99152252246bc15d02d2105c4978189121e20064618d0c89ef07ec4dd84b1920a23144ad86f5096108a60fd841b082e13dc4dd89c5120a26642da88cd041208a41ea8189125214e496995e089ef07ec40089d3133e242c46a81fb082a106cafd820912920f54368892d09ee4d8471648019002245446b88d581aa033c46a48d7882e10641058209045215cc1c8818924da03a440289b6900316d420d8417119a57ec10483d511ae200429c8189045222a447748d7882a106c3fc926909ee1b444a095e11235233605f80d5019e036446688d58c1a394a468c415083225c2466c415083223b44b888fc9163052445888a5029222c42e088cd103a1742466c5c103e2106c20c87bc88df11bc21c48b1916217040f881fb082a106c20c89d31376267cb06859b0282235a458c5c103e207ec20a841b083222c494195fb1afe164405f87bd0fca20244968895133d22c62e081f11162203e0fd89bb101e2522461c0fd11852316b28889b118703e401148b18b2e2022456c3f30bee0882454c59d13a1203e20a841b08321674368880e914b164c4e04149829222f2450c89b07e216bc110926d034a15fc21188750ff5226e07e964e9013106c20c87e183e25292258c5b50836105cb9f88f70e9e0e34b08414991ca20240c6846b0b6a1f840a4897d09622704487818f031227644b3889b290512c620a841b0832165c1dc94a5114212c46d98dc50372143c6b7489b87b258342f980731135228620d8419046e0e34a524149879606340c48149080216bc326c761120905260c685b5082a10640a4890511fa16bc2ca855f259d05260c4818d1142063ca4281490c9a2702450c3cb02ee010c482820f07da051a0a4c189002601cc038889b030605244ad489b882a105c85f850f21a5225634984b8901311ac2da8417083614e43a788210ba616544d147fb891650923f0c7e108d51fa61ec85b1175a229c0258d03087e18ec68a47e18fc2164c2df841b083252923f0c4e9096307ec20a84171b8a36e42588db28ec30fb40a394868abf) (q (ReplayFast.packedGroup 6 0x1144534bf997f2080a6c8c0511b225f3a6edc77f1421243e934890e9baf00fc01e857b2d4d374e1e29800921f568c4874dc580aa06dc74e4db9a62e37cc15f4da78e0657942d88da69b673dc483681b72069191ea8086472a91369e119894e9b4b0e0414642f7a6ca09ac17b4da391325bbcb684da18b2a35d26cac82b15b52b6614983c915b11c5638a86952a99364e03792f882f701440bd8d918d0e38f26c2c6312dc935fe1d1813f126535de05c96369adf4e5406d4d5da13a438c35990e69aab0924b3742c7858e00026a6d3db24ee1c8a3eac2470fa9352624b849d008e19d421f4bb1851a2ec41424d3788ca3942699d09d1a63439435890e695b34b2c56c82be9a5b09246b64d2b837a3b9a0d8c1b11dce3c240e38f109a4b17f4a4d44118f12498c3b89269103a1042690d51b21a5347e9cf8d1f24161acc9094d1f8d621ad49064d1183ee4c32686d5450581341e2cb859515ad33ce161863d057933b601180db0179338e93196ea998326c45994cb588d2118c7a44c5198a243fa651c5cd26dd23361db85991199322e40f87712d962ef23edc5990fb525be4b78bca967b165c2cc8b3c98fb16642c98b3498a3116486f4c3f82b215b25dcc5b92f652ec631b867686270a4c1894b4787de28aa58dc599161b16545a54ad9808a4e42515c383114642f2500c04127b5136e2e684da90e32804515845910e128ae86a84671e19280685f90c508c23c2a4edc0410096078a4eccd1f140227b40a68a2a93af127424b8635087d08461ea802301b605a410849d38bfa10fa4e8c383114642ca4e7c06f25ed272e1ea8400938b16ecba242c7a1c2430480b82c721c5270632082889377228c1c190b0936f1a54a7c8d1493671a044d4c0b90951228e4d488a318c926a64518ab506d630b24d3cc3b19561b4464f49a387c22074a6388288e3b1c741b289e0933f293c52b86d1145922361f0888c933358fc76b8da1232d265649980bc931b0a4c1ea9634930b20645da42db86fe091c04a82da90e70ecc43940db81a6036a4c0c6970dd525fe17a801e92fb01b462849799926322c71c8c3092ef1cdc70949738b2616545d849718da22ec24b7cbbd0da22e124b6c5b70e99242e1b38ecc8bf71d2c2fd4905916256644a048b181ce25043968ce7128217d452994c916be242c663881f0ee226c462a47d58af65674195474996f6163a026c3af062e549c68a8601009917d607389412b0617d44a080e70e5a0fac3a485b1259e0f349f780b50fa91d2607389410bea1fdcacc872d11620fac14987489107004c00381828fab339c3a4c90b103a1dfc5e145f59282039c2fa83cd041a1b142d894870faa4b3c40696ed09ae24143f494851162074467890e12caa220a2fac7d501ce1c0c2d8894107da4b3c0f983cd101a4fbca4280b50bea0ebc1a9c3530e911f5607387030b6225041f6948703e6018c149947712da0c643ea496d8b620fb4a4381f3052651dc00f837b026a5b6a4b5d6f519ad258613689789283329452982e5128225845a38973197525865af83b707c22582483c90715c92506663894101ce294c4ad8cd712ba2f0a4b3c0ef1d552586172925113862d424afc3710df5256e1f988b88ec71d8c16947e1ae821f82061c0e301863ec206dc0db004525461db83b3163525066738a5312a22504652895b12be0ed42dc92512c8e2d424afcb0d076e1664bd6495b994a294c4a8894101ce1cdcaf286872bb2335a4acd33321ed2546529934312a20b94651495194a64d0c172895092af0da4be149518b72323440c881d24ba1fc4646895118c21ebc64b495589ae0e7a4a9c5990b2a2d1a4a8d4f3192d231603a88c4929f1a5c34a830092930fbcaf5494185c62502212d6a125ae1092031c3f305260f5448a8063115a17dc30696a324d9018e0cd815d00c525061728bf2927b0ef41014939808207aa49ac0df271924c695695c8925b163c36484e692531cc46f249218aae38ba48dc59d0b423302266c4cd0ab6135240ac81518a924561ea972a920b0f2c93d89052ca120563688cde8e8f1d1c40a490f8ee2496a485c819198d24162b993e88187030c06380c51619030e60180c3168d235e345868d1805039e67480e711ae294c4828cc6920f0dac62a46e586d2170c72444c38e0a4cc2073c8d701ce130c52946ab827e008a261c6ab05ca130a355c3df1785130e1dc83fd0f821f0c93192691d8632ec9928bb281cf1aac19b88d714a60b9407383e12f2e56843e084c319750cde2d586e481cf0cdc5a3402781ce009a002c0e7000920460738810902b039c40a482d81ce20b22fdc0e70bf51cf6073873c8e8f039c3a3473f81ce1cfa482c84f183523de1b48c7e91af235c47b4901a8de06aa47ec3eb07920a4ca0c947691f31a2c25b48f794a62d7c3d88cc685d3167436882e891df4d1459447f38d52170c25184cf13361fcc1c296fe91af235c65288ef14a620ac66b48f3837e4132477c6ab2a6a02fc5d98bb911db1a2c2d095db0fca1fac92e885b2026569a474d5030e821f7a472d0cf11bf179c86148d78d561b1465248958b4a399a355cce719d21aac2588a528e4b16dc66b46ab912a329232ac6ab0e4a195426448d58b2a234616f8802919b0b94bd648c5a96e4a340d748bd87c236d2458cc7d0df64eac0004895912a339a454c5b715b1) (ReplayFast.packedGroup 6 0x16542e7881d24ba1fc440f8f9b02ae0fb40fa854f0526007c5d185b90a9216542e788230ede207c3f38771103a1ffc92e85cd018a353cb5288e303fe0e140a1814b0e521c9c352864f273a135c0748103020a2b640898687010601fc0db9659096e12d42b784a5046a14e483e844701e61f5c4a2873e8a9f16e42a485950b9e207492e8d9d0fe2207c2a7838d1465153e2dc85490b2a173c40e87f124ba207c92988a5137a153a452c38d1451153e1c689fe82af030c2ca85b90a92174c40e925d1b3a39745c980c30b2a16e42a481568187294c458890501850e1e1c385950b7222945f7854f17e615242e7881d103e49743f8838d1b3a317a5f9cc61258a325c2b994f31c5221945f987e724d21a3caf096591fc6329a2a7c5b90b2a153c2a48e5d0b9e2e24b48881c8a9f2e742a78c6097df22941c381a50b72165465285491cba173c40e881f24ba1fc41c68b9897cb1cbc68a978b097252cc24d48a5870e0f2c2dc8bef0fee381c4108779114a15249628e53270615cc0c48363250e521a452c5b91c0e207c3f3881d24ba16541e592c51ca6374c9c1857317ca521c967868f264e02fc03a96590f36229463a41a5820206925f7c5b90b2a1fdc703881d24c649745f78e5d1c212fbe5e185b9268a31fa594c141118b1b84adf4387918a0e1c59485490b6a16542e9881d103e49743f88d9d17de30de1c68c5e97df16542da85490ba6207c934881d0fe249741c68b33193a0404235800d17dd2e8e5aa838d89461aa495595a7099214b41c687449653173459481011ca6374c59bc9cd276e03947418f9302412ca62ca85b50a92174c40e87f124ba2ca480f8b54965316542da85490ba6207c3b881f508d6399c9628e5324a6160447e8bd8918b0e1c0fa85950b722ca459b846b0baa2fcc40f877107e604049628e530526399c2c082d3118a30da594c3870b722e8c703881d103e49743b88dd317ca380c5a894f316512f965f294f31819374e08083c928ee4e749b292b5256633bc1388ea2974716e45af8e07103e1dc40fa859508d6399c9628e5324a6160447e8bd68be332046e98b28870f16e42ca85f11d12175440e881f24ba1fc43b88e03203a39746ce8b6b17322e241c386a917463abc267501d973a572464b45f1a03a16e42ca8e5d0be215242ca81579cba173c40e87f124ba494c0ab901f89464aacad386a9071a529c264501d8b2a2f0c7058cd699e3088c6788120a0274e6463241a587e249b411085730349215e37a8020834b226c45081a50846215c090803d04154046b2f93a72c192c1e5978617160d3fce72e8d9d15e13a2659b8af31cbb0f9c72e4e119b3a2e4a43fc59510fe384440f87711c063a24bb89299184521fe43f8ce8867b53f456642a587c2159c1dc94cf067a0a9468245678f82159cb6249a18d525442481c3b70b3216ec1ef89a10ba608dc481975e9863399c6184ff1903e1dc45a58e6718892f465e88b089fcf2af44f2949d15890abe34782e1055d3ebe170973a9f5b0da451a4fab876a0ecc5094fa78d0e596464d4fa18e5e4dba71fc9f51cce284a5edcbdb1c7d05de4d98177095120d61ba88349f3f20a43e38b0f1bea2fa21c5c3b930010abe1da973b07160aba7cdc5cd2e4d3e66a3b83c9052633cc9658d0d0d3209c433d88989f2702a42694f91ab922af26ffcdff23653d5eb0d8a5e9e9b03bc64d428b84c20a2a35cc6b901d23d1e352963a994717343978ca29e8b1a2c6084f1b87de4dfa76fc9f30196281a76cc2e116d13b5e1b48b92914f57744534ed387c25f720bbc29b05a905960bb81651da303ec07f80229d9b109cada48cf87de07cc1ea829301b2233c2618cf31d153b2e62d95e117b13abe074800c9b2f41bc5834c9d92d232724d0c3b71d5e2684b3f877b0382365a763c64d16493ad6a76877a9d5f490c1db89a1038e59fa755c3dd2fb93aa613981209d4f0a6c3564ea187965f949ca84228be316545c985f1271d3a7635296649d13399c7018bd89d07049c094803b01c92536b068703079607cc1f4894d1a225b6a73dc81f0ee2380c54a42af9c06032c1574e71813a0a22727c59916952f467338bd08baf175c40f87711c9d398e50a9341146d2f6e7318b1111c62f6a731c7712d422c3a727ce0326822812722c0c72ef938fe50f8a57071e280a57cd2d71c0d055e5bf8af902ae29f25bbc68b0d1e2dda14bc68b0d1e2faa129c42d129e0b0c16082971266094c18046cb898a1b2a2dbc5b71c0d240e0dc89029a9b012c6a64ced926633b20fdc3e303f523e62d088f8934316644d0430986d60c226b7c3d51add38f61e795ca9c3f150470f4e2f8b6e5fea311c623048525361f4894c9c5b0ed4a3f4e218c624ae242cc54510b1224e2398892832b0fbc0ca49138c56244a0bdc10902f538361bd86a2911f0f14750488587be2212010c541004112b6256888e9c030f14b98430f9f2a0c3a0adc03502b5182e1e7860a9b0f17046c34df781ae04aa5cdc597077208da3a3ce0317dd10ae3458780885310ac214874696f304bc013470b8b6e2eea275c295052e12a21c3c4a30baa207c93487e70d163b0c4b488972cb256d4385838715e62de405f874525f613ac5cd4acf8b2a164c5674df586d217e2487c3cf121d37c640f87712ee130d60a78c349bdf10b494b4ddf8b2a35a26eec2550092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x533c215454f8b4210aa263c18f031a2e320ccd7ab2dda06aa0a5c5cb0a9206642a784c70b9a1cdc0a544c78bae153c0cc80c30b9a1cdc2f8881b2f12131c40f877119222d2cb578cc28be3393c263872725ae18522ebc54f018632344a987788a9f030c2a786b9198d153e2e587f70186393c06192530be1066606181990b2e3324662956b0bae17347128c47117631cc2a78fa08333030c6638549098e207440f925d24d236740cc87290fae31ca394c0c3098e20a43e385490e52324c6a2888d0dde06546234729898e152440f92690e8e1ca20ccc0c3198e131c40e925d1b3a207c93485cd033231cc72a972717bd06663fb80c30bae331c263881d24ba367440f92690a921e0466781990faf1d1c62e4199a4d21dc40fa8e550e8e2cc430a8bed05de4a341e7825b03311e060618cc7098e207492e8d9d103e49a43b88781164631cc6a8928f1a0a02fc5ef868725951e0606185d7198e131c40f87710f022d347339253188d1e06263881f24d21dc42e6872f2e263954aba8bd08ef3193465d45d78186175c2cb975319920634a8886a9197d1d1e1f084cb0f021ac499c472981863242082cd9d031e0412393ccc7098e20a43e3888d18891ae64c58c708c2b30c459845f19fe2131a2ebc5cb0186131c40e9263126e2ed22e5c0c3198d15ee3a38b328adf063c0c68b888ac3063c37a88428a9f226c45080f90be61fec245839301aa108c0d395aa8a2f1e34435872a89f31a94b0f44c78b6a389a25bc2e12ff912ae1b89004884b0b8c5fb4387870a353a1a4c2ef06e24e92193c18f031a282a14ac5cd0fc1099e34781ff8d16308a0ccd2690ee2500a0a1c2991e35045606c8371048e4a5c2bd82950c26024c13395c0822704044dc40c381860fd42ca81ff022604244a08bb911a21bd408a814306922fa20a1c5952f461a941fa810912822ee437a8d87028606643818b9307e6263497594b70bed06662dc838b1909050e0a18703070d050e1fa8109128215242e687330285045606183f50226042440c881f0ee256444a0859517721bd41a48b2c822707fc0618595033215246a286f50226045451a4113818616540cc85491b06207c93483e126721a946a286f51cba0c9c0ff8113084a12acaf084b70b622e4c1f9810127fe596c28b44b7972a4ffc1f98101258a596c2b98516895716542a48d83103a1ffc6a286f507c24ce472e85b916d238945f184df0202394c5f08189094624bca5284c71aad10960ff80c3033204562a48114822716542a48d83103e1dc46a286f5022610947018b2c884b16547cf8d8286d30e8c1ca8328822716542a48d8310521f1c1f097dd022616542dc97650c9a6004608411387a616542a48d83103e1dc4587811324860dc45948c1483330c9c06183490b72066460d83b511ee3b021a4c1ff018616540ca86ef177104562ca81151a890c9e0ff80c30b2a0c9c1a483690a92351437a84252b2e28d2212c59506d215246a286f5084a111e3268a32884b16542a48d83103e1dc440e925d07c24ce435282930f2a37fc7f9436994a6565c2dc81990b72165470397a3103a1a9493188ff06d223bc57e4369920617e41b48b8e86930c9c1a481fe870f07cc946434985de1c0c1e783710c290c9e0ff85b901860fd42ca8349064e25042a48d450dea0e2c51b432787c216e42ca83270a9239746a293390dea1a941c588ff17290c9e19380d925f60f842dc85950716320457097df26722f1435288fe864f16e42f8836903320c9a1a4c0c3069216542a483e106df579c99c43498b720e2c2ca864d19b10c9e1f085f907f60ee45b042f7817e12ac45341ff818607fc17b85950a920f846a286f526721a946c188290f8e0f8461697dd1f162f6217bcc5503ff16e444681998f8a1fb47034157942e380c4fd414383e6389494685611d7d030e1c380c3128216542dc85490b9a174c40e925d103e1fc439b90f709b6158422a84e921da0e3424684750902123c87f90df219e3c740cc862127ea502a08ac6ef0329030e1c385cd018617d42a48ca30b6220644108779022a521c961814109ae43842b285612666143c22a84e91c4a345487490c11a4641f467e80390fa61d2c0c8829d101a5374b559484822b050c0ab85f51032207492e8d9d0b2a39745c985f50b2a397440c8823108a15245ba82e3018e1a3c35c811482af206440e925d194616542fa8d9d1cba2e4c96180d32c1a1c0c2fa8549079607cc2e683e905260bdca3b894d069205dc2e584d70a0243820a1c5f50a92050a0a5ce1312b258320a1c5b90b2a173c40e87f124ba207c1c68a4c820b1bd4ae640f39b3a28d2061c387020a030c07981570286052c2a485950b72174c40e87f124ba2e8c40f414b8b2a16e42a485d3103a49746ce964717d215242ca85b90ba6591c40f81130ee25a940a088e3079a2f6460a836f1189050e2ca85b90a92174c40e925d1b3a207c5018771079a1c0c2a485b9137a380c5098a1506de0bbc3d3811314361b84b7483270cfe49c2089c7f90ee215242ca84df029e07fcb2e84ab09f104161c380c30b2a16e42a485d3103a49746ce80f3020a044c58380c301e6494c2dc85490b2a174c40f8bdb26822d92089c5950b7215242e9881d24ba3674212964710fe2faa082c5950ba6207c3b88e630bae38fc4fa9299144103ce06185b90a92) (ReplayFast.packedGroup 6 0xb5c1f989348d730f5c1498db9253e1c4c26a8947213a23c43bc42c787ae0a4c6dc82c701be5a2c98488e0858f0f5c1498cf30cee13542258e32843f2ae453189e70e521c7203dd55b00f617742f383d7052636e416380bf0d72430410f87811c464344330865b08b60b5c08c8f0e843f0f5c30a821f1c451856984832f2e950b1e14983d70e064a7c15e97cf024e04ac07d80ff007e1c5401184e30ac5087e33b8697047501eeaad83d7052636e4163807b0cc2196c32f8f8b05ae06b413780bf023223843a3407b858e01ecaad83d7052636e410f80bf0c2a1ae655c8a6314f21d1c2d18eb52365185630a878110e1185608f81190b9638ca10fc12507ae0a4c6dc929f057a087c30a9297049219940c086b913a2228c1c18e3b115e2b1a35cc00d0e763b42163c07b2ab60f5c1498db9058e1a5c34a821f0cee1ab47c58615057a02fc3a386b91ce64c2471946b98236047c16b93e310e118561238f8b0302274471d8ade858f01ec1eb82931b7216a4391929f057e49e406881250c82091c375818129f21afc254934d0bbe0b1a03dc3d7052636e4aad86b900f6198432d865f1f160b5c0d680ff04de10b408d8c69137509be14983d7253e0af494b8713050209fc45189d11df242e48568bc11e1101ee35c955b05260f5c2d487030c2a1a1c38980510a3e14642be84e30f0217a43f982bd085a046c08f826f00f600340d647f3aa4a3c6c3f0cae50faf262c55a478185da172a30ac3d70b525ba494f86150bd20494739857d261610b428d8e330e7604cc56489d10df6390a35cc3d70b521ae439192790b521ae430a8e73261638cc56547479572298c53c841b15551ae638992cd129d185614983d72dd24a7c08d84c59aca0e0c4519097216e1ad485a4163816a1854ad281f307ae16a496d86950e3e1c0c149924d2c1a43b426280d309720ae435c86090952433c84284550f02595c78d81630e8e176cb444781853a13a47284779957e0b944f6473b85260fbc4bf472995720b944f3471d87c2568230ac0b507ae16a496d871f098a185438e90ed0e52340c39d8483090a408c87b874721fe3c741368e5921291ca62d484c50526378c1eb92db0d2a1c7c38187292cae3c6c3a385db08ea250437d90df000214d482693b709524a523a3d0f70bd617244a086fb035a0004295904c8e5316a426286090526378c1eb92db0e3e18e440d8555145617ac1f7857d0b92007c745851b2e1e209a38ec4d121d9185630a86b989aa43b230ac5a905260f5c96d86950e3e37cc86786150e3a1ae4393c5db21d91c76565842715bd1ae66f187031036142451584a901f6003230ad55b0b5213141498de307ae1c7c38185ef21ee17ac2be86152cae3c6c0d686fb209a00042958ae48c2b0a4c6f183d70e3e206c28d8a2b07de003400f811b199a209a262c2931bc60f5c96d86950e3e1c0c4a784c5168e08ca2f8cf4b23323a122ebca61157e056454d45cb8cca4f8c16b433d893e197c24b40b595d22b5419e8aed0b961a7c2f885d70b5654d41e586c527de02d41f586152bc2214c3bf8a828c2b02fc4768a8e8baf1a2c2eb45f18be21b141e5868b27062a54af0885324c6497454190a3127e57f4359827921f117c62f88a5b0786578442983eb2ab62964b678f568be31a2c4b4838f1d2a0324429885d24c649743c1969f113e0424aad8a712dd636bcae48b788baf038c7d485d7018e031452d45d793ba032c4ef45cb95aa2bb42e585d70be20cdc54145f194b2386c07487f314cd175e576868b1d2a02fc7cc45cb85260fac576877f10a65c94a648aa4867b175c19e8aeb0b962b14ad285f08b972b142e58a85066e17c654b8e2d15b9172e4f8882b15b90cf62eb85cb067a2b0455d85f114ee0cdc7f38a8a8be327944158abc867b0cf42e5c5d70b962b0455d95a515165784429925d1f221c9a2e5c5d70b962b4cad28a8d1c5a2b322e5c3b907c2168476197d910a6217c92e87c707f60d8c2f886b907c21684bec83b91d86214c42f87c707f60d8c2f886152b4a2a242e58a708c2b2a042e58ab28be31c749d08a812b4a29c22ebc5d70be22b5c5628a6f15d60f844e189f11f5e2a5c8b5955b150917c630a833d0be22aea19ec3b9067a0ee41f0897b1d86214c92e96f513d5185630a8ac1157629844b4838f10a62a2ca768727aab629da30ac3e10c2a2b4c53285a52fb22a348b5955b14f518561dc83e10b423b0cbec885310be49743e396f507f60d8c30a871daab604044dc8a928c2b4e8453e45d78bae18545698ad715760ee4aad833d867a27a230ac6150e3a2b144f88a6f07c2270a38ec5f10d1616841f0897b08565f644ee89e310be277c74a8e090f8e02fc964871c8c2b175c30a955b15d518562eb86150e4d1ae63948d9d0d711ca6aad8ae28e4f556c53546158c2a1ae6aad8ab28c2b25a442f87c710a64974a7986150d163a5405f838f2ab64b245494615957a21ccaad8aa28baf175c56a45f193ca1ec453045d78bae29dc52c8a850d160f841c78e951c1229c405f92c914e5175e2eb85f114be2adc345838f1d2a2a2405f92c88be317c45628a6f083602fc06592c9152d17c62e58abd14c2572495689688baf0f9c2eb8a5f155e2aa455b8a992e3e57222ebc5c70bae2b145378aa72fd60edc1b28e488baf172c54d8abd12625c922e5c5a10772)) (q (ReplayFast.packedGroup 6 0x32214ac29b05b1088657185cd044204049b74221852a2b8caba80c9159208840ca826127520b5a110c3f31bca08842da8763122e1fca339c37125010c0633986750601298e9728adf05ad0a565718e2505291fce0a58a630fe62baa531c14b1a0e175440f926915d6298c7618e2f15192bae0a58d0715ba19345624ae38b9a532439b476387461d8a570c10107e64b943cd8adf85a64ad4959866501ed2b6614983cf1bf12b5eb438ab495a739b477f4acd95165fec5624ac98b9a1cdc40d829491df026c4774ac78e0207a2560c14b15a110461e28410957f16642c98afa94ff052c53f489fa10e4902098c1310f751e0e2cb8593177d0db6429885d24c61e0c10c889f2d3d03260a58ae4800b0edc2cc83df0b76381c40e881f10525d1c93187710f8e490476d812507f6016c0c9836d015e032400249bd82d657ec29b89bc957b1ac444547198b2e1c6255cc6092ae12aae1e692a6955349a47658c4495471bec54cc00115271bd461642fb8d920bea547c3c317b100b6146802d29a51f5640d8173079e0dfc3ea4a89903e387a53ecb4f2c9a302a53cc549158529de37d9013000129ce2a0964c94df15045ac4a678dea2cb2531cacd2bc22a3a52fc98b1909245637a8a348aef052c561446f9b3a2aa2105c6f5177105762378e29122a05742bb820a8187311c0618aa694b7052c5524a599c062a4251bc09d025522a62da88a88e4b16d43924223829629b2067d2832bf6035406782228a9b30542a68bfc94571734a144a219846594c5b248078dea36744038d66942f1bd46b448bd8b3222f2355c599076e1df22b4c5990ad10fde1ef83f68687171c0cb86f50685076604d81d90d5528560ce971693eb27b47b2474387261d0a4f8c00b000e06ca4f6ccb5043d27a680c9007037e3b9a4f3cf672ed211747aa49e3809610ea4bfc07703551cae4bf8ce68ac31584403872a9087210c40047958e06003494680ff0ec91b5e14981f50f2a04041898e53256a003436b4843908627761eb800d01f603fc3b2873b085a34b40114747a6421d1a05dc58f0e2a02ea4e8c4eb0b1d18662d186a08c1b068c0ce842c844718342ba8573044a088c1cd80fd1186186409f45618b7e15824dec0a503c1184e309960c93771a049bd493faf8a03942a99538924b0bd40b095aa8f67383c147430b9b96219c3d9830a9087307c4928801127e0694421493f93762496492893e93772f1c4dd8ae91906062ca8886a919b526eeb0d893e9087332c4218b62927f24fc654429f853e1eea4bfc54b196d25661e98ebc929b09b4a16493f9996307c34782e1127d25161ec85b12bd237723fac7f50c39200637d940700011afe25186be8f73154c0f142db88761462105c0d9118620040cf8cec82bf0dfc0af420987aa245406c8209114e0574768416982d2082a0afc2db02be38f2002c7b900091eb626f87ad0e5524feaec8cda87f30f841fc490383e2240a49ac2eb06ca57ba498c0e90e51228639b88a09207171c1db83e10bf239243e186a9045e171c1db85a307c217e4be188850ada1f04064812f24c6009c10d48f986fe176247bce530202066c0cf842d114d2316130939b13720de446248ef8122008a462c0ff01f63a7c01142db85260b6a453c0a5024105be0af816f004522962d892832bbe2286af295151c25227e0c4967a911b16b41de83d72fa6080c0a080bf0a3a1c4c94f42db85b637ba43fc3792501210e0b18cda9067566434f48278d524a42411c6f5156920862d4872d0bd91fce1e283c314b51e062d0929084a309440114779ad265782394c4a313351afe2de96288d730ee447c954f1d8518762de84a31b19145e1698277025113162d3851c88ef145c76d42c785720a22137c39505324fba0fdc78108950076701877b07c200746fd41638b461a3c0658e032aa2576a05ac763003d01ee57480b500f61cb4ac1407b80f6058c56141a986ca07ea0b1ca951c5a2b6a092c5a32365021e17082e513bd01ee03d8087066e27bc6ca8a82810f569403dcad5016a058c04386bf010e01ec2ef85e7024a124423b8483052611541eb87030ce636440d4919b07e6040c00f87290e2a1b244a741a987ae16a40d486950d5a09bc13f82791ada24d416b426f9f161c4c34a85a90e3a0f5c38182c7050a0b5c15c93672d7a09ba163cf8b1b220a4c13a81ad1ada2decb77861d2f5e22c472189d083530f5c3918ea3253e1ca413a827f048e037c18683ef114606a4b88903d215e42244198000824b01ec2ef808705260f5c3818d91024a466c40b83f30206007c11281390ce217dc38a80a304921b241448265129d0496043812501d22b0c53689ef0d721db2092c3d7024a179c1498d65035a0b1c70e92e505ad0b1e45886fb1c861ae484f412585263a8c94f8247126a1312043c07b2ab61344092810908aa02a4739812902561d9474d842d0e761bec0d680011e1e26ec82090d1048e5b4c043412580f613442d487f30aaa0a4c1638125015239cc3bc84988fe7049426880a91ce612743bcc12b25ca10b414693e10e760e0a394c2931d464a7c02282750e511d1ea7f82c48e534e44169471d87ae1a5c3198722858f0f5cb548bad19e5087e8d391ff08ca3d9a03dc07b043e0b1c2f386bfa13a1ae656182e513dd0b1e1eb82931b720b1c35c80df2d162384332866d260e) (q (ReplayFast.packedGroup 6 0x2941b48235028e0f7c02d824d03ce165cbec41e787be16ecbee87c124c6490457e81890b323aec0f3424d87be20a43e397dc80b716ec51c8333248206240f3853f1846016c587423586fe0bbc130939b2baa093401180fb1d71051e59e85bb17ee051c2e9853f03ce062465582351ca9051e40f814724d23954653819718cd0da6afc96b4866728e43aa423599c6214a0a3c5bb103a207c9319269248208641f18c6716424a3c5ee401d803a173439780170192275426d401d8192005c00e8d3f11a6206a00ec5bb003a032400b881d06fe1b840b983691b760e6c3bf401d9636175200bc0c9002e08d400e833307ea051c02985cd0e721a7c88283c1078e42ac5ba8eab1db10f063e287ed0f065e1cbad9778846b014c0a3833307ea007411a4333828e0f42152c8d71839051e00b805301920a9419983e70c9e5d0c1e0960f250616440a383c786e626f20a3c1472fb233a21e0c053128215ac0a343338a7e032400b816b11f21532152c0c9002e0a9400e864f0782536c19943c18b7632842e9881f24d239546554333876a0b849e142a5803a193c5fb82a50b2e164c60b42a587be4ce4611871907722af200ec0c92c1e005e029801d16ea00744978016815f491c6074017803a2c3c00e801707a60a941db85bb0b32174c41487c72cfe0d8c40f8771248646cc017881d24c64904097814103121f6c064838f015e0cca1c7c3b713450cce48f8026854b29c400ec01d054a00740298bb51c0616e457c42a580a62c02150c2af1769084e2358c70815f0bbc1f78e6b028a25341ab401d803a02bc100ce2d16a902be3ee801d803a166406495f91c16326a00ec0c92bf22cea00bc0170f2a005c5878017182a2d6c1098017003a29c402d85bb1fda0f143b892690e1a080202dc3df078a16ec0f885d32c8a5d7c40f805b0ee208bc10180af0ba10076611801780a60a8458082a1003a2d6c02982a506662ef400b881f0e16343a00bc3c10ee249a4be5870f0556005a199c0c92bf20a840298ba0854b0a840298bca854300745ad80c9054a2d94afc8b3b0b76174c40f926907861c3c40e926303e20f7c9e196451736490415080e903121eec339833316590a9600e80c9054a57e45ad83c10b76174c40f877124d21c3c8058a2a854b2d6c00e82a50b76174c1e0881d24c6591492080e90312268c3398c8486db12fc29c42a5819257e4655401d80a60074580801d00a62f2c00e805302630e3c5da401d803a2d947178b54803b032409895f91956333c065801d08363212098cb5b019204c43278c9f07be159c1528c7b06e64e82098c38f078216ec0f8853f05fa03240da85410822380432783c719220f7c2b392412d8a0fec10d805b06c604c4052836c878f22ac29f8213019259a41bf80ab03d104c61e0927f1a0a1b3c15081308427084c1e38b5b09e2392c5aa44f1878e1f6c08480532e86039cb0d8146878f014c5ba8b012c922eea109cb5b09e20fac40885bb0ba6207440f877104265934510856b07865b3c5964213961e2d6c40885bb0ba6207c27883c701920dfc6118dc705de084a278cb5b102216ec2e988290f8e29ec19084f09023014c385881116e9009e70596eb004e36ba537ca6f16bd24be4978c1a94f72c3c3ed8bf694e3193c5fb4a398b2e16645884213aad6084a4acc54114de5924669421397d20f8c1098c0e925f150460a4811ac9a2c023cac05316e9193eafc80c889e32fdcb268b3a8657014c19543d180a60324195d5f9174109b6722975d16dd08d65da8bcb17422dd44278a10842703bc4e24175832e22120a3d7870a825a1c63d414385de5754067816e81eb01bcb6a40cf83f2050a029c0c9028e0294064837f028e4b142b981010c9e0fcc2e6805307a61cdc4ac871f0c7239e434e40538192051c45a86fb0002394c3928101019e042432782130b9a1ccc78e8ff5114e54b405f956b0baa207c3b88bf916be014c93e8a6f21ed014e0298de1036a14fc0e8844d2046437c014852d010a52943ac84bf01e9051e32783f305fa0324136960f07a257ec106816b250615cc0a3926d03124e8c9e9804502ea1c944a08cc50b9a1ccc78e9023219e421411a90f709e25d0c52788d1182908d62e6853f2a6615742e990bd08aa20746ad82350ffe0164497426d81921e5417781a108420dccaea93b104da49ecb28857d020605bc0f0813f115a00fca16832a8faf367462e47958c9e185c4a046ff8b26387c26f945682af055c51c4679a0b245c4295917a8c9f0fcc95280c88c2f262c596822197d228d4b248c788193088425385cd01921e54929873324a61bfc97f44a78442173425392530dfe364494644c18002410429a90d0894f0884482814b0fad02c60f885d3103a498c40f83e7267235ac6d796eb045e19e432786f10a622044a5284c10162129a215d26520dd08861108ac90296341c30b85b5160e207c41492690f8e29c4a648acd20de2a5c2158a8c94e329ec54295e114e1185e0a58a7f15a22a4457385bb0c2d2c1e2da85d4959353245644a59958229645344afd96c23b6c5974afb80ae4dcc12c4aeba6ce50d2571c5490fad2b7e34595da94cb024c9be48fb8b32165453245f19e9617c48cc88fb1eb1245e1578a908fe74c1ca21479b82020fcc3cd82d30cb63a9a07bc2d705a6196c07b4763837234aa064c14b0fae) (ReplayFast.packedGroup 6 0x52659d81238292013409180e90b325d1a091c1490776008409180cb1769055e0ce89248293013419a80e9161e16ec1ef821b0f1a21ac93187c1002e0ed458e8873165a57f435288f4815f21943c4881f07a2174a026c021015e01342dc81490b320bfc2ea881f0ee2055c20d8212829327ec5798b3316621654725404d804202bc278804d0b761f6c0a483c1143d052600b8149142501362cc870b009a09b43b991b2809b1c2c2cc80171412013450344f189e214e42a38b4311aa2c2a2a3cb0d1c9514e61ef80172fae3eac4ff89fd0b6e268c99d8f4713f113c64f98aef078e234226dc0211421106e2cc8e4a8783166402642ff96d62e64b248a0c85432dac5cb8e030ee2207c2db8b9880a7151c0294123878e2c041e091b2809b175440f88290f8e1dc48d9924303de0132057c2a1024616ec05782ff17da37c470342ff8b7611ac64842a1815e2cea091c41b015f0a8405782ff0fba0edc2cc85bb0b9a136c40e881f1052498c3b887c72482490c8d9967f0312048a26dce07248e2ffa17fc5bb002e136c5848b0505fe381a26dc5bb20de1f143f684bf9c0e2d2a20cd5c916a10a8619a83bb00420a82091c363028202fc20c84d302450f1e2cc859515ed0eee0108b74815f02bc64f80af083631f41dd80170b760f1c61d441b80422e821fdd26324ba0f4659f96ea877702bc59d417586ca05d2057c3bb07a216641fd841b015e302c923881d1052498c3e3924110e6062443f8be2815f1664b658771103e02ba20dc3bb0fba0f421fdc0170fba2f621e8c3bb07a20bfc1fd8b4f2f12491a1fdc3d105fe164c9238b5485ff207441492630f8e4904439818905fd0f4600b8b19160a0b842c983b52ff90f063b8881f13090eee01083bb157e0cd4645924717750eee00b8b84866b008458042ff90fe365a013c12f004d0a7e0c281f7276508a67d28221a65221e2109c57b1911081645892df01cd0556175836502a9080e46e85d48293591c2cc8a27144a032c3b98124818f0ccc596404d87760f8440182ff1d81008602680210b9a031caef8d3f028f1cd49b740c7809a038c2e684d7018e49247d240c7828e01342e684d701c62c3c1718b4b018e3f020a3c04d01c6280c0268a1f009a291c2e684d701961a3c7ee8e7525fa4f947ef40f9a31a0aa48a1404d81f2013445a814718e22fa4af086930196216c3f5965918f1051e45a80f9004208a459640f981f2013408080a5024202fc60d8cc70ffa335a07cc5b5009a165c0108229258a0404052857d0ae63674432886b0ee249a43f680f9078a49fc3668121017e08142e78141131103e66ce886524d22d2caf08b0e809b01340a380f9116a32045558c6081f30084114814712a6013400b895118fe594444d81a10e4a03e41f089250aa6008c04d882503c60d8c29f8236828f16d40268147116a084c5f44147804208a445a8b2c809b0084114898b16be01346528aab19d1013660d85990b72080c2ea4021804205240268c1519865274669404d844200840a38017009a33920a4c2210042051c00b804d1436292c5218a51295a0522010c221028e17d414f833507820f442a085b90b26173c3a6881d24ba367465583fb004233721fdc3f30dde347464243d18a82164c6d488d118450f062a085b90b26005c2e78aa9103d0cd62a0833514ae25b45264335802e284c5148a27029228ba14fc1470442005c026c3f303ea1c0cb0685b10c0a0f649f78299009908d6368910c844305a40a3419f8b9a22820cdc3b3078105a69628e53020215cc2bf819f0336108c43a81690045056600b8bd8828f08d40ac814704420a7c3928335181633444ac8a7c866b1664b2492471826207492e8d9d17c6068441a429f97e2592464a423582b2051c11088bd182908860a38235149d05665ac8147846a164c1e88159044216e400b83f3066a051c0d083fb0dde106c25f829f01cd12fe2dc80170a8259340108bd28837294c0108a28828f005c0a3841b17ae5924625441b8b72005c2a0964d17a6215c5e64147828e294a19ac017128228945398bce853f22c41e68efc84432724b65415987a208d40ac81a10b262ee4377841082b3164c14f81590ada0d94110429f87c2164c00b829f1b6a2f6214fc0171459080e1f083b703de207440f882924ba1dc43e388b7040617e4b628335053d10461bc962687a32d7c2c9823514de185c1e88b3b07e606841fd86ef00422d521fdc37710f50f4600b823507a20ecc0d087250ba620a43e38d451d821bbc1b1962687a32c1446889f6866736749278872846b08d400b80a5020222d439283330b320f4409080bf0baa4b5c49e43d19852313c1f28a1686672c9c4c58b5686570d9459642358b261c9411a832b06660f1e3b996ca846b164c11a43c186ca0fe21b4d5e310a50cce00b8c5486571c942a0832b014a040409080bf0b9e4b5caae432b89be150439280171ca622d40c485cf103e201cb2e8c270946309211ac5b91ca622d40c48b5f0a82173c40e87ff14ce359a0a3ca2310ae28a2098c72f2aa902c61e694a880b727c4be2930301c9014e44586910161007653797892ebe065c5964017803a032400b80531af62c0402d8147003a014c0988bca828f051c00b881b07ea234a0f3c3e50e51051e064801d0655016e3ca801d8192005c00e8d7b2bf204240b985cd06fe)))) (q (q (ReplayFast.packedGroup 6 0x1bec0008a6718f61814b65464fad725b2a2ddca1715e102be2dd80ae84a30ecc3be4143929e3a8a067c3cf06e6033c0a182ef29465754128464d945e311cac88b1e8c2f4bd4010460b82962aec44b8ac4840725042da8b1b167628f41018c908c0b1dc454445d185ca29343d78a468b9f330464444b58d9a267425a43db86f22854b1c80da82cb0f6c0b288ce8b6f00844f7459380425fec54a4591a55e2cb229cc02115d9129e25389e08a6f19841ae44b794ce2d7a237c5af2e6911ae03481aa87c73b6c63c438f8bae03f461a41238bfa510a07ec14d02a62cd207ad47d261602d60398120805f00740a58ae5005e052c00e8ad7016a586c01740b581fa052c00e8ad5005e0074064814b0b2a02d47058aa0816b165401785bb003a052c1d980b51c0e12dc40e89a3152253b455840b5803a00bc1d9814b2d0e16541f385bb03e217546b4881d24c60fec92081230a620d8ca5293a109462aba017c01d02962a0c1c7801d0192052c0fa83ed11520404729802f0a7216442ea80f5103e297405a8a9f24d225a4553438f803a0e3c1f1801d029605a43f043e387c6007429b80c9029611ac54d8a5d153e0abc54388ff0d4a5e8a235c101003a052c2c98abb194a29842da88971c0e11ac562881d1516003492e846e8b2700740a585930b6e29a448b8ac08b6f164c2db801d02962b522dbc01d044614dc0a58e7b160d164e00e88ff0d4a14dcbd14591803a4b1472981690ae6374c4e69487002e4e9a05ac01d029602d400b8aa481eb00742e685931ca6040417e801d0b9a0f3436b9547166d00be2e692c51ca615cc57085912e7a5f9475083cb22c639a4a43802f01ea01d403484d3256602343cd8be48b2300742e685931ca604040fa83eb003a173405a85908b27394c08083eb0e5e38acacc956d222a2cda2c8cb370aef0f34aa343e3803a0e3e0a58a82816b0a4c00680b481fb00742bb402f81fa52140348128803b0084abc801c804f225c655401d804223141f1802f0b7600742cc81090baa207492e8027071e569c64d438f87c60e3c00e4027903e1dc440e9263004d12fe00c84be87c70084abc8590877b0ef440f92bf105100be1f183df18c9009eb75859918ca258c8d99243005e009a2c8c01d0b32008447b8ba10c9a2eea2acc5590f7112fe1bf816f1c79086e1b9860a803b12fc10d801c897f008400e959705260fac2c885bb0efe207425f4591ab2e374c580401d8042082459d801d0b222c6c2c985bb00425d1c2ea80e910521f1c43989b9165e225c5914593804216ecba385d501d220a400687c710e63b1a00ec591003a2d2c2dd8e07103e49a42a78b6488330ee42cb85bb09961d849b5401d8b222d2c58e80210b2a5d1c074800d07be173439b881b003a16ec703881d24ba10622c8c02111ee2c020a1c373028515062a086fe8aff00ac57d457baa061d1a082c5bf0209108e1ea84228adb03fc53241a58a7e27b20b4c1690349157630486ca8a9b0b943b6454781ae2b6229ccacf00f514de0a588fa89f707dc39d431383ea0c4a278cd0700f5136e09e82fa829706d40a544bb8e061c52211c1f31b4d106e240871a8807170c32a42338e0a08ca1e8c1cf117d0f06425907c804300841c085cd07770fac71543b59056334a19ac82b18910c862018b5485ff54b4126cac703d508de93188aa8437173409841599c222f0a029cc2f2d0e315a026c133036500860298bf700a601342e680212bbe324434f87390d1e4412010c02100a65d0a010c02100a6013410d95df19225d3c0ac421b846e014c10d979b004205660ac85d3103e49a4af08caa846f013410d80532f3600840ac85d3103e1f9c3fc92c3017e58340a08ca5193e137c27d86cd1f4e345210dc053192105662da85bb1739014e190824d0b76014c2ca815905fe17541d983df0b76207441492630f8e490410d967f031203a45f48363250105662ca8159049a014c11b432180a6301a17fc5950b7624644394237802e284cbfc8bd282b309340298159180e005c9e485bb3002308a0acc04d049a014c00b89452bbe58349618849180e16540ac83b301220f7c2dd85cd125e5914baf823701d206241b1812903d21574246958e82b3014c0ac424d80a60eea0cfc5b71499048e2dc812281ab15046614053876a0084029810905be250406a83211cc21f04931925d24823b6c0c488b70dde104463840d587c212ec3e287ed1309014e1da805309b6291c2ca84b680a700841da804d033e05b4aef9425066a0f7c02980d5198e1a4c126853f11150356aef8ce880a7008402695df02da509419a85b92ea20f7c0b6805301aa5784126885d0a7e562206ac16d284a035410683950722577c4c58c8502ae108c76896fa80a705b4a1295df076a333c4c5805318e232bc29b80a70ab2078a126d5e10d26214c74c926306c6227a0cfc0170b9a09340cf87330d46443440a8ce8849b005c010804d05fe16e4126819f802e067c02642ff8b720ed44b997870ba620a417f87c72c1a4b0c4248bc3131635147608b930dde0d8cb1c424d998a09342e9906f07f61f0219ac0bf17962ed4af0869310b61facb2c8bba85ff207c9348bcb2bc23a044b88b7c854320ac64d428b86f20a2a109cc4d1c72334a0a4c9751c3d048e1f08236809b008409181490542166402680e907ce27120cec3e71335) (q (ReplayFast.packedGroup 6 0x141f9802f0caa16d4afc85d5103a207c92e87f11b3a30dc3eb40878042005c0648293000a0fcc01786552bf2005459083e50dea377c598402f879e1e9c0d083730842346480240058042032432a8017079e00140178087015e4abc4328e10815f0844043c021002e032400a802f000a165c32a83cf2d0e16440574005810e001401080c9005e166432a85b501860f8435580210192007401780c30caa082c50540c38042032432a95f90289001601780870186166401080c90caa0f9c057968703de00740a582fd076e233411780051461030e01080c90caa5a1cafc8c65005f008400b8293019257e41e785cd005e1cd46f18de51e35021e01080c90caa005cafc8015010e2c0c579802f07c20f1c2dd4087802a008406486552d0e021c591859514ce5f9a043c021019219542da8017002a0fbc1778373005e54342af8b4c805f1c0c27d80ce804300bc07680870042195406183c901a9030e04380c30ee2207c40c8c448187030c04380c681db021c52d40d5a9522a8a063cc451876564451640c3810e005458e4087805e03b404380f3018d021e061808700420f2406a865502ae4abc4328d9d0326238ca548c70832700841e494a91469055e66788e314ad035600a865500422d9419083c9103a49746ce94a91659030e07680c301aa03ce0a582f681ab030c04386550b6a166400a820307c203544718ccf077a175206aca4702ae067a061c0c3010e0054501956b04a1021e0178086818f005406a854914d9021e04385b9018e2414079814b14a6591c54840f3818e021c00a80d5829629a2063c08701da00542a494a1044629b2043c08701da195406380210df60f34135859905260fac381853f002a2c1c6c8881f075e1dc426d9599111a1812063c0b1010f00bc07680d501e6031c1d988a31d821f0c3b88ae3010d031e32a8333002a0cd406340f394ee035601780d5032603b4079859907c21a8417bc223294103ce53c8ca481ab03b432a8021032603cc06a85ad07c20a4c1eb859907de173439b871f25b64cec36c8e9d129d0356a5588e301a9064e017894101da00542a48a6d0042005459d8b1b032503b601780ec842300545804157947a0f841de8a5681db16e407682f702ae16642e9881d103e49743b8966113de593447182111529055e17b815686a71aa45aa42f78caa0bdc69d881d24ba367419aca3511c631c217bc6fb04d7195400a8a67000108464828d9d155903b62dc80ed042216642e9881f0ee259844f7822391c62b52108c0ed02af005411140ed804203b4bed80210caa34ec40e87f10b7203cc1f085d10ad103ce00a820281db0084bed80ed004203cc1f0801516360dba079c6550b72005459885951032207440f925d0fe21dc41c685ce81db005450140c3802a2cea043c14b002a19544828a58802b052c00a406390563132013c33517010056076802701e6042400a8063018608441998905010e055a108c4b1156d055e01383b301da03cca7e84cb15b9030e06484b1154d005607685b9004e0324079810909e2175440f926900c65e8c06186a5002a3e2c043406381da009c2dc80c9154a018c2c9853880c71734076872f004e16e43058063282a2a0a061c0c30a9e2a7a076c0ed004e032407981090bea055c55283331569055e01380ed01e60f8456a859511a24cecaf38a9481db03b401387e081db03cc08483d90b621c0c0f983ef01da055c108826f101a0ebc1a994848423009c5614157804e2b0c27d870303e6597c47e88ac81db009c541961b1585018e5618da115a9009e079802701da008403186550422055cba983e10b6a35a42ea86f5103e2e545c692690a9d055e07683e10042018c108975302ad0846135821101da0f841fa802100c6173417b859512e65ad45be42f78042018c32a8d690dea2e4a135c2110e0603b41f0802100c607cc9468b7d0b2a055a108c0ed0caa00840318333172603b41d9802100c6064c2ca94fd175d064e1f08157abce4cea076c02100c61954076814993162e4a0a2cb972f8e4cdc40c40ed8042018cb028ba0804f03cc07686552d0e009c2ca8c7081db45ac01040eb9056310a013c655015e1fe43f3968703e216d401383f50292106412897e72f465d1c2ea86f30de21a9c07680eb103a498c1fd96eb032614c43de8c850caa17344bb8c7112c630b4370814518f5052601383ef00420a4cbd193012e8d009e01080272fce35d4809414588520bdc25a8540804f19541f38e4b0b6a58142ea8d69103a1bbc93196eb03120514619802107ce58144e280e905260fbc32a85b50baa207492c826b03e235a493196eb0a621ef42508149004e32420a4c5b109f608440048cec81e700bc4f780f30292055cafc8a2c82af19542da8a3d148e0e2c52b414981e60084031865514220f54b438a3507de05242d7846f02ae034c108826b24bd0526527814914ad03ce0178423094e008432a80f300c634fc2db40f38e0607cc2e680210caa03cc40e86172d6a28b230bd4ab2f26360a079d25d01e64a345164423805e108c30b8d3f13dd185e52989ef0042018c2db44238846185c4f744238b9a1cdc2118655120a27944f589df076651fa2dbd793160e20742db83eb0526376a211ce1305fa595c5278e1f103a49742db829308460fbc07946558042007448242518b720f8412846059316) (ReplayFast.packedGroup 6 0x282215ac7b7142107f639895690e5d00764dc8f8b04c20cc418883c9079e0aec15a832b05120a141bc801d01ae1cc495a86d303fa1bb419ad3a90e850c8678e88f321ed07f69e3910d220a425478e90850c4a15fa00ec00513723e2c18883c9079e0ad4130832b05120a14333801d06f201ec1b183b1017e0cd419081fd0ee21f0c1ff82e514ad0cd605f80e9066a28141728752866b0ec43528a0312962d2a00ecb3b003a4e44021804706f24acc33b8731066a0e3c4d386a320710cd62aa851f06674ad4373432b81660464b8d41fd83fa1932190c3e111910c467c589b904c20a4c1f7831101fe1d9421682f5075e4acca348f94862302cc06f830d27225c6c338824905ef51a4318828885bb0a4cab3929e854724cc94b428b8d1e1a7c8d4426f8c6251a2135c391269509460028310846b0014400422f800a2d8a111c4a30fc6133a10fc159005d085e7688120842b1a3c851420198e23214aaf8c7a82b305641008e2d055e32f2108c073291d082eb918c148353390c25e800082b3082c10a815916be33a41f0971f12d50566002820b042a087c0ac8ceb1846556c462821082b300140ac955b11ee307a0acc0050e6205645e38c1f035223146414159842e2dd4111885324ba23140ac4223ae4a2ed210bc5a507c206a4b91971f2dea57f446090ff181e42ac358821721da44142ab8d252a7e4f2cbf1421f800a2c3c5b1955b16022314117421598aa2f644c588c5185908465e581a91909082e105821107c231544c58c2d001a31144988c4c84230014421810911ee08442ab821517862d7c66b8cc712060d8c1114215800a210c2ab83e1042a087c5aa8b4b0e5203a4006822f965a0cac37c421f8b7e0ecc08481a9043e0d8c111916b18f1088e3549511031202940f4421f9c92240c3548cbc842b0f845dd8bb50d52569c394886901d21d4430e8bab09a2250a109c42d025508461098b5f19be08441b288c518fd084e109821506ca085c10f88c51659087eb65877b24ba53b4b7a8c78842f231463d42158b7e0ecc0848215132e2d5210ac2111206330a109c3e1177a2c045dd864f2b4d08462cf8c3e84172f6400288432ab62dd400288430416155c10884d1180e171c0f883e118362c3c60785a30d52569c25190e12a221494432421187c2301c60d8c0f17fa1aa43fa95a684172dd40f88c15180e2c3c2cd96cb0ef6306c35f8c0e84070f7c1fe87c10f86498c9349531042633720d2c2e50849067e4fa81a52f3e087a0c9c5c712cd052e0028cb681d71cc42f54097804217d2013c00519050086010961301a900869f98021012e03ac0cf80210326256caef8415004d03ae04b802103260cdc1ea829325ea15ec013ca2d170a135401380eb12ba251c61e40978042025c0a5819f8d3e0d0439891048297025c0108aa3128a064c96195df033d025e0c98021249a02fc04b8c3b18b6311462684a30d71025e0c98021012e052c55140978326156c20992f50fd226dc04b80210405025e04b8497067a4b94039969484074bd492680d3136e12a4381841300260a4c1ea85ab03e6177c2c795f309ce1b241d783ef1531066e2e4880e832f5c944bc41758bb6163a0a5c3ef0b5607cc1ec95df1c26579431c86eb0986030e149826e80434fcc0c9802102961c243988197018608441df85c1041605d44158c78832f052c38487310042064c6328a3d1b3a219443592690f1a38e464f8dfd03362e820a5c0210326065c1018c850296295a101c95b040608465c9814b1421080e96180bf07c20ecc2e08203041724d451a41978042064c8098cab18ca28f44ad95df05d616fc6ce8ba1193e0d0c433886b032e137c3a7878d042e14f429d80ef0a8611c2101c17505ca56cc63c419b9e9a0852010c1932b0a080c0cd87090e621a8c010820b177a38e4429925d2dea2eea105c235076a293a010c1930406066c1df9585147a2e8464f802117ee1a343ab8c9a84070fbcac285ab2bbe05b42ab820d2c561cc41ca85eb0afa146c9e6863f0dce4ad4b77419b8326066c101820b25860842105c20304160846398958d14ad082e0c98945033d066e0cd924c8407064c51e958503430a845d0419f84c24e6cb0683d90e060fbcac285ab03e64fa413793ef0fd2229416e84c3016e5184273858f08225f442ee85df1c624acc24b93510515066e1f78f8b27520f6a0c9c005100258144aa4157800a307a00ec7390039052e172819a828b0984b8040f3800a2f1a076c0cf01ab00141888a54819f001462c40c98d1a1a2c60040c7800a21ba045c4550115030e2669666815f1a343458bec8043167426f924d017e32443458020810f001452a402f800a32a2010c79d1935007600282a31475005e0028c98802b33ac002c021019219542da808707c200542cb83b90efa005401080c90caa005c1e780af000a36749578864800b008406480170526007400283f3005e28d200ac015010e233404380150b32008400b80c9052619540618d9d10ca1dc46ff40c3810e008406480150b32005c149801d000a0fcc0178446802b00840648655002a030c6ce886b0fda387c40c8b650042005c06480150faa2d12061c0870042005c0648293000a0fcc01780151646165476340af810e008400b80c90526007400283f3005e195400a97d7041627e2043c0870b32008400b80c90526))) (q (ReplayFast.packedGroup 6 0x337229dc4f3071a1bbc29d88651b9514ee17f877124d22254947896900f65f6c60344f38fee1334aad838d0dde2c0427983eb099a57fcaad8bcb08423412279d55b10a649749558bba85ff494c17f87f716390bfe266955b24a62e141c686ef24a613341f595ff05fe494c279829317b113ce1c684f3069e0fac16980e90dde39ba279c4cd07d657fcaad838d0dde494ca3b84f317b21bbc17fcdcb2716316a053c55b0b3e029c17f44f3970e2d9c947885324ba4aac5bf44cd8a7254ea25ec5e721fd0ffe1f595ff0bce20ca1fdc5a908dd0f6e0fc81f71d050f1e1df8a8e871f1c246268341188a1aa43c0438d86ea0e3210ec21d2b910e361f79383072609841ac40fd871e03f45894373829a054c5ac436f9f0e1abc7c4430f886e4c845d342bb980e333c7588b4a856f45f48c1845b1e850ad625e82b5205606e482f42b588b20ad40dc906084973eb451e42338e3e4b6c1198980834f11bc0434113a2fa4624231918a82030dc47494017878e055c00b83f3020214ec0fa88ff11ee13cc14986a525664ad44df8cef13720ee408981a706de1b941ff411385261694089817506e63604b7a83fd10ca0c3c487411387c2044c05f895700f5044e75482c0802f0f1c125853b057613cc15b811307b6005ca79886524d225a41c6411384960f1c08982ba878f0a74266824b88de005412583ed22c1092e2d6816907f60f1c1ff877904950fee2d680a3251e214c92e85b529e60fea2dac5a50196159a2d6c15708de23622cfc0a709a204aa2ccc9e72ed211a422f91d08b2f43ec78b844f21b111f623e947c8b2b43cc78b81bf2091164e28e931d110115d62ba94c28b23411c78a81b7203516362c690810c5641e22c6c62f0c5a432a2bfcd9f262d15ee263818b176515ae0e490428ad327a42b481b7038a410a2b4cf1103763bda2b3c68b130625a22afc63f110115261d489d08a830a4c08f811d057a0b742a0409b8122026c08f811d132a23ba2a1c4a31a71150613982d68a7b584c03d453b88de005229cc46f0e5d087e052955b09a60404094415da3e21ad48f54131aab60574237813082bb556c23787350a72087c0ae84230d3e134c90b4539aab611bc39a837f0a16134c05297f71e4e07a2298c5312fd23cd2298d4df08ca117c8a44409881214c48ac846922b514c622f846122d914962f789ab0bd1142eaad814a89e74b142b98e2886d30da4947404f82360474027827f081e179c0d8428b884e0a2a278c6032d5d1336237869f0e6a108c88244cb8b4e232a064c0c9182d12f6833918b037240ba25ac41f1dee070c80341c7896a2b4c0e481c71dc912d677d905b038a4022210cbcb0d162ed2209cb090d1a2d3219ecb7716de1a345db42ef94323854209868f067907de17781f7072e07d476880ff0b1a000caa380432d7a01ec192cd7119ee06dc6c442ef870234a20cad0b71e2a070c80d41698fee1b1411a4115868606d42108363005e0dac0678251010e0454017836b019e0944043846f002a06d4210815702d208bc1f0856724ba065405186ef064905a60b4856b01e50456237801505de397c1e78247022a1b34a518eb7045d12c623787388957437c78e845b219d07661c9968c83a7074c0ec44a788964f8c70b447189e6056a002c0050e5511be002884280f7001403d4447800a239a214c005108d10960028b90884700146104421800a512a20cc0051501105e0028cca8827001452243ff800a2caa1fec00518550fee0028c6e87b7001463143d1800a30621e6c00519a90f1e0028b5c877b001457f43b5800a2e0a1d8c005173d0e360028c8e8717001461c4373800a2aca1b7c00514d50d0e0028ae8867b001450e4335800a2f9a188c00516e50bde0028c04857700145fa42b7800a2ce2125c0051691069e0028b5282eb001463b40a3800a336a016c005179100767c5801d049600b417b883b13723e2c0ba8261003a028c16e83c9056e0cd40d3806f03564d9c26887390575069e08181a685ef3e2c130801d05ba0e4c1f7826f058209fc19e41759f16007416e83c902e9092624e8d9f093105d639890ec814709240518174857743fc85586b5220900b600e8f8b06223e2cb70802c81b31e5c80b402d803a3e2c16e80d91372547c1c980e904c20b0498b82bb118a0de46b093b1005a38cc81b8ba524c232b215dc01d05824c5c7c580d905760a4c4dc82f702563e2c00e82dd05820e4c13083ef04fa0cf69d4835885ef0fbc17b806b01590bdea8f8871206e5d6451f42bb9f160074124824badc20b0206cc01d1f1626e413084d5023a0364124817585ee0b0206cc9b91f161354462811d01fe0404269801d05ba0f541e483992f9e0a4c94b89b304c23b4419e82bb05120a34125931702ea1d0c1e8813b06860364a4686a281b3147c06c43438ac6176c2f085090a4105d6b8a8a750686060409b85a702ea14621a1c6630a161bda19ecf8b0623196c6c28676857726e47c589b304c21154a8f84d309aa231408e828904924c5c76885f10ac6176c2f084e30a12140429042b5a05e11648164147813a3b4206cd16b0c91007600e898d01b226e40598147034e366a0a3c26107de12ac002801d0fee0364073809700f63e2c3528147066e0ad415d831107660dac20b4311a2d62e8215dcc3b07c245ac5c3897b16f90ad651e82b522d6) (q (ReplayFast.packedGroup 6 0x4b8c6dc858f133209e40bb40d98b4e014c22a825f009e0a4c1e483eb2bfe556c0658091028e06b4a64856d0eca0ebc97181d301b236e495b851883a751dc14983c9204a09f447540d988aa03620a3d579009d03666dc85f080a7013c1f592e7009e51dcad28293079201141f595ff0196014c2d384d10aaa1ba42ba85810b060ebc06c851b062e23c206cc433086a20bc12b851c81231fcc5314053aab606b414985a704be1f845c58d89075e41042f385411b7215a418c831725c61462027d55b0196036404881ad00a615540a3804f03a5051e06c8e731d41013e022804f00a608342ee80d90532051c741421790fa208a0a3c29905360eac1d481470b4e138caa6420d80a6155406c80cb2ab602440d6804f05360e8c094812b059607ec10689990a1e011cad58ed0841b0facaff866b1a65014e04880d907d6013c1ca82992bfe556c0658217025204ac07f85f305960ad410694c900a50ad6b2a843501c9014e2ba81ad0b4e11540fd8599256e1f8428e81410b2a014c139c6b12139085e06c80cb2ab602441f5804f072a101c054828303f638cc106c1ad03a71f845c59040812303641f5804f072a101c14c83a30b4e155c2ba820d0122074a106c395041a0a6449f812a81b3013c14c829b07560ea41ca85a7008a556c06585e70bbe12a42c784e301b20834477821713e205c40f1421781ca085a06cc5a7009e0ea402285df07560a6c14c84a90b1e032caad81ad00f613440fd84e307d657fc34f85e7299215b47508023013a15a4a928043024203a4139404f808a0facaad80cb009e03642f382b500f606b42b4811d05a609dc9e042b5808a179c1c08d5281b3013cab485a7008a0facaff83db01b257e42ab89210aea147428d85810c7e541c1d784051aa5036602795690b4e0facaff955b019606b406c8019001631a427195ab01ca0e4c17c812b080e02a413b82d525661b9c9ec40d98196556c0d6807b009e55a41ed83eb2bfe011434f85a729920ad420285170fe63b4404e812b0ad2011c2aa825f01b24adc1d782fb0a410ad6aad81ad00f61a7c15a8195083e0d041b3829718e10ad6aad81ad00f602a404e8ed105a60b6413d93e3256610ec1b782b527e10b6e04e951c80a71bec3f08001096e3a946748bcb190a22ec0294287a206067690c86b122d103664cc836f0fc1016e14795c50509013e1f5805b009e03fc0358120809f169c02d83eb019603640ce80e92bfe1a7c027804904e70e246038c0f03ce2fa2027d4c90b4e016c1f580d9033a03ec00180452bfe3b4409b804f025613442f385df04be163c254860f0bfe1b9c199404f8b4e016c1f580cb01b2067476881352992556c97b807b000657fc022869f0152047412f84ab075e101414382d504f609cc16d850f1c66013a16dd0e5206e0b6c263436f9716131c8234287859e4acc9a8826584aa0a1a0cec0032a6a01141f582d305b2049c09082652992177c04e86ad02fa04dcb3140d982c205c476888a680b7556c065804301b23a840728019299205f41c08557014a016c0f440d987d656a2022c40f07020112027c38917f901161b780cb07d6067420683952932103cacc92e12bfe556c084807b009e115405484d11a7a04a409581ad0aaa03ec3f986a301ca1264012804504f21a7c77c859106824f141c680890eb249cca5e9091201a0c1c839404f87d610341ca840f01b2013c13b811d05a5013e065955b035a56641f595ff01b21a7c03d819d081a0e541c9840f0ad2128413c804f05a63b44ad585628943067425044aba60e4c22250c5690b22128425e404f86de0fac0ce840d072a103c13c804f05a5128635a892281b30dbc1f5840d019658bc0ce83952932103cacc92e12bfe1284266931101b2169c2f6857d256e148206cc4ab01b11336095851701f60394022955b27a201ec73893e313321a7c2c88b8b098f40ec35a904489430fac207840d072a032c28b819d07265664970955b04fa027408c8ed1094206b4ad544a187d601eca4c95ff0d3e405c1c483ff86e62f621b7c3eb2b324b841b780a909a204a409580fb0f490dbe1b780cb07d6067420683950726556c21d8439035a56ac76892b305b10dbe06583eb033a10341cc8397081e5664aff955b001202749e880470256048403d869f0ad217842ed84a109fa07ec2c789b302ee09e41ff836f17164132250c0cb07d60274023812b033a556c9e8807b2b3257fc34f81212932383c97093351ce20b3c9f183ff06de13321ffc4bd0ad10dbe1b78461071b40fc0db901485b715ec2638c6c833b0b6c0ce433393c6146216dc0cb07d61034aad92e1293206040d683952bfe14442f7807b05b60b64959833285b70474190419d87d64b84a4c81810b4e10341cc8397072a103cacc955b05b60e3437485ed0bd612840fd94f107fe14ec07480fb023604740bb827104f20e244388bfb033a2db229dc2d305b209dc99f812085b70fac97094990302169c2068395081e15f429d82d305b209dc094812109a2176c02192b305b514ee065955b035a1c9c2f7811d09e70c8403d44cd8f2e408a1c6c1810a02555a1a7c6011cb5032e3fb82ff099a0facaff838d0dde13cc0658b65077e372c43292691d862d2a065c4f307d60e34377853b1b9621943f380cb28ee0d3c92f40cb899a0facaff8c23199e1a3c06585a32bb6) (ReplayFast.packedGroup 6 0x1c0c09f81810a8e26d4011800f2f4e163c254867d1102059c15f413f803e084c07f80fb00f211bcad283fb0e06156c0b7812b05da035c17d829f0e3a249c33b401f842603fc3b2846f07ae0364149831707f615f42ee92db0e3e04ac21682b909f608cc00f82cd04a604fc13481dd050909a64d6828484a706b40eb828484670f5c1cd82f10465084e07f80fb08de036418b807907f60f5c2ab855503f60bec38e86770c0e196c2548f8b035a084c2ee871f1036144412942138eca01e41fd87030a12140421a821284a70e0c0cec1e100f6228c20f41678b0a12a409f832329f101e603c819d0a1a059a03cc07902510936237872d081d01e603c816782560fec1eb8bac80f301e40b396e90dc21a542a393db1cbe352c17983008397035c6b6416780f2072c1eb816701ae34b20e5c24d0255059e23783fb00f256941eb812b00f617a40d885831a0605f4391813505720acc00f82cd050901e609583fb00f20f5c5d680d7033a11bc70c81290aea164c76884fb02c2059c1c1419d87f60f5c391868700a21c7c23785dd025603445d684fd097501e61fd83d700f214345d6812a80f318fc23795a507f60f5c09580d7175a340c21d85030dc21b6424e807902b2078c2f781290c1a087438995370df6404c0e5910305620b440ce4079893a0e0c24c833300f209c4129842d00ee0a6a129c76b05ea0d2c158407987ae0a241348079068a094a24ec46f0e5a34f2158c49906660a2403b82b106b6007a24cc3d704fe0c0434a95f6833f067c24f8124838306e40e081bd1de511fe87290e30d6a4272221c9b9035a15b221ac4e30a410ad609282b5262224ea219d3db0abe10ea06ac46f01a9109e1fd85a901a910365fb872d18450f6e0928c51219d0f1e72b8124871f110c09240fd836a03f21c6c91514a50dbe37a8be8854f3efc1538fb505523f5a153c2a70556446a1b6d1d7235a116c7b64367849627ba199c49d0b32049218bd55b002d0bfe438812485f712644cc812485f317c409242e9884e049216ec0c52e190b2e1868768859342ac35a90fe82970fd43db8940824b0b24643812517fa38b4658412599620b2464382cb1482052cad28b4105ba2eac1f082e90ee232bc35489030e52049443b9511037203a405f88a715950ba643287890f8657f46e58daf2dd617e435280e906764bac1f78c6a85bb0b2c2858a4085970b2464382cb16820edca7e8cb085970b24643814b05962eac657895b066e32e44278bfc8593052c16482dd197239dc1658baa85bb0b2416e8bab02d22d043d88cae85bb0b24165c82b19610b260a58a410a162eac164872d19720fac06c805301962ff46598c6b07861a342ce96cf2d810b265208045029509b61368edf141d0ad6778902b08ce40ba14dc56900f50a5620f876309690a2e0c093c100f5095e0c58174846b12a43408294843b4b9413c8277093a08741a686fb1a86000210ec27904ee16620a2c3ef028908360aa8156840716942b341cb81a210b409c855882ab5f6c11a414f9b3a294a082c15514a5018eb6592b105d100860108a2d020a018c4b74021820a25bc62d8429004256941e3838e804310a40e58c5318b62c741018021154a06040a79016840713446268c4518821a2c21385428397316c629859d0852269c106896f03962a9412b899f188a1a2c2a7885b0fd608740ac85ab1c52080a10ec4d1189a3b34620420397b2311462993bb0ab63104474828a8397269c106896f07be316c1dc8c530b3a10a40da81cb2fb22f64ad282031459083662284290536072c106833717b1083621489a718b6213c15a41cb954a083458e410598b6205414d810518b60a6c21481cb134e087415ad55b133d08761dc94fd1899072e5528c5302d22c740c0935c820b316c5528c530a8a137c0828c2d08521cc41f4821d12de05a442a955b163a062451683c51d62072c5ec83632551087662d8aa518a615140c68c4d03e216fc26f95c9043a21944338e650e9e0db2010cc4d053625bc62d8c530b3a008458e83c5188a1aa434592908043008414d896f0b8a07c42148c5b18a61674a9a85ab1c5202fc6228bd9102a128c34994ea8043316c15a802110290ad614d8b1d18b62054214896f18a6316c15a82ff01b230b41b48bd8856b28b47ed898b0f1230b43b88d992fb62f6214dc42918a6316caad8a2d189a205404b85bd09be2c7462283c503de167406284a31a5e53a44c887850959095e62d83b904070b94101420d98a6269cb57878510be316c4b48c44814f134405341f78b8e11fa0e9c27b05ad051e0d3801482330e8c16440bd8532596c05e82d325664ad44dd40d987d657fc1e4829328ee036415e827105ba0b5206cd5a500a651dc1c094c903020a4c1e4804507d657fc06580d92ece0464318814704be134405484990fe6145a0a3c3eb019657fc02283c9299251dc1c095a500a6060406c81190c021a1c028807b05260ebc26d972d0272074c3438051008a15a42ee85e30e910366a3b838100f6035cad280532992060414983c9008a556c06583eb057e3e5413e827105aa0b4c4d981f701fe3b441d792f9027a036208cc07b2ab61a1c34c80510e0e39e433e93711b26046426d80d9a83615a2029c0d9008a17742f3805308aa097c027947705260f242d380cb07d6532473985170eca074c07d87f3075e))))) (q (q (q (ReplayFast.packedGroup 6 0x6a621397b482ff16fc3d64177817205da0bcd47d2faa067a09ec1250a624cd4204402d876a00b420c8d79077904de2a88124826322c44a0960101cd044e0d4915c820347f48f190630a56250470c80e681a301ec2ab933481770a4c1e483eb075d026e681849a809f013c4c585f4809f01142d58e290e5a532434f83310df6013c18583412205013e37a8ce918aa242c0278cde8107020c0924069945a05e4527401f85721a72007ca3d06d628b2006c46f001e134400f947d003e02941eb800f07f611bc03485e70e3e007c2ed8703013613fc2a481131036047c0e384d1039604741348125001a228c457409b88de003c03484d10ac501a6007801f023a047c2378069013617249a383f119e1026e00f8093001e007c034809b1c6200f408f80bb18d20a8a05dc29308de003c00f83d7014a047c26881cb00f609a409282bd02260a0469088af0a96241c080409b803e02941eb83fb08de003c04d85df0e3e01a400f811f2b4a06041918d6c8137007c034803d08de56941fd85eb013604f40bf409b801e007c08f97cf07f60f5c3818019026e02ea034c01f014a026c237800f00f6007c1fd80690bd615f41eb93c1022602740498d7e813711bc1fd80690bd617244ee81ac80d311bc007801f09a2047cbe7811d0bbe026c034934704d60fc409881c1276e04ec25d4069803e01a4237800f0bbe047cbe7811d07f60f5c381813d03820cb400c813b01a206ea09ec0a5003d03462a4813b1265026e00f8233001e007c08f809b03f60b0204dc01f08de003c0da80d10032569404d85df07ae047cbe78713097604f41458d6c81a311bcad2800f003e026c0da85df07ae047c068871304720e6c1ce82bd051709f4194828a847311bc00785df003e047c1fd83d70e0608e42a481fb057908e604d800f003e047427392b525d50346007801f023e5f3c23783fb07ae1c0c44082c309d658942a4409b88de003c00f83d709a2072c08e811f07f6034428f851b04721c4c2c2809b058201ec0e081fb84fa4f020e5c04108650706034967126b606aa068d2db0bd6351ca4b401f88de007c00784d1094e0fec1eb846f001e134400f80d10362353407f41b183d606c403d416f82de070425a40d1803e11bc00783fb07ae1c0c2f385db25b61c7c343869500a209142c78509269a4ddc273813703c20a5403d401f88de003c26883fb07ae1c0c00f87230e3e1a1c34a86970bbe179c02882450b1e0344187819d2eae094a0cec137027609c2068c46f001e0f5c1fd801f0e3e177c391868700a21c0c34a82450b1e179c26895a509c613844a782931b72147c068819d057a046c21683170b96110a0cec31b2a4903466dc80d10562154a080c54b1949007e237800f07f60f5c00f8101053e0a6c37081fb0bbe4b6c14984d1024a36e428d81cb033a0aca0e5c04903950ace2688db901a256940be802305630ac49f180f52faa0b1a158c1cf0ad90346092801101a24c2c15e827f0be107ee080829f05361b8400f846f001e1344ad283fb07ae1c0c2a48db90a3607ec34386950e260144aac858f0952002400c817c83f704041fd801f08de003c26883d70e0615246dc8125057e09fc0fd85f0853f11bc00783fb07ae1c0c34b864125b60afc2ef854885370fec237800f09a20f5c187801f04a6595c18f829b01fd094e0928677089617c2080c46f001e1344381857d0b0a162408085131cfd0406080800f08de007c26880fe82030404007846f0d82007c26893e3053e094c375429f8a0e0a6e793827183c60a6a129c3fb0e3a2702080c00f08de0f5c129801f063e0c7415f82c1073a046c9a3837f020201ec0d6856884a715f400f846f07f61c4c2f5401f88de003c1fd83d70e06179c2ed92db0d0e1a5434b8051048a14249a686eb129e0a4c18e82bd0236007a122cb7b095202e4090419d80264c2c4704113823e4dd2007c00f014a044a093ce330249044e23795a5001e049c2ba83fb048a0f5c04e80a90866146c47886e12c061b74092826904a613ec9a883831146044a093c3d708de003c04e824501261d9413495a504e20c5c093825309f606b463488a32322138c1fd846f0e061774b18819c84e30a4c007809304fa11bc122876504d256941fd83d70e060afc15e8b7b065610b4271858f0bba206c006838284d30364237424587ae11bcad2800f048a094e6ae828104f635b419582d6848b003c12292b3012602a4a35812526a238ca122c245001d049e2168ed1024d091605485628467029403d42138172049a0e3d7cf09260a0415e84eb0a12158a0ddc4bb05850676be783fb07ae1c0c00c84e3017505be0e38993037606fc7764079837e34dc82f400f80f2003c0cf816f1d3604a20b7c079001e04fe24b80ff91c20492007c00f0251007e33396cc801f01e423795a507f604241eb829d0e06036407d80ff0eca084c00f800f1bee008c09f84fb0ab604ac37d812505da0ad417d871d0cee191430486070cc212fc37584a902b21c8c1b6858f20260ae409d91691df20b9c3d587a9262a49cc122825d222104fe00780ff01f611bc06c8317004613ec09f8383035a06720b3c2b7024904fe07f80fb0046007c109876507ae0a4c1fd8703135e0b3409f84a90ac6163c272830127c104fe14983d70d2a3562007c01f042603fc3b280fb052611bcad283fb07ae) (ReplayFast.packedGroup 6 0x136e8358451097d10862fe844b2566142a027c46f0bfa41d411581910f22013c8938f250bce049414d844b2261013e93985fd0c36195c030873d0d7a459c82b8f3d0bce1144092829b23c5001613c86370c6a18c431986750bfa180430d80050e621bdc287868f0d12013c83a917922f644a411581910d7a195c2fd404f809e1a2c655873104f20d8c33a86b109b6316c1d98421121a13fa210c3170d1e1a2c08484211846240cad2801d14cd136e33793bd09b5143e1418477afaa1262232d1d305363da2212cee305363f4214bcf0f05364342029c4651eb60a2c7ba404f8d160052002c675062e0e041ba807b035a013c2b28005084a134c832404f87020c5c1ba81ad00f619d417482832faa03640298bbd0ac615a423b8181009e0a5a285cf2b053644ca283c37f02b10f0e88f829b1e45094e21785e7060105062d58e290a0e4b3c18b80bf04a6143c0a0853d1c4a494c67483c311ae246c5e1804f0a15143e6068c0316e2307424ec2330f7e5722129c5ab259e521c714872d1c2a386412687a30c72340c34e860f283e12742f7811f04a505062d58e290a0e521c0a0831700a6458c065836319d20f0c62a88d712362054ad88bc30a17209c63a4507994a331c2d58e291836585466b44978ab63a6c24b44ff862e2f12275d0f11e2a09a409282a321f2431c48890d689cb171468287872689138e14d91ee89c30a6c8ea43f787660fda1f1c3e319ad136e91b923d099b0d3c95c44c7aafa51ec79392a2897f475c7b6829b235912f61f793e32bae4ec223bc74105f2346c23b44b5a36e467c1518f50895b1c4caa144ab895612b414f82b11ee912b67ad826923bd12ae7be9223054647a2254cf15218e129e14d90d689433c74867849f8536437a24ccf8723ea0a6c8e4449389263dd47a782b51ef9124e24991b504d246f2249c2b7024a488a23bc74108cd11a66c78cdc88cf119c7ad8f7505163d3a233c465236a0a8c8ce4465824a0a6c8ef4463889246f2230d07d2da600e47a4445fa76e2734072445d85623c3a209cb0f0d1e104a057c0af195505c60b88f0e88b7474c228906888b33c4414f8f0c88af48248d881251ee10dbe789836f1e210c2e18590e288ab057c0ac4449856a0a2c8f4425784ae021c96180bf02ae0b8c07983e72b66028a12bca4907d60a4c96596ef0d4a025c03d808701e65444415916b04ad111697e841e8887009c221877b1362105a221d25d29e6028a21ad15522be0a6c7a0442fa1a2430414a90e2884f3dc414d91da883f0fac14983c91b45106679a829b22991046151828b1e5d0b9e17382d185a20a5415a9158881b0e44a11440ba13e149c84d44099f060ad47a9436f856a3c2a105cc9b01de2e820f2cf0d05163c2a04fc09f1fca3f541458fce813f027c7e682951fa5027e14f82b51f95025610683eb070251dc9f995ff00c6042404a814101ce1bec52f8001096e3a9417186b117d211dc5ba4095841a082c1f58381081e51dc9f995ff254a0fd40a28063021207940f58189012a027c1b78cfb2c5a1024071838888132c3c2068bd916ea223c2b8436faf421312105c20d07d60e049f992a505c651dc20783f5161e10341058bd8840f4acc21e4145828a156c1b781450ab610220a2c145040e10260aa840887fb0ed476d83fc88130b8c0ab4207828a1024207872d0bce04242ab94772c0e532420581db040e5d62205d4c90d460b8c87490b1202e0c145ec4409870205121fdd1af23b20a6c7b74171a1c60adc8604145828a05c41bc82612cd62ec432e865b2c3d00fe01d803f03b10dbe172802e81bb0a6414980dc828b07540b881452752104216fc2df053e0a2c8e042dfa44a0a548dc406380c6083617182e50419018e03192ed2b0a05c2100c2e5134d05c637d800105ca404a031c19b013e0fccac281cb07f60b7c95295ff07025554b0383950df6024400084b70402018c2ab85e70d4643a401082e3182a1b4452f40638df600041fd81eb06de05c49de82e30f6a1ac460a8a5f00c62f62100c55b0bb205c44c58a9304022fa216fd58505bd0dbe180804b12710b7e08489410df6000480982df06dd0fee084894111625552106c20d005d0906bea83fb21360a8c1458f2f0c6a53bc770824126421f2468d8e210cee37a479f8d250a4e00346638b5f018a294a120d09b05460fec83a8f3905460a2c79794ef1dc218d46808f3b0ca219dc3308f250482019474643fb9e660a8c8ab43bd808210ec2fe835e873b51f417681288737085c00042ef9e1242cc0df903c82030bbc080438784ee09e4199436d865a5ef4480434588465b72194c11521790c762f784cb090a15f4a4642ef85de1f3c919430f88f211cca62430186024354877828b21890c2e86082b521c10c06180829f056a42fa180d0d3052a430a179c38726490bc62d38e3685df14a4293907085cf453c8ad828b22d90b468a6829f2291022622a8088859b115421742c388aa1122092c46502490ade2338124856b118c092408181020492159c54b02490ac623081248547117c092429f88ba049214dc45b02490a5622c81248517115c092426b888a0492134c469024908e634382ee81fb03f42eb40d1890e0342119c5a115bd05661fa815883f7035c51b41658b5e059202ec05d29c5072e0848096838f183c2ae40d5881603520ddc4270c51)) (q (ReplayFast.packedGroup 6 0x47c6c28093014a0474029867504f618dc31a86310c6612c403c83890192103444040c9980e01ec2f380c911be03361598c1a81930cf403d84af05d2032428f82a5275e0acc0c68f96806704bc052811d00a617f433a835f04f6001431b8635081e00cc08a91472302089c8c34033825e001408f8d85023a014c2fe867506be09ec0f286370c6a18c4319861b292a04dc0ad820d006641d47e48ff9095e0ab40664033844e09048898fb91fee196425782ab0066189a120c303055208fc6038f450f2212bc13592731f7a39347c74227a2564464ae38ffa841b0a9c60384af1f45056ea4a811f2132468c0ad82a905563eca0adcc071e8a0e3c15241379d9e301c8e684af1f763e347ec8fc52b8e3eda029c5fd0cea04bc1af81e5000a18c4319815b00a647cc720828b2452179c91d40538cea0014097827b003619d43198631000a0794097827b02b604dc0299494826f19d43188635000a079409785fd06be056c09b918522fe0a2c8c985e7232904de39886750c6218d431b812f04f617f41af913f239247d489181372979056e043846f014a056c39c81152329056e237969a825f19d4269815b0bce04bc33a93e30c6a083424f8f1c841b14fc472415b8cea04bc9f1815a825f001433a812e83cb19d43b3415b8c6a056c78888e50536434a0adc1e5024a0a8c85f413780724f9a097c5fd176103b65c98c8518ca0ce463c4085810a0a8c09291a2810b3d8c1458f5281030a6c8f340799c36089c440873080a74ef4398888107224a7200dc3eb080e4ef494e40058cea5f5400282830c6a3c2c85f86310c6a001486380050c6e18d483c863504820014029802b0035014e13c908a800b19d4002829b04f2423433a80050536090431b8079096643640299275130d01e63188675094e0012029d5f120f500161418f0d0cea0a2c00294af050609e478240058f961e440028241050618dc31886750c36014c03c80392be210c47ba84e903ba158a03cc2831e0500161208279050618dc31886330cea01e401b800507863d7c796801b1f0901e67778eeb1dd23bd401c801b9c6a52bc3c8400580f213d400d8241050618dc31886751e423d6c18382a9000a1e8203cc4f5006e09e414186370c36014c21887cb0fa649cc3a5875d297a3c7a029c6750036001600284d48037090413c82830c6e18d4318867520fa118400d82591c6a1e4493982670cea18d41418279048218dc83e80790102006c31984bf08c218c412c8e350f2249cc04287990fa20a6c81684f512260fec029820d026d021689694bd232d006e03c80810c6e41f412082830c6a18cc33a943100363d248d6902b20be04bc6e281b702b6051423b401b80f21104040863720fa18c431986750bfa03b4042921508b6006c818408584f201e4a1880ed08ca18dc141863508c241f412086750c3638d43cc875f0fa2109404281b500a610c423bc4e90ac5014e0028053010d119602b805520a110960a28137810601ea076c079010218dc141907d048218c43198f691eda3bc4154830709ea1e84002805301d901e631b82830c6a118483e824104f218c431986750c02186c2328079084a04dc7b48f651c6a13bc3cc87d10862001402980870d623daca8f8f72826f01e42328125226a480471a879124e6261c901951f1ffe1ddc72683310cae2184903407988ca46948d48f49225a38d415487910f3249cc3af89872356547c7fe8e4d2a5e195c09b91af28ea01e2232c465234a3d24151919688cb1194092829b239d11967aa828b1ec902060ee847701010fee31b907d04820a0c31a84610cea18c412c8e350f321f4430d80530861020631b907d04820a0c31a84610cea18c412c8e350f2249cc040807a84b311948d4408184f20a0c1338675050618d413c808109d6097412c8657066213841fd44eba25a0a6c89744e18c02261c43084db89c246aa23bc6752fa90906120909c803713d40db801a848311dc14186370cea090484f44778cea11dca6b827909b34ef416b44778cea18d414184770bce10d2259c675277911de14186350cea136429c8434883310648ac44259eda049490242018402267a029c00504f20a0c31b867509aa41f4029829d03221e4493997d5277a08ee11d82679eaa52f4794423b853613844c3912e80a718dc26a907d0c6218cc2fe8053047622041c8839525660b5211dc4af09aa286411d842501c6099c15484219e660a6c8ab42678b56286426a8f450262025c1c7807b01063d5211dc32f26125bb4bb14053afaa1192002c675050618c431985fd000a06a4029823b04ce108211dc6310475014e00280530c6218cc0d4826704770f3c11d4053896619d4318828308ee0a0c02944778c6218d423b44b38cea00141bd825f0c6618c40d486370e72134c90b8ead084635f46af427384e6439a029c5e709d5013e2f28b14800b09e414186310c6619d42fe800508de525402784b30bce112c02944b38506108630a8464809f17f430086f7096600341748635095e1a3c344804f08420fec7f097c526211086319863108de525431b85fd0bce112c95984210d6209048b74421a45e0a2c8fc404f8c6618c423794950c6e18d42fe804f0d62108426d907d0bce112c95991210516447226dc65708de17f430d822b03221e4493980610e7a1af426d85e708964acc916883f23ed) (q (ReplayFast.packedGroup 6 0xbe2016d24d0029005e3fb801507d657fca9a80d328ee55a41ea8293066e005c041802d005e09dc131838909163444706896f1a2d00be00a8337005a2e4c00a83372ad254d49b288990df656942fa86a5012e273c1f5802d002e020c069807b052615847808bbd00d604d2016c015002e020c1f5925f002a54d4069947707d655a41ea829304ee0e2467c8d10802f00541f595ff2b4a295c00a95a5145a0054ad28a472a6a02fcb92885b0fd608cc5264015802e022c00a81a72e4d005e01781470146005400b808b010e069c01683b10716046ca76816510a6065a016c3e1005e051c051801500be06d400b808b034e021c05a815f02ca00b205ac02f22d60052013c665004e4c22051c0b50146099a05ac0a306e200ba051c08b034e5a72013c06d016900560458087051a032c0fe822f02d6017c00b81a7002a03cc05184e5004d07f604581a7110e0a320b5c08b034e108a0aad2e505f5017e1a1805f0116021c104808b034e1a7c211815505de021a0aac05f011601ec0d3815502d607f441841558116069c02f807b02aa34fc3518429060d017e0458147045e028c02f8416823708bc2d283c502360b0c87f82c921561acc948411b854a046c13c83ba854b046c13c82f70236098415242578832095c2089148854b0c44aaa802e82af0fa492b94a882370a940458087061209fc0ab82c11afa0a4c75182d30792046c1cf41578116069c00a815706121a3488283118116069c39743098c62022c0d3831125821a6c33f960b06110c4604581a706225c9c0174311a61e3e2a184c949005d0bde045808709620ca2177c4b122090a9604581a72d36099e133828d8116069c04384b10689099e1dd808b034e00740174257883210440928f3082bf005c0af41ed99fe0a220ecc129025602ccbbd41758cbe18520afc3b506122ef2017c147005e0ee40ec815f02ea4944045808705c207b419a415f805e07640a3808b010e057c1e681ed2c320f420f6c20908a9057e0a3802f0772099c12b82e11b3a21949348ec3005e07640458087051a05640af81ec851b022c043820905ed099e017836503b2005c04580871b3a1bd4435878d04ce0b84b4383fd02be0c42133c08b034e1cd4b4c425787720fe2128d311000e51720f6c01706220cd4b4383d0828f022c0a341d98116069c00b8343005e03cc00a81ed004d05f6bc6809d813a0a9200bc08b002e021a09ac7fb007635bc07040cf84d2456a063cd1102fa012402181d88117031c133825102124dbc39b872f019e022c221822e821f0a1414680492c2d020e0848083020f025c03d40838fee020c0da95352ad2010c03e80bb021205a40739163021e041c2aa837b03064d9c7b9410f8fee05a405d810901ce54d41e58135020f06d40d681090df6000410b810f0166041c0398112821f3fa4087903a826b179cab640db80fa0bbc0de856a817739a4045c10906720e3c149870303e602ec0b4872d04ae0facb0692c32a2604d406d84d7083e111403580730cb6022a1c7c339021216c41e593e887132634131802286731cb4084816907d6095c73c83390d3a4e74991936486730fac396816904ae1a5c95986c2860f1a7c21191008447168c111430586ee1cc2181c269024a470a174c4091ef50b0e258895485670de400282ad899a14dc33b42ab860a0082154c7410876269428a40f1814a1352060ca47149a017e1e28ec310b621143f588530fe2497434585a303de128cae486a90b86080c9558403099e56d43de86b70992030414a852d00be03c43ec82c2854f0f7c2158218854b011c09541918df60642135d15f052a4552133c577088d09362a28a4e847308e434f91028483156c2ab978e83230e34000415b82b6179c0c8423fa386138c7c140d5949a08fc52380872a6a02fc1f580d5093a295a11fc1691421054e2d583a107321b7c200408b85f6342c199401f8c7a007a01bc037107220f496c93150ebe0b3412181530115037e06f830d0355089e151829f05163c1c8508ed5213107fe0ff849127790836002867683ff224405490c721f20a5486b41e5805602220c8d1a924160a548e9415b82b61124231829f2339056e8da9223052a477a09bd1cb23f60a6c7c4412f83fe301a07cd0c70516435a064c6b1025d019692a8730800b032431a8675000a4f8c13d805d852e430201cc4db1ed5001631b80c920fa001431a86310c6619d42fe8065231a46a490a9137007253743c8927301f20d7c19790012566017207cc005019218c4032918d0c66485431b907d0c6a46a401c94dd0f2249cc89b94bd23a5019609b80c90cea5f54032405d80ba3dac8c793852afa4862032c63720fa001431a86310c6601943cf931501f2452a032c00500c9023e2758f2880cb450c893915700ca4ff404783310dfa45a209bc61b0c6618c431a8005019218dc83e82a9026e1e4493985fd0cea0a141af92b30d624754a5e9138826f03e411f97ef22f904be210914a822b109c8d840f98072064407c94dd22ce0aa490a40cd8d6247ec8a091252396571c80140c9806619d426a40938d6248c48fd828b239501e6358910880a745548af828b22e100ce029812f0c6e18d4318811f1b0a00cc1c4841d180d00ce019812f023e36140528053000a18dc318867500f2093421185e700f60e2435893bd019a43ca03cc033025e) (ReplayFast.packedGroup 6 0x5ac692820d015e0c02051c0af01460834163865f01e5028e05180af09aa0c2a051c0af016a0eb4051835f04a5028e1d680b5015e00bc179832f0146048411e930927c61a7cbe282892c1a0c6c69140afa62e55049ed863b28ce28041e882710016001c20083f9075a02d47389309069a02bc0d7440182d61014686869e87f313541fc43fda2da3cd4158915887f73de491282b123c90fe699081e304c60e2425643d1aa8228040d843cf865a4d4a1dac3cf06dd0b1e1d684d481470eb40518a01029a0f42051c68700a202d41d6814d0236028c00a8125015e00bc98b93212a8218eca33850300b60a24138834d0769049619793e3058e0482060c0c1229e45b40928f3687a302d41af830085e70bcc199430d86de0f3c13482b706190f3e877812521890f3622c82690562434a1e1d0fb21e609a478b43bd813a4f6a1ddc3cf1bae57d401143b59d660e0a1d6c0b504190bce54e817885e30a6c7bb42dda3c212d40928f5c82bb057435986b123d10b0615a86b3238900d601a8774851f284458089c31741073e65e8cdd0f622d520b6cce12d7d058616e87e50fde498c3c282f282b30f7c4e140b9ac6e163a05bc343016604a2024c0b7009203aa05bcf27015d012605780a503d20dfc1c080b70bfa19b44f182890926012412a800d048a05641da8caa816f112c057c0a5066600bc98b828f06fe0de41c080b909560bc43a081cf016e05b40b08159015e0b042b6842c85e302940179317051e0de4075821f005e4c5c1448075033b27c40d98439033a0bc209ec13d055312acb4286b50d6247ac1518f7e81734f6c005800713b60c5c0d940b7820e1c0c3a092771a9a012c28283ad072e046c154858f017202dc09043b58d163242079c0f321c1026e129815e809f0ad404d4015809e00521d8d2dd00290eb6a4a801482b7056c00a4141828200521d5c4970029094e12980148483090400a430f861e005218ec31d00290406080801485e30bc400a43a1a91a0052068c0d1002907060e08014873f131400a4391ab72005206cc0d90029029e0538014808b011400a438f9cee00521c5c57f00290e262ba801486e7132c00a43458a4a00521a1c59f00290d0649080148493092400a419b8336005219cc82100290cde27b8014866b0cdc00a432992b60052188c8e500290c3646f80148613202400a430797aa0052182c88100290be645c801485ef466c00a42ef9c8e005216cd56900290b4e70c8014859757fc00a42c59c360052161cde700290af670a8014854b413c00a428daa6a0052136d3470029099eac5801484c74eec00a425bab0a0052122d5a5002908e63ef801484674e4c00a422f8bba0052107c5db002908262ab801483fb155400a41e38b4e00520d3c55b0029065e2e4801482d71cb400a416589a200520afc5ef0029054e2f58014829b179c00a41478bca00520a1c5e3002904d62f080148237177c00a41118b560052083c5a9002903ce868828b218103ae05281e281a7434414f90e2818303048a682b71e69030613482b51e5d02d673a800d1a49028e33e8244813722441de91510d5e454a043c965002901fe23e8211025101aeb7387cd03c9019637a8c84807700542c385790b020eb42c580210bd6013c268803b00ca4fa41d0870707561c1416982d925664dea032c01500ca15e401d8401041e010c2c083ad0b16161c01085eb009e134438180d302a601ac7ca96e1083d01ae00a87030b0215e4075403b802a00ec2c083ad0b16161c2bc80210bd6013c268870300ca0c14398805f012a36b2032c0150b0215e401086530bd5017e50180c114ad00ee010803b002a16042bc85eb07421c0c032403b802a162c1d685870b0215e401085eb00f6013c268805f007601ac6b982cb19f2349c0888dac80d737240e28cf8807700542c583ad0b0e16042bc80210bd601ec02784d104b60eac035807f27ee0af400a87030b160eb42c385810af217ac02796e109a20eac1d0830d0076263a03fc7030d3e37441a08413029a35ca035c01500f616042bc85eb04b60eac1d683a10e06161c16581812c0600f4a1e801902660b1436f88b100d609b419e8d4080bf00542c083ad0b16161c2bc80210bd6013c26885790b0e017c4288d730a3a276202fc25b07560eb42c085790e06161c1658181287a0b1450c8dd08043017c043802104bd00de1c6823880430054381855b091e155423a848d09a21204351807b030200846b9825b13b201fc6db88b31b7a37342c680370c965902010c7030d46345c67a83730041017e02f808785fa00542f3881304be11d424684811d2e3b247488e7c80bf005402f855504bd017e02f80970af2083c20080430b020e8438193a7044a1a8c2fa807b1bb225bc035c18d1b15017e00a84d104bd005e00a8337002e021c02f826104c61bec00a95a5012e0e0c45183d50b565b8c0358940811756b400a4087802a5694083408380da523a02fc05f002a569404b80170706228c03d8337128206b437d806b80d61bec0d6808320ba4514172856e810706b4809821705ca414a035c915064e417202fc015003a13ecad2809713722014b6d898d13723e2c1ea81f305260fbc261809127520d7403585f3002a0f54ad285ab00ce37b402f820f0802135415c855501363452035c27f0cb6050a02fc01505f60924219402f8936)))) (q (q (ReplayFast.packedGroup 6 0x3b546a3814d004e5a140b290a502ba0a7c95e4027801205940018041256610ea004c1650012094c0b28031277a009a018c1650cc20832013c003023a0b5a004c009004e019c0408002804f059405a820d02ca0f6a004c0090006035c0ff4009859203643438003023a059409a8053041a0a0433080cd010d000e0b28027000600cc018814d001210d43588136801305940138003006600c4004820d016a053424c403184ae00c40078048806700840b280f480130324001c02702ca000c2fe86350c76014401c814d00cd000e0138021024200cc0b289e3087600240038003135224acb1b8607009e0534106806782b604d408f404faf6e49e401c40038042059421d80070006278c0198015036209c4027821f06f20672027c16513c600cc010843b000e000c00a800b04e20c5c0d540398786019c255401583c6083c27e8014804f05949de8027004204840b282cf05124c5c01c863d009d00e60b2802f078e00e40a6808e8067059404693bd006602d40b2820d011900ce04680c100f20534046866f02ca00cc21b8093009201f407c85970d62435a07cc0f90d62432414590f281f303e4878404988ce1ac40244093829a059484d8227213d01e685580792209014e029809323ea4724145922a8183008422794d702410236046813b027a03040a6802702b503060b2813d006610dc0a1947d0181050e09e813b011a009c95e413d82ca00cc21b8301027602340b28033086e053409e815b0286023e0478f7d237a0a6c8f4415b826a48d20a1c14d02ca00cc21b813b059207fa09ec08d214104ee0468165001e43fa046c165006610dc01c800f016a013c028826b0d6604ea027d469001a023201cc165009e04f40ff8493029a009c01c413d82ca1ad409e802704d504f60b2814d004e0b42027c165009e04d435786b5029a454c15a9684809f059408f814d02b6124cb4282c1009d047e91c86b322e900ce08f803321fe4acc08f8033026a17f40b2813d0d6645d4990805104d504f6959811f006604d42fe816524724c84028813ba3960a548fd4135826a1abc35a9176826b48dc3589172823f4acc2fe8165029a003c028811f041a5a140ad82e70d621ad40ae828b237d047e99a8889027903660b293bc81af02d497e40278042059401340cf81ae0a8c06740d79e620a7c79b40c98042059407a82fe81730cb40b74081823a074a010c1650042083c040811f01725f5407f40b98042083c040811f02ca028a010c081023e0594010813501fe5f54051c36f076a0adc13490c2810b0ba41819227056e46ea010c16500422bd43038085029a0834040811f02ca43fc78e82b7219d021657a8607023e02040b28085041a00ba042caf50c0e01460b2844a80930b7425a828b05e100860108081023e0594106865f01fe0534250402180a200842c485870102047c0b2804900f602140a682ff089a112c98586090026139c28082c90b21023e35a823e810b020408f8165061a054a024c051004205940248081023e05940a680850c120b0c01c40858412020408f816509ce004c98582fe8073437c01c829505623d4a028c051016a0594106405182ca02d4040811f08960bfa010c165002a01443438165002a00840a9839703e607e40fa8081023e0594042800d060a5f14072804304e2146c0d8808f041a595c1b889f0811f0d6c463802e810b07cc0fc808501ca0364398408580a207d408f80d700860cf41388189134211a2010c165002a05346f14015802a163c010815281030594a109503262e011ca3385ff03c62bd4042820f09fa02042c7802187320082040c1f3072e0ea40408dea810b059454e811f079a047c0b294ef153a3c4c87782a321a9020615f97c480cf1a94b4282a90d5e456c1518f3680733e0c14d91c2806302148dd80811ef5007e01c80c904b1003e12f8687014605340a1822f00ce00c49ed800f016a0eb4028845105f6084c0ea858f027602e2007c0671e4e00c403380a329a64f6c0a682fb277a346c1068661053a181c692816b0e2612fc047879f262a0bcc00f827f048e5d640b3800f02e201ea047c08f007208ec4c38f488063019c051814d038205ac34f8d25041a11440fd803105f60e2c31d9467080251da018c151006107ee05181c102d61a7c0a681fa8383019c79380a3029a019c0b8800700120704500842f0c624ae468d820d0cc20a0c69290b107761c5c45194731aa9070686881711e1e0a5c15890c121c60e2c990850d1a360834330907d21d20a74322908f0c5a27341988d3482e308240ea932102e24304a188296824b58344e5869e81730704461846a80cf0494051822f0286053412f823d00ce02e49de8d1b041a19846928ef90e261c5c1638039097e0834330808f0c8a0a7412e879f262a0bcc15c975927c90bce230871120f90b1e1c594671ad902e605c82fb00f608249904067858e2804092823d04a6028c03385230286346c10682811396349419587171ad90b1e09280a3029a41041638a01085e4ef4b66820c858f434414b8f0f21820ac4a7890e3202e06dc06840b985f653c499093db064a13f400480b8847b0494051814d077a0eb4217421396f6084cb1b41258146053454e947d015f5f540b840a3815e028c0b58d25041a08f4092835f033d049626a823d014605ac692820d0d3e0d7c092423d8146) (q (ReplayFast.packedGroup 6 0x1f0493183e2812700240d08a3c809b02aca3e80a509aa013203ac4cd0225013601a804d099a008a026c009014a00d40898940806b069c052947d009a053401a842f099a00242608940806b069c052804d029a077c0ed820926be4f7c820947d00122504a7b81b520fa00d41a78000806b14d480a90af006a436a026c0ab0099014e87b90df0a524132026c0f1001202944a0815f0412069c0298093009a01d2049c47d02bd01d60af81a7085d01960048093128101460a48bc2809b13342604045815e017200fc06701810026004801f05b207748b1401f8012069c104804d008a57e4007801e809b002402697db2b32064404a804f829a4272026c0e304520024025c1a709a900de5e5882b19b9008ea3e81268013008c0048381014a0fac20383950096096c16282ef03360e343f980a1008200dc028404b80120e041f58407072a0294a3b96df0096103416a970f256602ac00d8264809700240528023070251dc50f840f02d6029404b8261146a280c526836914ad00de10693bd0cc2582a011c009014a0e042078097006e008c08d9477045100de00480a50702025ca3b80e28047008c00480a50702103c458804b001e52d4026803729520e4c1ca84bd013e4ef44a4404d8012029404b8220809702ac004403782d61a7c37d80951f8e3f0c6c78064804700240208023068202ac21c40238012029424284d4801300dc6d294c9016200dc004838125da1eca004c04b004600241c085d903d201d4026404b8702065c011803703d607a42078133023606cc03b8332804700dc1bb81e9081e008c08d8333267a4b940ab402381620ddc0f5960524a6012c0f48133030a068c01194a907920e6469480a704b60fa428a80e325a202f2004c037004e4f8c0728009012a013a058c037005e4b946d24037870200dc1c48003012e15f418380e70cde02c41e494a90df6048402f40b1806e0e2400180970afa0c1c02f80b1006e0e2400181eb0afa0c1c073866f021e1bec09040b1806e15f418383890006025c073866f023e017c1308120806f047c01b83e904b60ddc05880a703d2025c0d194a9081e34a40ab8399079209d4071869f0246051c08d858f25a202f411a4123aeb20f0450f4037823e19bcaaa816b0702029c45881212af200da090c097012a000425b8065078a1aec08e411f8df60ddca5481eb03d20f241aa810fa4a6043a08ec6f518e103ee4ea80fa81fb000476290f681f7082401384d503c608240138267001e5ba40b9826307120df437183a1008249f2053c0a7004d03e60a085f481eb009c26a40e592820c1c073403782d600da05cc00309a901c679382fe80770e6401d4047800643b2005c00d2856041c001865b041a01c41418047034e07f400a807b035206ec1d8831f06e21b6c117960d025604a405980e508be002c1929678808f000c023800d285601c432d8283041a1ab434180b91ce6595205cc0f5017234541ec84b9054903d6001809c8173001415e800d000610fcb7483831aca03ecbb640478cb60034a158071050608340018343016e04a41d586ad008e213407240718cb60834006942b017206a40dd83b10dc21a0405480f5050a01c4054800302564b946a4407187a600340838003045e04ac09483a5016601c4309977a81eb0f4c0d4800d00060c8c18a960d03b102e632d820d014e01ec006942b020e000c00a823301ea0a0431b827504aa043c05c40f5800603d444e828481eb196c054820c81c35d9c0fe946681b30394be2932c81af158c00a93d7049e0dc418b81ac819f038c06740d3a5ca114c03b8360819f08847ce405185be01448d082b523d9013e37d8915009e0fea01ac33b006903364e994428127064400081450125032637d86630dee1b1c1ab4067834e019c05740c1a1a21174871409b9396038411c4093923a40ea047cf4323060ac48c54031a05e00c4816408da41e436c1588f18810f48448ed82b11ee10206001809d0879007e00a80810006007c68f81292a3e0bec00a8003003e347c04e8206803f00540408003277a083432f817d003d020600a80a50ac50056054801500af000c7874015834e01ec0fe8003002a0b6c02a805704fe184202bc015000604a404380030422347a02ac00302520604122961704aa048c1244015802a00ae001909c802b000c094812b002a069c084805700860cfc35a907d0056015402c906708f6418202bc1a700f6005404680030252042435a808120fa09cc871802b04f2084402b8059211902360018129021241f4139802b04220164816402b805638d43c981e4810f000c1244081838642c203cc0fd05c20ffa00ac00321c9001e87280791e2a001c86b82b121f1001e03c84a91e2a01e400390d7054643c2003c007036a0342003d3fb0c6a373c604800b000e034499a8591032a00540d78279065a0d2c0bb826c80f301e4bea8f15056e43e203cca9d218d019e10489c680a71224444405185be4792027c04f1ec20a7c7c0404f854609a48f6403185623bc2013c03128fa009c00180d300064382024c3b71109009e0188ed5004d00e600696e91c1d00ce9048f710546476a018c02700060274010945d0665009e01380030042026a013c00302ea03ca010c0030739002606783fc800700840b280f5000605940048ed50082351c21d80272566019a013c0030012) (ReplayFast.packedGroup 6 0x51f400a802700220a0c0114011804e07f423e82830021009e023820f03fa009cabe84cd0181009e0018027005e011c1078941098207f497282ed098d009e001802f008e083c4a08197004e21f48204047805e011c03d90e1208206fc7874047823613cc017c003032e0cb40d68aeb06960d1c1a68351005e011c02a8057023604fc31a802880af000c0cb832d15d600bc0d6834b068e0d440238055069a15cc2be805709aa120c28c8633005300a416b4057832e0cb401781ad06960d1c1a8804702be015610781fd28ba0172023c65f01a500be017820f03fa0192017c003032e2bac196818906c616cc2b9802f02360ccc03b897f275e006404d80df2ec628f45018049142100be001802f032e06b41a889410afa011c1cf93af00ee03f2017c1970ae615f428d8075005d011e0018197035a0d444a080fd032e0cb431f843b08da057a020c003032e066201ec003020208046d5402b823a331a012c003146a062c50840218006033a00ac11b0129003607482f680170fbc22992e901220e8c4b04003804a002c001807d02523a6c00a400b801a002c001807d025604a4059802b004200f4199819f00e65d9c32181ec807b000c03e812b0056038417d807f1ab90036001807d025600ac006803d01c2055201ec00325ca0cca006c00b001a01ec01e827901b5002e18b800d035a098403e802b000604ac02080e102521c04023807f00160bea023c317001a06b41f7832d05aa4aec1ca808b01b10106001838902be04a4095831700de1c04010800d2caa06b4bb380cb281e0e7a015c003005604ac094804721c23c3c02081bf038a41043809016808f000c23f803d804211ec00a4029a56a0fbc07b4015802a00960158056802b011c010800d000601f4014802503fa04ac00a803d05f6038406b403d84f209fc001908f00b2008408496d3011252bc3ac4015802a00f2012c01500064104014800300fa0ccc0238021004a01540f18d49025501560068003046606b2012c003043a0cc41a8802504fe5b4a012c0030212009489a8d132275009602c80210212009201ec003208100a6006807b002a000c820807d000604a409587010c2100560018015008206f48584025aa1e4ff200ac07d0006005401296d3005200f403e802103fa00840068003202e0c6c02a4015802a0106006807a802b000c0df90e100fa000c09581b7008e000c80b80bf004207f402c810901121d6c98a92d9001a000c0218041002a06040c186872ece348c07c812d1b7e430483e85330a5e18bc035822b059a166c39f84a529d10106010800305fa0c7c18d907d0c46090c317862d241e121c8d6402b815200860108041041a02d49de80031a6200aa023c00321a10106001808e807b09fc1994033806211e40af4031810e00c487680410066413401e827d04ee06d41ed889100da202c87f90952156421488486471f6100f60da803121da011c020803300c200f44be83da80c30184826403180664134018808705060182043c033009a01ea018c033006201ec019804700620a0c0028281007a43b44be97f504f6010420790bd219e437c84a8ff521564214c0282ad05c6092a030d0bd0372408a020c04704ce00cc020801f1126517404a40338172027c33780870896027c33780870066413432286650cda19a47b882b72362486c89e9221014208b490f80610c3e1af43cf86a7105902862fe9318813f00cc908809f27f636cc068409fafaa0452019c0f50066115c1289209242209a47b8408d801201ea005c00b04dd021604a89c728fa021203ac077275d009e00f807a80370234141827b0036009c04683cf00ea250204ec01101e902560088093804e099a008c0b90022023e046809d27b611fa008c01f0172023412f80c1008202b4008801f0ac6078c27e843b21da37042ff822f2a99023605c842e810306340c78b8905ca0c9a038c6fb0735016e16b83ef05aa0e8c14c929b12c1012e1e4837b06ea333c6388b4b188a0f142d283e505d607bc148404583e624a4946403986d60fda01ac40b000100c60e6804c801b007c05280030252009c1a1800d0666067c36a80cd003e009c001800d014a02dc094833300e6067c1c4815f001203ec2a992e5073e510ca078ab9007259da006c01f014a000c01380b707120d0c004803103c6098caef800d127d00c600f8003014a009c01880eb0686010c0948e9b13ad00c600f80a704fe0014013837f06f20294001812900de0d0c380815f00120d1439886fb032e58341d581b30a0e5d9c0969013050e4ad4375801f036a41f4819920708e2487200fc209034e00d400f80030256540c022401f803e00d40d3804b0102012c00f8035034e0194025801f0062041c0d380350412106c038404b8096069c002801f03ae00d4104808d29ee016a046c1a7011900c600487310061023601a804481030534032cf27018100c60498081006a069c1048031266a0452018c081003e075c0e88035034e082417d803104820192040c01f034e3c9a032c08f0d460aac046401f8412069c01a801f000a020426697d505660192040c0030102011200fc01f0127069c05c401f834e007c01ac1d50069019e026809303d207840d38095029a011403393fb018102560d3853f1e3a43b4a78831109420adcbea90fe81270d8c1bc80930322014411882e50326))) (q (ReplayFast.packedGroup 6 0x140018019003628d408282248037000c00c83e10066291c12d83f100f60be430c8a028033000c5238a110032280c1578903143e006c516836522d628d200dc003142200645018a47055e287c8b5800307ea284400c8a4714060abc50f8903002a293c01987d506cd00660018015149e00cc00d807b007228b41a48a532d0e28d200ac003149a000c00a8a47003200f400d807b000628444d0916b004900660018a4709460fd400a80190b3600cc1478a03006a07c42e296f507ae219401887710fce1d14343887709da56d201ac003148e280c0b18a1e802b000c01d807b14a6010401a80148083000c01983d906125b0c51a403589e200d201ed615143d00ee0018a470b360fd400d825b140628d49f28a4d03de128c0bf89408073000c0a540358006280a019c003148e295c2a7885324ba5bd4526403190ca1dc43429580805f00141d3892c8053000c0c840278726031a011c1071751007e01d8dc28037000c04b401987ce000c1f08a0c80270cd464d949d17ed002e354868b11da043442083850e410016001800500260fa400582048027002c66b80030ae6002c098868701f2294c0cb88db096e00ac0b08bc28017000c0098005011a002c0c689a11499002e0018013001500560018a4c8027065c009820f1316007c00c88db0df60054089805118f21104684811c8033006c00c401f80320014004819706ea06b200cc0130236103c00240138026005400c822f000a103c00dc375000900660028013011a06340cb8bbb003200049d493dc8033004c29590e0802b0014004819700e1004e0028009032e004c0d690408027000c0028009032e41045758f7300060014004819715d638c40a882d906da4d22002c003000a00541db8013032e2844a7e8bba802b065c0098ba0800b000c00281970026025c58040138006001404b8941002a28f4b43801b0f823b4c0098b0f22d627e2009c00300361f0400a8a3d000a0f9c00f85b30bf20d8c00c8dcb10d61e3400982188033000c00a8a3d00361f042fc836312825a1c1f386ef00321e3443595a72bfa13e45194019800600141f381970b66006200dc003000a0f9c0cb85b30035005600183e7000a065c2d982a1002a008c747401580060a84172882b12825a1c1f38005012e065c2d98b25002a008e3e0801ba4c6006610c818900cd005600180970b025ddc0b683b304362c5a009c189009a07a2002c003000a004c4a0968718f220ac51a40058006004c4a080051b9621ac3c68003126e2b6c41589ee800b00140cb86ef002a4b941ae897f05ea0fbc1ac4015802a006c0c480132a22000c00d81891282004c0cb85b30b0616049f280ef04162b6c15382e50072303c9468c4c802b005400c8feb000600544a085271fdd006600a801880371bbc0029626802b006c1678005002a008a00dc003003600140cb8aeb06ba008e00180e9002625046d7878d10d63674abf86a918f1006e00180050df6065c575802307de046400d82d48047098437d401b8df60fbc16780c8803308bc7fa40158006065cb1d894915d60462009c1971742004c0cb80032b1a2842009c0030026065c5d08a1117762a0c002811b045e098c96182e52dea02fc43490e121621dbc0e481168027000c0cb8ba1142200465dd96f11601001600980048017065c508400580060064972801500163a6c00282831ee600a40c8400b802a004400c800b00363814011845300ee5bcc1384023800600640cb801106c625042d986690002008c25b82172026012402840238006065c00c86650cd24b9402d401b833e020c6ae40198006005400d8333027e18d41c38197003206b457580288037000c00a81970022002c4a08019065a06b457583511c620dc401a807b000635944dc80dd00f24d2412690188033000c00a8edd128100560018941023600540298003002a046c0cb8941035a0d4407e40158006005403d811b032e0044005894108f213cc57580df21ee042c12640158016158c00a97d528fa271c0514015800600540058563032e250404e8283099a03fc089832d2f1900560058563003603cc99a81268023002c0088563002a006200dc9c702f10066001800b0ac6065c3988085006209e457584d8802b065c20a8093023605e400d813e80230044009c22f041e43b2008c0110026098cb0692c300165d9c24a8e1d04c6005400c865f1ab900662be8453129e220c4af81c6802b000c73a96ed08a5004e008801307b20f5434f4013800615cc00881250236002c4a082a5002a5adc70990112cae53e4441818700250056001804300162504ac3953d1a4a1bdc00a8371274e220c229803c802b000c4a08197035a1bec8268679010201ea008c00b002215cc0cb832d10c606b41b893a713960102009c45302250046001807b1282004408d820f064200cc029401180f6002c0088371002a08bc13196db0fd20f6468a965f0032004c24a963d08a500560018941032e579482686a3031a25bc90f4011800601ec4a0819707065e2c43e87312099002e0018023002a009c0088941032e098c01796e901320a0c13e8383001638c49da830f006a438c35a90e48017000c4a0800b1db900be001857d0ae6008c008815f002a009c4a08197281e14641cf84731c623b72011c015004e00440cb811b08f20c74718800300a6250200ac0270506) (q (ReplayFast.packedGroup 5 0x2456d4003800e000c00283f5001a00440058b551d1e1f0493197bf12810046003800500020042006c007000a0004008800700060014000800b16aa2b6c7478067046e1f02005c82b000d001600380010396001400692c3017e0b940058adb2e0a2a0a005c007000a0b94000800d0e0607cc0058bbb07c2569c716925110da2dd41d987c7170a08c49468ed68017001c0018005001a4b0c05f82e507be56cc1ec870303e604440fb8c7901863c6c01c8c4c800b001c00081a1000e02ec0094001802a002c00b801900020ca417b8021000a1c0c0fa8329258e0fcc1498313027217dc01f8f070036013c84f401b836a07240e29097201e0c640134019800e00140fa82e5034a326c19492c705ee040c40b83d705260c4c35485c3167603a409c81ef0ce212ec64884dd0445005e003800500161c0c083801503ea054c85581a5258e0bdc1eb831300460e4409c8d770a1200ba000c00b002a0ca400382f701d201ec12d806305de000480984b70eda00aa005c00b002b0e3c009c00f0119002e006800b1921003e003800b197a003c4158bb4801f001c006800b192205a41f682bb0792012c203400d800e002c6678cbd077253f2005c007001a002c0078169066a004c398869f109e04bc882400f800a001c0058111003e003c39890ed1bc2054c05c853f091a11d4247848121fe437c78e831101f2192c02c86212c823a1c41c88370b7a4b649398db104ba137c84a8d6304c21e3c7ed8050801f000c08880c303e60b6414683cb07d6101cb778d11075e4ad4b96400d800e002c0068169006d00360038cdd001632ac172800d005a005c0228335017e03b43c58bca801b001c65582e50d3e0854611400b800e073c005800f02c6308c00a8cab02b215340068bca802b001c002801f02f600dc96382f711fa03a40f38c84801f001c00580c50406073a005c007039e2d942d0868b001e002c59d82e51baa0f7400e8b2c8017001c00284a3003e05ec1a9890900162c040f392c711fa2cb2007c0030d3e038c1108fa8800f000c5238015000e05ac02f8a5702d2035434585a1142228b41df93e52521001e00a802907d20b2c0028003000e0dcc00c4007800a005400380b90671001e00180150012291c52985bf003613a402f8a5702d20b641e593950d1600a403496fd2e4a003c429800724ba11ac41a401b800600665298003002a002403d805f14ae293c06a8859145900560018a3d00060054527801b145a006407d807a8033000c00c8015149e006c5168e25140600cc0fa8703148e0abc50f8025251a28d2012c003002a293c00d8a2d1c4a280c6fa87c124ba053a00dc01907e6) (ReplayFast.packedGroup 1 0x1000600145d08bbb00122a0c007816b057a0b4c31c86a9221219ec19b869c800b001c41580050006326c0b59582800b000c007800b1936)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36994 : (runProg 6 (evenMask 217) (s36994,get4 s36994 0) p36994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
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
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h40 h56 h60 h63 h64 h80 h84 h87 h88 h102 h103 h107 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s36994 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R Z7147 u40 40),(R u1 Z3 1)⟩,⟨(R Z694 u16 16),Z4761,(R Z7798 u40 40),(R Z694 u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5474 u102 102),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6400 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z150,Z3992,(R (R Z7408 u16 16) u80 80),Z150⟩,⟨(R u84 Z1031 84),Z4932,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1855,(R Z5696 u107 107),Z1855,Z1855⟩,⟨(R u113 Z2719 113),(R Z6572 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4223 u103 103),(R (R Z7480 u16 16) u80 80),(R u87 Z334 87)⟩,⟨Z1321,(R (R Z5070 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2166,(R Z5982 u88 88),Z2166,Z2166⟩,⟨(R (R Z3051 u107 107) u127 127),Z6777,(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨Z508,Z4547,(R Z7696 u64 64),Z508⟩,⟨(R u84 Z1456 84),Z5240,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2320 109),(R Z6202 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3455,Z6872,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R (R Z7200 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z771 u80 80),Z4811,(R (R Z7817 u40 40) u64 64),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5501,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6442,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z182,Z4064,(R (R (R Z7428 u16 16) u80 80) u88 88),Z182⟩,⟨Z1099,(R Z4983 u103 103),Z1099,Z1099⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨(R Z2785 u102 102),(R Z6612 u40 40),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4327,Z7548,(R (R Z400 u80 80) u88 88)⟩,⟨Z1352,Z5127,Z1352,Z1352⟩,⟨Z2187,Z6034,Z2187,Z2187⟩,⟨Z3208,Z6797,Z3208,Z3208⟩⟩,⟨⟨Z544,(R Z4604 u102 102),Z7739,Z544⟩,⟨(R u93 Z1492 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),(R Z6292 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3501,(R (R Z6936 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R (R (R Z7299 u16 16) u40 40) u80 80),(R u65 Z65 65)⟩,⟨(R Z906 u20 20),(R (R Z4865 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1765,(R (R Z5614 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R Z6478 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z256,Z4122,(R (R (R Z7445 u16 16) u40 40) u80 80),Z256⟩,⟨(R Z1144 u88 88),Z5007,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1993,(R (R Z5796 u102 102) u107 107),Z1993,Z1993⟩,⟨(R u113 Z2927 113),Z6656,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z459,(R Z4435 u102 102),(R Z7629 u64 64),Z459⟩,⟨Z1383,(R (R Z5154 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2243,Z6084,Z2243,Z2243⟩,⟨Z3320,(R (R Z6828 u64 64) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z575,(R (R Z4663 u60 60) u124 124),Z7757,Z575⟩,⟨(R u29 Z1508 29),(R Z5298 u107 107),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3614,(R (R Z6974 u40 40) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3880,(R Z7362 u40 40),(R u1 Z102 1)⟩,⟨(R u87 (R u84 Z967 84) 87),Z4910,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1828,(R Z5657 u107 107),Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6536,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4172,(R (R (R Z7461 u16 16) u40 40) u80 80),(R Z296 u102 102)⟩,⟨(R u56 Z1216 56),Z5040,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 Z2115 109),(R Z5841 u107 107),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2991,(R Z6719 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z489,Z4496,(R (R Z7661 u40 40) u88 88),Z489⟩,⟨Z1412,(R Z5181 u107 107),Z1412,Z1412⟩,⟨(R (R Z2291 u107 107) u124 124),Z6126,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨Z3359,Z6854,Z3359,Z3359⟩⟩,⟨⟨(R Z612 u80 80),Z4738,Z7778,(R Z612 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5446 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2472,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2472,Z2472⟩,⟨Z3652,(R Z7014 u40 40),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,Z7177,(R u65 Z20 65)⟩,⟨(R Z718 u80 80),Z4771,(R (R Z7802 u40 40) u64 64),(R Z718 u80 80)⟩,⟨(R Z1654 u88 88),(R Z5479 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),Z6412,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4016 u102 102),(R (R Z7412 u16 16) u80 80),(R Z164 u20 20)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4954,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1859,(R (R Z5717 u102 102) u103 103),Z1859,Z1859⟩,⟨(R u56 Z2737 56),Z6580,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z353,(R Z4232 u107 107),(R (R (R Z7485 u16 16) u64 64) u80 80),Z353⟩,⟨Z1328,(R Z5093 u102 102),Z1328,Z1328⟩,⟨Z2174,Z5996,Z2174,Z2174⟩,⟨Z3158,(R (R Z6782 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z512,(R Z4560 u103 103),(R Z7705 u40 40),Z512⟩,⟨(R u29 Z1473 29),Z5247,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3462,(R Z6880 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,Z7241,(R u1 Z37 1)⟩,⟨Z830,(R Z4830 u103 103),Z7824,Z830⟩,⟨Z1729,Z5591,Z1729,Z1729⟩,⟨(R u49 Z2529 49),(R Z6454 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z186 84),Z4075,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u84 Z186 84)⟩,⟨Z1108,Z4991,Z1108,Z1108⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5744 u60 60) u124 124),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u63 (R u56 Z2795 56) 63),(R Z6620 u40 40),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4343,(R (R Z7577 u64 64) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1356,(R Z5132 u107 107),Z1356,Z1356⟩,⟨Z2198,Z6046,Z2198,Z2198⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6810 u40 40),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z559,(R Z4615 u102 102),(R Z7743 u40 40),Z559⟩,⟨(R u93 Z1496 93),(R Z5271 u107 107),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3545,(R (R Z6941 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3847,(R (R Z7303 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u84 Z921 84),(R Z4874 u102 102),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1789,(R Z5625 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2577 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z265,Z4140,(R (R Z7449 u16 16) u80 80),Z265⟩,⟨(R u87 Z1186 87),(R Z5015 u107 107),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1998 u40 40),(R (R Z5805 u102 102) u107 107),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2939 113),(R Z6672 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z466,Z4451,(R Z7643 u88 88),Z466⟩,⟨Z1391,(R Z5160 u102 102),Z1391,Z1391⟩,⟨Z2249,Z6092,Z2249,Z2249⟩,⟨Z3327,(R Z6840 u40 40),Z3327,Z3327⟩⟩,⟨⟨Z585,(R (R (R Z4682 u60 60) u107 107) u124 124),(R Z7762 u64 64),Z585⟩,⟨(R u93 Z1528 93),Z5305,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3620,(R (R Z6981 u64 64) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R Z7372 u40 40),(R u65 Z116 65)⟩,⟨(R u84 Z971 84),(R Z4915 u107 107),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1838,(R Z5666 u107 107),Z1838,Z1838⟩,⟨(R u113 Z2615 113),Z6544,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z4183,(R (R (R Z7465 u16 16) u40 40) u80 80),Z300⟩,⟨Z1254,(R (R Z5048 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2136,(R (R (R Z5860 u60 60) u107 107) u124 124),Z2136,Z2136⟩,⟨(R Z2995 u124 124),Z6750,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z496,(R (R Z4504 u60 60) u124 124),(R (R Z7665 u40 40) u88 88),Z496⟩,⟨Z1419,Z5210,Z1419,Z1419⟩,⟨(R u45 Z2299 45),Z6142,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3382,(R Z6858 u40 40),Z3382,Z3382⟩⟩,⟨⟨(R Z616 u80 80),(R Z4742 u102 102),Z7782,(R Z616 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2483 u80 80),(R Z6354 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3674,(R (R Z7053 u16 16) u80 80),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R (R Z7191 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z722,(R (R Z4781 u60 60) u124 124),(R (R Z7807 u40 40) u64 64),Z722⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5486 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R Z6420 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z172,(R (R Z4038 u60 60) u124 124),(R (R Z7420 u16 16) u80 80),Z172⟩,⟨Z1042,(R Z4960 u107 107),Z1042,Z1042⟩,⟨Z1863,(R (R (R Z5722 u60 60) u102 102) u124 124),Z1863,Z1863⟩,⟨Z2752,Z6590,Z2752,Z2752⟩⟩,⟨⟨Z365,(R (R Z4244 u60 60) u124 124),Z7499,Z365⟩,⟨Z1336,Z5100,Z1336,Z1336⟩,⟨Z2178,Z6008,Z2178,Z2178⟩,⟨(R Z3183 u61 61),(R (R Z6786 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z524,Z4584,(R (R Z7711 u40 40) u64 64),Z524⟩,⟨(R u93 Z1484 93),Z5253,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z6258,Z2329,Z2329⟩,⟨Z3488,(R (R Z6902 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3771,(R Z7267 u40 40),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4840 u102 102),(R Z7829 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1737,(R Z5599 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2549 113),(R (R Z6462 u40 40) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4087 u102 102),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u1 Z207 1)⟩,⟨Z1127,(R Z4996 u107 107),Z1127,Z1127⟩,⟨(R Z1945 u40 40),(R (R (R Z5765 u60 60) u103 103) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u56 Z2844 56),Z6630,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4359 u60 60) u124 124),Z7598,(R u1 Z420 1)⟩,⟨Z1360,(R Z5139 u102 102),Z1360,Z1360⟩,⟨Z2205,Z6062,Z2205,Z2205⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z6820 u88 88),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z563 u107 107),(R (R (R Z4638 u60 60) u103 103) u124 124),(R (R Z7747 u40 40) u64 64),(R Z563 u107 107)⟩,⟨Z1500,(R Z5278 u102 102),Z1500,Z1500⟩,⟨(R u109 Z2365 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3566,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R Z7324 u40 40),Z88⟩,⟨Z926,Z4887,Z926,Z926⟩,⟨(R Z1815 u107 107),Z5633,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u49 Z2587 49),(R Z6502 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z276,(R Z4155 u102 102),(R (R (R Z7453 u16 16) u40 40) u80 80),Z276⟩,⟨(R u87 Z1194 87),(R (R Z5023 u102 102) u107 107),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2074,(R (R Z5817 u103 103) u107 107),Z2074,Z2074⟩,⟨Z2965,Z6694,Z2965,Z2965⟩⟩,⟨⟨Z474,(R (R Z4460 u60 60) u124 124),(R Z7647 u88 88),Z474⟩,⟨Z1396,(R (R Z5166 u103 103) u107 107),Z1396,Z1396⟩,⟨Z2257,Z6102,Z2257,Z2257⟩,⟨Z3335,Z6844,Z3335,Z3335⟩⟩,⟨⟨Z595,(R (R Z4700 u60 60) u124 124),(R Z7770 u40 40),Z595⟩,⟨(R u93 Z1532 93),(R Z5434 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6332 u16 16) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3639,(R Z7001 u40 40),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3902,Z7395,(R u65 Z126 65)⟩,⟨(R u84 Z1017 84),Z4922,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1847,(R (R (R Z5677 u60 60) u102 102) u124 124),Z1847,Z1847⟩,⟨(R (R Z2652 u20 20) u60 60),Z6556,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z321 u23 23),Z4206,(R (R Z7469 u16 16) u80 80),(R Z321 u23 23)⟩,⟨(R u93 Z1286 93),Z5061,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,Z5954,Z2151,Z2151⟩,⟨(R u63 Z3011 63),(R Z6756 u40 40),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z500,(R Z4523 u103 103),(R (R Z7672 u64 64) u88 88),Z500⟩,⟨(R u84 Z1441 84),(R Z5216 u107 107),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6174 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3397,(R (R Z6862 u40 40) u64 64),Z3397,Z3397⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4749,Z7787,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),Z5457,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2487 u80 80),Z6368,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3680,(R (R Z7078 u16 16) u80 80),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R (R Z7195 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z747 u16 16),(R Z4804 u102 102),(R Z7813 u40 40),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5494 u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6432,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4044,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u84 Z177 84)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4979,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1867,(R Z5727 u103 103),Z1867,Z1867⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z6602 u40 40),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z380,Z4318,(R Z7521 u64 64),Z380⟩,⟨Z1345,Z5120,Z1345,Z1345⟩,⟨Z2183,Z6024,Z2183,Z2183⟩,⟨Z3204,(R (R Z6790 u16 16) u80 80),Z3204,Z3204⟩⟩,⟨⟨Z536,(R Z4595 u102 102),Z7734,Z536⟩,⟨(R u93 Z1488 93),(R Z5260 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2333 45),Z6278,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3495,(R (R Z6932 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R Z7291 u64 64),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4850 u102 102),(R Z7845 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1760 u102 102),Z5603,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2553 113),(R Z6470 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4104,(R (R Z7441 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1140,Z5002,Z1140,Z1140⟩,⟨Z1949,(R (R Z5786 u60 60) u124 124),Z1949,Z1949⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),Z6642,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4422,(R Z7608 u40 40),(R u65 Z446 65)⟩,⟨Z1369,Z5143,Z1369,Z1369⟩,⟨Z2211,Z6074,Z2211,Z2211⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z6824 u88 88),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z568,(R Z4644 u103 103),Z7752,Z568⟩,⟨(R u29 Z1504 29),(R (R Z5286 u103 103) u107 107),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6313 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3585,(R Z6958 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R (R Z7342 u64 64) u88 88),(R u1 Z92 1)⟩,⟨(R (R Z957 u20 20) u23 23),Z4904,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1821,(R (R Z5644 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z6518,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z287,(R Z4160 u103 103),(R (R Z7457 u16 16) u80 80),Z287⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5030 u103 103) u107 107),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5826 u103 103) u107 107),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2978,(R Z6708 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z478,(R Z4483 u103 103),(R Z7653 u88 88),Z478⟩,⟨Z1408,(R (R Z5175 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2283,(R (R Z6110 u16 16) u80 80),Z2283,Z2283⟩,⟨Z3351,Z6850,Z3351,Z3351⟩⟩,⟨⟨Z605,(R (R Z4723 u60 60) u124 124),(R Z7774 u40 40),Z605⟩,⟨(R u93 Z1536 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z6340 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3645,Z7006,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3976,(R (R Z7401 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u84 Z1024 84),Z4927,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1851,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1851,Z1851⟩,⟨(R u49 Z2682 49),Z6564,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z328,Z4215,(R (R Z7474 u16 16) u80 80),Z328⟩,⟨(R u93 Z1299 93),(R Z5065 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2158,(R (R Z5972 u16 16) u80 80),Z2158,Z2158⟩,⟨(R (R Z3047 u124 124) u127 127),Z6766,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z504,Z4536,(R (R Z7686 u64 64) u88 88),Z504⟩,⟨(R u84 Z1447 84),Z5236,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2316 109),Z6184,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3434,Z6867,Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4756,Z7792,(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1628 u64 64),Z5462,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2497 49),Z6382,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3708,(R (R Z7117 u64 64) u88 88),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R Z7169 u64 64),(R u1 Z8 1)⟩,⟨(R Z695 u16 16),(R (R Z4765 u60 60) u124 124),(R Z7799 u40 40),(R Z695 u16 16)⟩,⟨Z1639,(R (R Z5475 u102 102) u107 107),Z1639,Z1639⟩,⟨(R u113 Z2509 113),(R Z6402 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z159,Z4006,(R (R Z7409 u16 16) u80 80),Z159⟩,⟨(R u84 Z1035 84),(R (R Z4934 u60 60) u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1856,(R (R Z5699 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2720 113),Z6574,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4224 u103 103),(R (R Z7481 u16 16) u80 80),(R u87 Z340 87)⟩,⟨Z1322,Z5071,Z1322,Z1322⟩,⟨Z2170,Z5986,Z2170,Z2170⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6779 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z509,Z4548,(R Z7697 u40 40),Z509⟩,⟨(R Z1462 u124 124),Z5242,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2321 109),Z6218,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3456,(R Z6873 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨(R Z772 u80 80),Z4826,Z7818,(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5506 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z6444,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z183 84),Z4070,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u84 Z183 84)⟩,⟨Z1101,Z4986,Z1101,Z1101⟩,⟨(R u45 Z1873 45),(R Z5738 u107 107),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z6614 u40 40),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4334 u102 102),(R Z7560 u64 64),(R Z401 u80 80)⟩,⟨Z1353,(R Z5129 u102 102),Z1353,Z1353⟩,⟨Z2188,Z6038,Z2188,Z2188⟩,⟨Z3209,Z6803,Z3209,Z3209⟩⟩,⟨⟨Z546,(R (R (R Z4611 u60 60) u102 102) u124 124),(R Z7740 u64 64),Z546⟩,⟨(R u93 Z1493 93),Z5266,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3505,(R (R Z6937 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R (R Z7300 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z907 u20 20),(R Z4869 u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1770,(R (R Z5617 u102 102) u103 103),Z1770,Z1770⟩,⟨(R u113 Z2558 113),(R Z6480 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z261,Z4123,(R (R Z7446 u16 16) u80 80),Z261⟩,⟨(R Z1145 u88 88),(R (R Z5009 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1994,(R (R (R Z5799 u60 60) u102 102) u124 124),Z1994,Z1994⟩,⟨(R u113 Z2928 113),Z6658,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z460,(R Z4436 u102 102),(R (R Z7635 u40 40) u88 88),Z460⟩,⟨Z1386,(R (R Z5157 u102 102) u103 103),Z1386,Z1386⟩,⟨Z2244,Z6086,Z2244,Z2244⟩,⟨Z3321,(R Z6831 u40 40),Z3321,Z3321⟩⟩,⟨⟨Z579,(R (R Z4664 u60 60) u124 124),(R Z7758 u64 64),Z579⟩,⟨(R u29 Z1509 29),(R (R (R Z5300 u60 60) u107 107) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3615,(R Z6977 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,Z7367,(R u1 Z103 1)⟩,⟨(R u87 (R u84 Z968 84) 87),Z4911,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1832,Z5658,Z1832,Z1832⟩,⟨(R u113 Z2612 113),(R Z6538 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4178 u60 60) u124 124),(R (R (R Z7462 u16 16) u40 40) u80 80),(R Z297 u102 102)⟩,⟨(R u56 Z1217 56),(R Z5042 u107 107),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 Z2116 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2992,(R Z6723 u40 40),Z2992,Z2992⟩⟩,⟨⟨Z491,(R (R Z4501 u60 60) u124 124),(R (R Z7662 u40 40) u88 88),Z491⟩,⟨Z1413,(R (R Z5184 u60 60) u124 124),Z1413,Z1413⟩,⟨(R (R Z2292 u107 107) u124 124),Z6130,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3372,(R Z6855 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z613 u80 80),Z4739,Z7779,(R Z613 u80 80)⟩,⟨(R u29 Z1565 29),Z5447,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2473,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2473,Z2473⟩,⟨Z3665,(R (R Z7015 u40 40) u64 64),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,Z7181,(R u65 Z21 65)⟩,⟨(R Z719 u80 80),Z4772,(R Z7803 u40 40),(R Z719 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5481 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),Z6414,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4020 u103 103),(R (R Z7413 u16 16) u80 80),(R Z165 u20 20)⟩,⟨(R u84 Z1039 84),Z4955,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1860,(R Z5718 u102 102),Z1860,Z1860⟩,⟨(R u56 Z2748 56),Z6584,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z354,Z4235,(R (R Z7486 u16 16) u80 80),Z354⟩,⟨Z1329,(R Z5094 u103 103),Z1329,Z1329⟩,⟨Z2175,(R Z5998 u40 40),Z2175,Z2175⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z6783 u16 16) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z518,Z4564,(R Z7706 u40 40),Z518⟩,⟨(R u29 Z1474 29),Z5248,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3464,(R Z6883 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R Z7249 u40 40),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4831,(R Z7826 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1730,Z5593,Z1730,Z1730⟩,⟨(R u49 Z2530 49),(R Z6456 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u84 Z187 84),Z4078,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u84 Z187 84)⟩,⟨Z1111,Z4992,Z1111,Z1111⟩,⟨Z1931,(R (R Z5750 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u63 Z2804 63),(R Z6624 u40 40),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4344,(R Z7587 u64 64),(R (R Z405 u80 80) u88 88)⟩,⟨Z1357,Z5133,Z1357,Z1357⟩,⟨Z2199,Z6050,Z2199,Z2199⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6814,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z560 u107 107),(R Z4616 u102 102),(R Z7744 u40 40),(R Z560 u107 107)⟩,⟨(R u93 Z1497 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3546,(R (R Z6942 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R (R Z7305 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u84 Z922 84),(R Z4876 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1812 u103 103) u107 107),(R (R Z5626 u103 103) u107 107),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u49 Z2578 49),Z6494,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z267,Z4147,(R (R Z7450 u16 16) u80 80),Z267⟩,⟨(R u87 Z1190 87),(R (R Z5018 u60 60) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z1999 u40 40),(R (R (R Z5808 u60 60) u102 102) u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2942,Z6676,Z2942,Z2942⟩⟩,⟨⟨Z470,Z4452,(R (R Z7644 u40 40) u88 88),Z470⟩,⟨Z1392,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1392,Z1392⟩,⟨Z2251,Z6094,Z2251,Z2251⟩,⟨Z3328,Z6841,Z3328,Z3328⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4683 u60 60) u107 107) u124 124),(R Z7765 u64 64),(R Z588 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2433 u103 103) u107 107) u127 127),(R (R Z6326 u16 16) u80 80),(R (R (R Z2433 u103 103) u107 107) u127 127),(R (R (R Z2433 u103 103) u107 107) u127 127)⟩,⟨Z3632,Z6992,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R Z7374 u40 40),(R u65 Z117 65)⟩,⟨(R u87 Z979 87),Z4916,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1840 u40 40),(R (R Z5669 u60 60) u124 124),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2616 113),Z6546,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z302,Z4194,(R (R (R Z7466 u16 16) u40 40) u80 80),Z302⟩,⟨(R u29 Z1255 29),Z5049,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2144,(R (R Z5866 u60 60) u124 124),Z2144,Z2144⟩,⟨(R Z2996 u124 124),Z6751,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z497,Z4507,(R (R (R Z7666 u40 40) u64 64) u88 88),Z497⟩,⟨Z1425,Z5211,Z1425,Z1425⟩,⟨(R u45 Z2301 45),Z6154,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3385,(R Z6859 u40 40),Z3385,Z3385⟩⟩,⟨⟨(R Z617 u80 80),(R Z4743 u103 103),Z7783,(R Z617 u80 80)⟩,⟨(R u93 (R u87 Z1581 87) 93),Z5452,(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨(R Z2484 u80 80),Z6358,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3675,(R (R Z7073 u16 16) u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R (R Z7192 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z724,Z4800,(R Z7808 u40 40),Z724⟩,⟨Z1659,(R Z5488 u107 107),Z1659,Z1659⟩,⟨(R u113 Z2517 113),Z6422,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z4039 u60 60) u124 124),(R (R Z7421 u16 16) u80 80),(R u84 Z173 84)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z4961,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1864,(R Z5723 u102 102),Z1864,Z1864⟩,⟨Z2754,Z6592,Z2754,Z2754⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4246,(R Z7500 u64 64),(R (R Z375 u16 16) u40 40)⟩,⟨Z1337,Z5116,Z1337,Z1337⟩,⟨Z2179,Z6014,Z2179,Z2179⟩,⟨Z3195,(R (R Z6787 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z525,(R (R Z4590 u102 102) u103 103),Z7713,Z525⟩,⟨(R u93 Z1485 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z6260,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3489,Z6907,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R Z7270 u40 40),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4841 u103 103),Z7830,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1752,(R Z5600 u103 103),Z1752,Z1752⟩,⟨(R u113 Z2550 113),(R (R Z6464 u40 40) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4088 u102 102),(R (R Z7437 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1131,Z4997,Z1131,Z1131⟩,⟨(R Z1946 u40 40),(R (R Z5771 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u56 Z2847 56),Z6636,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4360 u60 60) u124 124),Z7601,(R u65 Z434 65)⟩,⟨Z1363,(R Z5140 u103 103),Z1363,Z1363⟩,⟨Z2207,Z6066,Z2207,Z2207⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z6821 u40 40) u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z564 u107 107),(R (R (R Z4639 u60 60) u103 103) u124 124),Z7748,(R Z564 u107 107)⟩,⟨(R u29 Z1501 29),(R (R Z5279 u102 102) u107 107),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,(R (R Z6309 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3575,Z6949,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R Z7332 u88 88),(R u1 Z89 1)⟩,⟨Z928,(R (R (R Z4891 u60 60) u107 107) u124 124),Z928,Z928⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5635 u60 60) u124 124),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u49 Z2588 49),(R Z6504 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z281,(R Z4156 u102 102),(R (R Z7454 u16 16) u80 80),Z281⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5024 u102 102),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z5820 u60 60) u103 103) u124 124),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R Z2969 u60 60),Z6696,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z475,Z4470,(R Z7648 u88 88),Z475⟩,⟨Z1402,(R Z5167 u103 103),Z1402,Z1402⟩,⟨(R Z2266 u60 60),Z6106,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3337,(R Z6847 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z599,Z4703,(R Z7771 u40 40),Z599⟩,⟨(R u93 Z1533 93),(R Z5435 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6334 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3641,Z7002,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3946,(R (R Z7398 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u84 Z1018 84),Z4924,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1848,(R Z5678 u102 102),Z1848,Z1848⟩,⟨(R u84 Z2664 84),Z6558,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z323 u23 23),Z4207,(R (R Z7470 u16 16) u80 80),(R Z323 u23 23)⟩,⟨(R u93 Z1287 93),Z5062,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,Z5962,Z2152,Z2152⟩,⟨(R u63 Z3016 63),Z6757,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z501,(R Z4524 u103 103),(R (R Z7677 u64 64) u88 88),Z501⟩,⟨Z1442,Z5217,Z1442,Z1442⟩,⟨(R u109 Z2313 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3399,Z6863,Z3399,Z3399⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4751,Z7788,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 (R u87 Z1593 87) 93),(R Z5458 u107 107),(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R u49 Z2490 49),Z6374,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3682,(R (R Z7080 u16 16) u80 80),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R (R Z7197 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z748 u16 16),Z4806,(R (R Z7814 u40 40) u64 64),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5496 u60 60) u107 107) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z6434,Z2522,Z2522⟩⟩,⟨⟨Z178,Z4051,(R (R (R Z7425 u16 16) u80 80) u88 88),Z178⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4980,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1868,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1868,Z1868⟩,⟨(R Z2782 u120 120),(R Z6604 u40 40),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z383,Z4319,Z7534,Z383⟩,⟨Z1347,(R Z5121 u107 107),Z1347,Z1347⟩,⟨Z2184,(R Z6026 u64 64),Z2184,Z2184⟩,⟨Z3205,(R (R Z6791 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z539,(R Z4596 u102 102),Z7735,Z539⟩,⟨(R u93 Z1489 93),Z5261,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z6280,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3496,(R (R Z6933 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3797,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z62 65)⟩,⟨Z883,Z4854,(R Z7847 u64 64),Z883⟩,⟨(R Z1761 u102 102),(R (R Z5605 u60 60) u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2554 113),(R Z6472 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4110 u60 60) u124 124),(R (R Z7442 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1141,(R Z5003 u102 102),Z1141,Z1141⟩,⟨(R Z1950 u40 40),(R (R (R Z5790 u102 102) u103 103) u107 107),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),Z6644,(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4426,(R Z7610 u40 40),(R u65 Z447 65)⟩,⟨Z1370,(R (R Z5145 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2212,Z6076,Z2212,Z2212⟩,⟨Z3317,(R Z6825 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z569,Z4655,(R Z7753 u64 64),Z569⟩,⟨(R u29 Z1505 29),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3589,Z6968,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3877,Z7346,(R u1 Z99 1)⟩,⟨(R (R Z958 u20 20) u23 23),Z4906,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1822,(R (R Z5650 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z6528,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z290,Z4163,(R (R Z7458 u16 16) u80 80),Z290⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (R Z5033 u60 60) u103 103) u124 124),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z5829 u60 60) u103 103) u124 124),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z2979,(R Z6710 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z483,Z4487,(R Z7654 u88 88),Z483⟩,⟨Z1409,Z5176,Z1409,Z1409⟩,⟨Z2286,Z6114,Z2286,Z2286⟩,⟨Z3352,Z6851,Z3352,Z3352⟩⟩,⟨⟨Z606,(R (R Z4724 u60 60) u124 124),(R (R Z7775 u40 40) u64 64),Z606⟩,⟨Z1553,Z5441,Z1553,Z1553⟩,⟨Z2466,(R (R Z6341 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3647,(R Z7009 u40 40),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z139,Z3980,(R (R Z7402 u16 16) u80 80),Z139⟩,⟨(R u84 Z1025 84),(R Z4928 u102 102),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1852,(R (R Z5690 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u113 Z2708 113),(R Z6566 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4218 u102 102),(R (R Z7475 u16 16) u80 80),(R u87 Z329 87)⟩,⟨Z1304,Z5066,Z1304,Z1304⟩,⟨Z2159,Z5974,Z2159,Z2159⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),Z6768,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z505,(R (R Z4542 u60 60) u124 124),(R (R Z7687 u64 64) u88 88),Z505⟩,⟨(R u84 Z1450 84),Z5237,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2317 109),(R Z6186 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3451,(R Z6868 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z671,Z4757,(R Z7793 u64 64),Z671⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5465 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6386,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3710,(R Z7127 u64 64),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R Z7172 u64 64),(R u1 Z18 1)⟩,⟨Z696,Z4766,(R Z7800 u40 40),Z696⟩,⟨Z1645,(R Z5476 u102 102),Z1645,Z1645⟩,⟨(R u113 Z2510 113),(R Z6404 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z162 u20 20),Z4008,(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z162 u20 20)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4935,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1857,(R (R Z5705 u60 60) u124 124),Z1857,Z1857⟩,⟨(R u113 Z2726 113),Z6576,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4227,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u87 Z343 87)⟩,⟨Z1323,Z5089,Z1323,Z1323⟩,⟨Z2171,Z5990,Z2171,Z2171⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6780 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z510,(R Z4555 u102 102),Z7700,Z510⟩,⟨(R u29 Z1468 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6222,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3458,Z6875,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3762,(R Z7214 u64 64),Z35⟩,⟨(R Z773 u80 80),Z4827,Z7821,(R Z773 u80 80)⟩,⟨Z1712,(R Z5589 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2527 49),(R Z6446 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4071,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u84 Z184 84)⟩,⟨Z1105,(R (R Z4988 u60 60) u124 124),Z1105,Z1105⟩,⟨(R u45 Z1880 45),(R (R (R Z5740 u60 60) u107 107) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2787,(R Z6616 u40 40),Z2787,Z2787⟩⟩,⟨⟨(R Z402 u88 88),(R Z4336 u102 102),(R Z7563 u64 64),(R Z402 u88 88)⟩,⟨Z1354,(R Z5130 u103 103),Z1354,Z1354⟩,⟨Z2193,(R (R Z6042 u16 16) u80 80),Z2193,Z2193⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6806 u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z550,(R (R (R Z4612 u60 60) u102 102) u124 124),(R Z7741 u40 40),Z550⟩,⟨(R u93 Z1494 93),(R Z5268 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3506,(R (R (R Z6938 u16 16) u40 40) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R (R Z7301 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z908,(R Z4871 u102 102),Z908,Z908⟩,⟨Z1771,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1771,Z1771⟩,⟨Z2575,(R Z6482 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z262,Z4131,(R (R Z7447 u16 16) u80 80),Z262⟩,⟨Z1146,Z5010,Z1146,Z1146⟩,⟨Z1995,(R Z5800 u102 102),Z1995,Z1995⟩,⟨(R u113 Z2933 113),Z6660,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z463,(R Z4437 u103 103),(R Z7641 u88 88),Z463⟩,⟨Z1388,(R Z5158 u102 102),Z1388,Z1388⟩,⟨Z2246,Z6088,Z2246,Z2246⟩,⟨Z3323,Z6832,Z3323,Z3323⟩⟩,⟨⟨Z580,Z4667,Z7759,Z580⟩,⟨(R u29 Z1510 29),(R Z5301 u107 107),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2397 45),(R (R Z6321 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3618,(R Z6979 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R Z7370 u40 40),(R u1 Z104 1)⟩,⟨(R u87 (R u84 Z969 84) 87),(R Z4912 u102 102),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1833,(R (R Z5660 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R Z6540 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4179 u60 60) u124 124),(R (R (R Z7463 u16 16) u40 40) u80 80),(R Z298 u102 102)⟩,⟨(R u56 Z1221 56),(R (R (R Z5044 u60 60) u107 107) u124 124),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z2128 109),(R (R Z5850 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2993 u124 124),Z6748,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z492,(R (R Z4502 u60 60) u124 124),(R (R Z7663 u40 40) u88 88),Z492⟩,⟨Z1414,(R (R Z5190 u60 60) u124 124),Z1414,Z1414⟩,⟨(R (R Z2293 u107 107) u124 124),Z6134,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨Z3373,(R Z6856 u40 40),Z3373,Z3373⟩⟩,⟨⟨(R Z614 u80 80),Z4740,Z7780,(R Z614 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5448 u107 107),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2475,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2475,Z2475⟩,⟨Z3671,Z7016,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R (R Z7189 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z720 u80 80),Z4773,(R Z7804 u40 40),(R Z720 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5482 u103 103) u107 107),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6416,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z166 u20 20),Z4024,(R (R Z7414 u16 16) u80 80),(R Z166 u20 20)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z4957 u102 102),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1861,(R (R Z5719 u102 102) u107 107),Z1861,Z1861⟩,⟨(R u56 Z2749 56),Z6586,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z356,(R (R Z4242 u60 60) u124 124),(R (R (R Z7487 u16 16) u64 64) u80 80),Z356⟩,⟨Z1330,(R Z5096 u107 107),Z1330,Z1330⟩,⟨Z2176,(R Z6000 u40 40),Z2176,Z2176⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z6784 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4579 u60 60) u124 124),(R Z7707 u40 40),Z519⟩,⟨(R u29 Z1475 29),(R Z5249 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2326 109),Z6238,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3465,Z6898,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R Z7257 u40 40),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4835 u60 60) u124 124),Z7827,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,(R (R Z5595 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u49 Z2531 49),(R Z6458 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z189,Z4083,(R (R Z7434 u16 16) u80 80),Z189⟩,⟨Z1114,(R Z4993 u102 102),Z1114,Z1114⟩,⟨Z1941,(R (R Z5753 u102 102) u103 103),Z1941,Z1941⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6626 u40 40) u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z406,Z4351,(R Z7589 u40 40),Z406⟩,⟨Z1358,(R (R Z5135 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2203,(R Z6054 u88 88),Z2203,Z2203⟩,⟨Z3306,Z6815,Z3306,Z3306⟩⟩,⟨⟨(R Z561 u107 107),(R Z4624 u103 103),(R Z7745 u40 40),(R Z561 u107 107)⟩,⟨(R u93 Z1498 93),Z5275,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3555,(R (R Z6943 u16 16) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨(R u84 Z923 84),(R (R (R Z4880 u60 60) u103 103) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R (R Z5629 u60 60) u103 103) u124 124),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u49 Z2579 49),Z6498,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z270,Z4151,(R (R Z7451 u16 16) u80 80),Z270⟩,⟨(R u87 Z1191 87),(R (R Z5021 u102 102) u103 103),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2000 u40 40),(R Z5809 u102 102),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2946,Z6680,Z2946,Z2946⟩⟩,⟨⟨Z471,(R (R Z4458 u60 60) u124 124),(R Z7645 u88 88),Z471⟩,⟨Z1394,(R Z5163 u102 102),Z1394,Z1394⟩,⟨Z2253,Z6096,Z2253,Z2253⟩,⟨Z3331,Z6842,Z3331,Z3331⟩⟩,⟨⟨Z593,(R (R (R Z4684 u60 60) u107 107) u124 124),(R Z7767 u64 64),Z593⟩,⟨(R u93 Z1530 93),Z5431,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,(R (R Z6328 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3633,Z6994,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R (R Z7376 u40 40) u64 64),(R u65 Z118 65)⟩,⟨(R u87 Z980 87),(R (R Z4918 u60 60) u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1845,(R (R Z5674 u102 102) u107 107),Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z6552,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z305,Z4195,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z305⟩,⟨Z1278,(R (R Z5054 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2145,Z5886,Z2145,Z2145⟩,⟨(R Z2998 u124 124),Z6753,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z498,(R Z4519 u102 102),(R Z7667 u88 88),Z498⟩,⟨(R (R Z1437 u20 20) u60 60),Z5212,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2303 45),Z6156,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3393,(R Z6860 u40 40),Z3393,Z3393⟩⟩,⟨⟨Z618,Z4744,Z7785,Z618⟩,⟨(R u93 Z1582 93),(R Z5455 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2485 u80 80),Z6362,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3677,(R (R (R Z7074 u16 16) u40 40) u80 80),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,(R (R Z7193 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z745 u16 16),Z4801,(R Z7809 u40 40),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5491 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),Z6426,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4040 u60 60) u124 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u84 Z175 84)⟩,⟨(R u93 Z1076 93),(R (R Z4963 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1865,(R Z5725 u103 103),Z1865,Z1865⟩,⟨Z2769,Z6596,Z2769,Z2769⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4247,(R Z7503 u88 88),(R (R Z377 u16 16) u40 40)⟩,⟨Z1342,Z5117,Z1342,Z1342⟩,⟨Z2180,Z6018,Z2180,Z2180⟩,⟨Z3198,(R (R Z6788 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨Z530,(R (R Z4591 u102 102) u103 103),(R Z7726 u64 64),Z530⟩,⟨(R u93 Z1486 93),Z5256,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),(R Z6262 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3491,(R Z6916 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R (R Z7271 u40 40) u64 64),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4846 u60 60) u124 124),(R Z7836 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1753,Z5601,Z1753,Z1753⟩,⟨(R u113 Z2551 113),(R Z6466 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4096,(R (R Z7438 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1138,(R (R Z4999 u60 60) u124 124),Z1138,Z1138⟩,⟨(R Z1947 u40 40),(R (R (R Z5776 u60 60) u107 107) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u56 Z2853 56),Z6638,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4363,(R Z7605 u40 40),(R u65 Z440 65)⟩,⟨Z1364,Z5141,Z1364,Z1364⟩,⟨Z2209,Z6068,Z2209,Z2209⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z6822 u88 88),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z565,(R (R (R Z4640 u60 60) u103 103) u124 124),Z7749,Z565⟩,⟨(R u29 Z1502 29),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3581,Z6950,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R Z7336 u88 88),(R u1 Z90 1)⟩,⟨Z934,(R (R Z4895 u60 60) u124 124),Z934,Z934⟩,⟨Z1818,(R (R (R Z5640 u60 60) u107 107) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z6512,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z284,(R Z4158 u103 103),(R (R Z7455 u16 16) u80 80),Z284⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R (R Z5026 u60 60) u102 102) u124 124),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R Z5823 u103 103) u107 107),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R Z2970 u60 60),(R Z6698 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z476,Z4475,(R (R Z7651 u64 64) u88 88),Z476⟩,⟨Z1406,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1406,Z1406⟩,⟨Z2279,Z6108,Z2279,Z2279⟩,⟨Z3339,(R Z6848 u40 40),Z3339,Z3339⟩⟩,⟨⟨Z600,Z4704,(R Z7772 u40 40),Z600⟩,⟨(R u93 Z1534 93),Z5436,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6336 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3642,Z7003,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3962 u60 60) u124 124),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z128 65)⟩,⟨(R u84 Z1019 84),Z4925,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1849,(R (R Z5681 u103 103) u107 107),Z1849,Z1849⟩,⟨(R u84 Z2670 84),Z6560,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z324 u23 23),Z4210,(R (R Z7472 u16 16) u80 80),(R Z324 u23 23)⟩,⟨(R u93 Z1292 93),Z5063,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z5964,Z2156,Z2156⟩,⟨(R u63 Z3018 63),Z6759,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z502,(R Z4532 u107 107),(R (R Z7681 u64 64) u88 88),Z502⟩,⟨(R u84 Z1444 84),(R (R Z5219 u60 60) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2314 109),Z6178,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,Z6864,Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4753,(R Z7790 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,Z5459,Z1606,Z1606⟩,⟨(R u49 Z2492 49),Z6376,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3684,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,(R (R Z7198 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z750,Z4808,(R Z7815 u40 40),Z750⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5497 u107 107),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z6438,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4052,(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),(R u84 Z179 84)⟩,⟨Z1095,Z4981,Z1095,Z1095⟩,⟨Z1869,(R Z5730 u103 103),Z1869,Z1869⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6606 u40 40),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z386,Z4320,Z7535,Z386⟩,⟨Z1348,(R (R Z5124 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2185,(R Z6028 u64 64),Z2185,Z2185⟩,⟨Z3206,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z541,(R Z4602 u102 102),Z7736,Z541⟩,⟨(R u93 Z1490 93),(R Z5262 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),Z6282,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3498,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R (R Z7296 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z904 u20 20),(R (R Z4856 u60 60) u124 124),(R Z7851 u64 64),(R Z904 u20 20)⟩,⟨Z1762,(R Z5609 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2555 113),(R Z6474 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,(R (R Z4111 u60 60) u124 124),(R (R (R Z7443 u16 16) u64 64) u80 80),Z244⟩,⟨(R Z1142 u88 88),(R Z5004 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1989,(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),Z1989,Z1989⟩,⟨(R u49 Z2895 49),Z6648,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4431,(R (R Z7611 u40 40) u64 64),(R u65 Z452 65)⟩,⟨Z1376,Z5146,Z1376,Z1376⟩,⟨Z2215,Z6078,Z2215,Z2215⟩,⟨Z3318,(R Z6826 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z573,Z4656,Z7754,Z573⟩,⟨(R u29 Z1506 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2393 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3591,(R Z6970 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,Z7351,(R u1 Z100 1)⟩,⟨(R (R Z959 u20 20) u23 23),Z4908,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1826,(R Z5654 u102 102),Z1826,Z1826⟩,⟨(R u113 Z2603 113),(R Z6532 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z294,Z4164,(R (R Z7459 u16 16) u80 80),Z294⟩,⟨(R u87 Z1200 87),(R Z5034 u103 103),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2083,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2083,Z2083⟩,⟨Z2989,(R Z6712 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z486,(R Z4492 u107 107),(R Z7655 u88 88),Z486⟩,⟨Z1410,(R Z5178 u107 107),Z1410,Z1410⟩,⟨(R (R Z2289 u107 107) u124 124),Z6118,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3355,Z6852,Z3355,Z3355⟩⟩,⟨⟨Z607,Z4733,Z7776,Z607⟩,⟨(R u29 Z1554 29),Z5443,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2467,(R (R Z6342 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3649,(R Z7011 u40 40),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,Z3990,(R (R (R Z7403 u16 16) u40 40) u80 80),Z141⟩,⟨(R u84 Z1029 84),(R Z4929 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1853,(R Z5693 u107 107),Z1853,Z1853⟩,⟨(R u113 Z2713 113),(R Z6568 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z331,(R Z4219 u102 102),(R (R Z7477 u16 16) u80 80),Z331⟩,⟨Z1307,(R Z5067 u107 107),Z1307,Z1307⟩,⟨Z2164,Z5978,Z2164,Z2164⟩,⟨(R (R Z3049 u107 107) u124 124),Z6770,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z506,(R (R Z4543 u60 60) u124 124),(R Z7689 u40 40),Z506⟩,⟨Z1451,(R Z5238 u102 102),Z1451,Z1451⟩,⟨(R u109 Z2318 109),Z6194,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3452,Z6869,Z3452,Z3452⟩⟩,⟨⟨(R Z692 u16 16),(R Z4759 u102 102),Z7794,(R Z692 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5470 u60 60) u124 124),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z6390,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3712,(R Z7129 u40 40),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R (R Z7173 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z714,Z4769,(R Z7801 u40 40),Z714⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5478 u60 60) u102 102) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z6410,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z163,(R Z4015 u102 102),(R (R (R Z7411 u16 16) u80 80) u88 88),Z163⟩,⟨(R (R u84 Z1037 84) u88 88),Z4953,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1858,(R (R Z5714 u60 60) u124 124),Z1858,Z1858⟩,⟨Z2734,Z6578,Z2734,Z2734⟩⟩,⟨⟨(R Z348 u103 103),(R Z4231 u107 107),(R (R Z7484 u16 16) u80 80),(R Z348 u103 103)⟩,⟨Z1327,Z5090,Z1327,Z1327⟩,⟨Z2172,Z5994,Z2172,Z2172⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z511,(R Z4556 u102 102),(R Z7704 u64 64),Z511⟩,⟨(R u29 Z1471 29),Z5245,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),(R Z6232 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3460,(R Z6877 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R (R Z7237 u64 64) u88 88),(R u1 Z36 1)⟩,⟨(R Z774 u80 80),(R Z4829 u102 102),(R Z7822 u64 64),(R Z774 u80 80)⟩,⟨Z1723,(R Z5590 u103 103),Z1723,Z1723⟩,⟨(R u49 Z2528 49),(R Z6448 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z185,Z4074,(R (R (R Z7431 u16 16) u80 80) u88 88),Z185⟩,⟨Z1107,Z4989,Z1107,Z1107⟩,⟨Z1894,(R Z5741 u107 107),Z1894,Z1894⟩,⟨(R u63 (R u56 Z2789 56) 63),(R Z6618 u40 40),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4340 u103 103),(R (R Z7570 u40 40) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1355,Z5131,Z1355,Z1355⟩,⟨Z2197,(R (R Z6044 u16 16) u80 80),Z2197,Z2197⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6809,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z555,(R Z4614 u102 102),(R Z7742 u40 40),Z555⟩,⟨(R u93 Z1495 93),Z5270,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3531,(R (R Z6939 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R (R Z7302 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u84 Z920 84),(R (R (R Z4873 u60 60) u102 102) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1788,(R Z5623 u102 102),Z1788,Z1788⟩,⟨(R u49 Z2576 49),(R Z6484 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z263,Z4132,(R (R Z7448 u16 16) u80 80),Z263⟩,⟨(R Z1147 u88 88),Z5014,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1996,(R (R (R (R Z5804 u60 60) u102 102) u107 107) u124 124),Z1996,Z1996⟩,⟨(R u113 Z2934 113),Z6668,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z465,Z4444,(R (R Z7642 u64 64) u88 88),Z465⟩,⟨Z1389,(R (R Z5159 u102 102) u107 107),Z1389,Z1389⟩,⟨Z2247,Z6090,Z2247,Z2247⟩,⟨Z3325,Z6839,Z3325,Z3325⟩⟩,⟨⟨Z581,Z4668,Z7760,Z581⟩,⟨(R u93 Z1527 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6322 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3619,(R Z6980 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R Z7371 u40 40),(R u65 Z115 65)⟩,⟨(R u84 Z970 84),(R Z4913 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1834,Z5661,Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z6542,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4180 u60 60) u124 124),(R (R (R Z7464 u16 16) u40 40) u80 80),(R Z299 u102 102)⟩,⟨(R (R Z1222 u20 20) u23 23),(R Z5045 u107 107),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨(R Z2133 u107 107),(R (R (R Z5854 u60 60) u107 107) u124 124),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R Z2994 u124 124),(R (R Z6749 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z495,(R (R Z4503 u60 60) u124 124),(R (R Z7664 u40 40) u88 88),Z495⟩,⟨Z1416,Z5209,Z1416,Z1416⟩,⟨(R u45 Z2297 45),(R Z6138 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3375,(R Z6857 u40 40),Z3375,Z3375⟩⟩,⟨⟨Z615,Z4741,(R Z7781 u64 64),Z615⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5449,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2478,Z6350,Z2478,Z2478⟩,⟨Z3672,(R Z7021 u64 64),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u65 Z23 65)⟩,⟨(R Z721 u80 80),(R Z4775 u102 102),(R Z7805 u40 40),(R Z721 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5485 u60 60) u103 103) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),(R Z6418 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z167 u20 20),(R Z4028 u107 107),(R (R (R Z7415 u16 16) u40 40) u80 80),(R Z167 u20 20)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4958 u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1862,(R Z5720 u102 102),Z1862,Z1862⟩,⟨(R u56 Z2750 56),Z6588,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z359,(R (R Z4243 u60 60) u124 124),(R (R (R Z7488 u16 16) u64 64) u80 80),Z359⟩,⟨Z1335,(R (R Z5099 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2177,Z6004,Z2177,Z2177⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z6785 u16 16) u40 40) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z522,(R (R Z4580 u60 60) u124 124),(R Z7708 u40 40),Z522⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5252 u107 107),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2328 109),Z6252,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3467,(R Z6900 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3769,(R Z7266 u40 40),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4836,Z7828,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1736,Z5596,Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R Z6460 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4086 u102 102),(R (R Z7435 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1119,(R Z4994 u103 103),Z1119,Z1119⟩,⟨Z1943,(R (R (R Z5758 u60 60) u102 102) u124 124),Z1943,Z1943⟩,⟨(R u56 Z2841 56),(R (R Z6628 u40 40) u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4358 u60 60) u124 124),(R Z7597 u40 40),(R u1 Z408 1)⟩,⟨Z1359,Z5136,Z1359,Z1359⟩,⟨Z2204,Z6058,Z2204,Z2204⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z6819 u88 88),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z562 u107 107),(R (R Z4628 u103 103) u107 107),(R Z7746 u40 40),(R Z562 u107 107)⟩,⟨(R u93 Z1499 93),(R (R Z5277 u102 102) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3564,(R (R Z6944 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z87,Z3866,Z7323,Z87⟩,⟨(R u84 Z924 84),(R (R Z4886 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1814 u103 103),(R Z5632 u107 107),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),Z6500,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z275,(R Z4154 u102 102),(R (R (R Z7452 u16 16) u64 64) u80 80),Z275⟩,⟨(R u87 Z1193 87),(R Z5022 u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2001 u40 40),(R (R (R Z5814 u60 60) u102 102) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2952,Z6690,Z2952,Z2952⟩⟩,⟨⟨Z472,(R (R Z4459 u60 60) u124 124),(R Z7646 u88 88),Z472⟩,⟨Z1395,(R Z5165 u103 103),Z1395,Z1395⟩,⟨Z2255,(R Z6098 u64 64),Z2255,Z2255⟩,⟨Z3333,Z6843,Z3333,Z3333⟩⟩,⟨⟨Z594,(R (R Z4699 u60 60) u124 124),(R Z7769 u40 40),Z594⟩,⟨(R u93 Z1531 93),Z5432,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6330 u16 16) u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3637,Z6995,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3898,Z7380,(R u65 Z125 65)⟩,⟨(R u87 Z981 87),Z4919,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1846,(R Z5675 u102 102),Z1846,Z1846⟩,⟨Z2628,Z6554,Z2628,Z2628⟩⟩,⟨⟨Z309,Z4203,(R (R Z7468 u16 16) u80 80),Z309⟩,⟨(R u93 Z1281 93),Z5058,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,(R (R Z5894 u16 16) u80 80),Z2150,Z2150⟩,⟨Z2999,Z6755,Z2999,Z2999⟩⟩,⟨⟨Z499,(R Z4520 u102 102),(R Z7671 u88 88),Z499⟩,⟨Z1440,(R Z5213 u102 102),Z1440,Z1440⟩,⟨(R u45 Z2306 45),(R (R Z6173 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3395,(R Z6861 u40 40),Z3395,Z3395⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4748 u60 60) u124 124),(R Z7786 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 (R u87 Z1590 87) 93),(R Z5456 u103 103),(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R Z2486 u80 80),Z6366,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3679,(R (R Z7075 u16 16) u80 80),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R (R (R Z7194 u16 16) u40 40) u80 80),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),Z4802,(R (R Z7811 u40 40) u64 64),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5492,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6428,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z176,Z4043,(R (R (R Z7423 u16 16) u80 80) u88 88),Z176⟩,⟨(R u93 Z1077 93),Z4964,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1866,(R (R Z5726 u103 103) u107 107),Z1866,Z1866⟩,⟨Z2778,(R Z6600 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4248,(R Z7509 u88 88),(R (R Z379 u16 16) u40 40)⟩,⟨Z1343,(R Z5119 u103 103),Z1343,Z1343⟩,⟨Z2182,Z6020,Z2182,Z2182⟩,⟨Z3199,(R (R Z6789 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨Z531,(R (R Z4592 u102 102) u103 103),(R Z7733 u40 40),Z531⟩,⟨(R u93 Z1487 93),(R Z5259 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2332 45),(R Z6264 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3493,Z6925,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R Z7286 u64 64),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4847,(R Z7839 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1759 u102 102),(R Z5602 u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2552 113),(R Z6468 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4100 u107 107),(R (R Z7439 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1139,Z5000,Z1139,Z1139⟩,⟨(R Z1948 u40 40),(R (R Z5780 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z6640,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4364,(R Z7607 u40 40),(R u65 Z441 65)⟩,⟨Z1368,(R Z5142 u107 107),Z1368,Z1368⟩,⟨Z2210,(R Z6070 u40 40),Z2210,Z2210⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z6823 u88 88),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z567,(R Z4643 u103 103),Z7750,Z567⟩,⟨(R u29 Z1503 29),(R Z5283 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2384 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3582,Z6956,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R Z7340 u88 88),(R u1 Z91 1)⟩,⟨Z936,(R (R Z4901 u60 60) u124 124),Z936,Z936⟩,⟨Z1820,(R Z5641 u107 107),Z1820,Z1820⟩,⟨(R u49 Z2590 49),Z6516,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z285,(R Z4159 u103 103),(R (R Z7456 u16 16) u80 80),Z285⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5027 u102 102),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R (R Z5825 u60 60) u103 103) u107 107) u124 124),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R Z2972 u60 60),Z6704,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z477,(R Z4479 u102 102),(R (R Z7652 u40 40) u88 88),Z477⟩,⟨Z1407,(R Z5172 u107 107),Z1407,Z1407⟩,⟨Z2281,(R (R Z6109 u16 16) u80 80),Z2281,Z2281⟩,⟨Z3341,Z6849,Z3341,Z3341⟩⟩,⟨⟨Z601,(R (R Z4722 u60 60) u124 124),(R Z7773 u40 40),Z601⟩,⟨(R u93 Z1535 93),(R Z5437 u107 107),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6338 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3644,Z7004,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3963 u60 60) u124 124),(R (R Z7400 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u84 Z1023 84),Z4926,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1850,(R Z5682 u103 103),Z1850,Z1850⟩,⟨(R (R Z2675 u120 120) u124 124),Z6562,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z325 u23 23),Z4211,(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z325 u23 23)⟩,⟨(R u93 Z1293 93),(R Z5064 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2157,(R (R Z5970 u16 16) u80 80),Z2157,Z2157⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R Z6764 u16 16) u80 80),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z503,Z4534,(R (R Z7684 u64 64) u88 88),Z503⟩,⟨Z1445,Z5220,Z1445,Z1445⟩,⟨(R u109 Z2315 109),Z6182,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3424,Z6865,Z3424,Z3424⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4755,Z7791,(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1627 u16 16),(R (R Z5461 u60 60) u124 124),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2496 49),Z6378,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3707,(R Z7094 u64 64),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,(R (R Z7199 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z768,(R (R Z4810 u60 60) u124 124),(R (R Z7816 u40 40) u64 64),Z768⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5500 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6440,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4061,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u84 Z181 84)⟩,⟨Z1098,(R Z4982 u102 102),Z1098,Z1098⟩,⟨Z1870,(R (R Z5735 u60 60) u124 124),Z1870,Z1870⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z6608 u40 40),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z392,Z4321,Z7536,Z392⟩,⟨Z1349,Z5125,Z1349,Z1349⟩,⟨Z2186,Z6030,Z2186,Z2186⟩,⟨Z3207,Z6793,Z3207,Z3207⟩⟩,⟨⟨Z543,(R Z4603 u102 102),Z7737,Z543⟩,⟨(R u93 Z1491 93),Z5263,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z6288,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3500,(R (R Z6935 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R (R Z7298 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z905 u20 20),(R Z4859 u102 102),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1763 u102 102),Z5610,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2556 113),(R Z6476 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,(R (R Z4112 u60 60) u124 124),(R (R Z7444 u16 16) u80 80),Z247⟩,⟨(R Z1143 u88 88),Z5005,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1990,(R (R Z5794 u102 102) u103 103),Z1990,Z1990⟩,⟨(R u113 Z2921 113),(R Z6652 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z455,(R Z4434 u102 102),(R Z7626 u64 64),Z455⟩,⟨Z1380,Z5150,Z1380,Z1380⟩,⟨Z2242,Z6082,Z2242,Z2242⟩,⟨Z3319,(R Z6827 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z574,(R (R Z4662 u60 60) u124 124),Z7755,Z574⟩,⟨(R u29 Z1507 29),Z5296,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R Z6317 u16 16) u40 40) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3613,(R Z6973 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3879,(R Z7354 u40 40),(R u1 Z101 1)⟩,⟨(R Z960 u20 20),Z4909,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1827,(R Z5655 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2604 113),Z6534,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4167 u107 107),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z295 u102 102)⟩,⟨Z1215,(R (R Z5039 u60 60) u124 124),Z1215,Z1215⟩,⟨(R u45 Z2084 45),(R (R (R Z5840 u60 60) u107 107) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2990,(R (R Z6716 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z488,Z4495,(R (R Z7659 u64 64) u88 88),Z488⟩,⟨Z1411,(R (R (R Z5180 u60 60) u107 107) u124 124),Z1411,Z1411⟩,⟨(R Z2290 u107 107),(R Z6122 u88 88),(R Z2290 u107 107),(R Z2290 u107 107)⟩,⟨Z3357,Z6853,Z3357,Z3357⟩⟩,⟨⟨Z611,Z4736,Z7777,Z611⟩,⟨(R u29 Z1556 29),(R Z5445 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2469,(R (R Z6344 u16 16) u80 80),Z2469,Z2469⟩,⟨Z3651,(R Z7012 u40 40),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z146,Z3991,(R (R Z7406 u16 16) u80 80),Z146⟩,⟨(R u84 Z1030 84),(R Z4931 u107 107),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1854,(R (R (R Z5695 u60 60) u107 107) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2714 113),(R Z6570 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4220 u102 102),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u87 Z332 87)⟩,⟨Z1310,Z5068,Z1310,Z1310⟩,⟨Z2165,Z5980,Z2165,Z2165⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),Z6772,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z507,(R (R Z4544 u60 60) u124 124),Z7692,Z507⟩,⟨(R u84 Z1453 84),(R Z5239 u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2319 109),Z6198,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3454,Z6870,Z3454,Z3454⟩⟩,⟨⟨(R Z693 u16 16),(R Z4760 u103 103),(R Z7797 u40 40),(R Z693 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5473 u102 102) u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z6392,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3716,(R Z7145 u40 40),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36994 ok36994)
