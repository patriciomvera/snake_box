import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s32003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 7674737348549831868472) (lf 57349)) (node (lf 319525) (lf 774702704428941336) (lf 319525) (lf 319525)) (node (lf 47834058006599) (lf 1080962874132250676) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927751) (lf 6051207670890045292552) (lf 7449927751) (lf 7449927751))) (node (node (lf 1122313) (lf 900827138058944536) (lf 9076870068527682142312) (lf 1122313)) (node (lf 1071961176664260750) (lf 8265105198911463276568) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939107644646129676) (lf 9298167925027583557696) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131957436268774) (lf 9076861010750892507148) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14161207443) (lf 1008901984982138926) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 6715398563727063498796) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839052823) (lf 1130534357481406472) (lf 5839052823) (lf 5839052823)) (node (lf 135805995245751) (lf 8781695096670051434518) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 101715094462613) (lf 1135017070347386952) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074925) (lf 7527091332868290822190) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 1130511269750145062) (lf 6510338135) (lf 6510338135)) (node (lf 3293453) (lf 7674593222366639472676) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597575) (lf 3318163) (lf 7674737355146901635140) (lf 1597575)) (node (lf 860169) (lf 6715425574329711493144) (lf 860169) (lf 860169)) (node (lf 4899528773) (lf 7527172402059630149686) (lf 4899528773) (lf 4899528773)) (node (lf 925801) (lf 7674584199774221926408) (lf 925801) (lf 925801))) (node (node (lf 1155085) (lf 900806791725080606) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 9297933719155262193694) (lf 12282405043) (lf 12282405043)) (node (lf 61028197523471) (lf 8855401035659521736776) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584161873) (lf 9076536752677232869390) (lf 7584161873) (lf 7584161873))) (node (node (lf 1237015) (lf 1080962877555081268) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 9297969755648862617644) (lf 3825655861) (lf 3825655861)) (node (lf 712789) (lf 137998239006734) (lf 712789) (lf 712789)) (node (lf 860217) (lf 1107975676205760544) (lf 860217) (lf 860217))) (node (node (lf 14765490316) (lf 117653516173379) (lf 14765490316) (lf 14765490316)) (node (lf 4362592287) (lf 7896107279136445759534) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600452128) (lf 1107986671322202139) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522847) (lf 7674728330355460833316) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3309935) (lf 1153052359644790852) (lf 4630814725)) (node (lf 3020201997) (lf 8264961083723387158552) (lf 3020201997) (lf 3020201997)) (node (lf 5436416009) (lf 1080963973643927606) (lf 5436416009) (lf 5436416009)) (node (lf 1941613) (lf 7305793433487435923464) (lf 1941613) (lf 1941613))) (node (node (lf 13758472325) (lf 1134993975838007326) (lf 13758472325) (lf 13758472325)) (node (lf 134702591025331) (lf 8264961087021922041886) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396644407632502292552) (lf 8855446073854818779212) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1153054011731804368) (lf 7305649324896429572116) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 118207768879239) (lf 918839882200670272) (lf 118207768879239) (lf 118207768879239)) (node (lf 532537) (lf 7896107278036934131756) (lf 532537) (lf 532537)) (node (lf 598041) (lf 1130533258775068692) (lf 598041) (lf 598041)) (node (lf 9335178535360133824700) (lf 1098986069003108384) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1297071879269629976) (lf 1008923970718318659) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 4362543137) (lf 1008901980485746734) (lf 4362543137) (lf 4362543137)) (node (lf 1925351) (lf 1130537660177088582) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 8707908128071660404772) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543626759) (lf 3359103) (lf 1153056757825585222) (lf 1543626759)) (node (lf 3154468879) (lf 8855337958876459368472) (lf 3154468879) (lf 3154468879)) (node (lf 1044949476249731208) (lf 8265060184905422045248) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9298240007368016167116) (lf 8707908112678497615880) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9597722761) (lf 107213927120940) (lf 9597722761) (lf 9597722761)) (node (lf 9002857884217955877012) (lf 918821191039942686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 1135030259721961556) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 7231862349700968775702) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 18143619768341) (lf 918844280247222339) (lf 18143619768341) (lf 18143619768341)) (node (lf 11584834534455200006170) (lf 1135001672419541036) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056395) (lf 138004682096672) (lf 2056395) (lf 2056395)) (node (lf 3162371) (lf 1071984262045827104) (lf 3162371) (lf 3162371))) (node (node (lf 810742502000967812) (lf 7084261376612771282968) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663171) (lf 7896071253637961613364) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1130534364192292972) (lf 7852564517) (lf 7852564517)) (node (lf 3178821) (lf 7305793449980110340134) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3211601) (lf 9002947957855609290808) (lf 155659)) (node (lf 319497) (lf 9297933715856727310360) (lf 319497) (lf 319497)) (node (lf 98531217821732469624815622) (lf 1135006070466052148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 9002686722688942260232) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490004103) (lf 83568521404440) (lf 1153056760107286632) (lf 13490004103)) (node (lf 7583686701) (lf 9298167903037351002136) (lf 7583686701) (lf 7583686701)) (node (lf 121510062301381) (lf 8265060189303468556360) (lf 121510062301381) (lf 121510062301381)) (node (lf 131957436235950) (lf 738668406630514702) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10182981044251920580612) (lf 819754099167117364) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 100617327796375) (lf 783720898799976492) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 1130481581190922252) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928128694) (lf 9076861016248450646038) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 84122707067016) (lf 112163272949836) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559213) (lf 8855256906177794457646) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 1130533259983028262) (lf 6376054863) (lf 6376054863)) (node (lf 3326223) (lf 9002758795676143108132) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3514795) (lf 9002902928456405270596) (lf 1335443)) (node (lf 3154485291) (lf 810731501045317656) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 8265042165009354391606) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992019110461640) (lf 1153011673687425032) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1155211) (lf 86866653634590) (lf 1155211) (lf 1155211)) (node (lf 16308953267) (lf 783713201815928862) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644899552838074382) (lf 9298239987019668127816) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192107217) (lf 8560181040999756775438) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47830836387863) (lf 900819985864613942) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558553) (lf 8855256905078282829868) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510272537) (lf 1130511268139532302) (lf 6510272537) (lf 6510272537)) (node (lf 2056427) (lf 1062940778772611104) (lf 2056427) (lf 2056427))) (node (node (lf 86441664369572614550798358) (lf 131954482479182) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516151) (lf 918829986730311726) (lf 516151) (lf 516151)) (node (lf 140752589668572) (lf 1130517868833275972) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162407) (lf 8560181053094384680996) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 9002947965552190685254) (lf 13221568645)) (node (lf 90673421238057828838834188) (lf 7527136356769936703512) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107132035271) (lf 8855446061760190873654) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930605) (lf 8781532959386884407304) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43433863667727) (lf 819749701120606252) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916265447573) (lf 864777995511398430) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078755400) (lf 123151745450062) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16577896691) (lf 8707908119275567382548) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 105558753960000) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974297) (lf 918828887218683948) (lf 101717107974297) (lf 101717107974297)) (node (lf 761883) (lf 1130533258909286422) (lf 761883) (lf 761883)) (node (lf 210014103650366) (lf 1044943972181000224) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 319523) (lf 1135024762163740739) (lf 319523) (lf 319523)) (node (lf 106115624304824) (lf 8855401021365870575662) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 1130533262801600592) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 1153049058962374692) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3473791) (lf 1153049061915164752) (lf 4765048839)) (node (lf 61026049810471) (lf 8265060162915189489688) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 963875879145553984) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 9076861008551869251592) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9530605704) (lf 1008913530458210348) (lf 9530605704) (lf 9530605704)) (node (lf 65424767508503) (lf 1008893184392675358) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134419) (lf 9298239994716249522262) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980596) (lf 8707601875600417259542) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31338296188951) (lf 109956800512067) (lf 31338296188951) (lf 31338296188951)) (node (lf 2056381) (lf 8855446056262632734764) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 17181925408) (lf 6510321741) (lf 6510321741)) (node (lf 3260675) (lf 1071986461069115424) (lf 3260675) (lf 3260675))) (node (node (lf 8412526040113556504708) (lf 711652309645639704) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412128261) (lf 900818887158333492) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241477) (lf 1130537662861443182) (lf 15638241477) (lf 15638241477)) (node (lf 3293509) (lf 1153035864956862502) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 9076843020541638803512) (lf 1106053)) (node (lf 7046750217) (lf 7379481339386699038744) (lf 7046750217) (lf 7046750217)) (node (lf 127008023044231) (lf 8855446060660679245876) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577847527) (lf 882780298318970888) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490135177) (lf 1008913529116033048) (lf 1153055660864077932) (lf 13490135177)) (node (lf 532525) (lf 7084324430306089467934) (lf 532525) (lf 532525)) (node (lf 8707854109071898132676) (lf 963880277192065096) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856946257) (lf 6789140487533087719438) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268876947) (lf 900818886352986164) (lf 10268876947) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 9297942734051098345516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 1130504670935449612) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974965) (lf 828752495148040224) (lf 974965) (lf 974965))) (node (node (lf 253979) (lf 1008918473160097859) (lf 253979) (lf 253979)) (node (lf 1548469) (lf 864786791604420654) (lf 1548469) (lf 1548469)) (node (lf 6375989279) (lf 140754334040102) (lf 6375989279) (lf 6375989279)) (node (lf 3211543) (lf 7305739405685070168100) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 3309923) (lf 9002947964452679057476) (lf 872488965)) (node (lf 11745452171) (lf 8855247886883911794712) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 7896125297933001785398) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957033582792) (lf 8707610875103090622472) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13758472331) (lf 963857187447791646) (lf 13758472331) (lf 13758472331)) (node (lf 64324987297813) (lf 7084360459103108497438) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434573) (lf 1135019264605536332) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347177) (lf 675621310113693716) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 84023517438318590189256710) (lf 1008906378532012067) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825655833) (lf 864785692092792876) (lf 3825655833) (lf 3825655833)) (node (lf 6510256201) (lf 1130534357884059662) (lf 6510256201) (lf 6510256201)) (node (lf 1711436585662906428) (lf 1071957873766367264) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 122056462221454) (lf 117660831105108) (lf 122056462221454) (lf 122056462221454)) (node (lf 12953575607) (lf 8855355985369596788782) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 1130537660042870852) (lf 843877) (lf 843877)) (node (lf 3326247) (lf 9076689887159191650340) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 8781695123058330501190) (lf 11074183301)) (node (lf 130303739076749) (lf 8265006119719660945432) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 900825483825446976) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104396091627) (lf 8560181037701221892104) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671480971) (lf 878307491996762156) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025301) (lf 7527172388865490616350) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353741) (lf 1135024762163740750) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577880243) (lf 738672804677025814) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145159) (lf 963877535526600768) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532897460) (lf 8855355984270085161004) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810643) (lf 137999715434528) (lf 1810643) (lf 1810643)) (node (lf 141304224555201) (lf 140750776483872) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1400995) (lf 1135030259721961539) (lf 1400995) (lf 1400995)) (node (lf 140750441922744) (lf 7084369478396991160372) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990819) (lf 1130538760359821392) (lf 1990819) (lf 1990819)) (node (lf 3440955) (lf 9076870031144286797860) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355786375) (lf 878288798956634136) (lf 1153051260938453072) (lf 13355786375)) (node (lf 131403384971431) (lf 963853888912998424) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 963875879145603136) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584210991) (lf 1153056753664835592) (lf 7584210991) (lf 7584210991))) (node (node (lf 13959790728) (lf 1135001675037114412) (lf 13959790728) (lf 13959790728)) (node (lf 93696104730989123407855654) (lf 1080950779504394270) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 46734814781461) (lf 1130493675550572552) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554908639412) (lf 8707610882799672016918) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 18143619751945) (lf 963880284506996808) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466539) (lf 7379508373079091216430) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 1130517866685792292) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 1108016358136594464) (lf 3547567) (lf 3547567))) (node (node (lf 100617059360903) (lf 9297870665461944008728) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 9298059832039456702516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 140754334679156) (lf 15906676901) (lf 15906676901)) (node (lf 3227975) (lf 1153051258119880742) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1153052358839484472) (lf 1597573)) (node (lf 3825508361) (lf 7895990173451506008088) (lf 3825508361) (lf 3825508361)) (node (lf 8486466154191170060422) (lf 864791189650931766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 1071931485487104008) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 878296495940796446) (lf 11476770955) (lf 11476770955)) (node (lf 1369155863667130412) (lf 774706002963824670) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 8707854109071898083468) (lf 1008916274136907848) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211025) (lf 8560027918612425900046) (lf 7584211025) (lf 7584211025))) (node (node (lf 12147957909) (lf 107214463991860) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651826838) (lf 810742496564248620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 1130534357749841932) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974905) (lf 1044925280483049504) (lf 974905) (lf 974905))) (node (node (lf 14832279693) (lf 1135019264605519939) (lf 14832279693) (lf 14832279693)) (node (lf 2072765) (lf 9298023799943902789678) (lf 2072765) (lf 2072765)) (node (lf 14967038111) (lf 1130531062167699512) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 8781478931584518651940) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3309933) (lf 1153049061109858372) (lf 2483134469)) (node (lf 3020251173) (lf 7527091320773662916632) (lf 3020251173) (lf 3020251173)) (node (lf 7047028805) (lf 1008906378532208694) (lf 7047028805) (lf 7047028805)) (node (lf 15906726091) (lf 7231952413996934955016) (lf 15906726091) (lf 15906726091))) (node (node (lf 1417357) (lf 1008913529518686238) (lf 1417357) (lf 1417357)) (node (lf 93091568007182266614972436) (lf 8264952079822667284510) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53331750395977) (lf 1135019264605585484) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445818464107210014928) (lf 1098959680723746836) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118207768879251) (lf 1080963977066709046) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639449) (lf 9298023798844391161900) (lf 3825639449) (lf 3825639449)) (node (lf 696345) (lf 1130494775867523092) (lf 696345) (lf 696345)) (node (lf 141304224719037) (lf 891820483057057824) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 35736342749209) (lf 138549404860500) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819292319) (lf 1008901980485697582) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 1130517868967493702) (lf 1925349) (lf 1925349)) (node (lf 3309873) (lf 8781587017975575740452) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 9076861042636729712710) (lf 1006706695)) (node (lf 1062952877763674252) (lf 900803493592891416) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 936859236700815496) (lf 8855337980866691924032) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104396091597) (lf 1153030365385375752) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11745353871) (lf 918841537910636588) (lf 11745353871) (lf 11745353871)) (node (lf 6936804533563976614036) (lf 8265042151815214858270) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 1008923970718318676) (lf 15101206729) (lf 15101206729)) (node (lf 8389566579) (lf 1071939182068498454) (lf 8389566579) (lf 8389566579))) (node (node (lf 7896026202252887867526) (lf 1080969471201927232) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565532881048) (lf 1135001672419491884) (lf 105565532881048) (lf 105565532881048)) (node (lf 1827019) (lf 138002668584992) (lf 1827019) (lf 1827019)) (node (lf 141304157438144) (lf 1098992666072973344) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 29140078338053) (lf 6346391613663047041048) (lf 29140078338053) (lf 29140078338053)) (node (lf 614467) (lf 7379562419573154644020) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1130537662458789992) (lf 7047258181) (lf 7047258181)) (node (lf 3408193) (lf 8560118003799113007142) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 819744752580083736) (lf 8781713156148537688168) (lf 11208417415)) (node (lf 131404458745999) (lf 963853888913047576) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114947140) (lf 8265105220901695832128) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449731119) (lf 7674584201973245181964) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 819750800632234030) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 8855446048566051340318) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 1130512367248523272) (lf 64327135043605) (lf 64327135043605)) (node (lf 974935) (lf 8707691947592964833302) (lf 974935) (lf 974935))) (node (node (lf 2214797321) (lf 1080973872671359048) (lf 2214797321) (lf 2214797321)) (node (lf 1548349) (lf 8264952088618760306734) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 1130537657895387172) (lf 16980353229) (lf 16980353229)) (node (lf 3178765) (lf 140753998102560) (lf 3178765) (lf 3178765))) (node (node (lf 1035927981531652258) (lf 7084324427007554584600) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412634141899923931268) (lf 9298077846437966217268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 8559928836122088685576) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 7305793459875714990136) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90117) (lf 3408207) (lf 8560181064089500958776) (lf 90117)) (node (lf 2617548809) (lf 7895981166252251250712) (lf 2617548809) (lf 2617548809)) (node (lf 98531217821735768226848834) (lf 963869282075836468) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798663) (lf 6789077433839769534472) (lf 7986798663) (lf 7986798663))) (node (node (lf 4899151881) (lf 918817891968114712) (lf 1153052362060709992) (lf 4899151881)) (node (lf 1071961176664227982) (lf 8855401009271242670104) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114897932) (lf 9298239982621621616704) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080995317913796782) (lf 6051198666989325418510) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 945853788350218387) (lf 1008901980485607470) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101717107859607) (lf 7084333445201925619756) (lf 101717107859607) (lf 101717107859607)) (node (lf 7986667543) (lf 1130537656016338952) (lf 7986667543) (lf 7986667543)) (node (lf 135805189939383) (lf 9003056025554968707094) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 101715094462601) (lf 112155421147203) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107765) (lf 819750794927980590) (lf 8389107765) (lf 8389107765)) (node (lf 6510338127) (lf 1130512369261789222) (lf 6510338127) (lf 6510338127)) (node (lf 3162383) (lf 8560036937906308562980) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3375457) (lf 8560181070686570725444) (lf 1204363)) (node (lf 7046897673) (lf 7084360455804573614104) (lf 7046897673) (lf 7046897673)) (node (lf 57729259987013) (lf 900819986267308086) (lf 57729259987013) (lf 57729259987013)) (node (lf 860233) (lf 8707601867903835865096) (lf 860233) (lf 860233))) (node (node (lf 1206988890263601156) (lf 900827138461597726) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12148170899) (lf 7084333437505344225310) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465414) (lf 9298122893429356281928) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510992464) (lf 1153011674090078222) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 17044108140563) (lf 1135006073083625524) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339772813337) (lf 7379517379178834346028) (lf 31339772813337) (lf 31339772813337)) (node (lf 5839167513) (lf 1130493675953225742) (lf 5839167513) (lf 5839167513)) (node (lf 1693418338862825528) (lf 140748494503968) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 120958896734348) (lf 117660831105102) (lf 120958896734348) (lf 120958896734348)) (node (lf 532543) (lf 8265042160611307880494) (lf 532543) (lf 532543)) (node (lf 141302345490641) (lf 1130538758749208632) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178785) (lf 8560172045895129923620) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 1153055658179723332) (lf 9463472261)) (node (lf 7315234853) (lf 8855256894083166552088) (lf 7315234853) (lf 7315234853)) (node (lf 7047028745) (lf 8265105215404137693238) (lf 7047028745) (lf 7047028745)) (node (lf 68726792478797) (lf 7674728314962298044424) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13758734477) (lf 1135014319085289502) (lf 13758734477) (lf 13758734477)) (node (lf 99517816152213) (lf 8855256897381701435422) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716465226540220488) (lf 9298167931624653324364) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1153054011597586640) (lf 7674584206371291693076) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 118209782161559) (lf 918841539252813888) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543129) (lf 8265042159511796252716) (lf 4362543129) (lf 4362543129)) (node (lf 12691792315561036808216) (lf 1130534358286712852) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 210014640652382) (lf 1107993268392067104) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1297089471455674392) (lf 1008923977362178134) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 11806208975238779568160) (lf 1080959575597416494) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990887) (lf 1130538759688732742) (lf 1990887) (lf 1990887)) (node (lf 3473717) (lf 8781695104366632828964) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 8707908152260916215888) (lf 2617368583)) (node (lf 3154436111) (lf 9298059816646293913624) (lf 3154436111) (lf 3154436111)) (node (lf 5302231115) (lf 8855355995265201438784) (lf 5302231115) (lf 5302231115)) (node (lf 9298240007368016167084) (lf 8781695088973470040072) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14026924173) (lf 963864889196724268) (lf 14026924173) (lf 14026924173)) (node (lf 9002857885867424645268) (lf 8265060166213724373022) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 1135039055815114836) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576181) (lf 7305649325995941199894) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13745439023113) (lf 918844288233209928) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 8265105209906579554348) (lf 1564861) (lf 1564861)) (node (lf 1126021967398977738) (lf 138005084799008) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3187075) (lf 1099005860212703264) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682631049378) (lf 7379409281792660979736) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1728707) (lf 8265006135112823734324) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1130537662727225452) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 7674728331454972461094) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3244369) (lf 1153035866164822072) (lf 286731)) (node (lf 860199) (lf 6641611576436974796824) (lf 860199) (lf 860199)) (node (lf 98531217821735768159698950) (lf 8265105214304626065460) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 738665108095631368) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187370119) (lf 107212584943640) (lf 9076870070726705397868) (lf 110511187370119)) (node (lf 532527) (lf 9298239960631389061144) (lf 532527) (lf 532527)) (node (lf 130306155323589) (lf 8855355999663247949896) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 936826793187606542) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10182981059645284720658) (lf 878301994975412276) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 135801968418983) (lf 7895990184446622285868) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 1130484879725854732) (lf 118211661586583) (lf 118211661586583)) (node (lf 1112522164304265398) (lf 9076870023447705403414) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101165338640532) (lf 963882476215304259) (lf 101165338640532) (lf 101165338640532)) (node (lf 1581245) (lf 7379562416274619760686) (lf 1581245) (lf 1581245)) (node (lf 778327) (lf 1130534359494672422) (lf 778327) (lf 778327)) (node (lf 3195157) (lf 9076545771971115532324) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3539297) (lf 1153030369411907652) (lf 1597587)) (node (lf 11745468587) (lf 810731501447970840) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 8855337975369133785142) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957033582820) (lf 6789149491433807593480) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11610988683) (lf 107212987547678) (lf 11610988683) (lf 11610988683)) (node (lf 8929043885775664726162) (lf 783713202218582046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 112155823816780) (lf 1712209) (lf 1712209)) (node (lf 141303419363561) (lf 8781695092272004923406) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 47832447000599) (lf 900827140072210486) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543159) (lf 7379562415175108132908) (lf 4362543159) (lf 4362543159)) (node (lf 712777) (lf 1130512367651176462) (lf 712777) (lf 712777)) (node (lf 2072701) (lf 1107976775717404704) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798350) (lf 138546787237955) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228243487) (lf 918829987132964910) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 1130531062973005892) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227943) (lf 8707755005684329529380) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 9076734941847163109446) (lf 10000375941)) (node (lf 130303739125925) (lf 864774696573861912) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 9298167919530025418806) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722466349) (lf 9002893888271801679880) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961448981879698046982) (lf 878301994438541356) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702859493557) (lf 8265006123018195828766) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085556937) (lf 131948912214094) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662547) (lf 9003074038853966594068) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488007) (lf 107215269298240) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719513) (lf 918828887621337132) (lf 106115288719513) (lf 106115288719513)) (node (lf 778267) (lf 1130534358420930582) (lf 778267) (lf 778267)) (node (lf 1720439936224313406) (lf 1062958370958917664) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 417827) (lf 1135024766928781398) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 8855446057362144362542) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 1071971067906097179) (lf 1925315) (lf 1925315)) (node (lf 3506487) (lf 9003074047650059616292) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597689991) (lf 3506559) (lf 8781713142954398154832) (lf 9597689991)) (node (lf 61026049777679) (lf 8855355973274968883224) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 1008911876090347584) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007367613317292) (lf 1153051256106614792) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 114358739894408) (lf 1080958479508570156) (lf 114358739894408) (lf 114358739894408)) (node (lf 65424633258007) (lf 1080950779504345118) (lf 65424633258007) (lf 65424633258007)) (node (lf 1089988771729391762) (lf 9298240000213807661152) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 138554908754100) (lf 8781388851895389683734) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 2214797335) (lf 109964249694280) (lf 2214797335) (lf 2214797335)) (node (lf 1564851) (lf 9298167914032467279916) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 1130494776941264932) (lf 8389402717) (lf 8389402717)) (node (lf 3293443) (lf 1099008059235991584) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 7895918115857467949080) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904130) (lf 7896107282434980642868) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 1130538762373087342) (lf 15638241445) (lf 15638241445)) (node (lf 3342661) (lf 9003056034351061729318) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1153049060304551992) (lf 1138821)) (node (lf 466981) (lf 7527055291976643887128) (lf 466981) (lf 466981)) (node (lf 1035945575462789314) (lf 9298167918430513791028) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 891787497707929608) (lf 16040911047) (lf 16040911047))) (node (node (lf 900803497552822404) (lf 1080947480969109528) (lf 1153056760375722092) (lf 900803497552822404)) (node (lf 925741) (lf 7379472335485979164702) (lf 925741) (lf 925741)) (node (lf 8117504253868195217548) (lf 1008916274136858696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211053) (lf 7231862345302922264590) (lf 7584211053) (lf 7584211053))) (node (node (lf 99516071190675) (lf 918833290969448500) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 7084360466799689891884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 1130511268005314572) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986913337) (lf 882795691481792544) (lf 7986913337) (lf 7986913337))) (node (node (lf 221203) (lf 1008918479804039244) (lf 221203) (lf 221203)) (node (lf 16980091061) (lf 7896071250339426730030) (lf 16980091061) (lf 16980091061)) (node (lf 778271) (lf 1130511270958104632) (lf 778271) (lf 778271)) (node (lf 3227927) (lf 7674674287159932289060) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409359877) (lf 3178861) (lf 1153035866970128452) (lf 1409359877)) (node (lf 15772016811) (lf 9297969744653746339864) (lf 15772016811) (lf 15772016811)) (node (lf 5436416069) (lf 8265060179407863906358) (lf 5436416069) (lf 5436416069)) (node (lf 131957033566408) (lf 8781397851398063046664) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1155205) (lf 963877533244899358) (lf 1155205) (lf 1155205)) (node (lf 93089501971846011145191444) (lf 7379508364282998194206) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750412361) (lf 963882476215369804) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057856721) (lf 738671705165398036) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84023517546404981246148614) (lf 1008906383028650038) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543157) (lf 7896071249239915102252) (lf 4362543157) (lf 4362543157)) (node (lf 794709) (lf 1130537656418992142) (lf 794709) (lf 794709)) (node (lf 1711436585126035516) (lf 1098979471933243424) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 122058542669974) (lf 123151745450051) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953575599) (lf 9298077843139431333934) (lf 12953575599) (lf 12953575599)) (node (lf 876647) (lf 1130538759554515012) (lf 876647) (lf 876647)) (node (lf 3457321) (lf 1153030367264423972) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 9003056051943247773766) (lf 13221666949)) (node (lf 846771849111306380) (lf 8855301930079440338968) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595131529) (lf 900825484228100160) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873069) (lf 8707754990291166740488) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745222795) (lf 900814494413422636) (lf 11745222795) (lf 11745222795)) (node (lf 103915996881045) (lf 900806792127774750) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206733) (lf 1080987063388209230) (lf 15101206733) (lf 15101206733)) (node (lf 16309182643) (lf 828744798566613014) (lf 16309182643) (lf 16309182643))) (node (node (lf 6715326495144419672198) (lf 1008911876090257472) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845495992472) (lf 963864884029276204) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810635) (lf 137999849668640) (lf 1810635) (lf 1810635)) (node (lf 141303419248833) (lf 1044949469739221024) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1466531) (lf 1135030264486920288) (lf 1466531) (lf 1466531)) (node (lf 140750441906360) (lf 7379517383576880857140) (lf 140750441906360) (lf 140750441906360)) (node (lf 8929278100447367282850) (lf 140754334384208) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522875) (lf 9076897052742051069988) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134610055) (lf 774708756306296856) (lf 9076870055333542608976) (lf 10134610055)) (node (lf 131403384971407) (lf 1008889885857792024) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 1008911876090396736) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856700463) (lf 936825693675978764) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1204243) (lf 1135001672419401772) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1134993975838146590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852433477) (lf 1130494775062216712) (lf 7852433477) (lf 7852433477)) (node (lf 2023543) (lf 9076545764274534137878) (lf 2023543) (lf 2023543))) (node (node (lf 2214797333) (lf 1008916278633300040) (lf 2214797333) (lf 2214797333)) (node (lf 2056371) (lf 7527082325669036064814) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 1130531060825522212) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 140753461166112) (lf 3178761) (lf 3178761))) (node (node (lf 127005875364007) (lf 6420241640352802766872) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 918833285667848244) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 140754334695542) (lf 16443547845) (lf 16443547845)) (node (lf 3260743) (lf 1153052357631524902) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 9076897063737167347768) (lf 1138823)) (node (lf 7046733833) (lf 8264925054926368129048) (lf 7046733833) (lf 7046733833)) (node (lf 1035945575395639430) (lf 7896071254737473241142) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 1107960283042938888) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 783715955963707422) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 7895981169550786134046) (lf 1466419) (lf 1466419)) (node (lf 61028331806791) (lf 1080973869248577608) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722695761) (lf 8707601871202370748430) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516071190661) (lf 1008905283517022260) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 7896017206044386557996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1130537656284774412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958569) (lf 1062939679260966944) (lf 958569) (lf 958569))) (node (node (lf 12617678988) (lf 1135019269370642508) (lf 12617678988) (lf 12617678988)) (node (lf 1564735) (lf 7527172397661583638574) (lf 1564735) (lf 1564735)) (node (lf 123160269340830) (lf 1130533261190987832) (lf 123160269340830) (lf 123160269340830)) (node (lf 3440927) (lf 9076626836764408348708) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 8781713136357328388164) (lf 4630618117)) (node (lf 3020251149) (lf 819738700300075032) (lf 3020251149) (lf 3020251149)) (node (lf 4899512329) (lf 1080963973643878454) (lf 4899512329) (lf 4899512329)) (node (lf 15906726059) (lf 7305739390291907379208) (lf 15906726059) (lf 15906726059))) (node (node (lf 1679501) (lf 1080950779504255006) (lf 1679501) (lf 1679501)) (node (lf 93091568025196665124454420) (lf 8855247890182446678046) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62127843418185) (lf 8265105227498765598796) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153054011731837160) (lf 1107966880112705556) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 87421443301511) (lf 1135007172595253302) (lf 87421443301511) (lf 87421443301511)) (node (lf 466997) (lf 7527172396562072010796) (lf 466997) (lf 466997)) (node (lf 794697) (lf 1130512368053829652) (lf 794697) (lf 794697)) (node (lf 9445872513900345131196) (lf 936856480001851424) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 53328528793625) (lf 138546787287107) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819226783) (lf 1080959575597367342) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 1130531063107223622) (lf 1990885) (lf 1990885)) (node (lf 3195187) (lf 9002947946860493013028) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1543577607) (lf 3473789) (lf 1153051260267364422) (lf 1543577607)) (node (lf 1062952877763625100) (lf 900803493995544600) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560226109437932765320) (lf 9298059838636526469184) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104396091565) (lf 8560226073697495678984) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96217938911371) (lf 94563235029036) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 8855337962174994251806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 1080981565829988436) (lf 16174948553) (lf 16174948553)) (node (lf 8389566549) (lf 1107967979624333334) (lf 8389566549) (lf 8389566549))) (node (node (lf 7896026205551489900678) (lf 1135012670153392192) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499739) (lf 963864884029325356) (lf 499739) (lf 499739)) (node (lf 2056415) (lf 138004279394336) (lf 2056415) (lf 2056415)) (node (lf 1157563658807279808) (lf 1107999865461932064) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 55528894341157) (lf 6420178589958019465240) (lf 55528894341157) (lf 55528894341157)) (node (lf 680003) (lf 7527136372163099492404) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1130538761970434152) (lf 7852630117) (lf 7852630117)) (node (lf 3506497) (lf 8707691956389057855526) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 864780748853870616) (lf 9003074085033454960744) (lf 13355901063)) (node (lf 855780147877691534) (lf 1008889885857841176) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344237589254090412032012) (lf 8855401031261475225664) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110620845065368920025317422) (lf 9002749775282748817420) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013707411) (lf 864786796906020910) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 9298167906335885885470) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726246480931749908) (lf 1130517864806744072) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974903) (lf 9076626829067826954262) (lf 974903) (lf 974903))) (node (node (lf 3825475609) (lf 1080973869248479299) (lf 3825475609) (lf 3825475609)) (node (lf 4362575925) (lf 8855247898978539700270) (lf 4362575925) (lf 4362575925)) (node (lf 1810637) (lf 1130538757407031332) (lf 1810637) (lf 1810637)) (node (lf 3195149) (lf 6789149506826970382372) (lf 3195149) (lf 3195149))) (node (node (lf 1035923583015338118) (lf 7379472332187444281368) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026930679425286276) (lf 98961684283444) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 5534689829625983565832) (lf 7047274567) (lf 7047274567)) (node (lf 3391821) (lf 7674728341350577111096) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 1153030368606601272) (lf 155653)) (node (lf 7046750245) (lf 8264916047727113371672) (lf 7046750245) (lf 7046750245)) (node (lf 98530627489893313900199942) (lf 1008905279020630068) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798631) (lf 8707538817509052563464) (lf 7986798631) (lf 7986798631))) (node (node (lf 9740205143286557491204) (lf 918841536568459288) (lf 9076897090125446414440) (lf 9740205143286557491204)) (node (lf 385069) (lf 9298122867041077215256) (lf 385069) (lf 385069)) (node (lf 114912724082829) (lf 918844280381472840) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080995317913796782) (lf 6051207674188580175886) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1220629) (lf 1008913530592428078) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 7379481350381815316524) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 1130538755527983112) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928259798) (lf 8781713111068560949270) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 101715094446217) (lf 112163272900684) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107757) (lf 819750795330633774) (lf 8389107757) (lf 8389107757)) (node (lf 794719) (lf 1130517866820010022) (lf 794719) (lf 794719)) (node (lf 3244303) (lf 8707610890496253411364) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3408225) (lf 8707755023276515573828) (lf 1335435)) (node (lf 10920940896786177097736) (lf 7379508360984463310872) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 40136939708425) (lf 900819986669961270) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 9002749773083725561864) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887797121270128132100) (lf 918821190502998046) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308936883) (lf 7379481342685233922078) (lf 16308936883) (lf 16308936883)) (node (lf 100948774286038799349235726) (lf 8855446071655795523656) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192107241) (lf 8560036925811680657422) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 17044108140551) (lf 1135014320561684532) (lf 17044108140551) (lf 17044108140551)) (node (lf 3825655861) (lf 819749695819005996) (lf 3825655861) (lf 3825655861)) (node (lf 6510272585) (lf 1130494775464869902) (lf 6510272585) (lf 6510272585)) (node (lf 2072827) (lf 936839987327189024) (lf 2072827) (lf 2072827))) (node (node (lf 1302559) (lf 123151745400899) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 8855337970971087274030) (lf 4228309039) (lf 4228309039)) (node (lf 141302345474257) (lf 140754334187576) (lf 141302345474257) (lf 141302345474257)) (node (lf 3277089) (lf 9002893903664964468772) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 8560226107782356140102) (lf 10000343173)) (node (lf 7315234829) (lf 9297978751853001097240) (lf 7315234829) (lf 7315234829)) (node (lf 128106595147973) (lf 8855401025763917086774) (lf 128106595147973) (lf 128106595147973)) (node (lf 59930564993069) (lf 8560172030501967134728) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1171471) (lf 783720904101576748) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 7379562407478526738462) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396716473473078771788) (lf 9298239989218691383372) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7986913395) (lf 8707610881700160389140) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488019) (lf 105558351306816) (lf 100615985488019) (lf 100615985488019)) (node (lf 466969) (lf 8855337969871575646252) (lf 466969) (lf 466969)) (node (lf 778333) (lf 140754333892628) (lf 778333) (lf 778333)) (node (lf 210014640652350) (lf 140750642249760) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10625756967207516225560) (lf 1080981565829988387) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197744825) (lf 1135002771931168814) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892547) (lf 140754334302278) (lf 1892547) (lf 1892547)) (node (lf 3359031) (lf 9003056033251550101540) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764852231) (lf 3408255) (lf 8781695128555888640080) (lf 4764852231)) (node (lf 7449468967) (lf 918817892102406168) (lf 7449468967) (lf 7449468967)) (node (lf 5167996939) (lf 9298077853035035983936) (lf 5167996939) (lf 5167996939)) (node (lf 8855504637150434525356) (lf 1153049057083326472) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14026924169) (lf 1008900885470511148) (lf 14026924169) (lf 14026924169)) (node (lf 1499191) (lf 8855355976573503766558) (lf 1499191) (lf 1499191)) (node (lf 102158438002440724053245970) (lf 8855446079352376918102) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461493) (lf 7674584207470803320854) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1677910037) (lf 109956397858883) (lf 1677910037) (lf 1677910037)) (node (lf 1548467) (lf 8855401020266358947884) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 138005219033120) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 1108013059601661984) (lf 3195139) (lf 3195139))) (node (node (lf 1026915284114751620) (lf 7526983234382605828120) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 8855301945472603127860) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 1130538762238869612) (lf 15906709733) (lf 15906709733)) (node (lf 3227973) (lf 9002893904764476096550) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3342673) (lf 8707908139066776682552) (lf 286739)) (node (lf 3825524745) (lf 6715398552731947221016) (lf 3825524745) (lf 3825524745)) (node (lf 127008023060679) (lf 8855401024664405458996) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 747672307484590088) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268778629) (lf 963877532842246168) (lf 1153052362329145452) (lf 10268778629)) (node (lf 925743) (lf 6420241643651337650206) (lf 925743) (lf 925743)) (node (lf 114912724033677) (lf 9298077857433082495048) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 1107963581577822222) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840614172431630340) (lf 864790095440904244) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802505322663) (lf 8264925065921484406828) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 1130493675819008012) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805122822326) (lf 9076897045045469675542) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 101165338640520) (lf 963882483530252364) (lf 101165338640520) (lf 101165338640520)) (node (lf 16980123837) (lf 7527136368864564609070) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 1130537658029604902) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 1153012775078117412) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 8560226106682844512324) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 7896017195049270280216) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 9298059833138968330294) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461640) (lf 7674593206973476683784) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13758472331) (lf 86867056287774) (lf 13758472331) (lf 13758472331)) (node (lf 1482805) (lf 8264925058224903012382) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 1008918473160114252) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192074449) (lf 9076861011850404134926) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47832447049751) (lf 100061195821110) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 7527136367765052981292) (lf 3825655833) (lf 3825655833)) (node (lf 5839069209) (lf 1130517865209397262) (lf 5839069209) (lf 5839069209)) (node (lf 1711436585663037532) (lf 140748628738080) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 86441664369572064459407374) (lf 138551552344142) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516143) (lf 7896125293534955274286) (lf 516143) (lf 516143)) (node (lf 140752589668560) (lf 1130533261996294212) (lf 140752589668560) (lf 140752589668560)) (node (lf 3260711) (lf 8781541981979301953572) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 1153035867104346182) (lf 11074117765)) (node (lf 130303739125901) (lf 864774696976515096) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 9298239977124063477814) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 1153029265873731592) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593105863866925062) (lf 864785697394393132) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101716973625493) (lf 8855301933377975222302) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579145) (lf 1008923970718318670) (lf 132505178579145) (lf 132505178579145)) (node (lf 16443662515) (lf 9076861015148939018260) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532423) (lf 963875884313002048) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 7896125292435443646508) (lf 106115288703129) (lf 106115288703129)) (node (lf 12765570287955020955674) (lf 1130537656955863062) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304224686305) (lf 1071965570347876384) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1351843) (lf 1080987066810892384) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 9298167915131978907694) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 1130534362313244752) (lf 1925283) (lf 1925283)) (node (lf 3359035) (lf 9076861023945032040484) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3539327) (lf 9003074071839315427408) (lf 10134560903)) (node (lf 91277957943849737030778894) (lf 9298077831044803428376) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1053954476615417994) (lf 1080969471202017344) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 1153052355618258952) (lf 1957999) (lf 1957999))) (node (node (lf 13959807116) (lf 1080958476085649452) (lf 13959807116) (lf 13959807116)) (node (lf 65424633159703) (lf 963857187447930910) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704933445) (lf 1130480481410842632) (lf 5704933445) (lf 5704933445)) (node (lf 134706416615604) (lf 9002749780780306956310) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1677910025) (lf 963880282359513160) (lf 1677910025) (lf 1677910025)) (node (lf 1564843) (lf 9298239971626505338924) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 1130511269615927332) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 1108015258624950304) (lf 3449251) (lf 3449251))) (node (node (lf 3691372583) (lf 8264852997332330070040) (lf 3691372583) (lf 3691372583)) (node (lf 97926090784102505085681668) (lf 8265042163909842763828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 140754334629998) (lf 16443613413) (lf 16443613413)) (node (lf 3162439) (lf 1153049059096592422) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 9076861034940148318264) (lf 1204357)) (node (lf 303113) (lf 783709903281045528) (lf 303113) (lf 303113)) (node (lf 963880284776317062) (lf 9298239976024551850036) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 1044909887320227848) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 1134990677303123992) (lf 1153055660998295662) (lf 1006739467)) (node (lf 7583834157) (lf 7527046288075924013086) (lf 7583834157) (lf 7583834157)) (node (lf 8707800064226900869260) (lf 1080973869248528456) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913489) (lf 7305649321597894688782) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147925139) (lf 98966985932852) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 7379508371979579588652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 1130517865075179532) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974953) (lf 891802890870751264) (lf 974953) (lf 974953))) (node (node (lf 221195) (lf 1080976068271767619) (lf 221195) (lf 221195)) (node (lf 1548461) (lf 8265006131814288850990) (lf 1548461) (lf 1548461)) (node (lf 15101321431) (lf 1130512370469748792) (lf 15101321431) (lf 15101321431)) (node (lf 3277079) (lf 8560118002699601379364) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3195245) (lf 8707908145663846449220) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 7084369463003828371480) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 8855355989767643299894) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 9002758780282980319240) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988677) (lf 1008895937332641822) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025198314593337380) (lf 810734799580200990) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843434569) (lf 1008918473160163404) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419347153) (lf 882786895388737556) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 84023517546408279848181766) (lf 1008906378532118582) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737953542169) (lf 8265006130714777223212) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510256153) (lf 1130538755930636302) (lf 6510256153) (lf 6510256153)) (node (lf 14020088509751603462204) (lf 1107986671322202144) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 122058542669966) (lf 123158389325908) (lf 122058542669966) (lf 122058542669966)) (node (lf 12953575583) (lf 95663149400110) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 140750642249755) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457325) (lf 8560226089090658467876) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 1153049061244076102) (lf 13221798021)) (node (lf 1062952877763674276) (lf 9298023787849274884120) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035209) (lf 7896107289032050409536) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104396091621) (lf 8781541966586139164680) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671480967) (lf 900814488306475052) (lf 10671480967) (lf 10671480967)) (node (lf 134702859460757) (lf 900806792530427934) (lf 134702859460757) (lf 134702859460757)) (node (lf 16174948557) (lf 1135030259721961550) (lf 16174948557) (lf 16174948557)) (node (lf 9224480056519836713138) (lf 891795194289324054) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7895918115861830975622) (lf 1008913531800387648) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717040857240) (lf 1008900880974069804) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056413) (lf 138001863180320) (lf 2056413) (lf 2056413)) (node (lf 141304157569248) (lf 1062963868517138464) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1351717) (lf 1135039055815114819) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 8264961099116549947444) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1130533264412213352) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 1153055656032239652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 878296495538143256) (lf 1153052360450097232) (lf 11208351879)) (node (lf 131404458746023) (lf 1080947480969461784) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162573) (lf 1080969471202066496) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960527) (lf 1107962482066194444) (lf 7449960527) (lf 7449960527))) (node (node (lf 1543675923) (lf 1135014320024813612) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 8265105202209998159902) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5704818709) (lf 1130504670667014152) (lf 5704818709) (lf 5704818709)) (node (lf 974963) (lf 7231952421693516349462) (lf 974963) (lf 974963))) (node (node (lf 31337759285257) (lf 1008916274136809539) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056363) (lf 810743596075876398) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 1130533259848810532) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 1108019656671526944) (lf 3211529) (lf 3211529))) (node (node (lf 127005338427527) (lf 6641602569237720039448) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026932878649893058) (lf 8265060178308352278580) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443547813) (lf 6051171642093026263048) (lf 16443547813) (lf 16443547813)) (node (lf 3293511) (lf 9076897053841562697766) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1153055657374416952) (lf 1204359)) (node (lf 466953) (lf 8855220865286147522584) (lf 466953) (lf 466953)) (node (lf 1646665) (lf 8265006136212335362102) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 140746615422984) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 864780749256523806) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 8264916051025648255006) (lf 3691421747) (lf 3691421747)) (node (lf 44535523106831) (lf 1135017065582329928) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194665) (lf 8781388847497343172622) (lf 7584194665) (lf 7584194665))) (node (node (lf 12147925125) (lf 1008905279020490804) (lf 12147925125) (lf 12147925125)) (node (lf 1515577) (lf 8264952087519248678956) (lf 1515577) (lf 1515577)) (node (lf 6510272597) (lf 1130538755796418572) (lf 6510272597) (lf 6510272597)) (node (lf 7852597305) (lf 1071946878649925664) (lf 7852597305) (lf 7852597305))) (node (node (lf 14765162636) (lf 5637783619) (lf 14765162636) (lf 14765162636)) (node (lf 4362592311) (lf 900815588220796974) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1130534360702631992) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 1153022670682914852) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3244399) (lf 9076861041537218084932) (lf 2483200005)) (node (lf 7315234859) (lf 819738700702728216) (lf 7315234859) (lf 7315234859)) (node (lf 57729259970569) (lf 963870381587464246) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 8560117987306438590472) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758734477) (lf 1080971123556745246) (lf 13758734477) (lf 13758734477)) (node (lf 93091568025198314593222676) (lf 7379517371482252951582) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192781) (lf 8855401037858544992332) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587536) (lf 140747420729364) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 100615985504407) (lf 900825483422752832) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825639449) (lf 900814488709169196) (lf 3825639449) (lf 3825639449)) (node (lf 6510157849) (lf 1130517865612050452) (lf 6510157849) (lf 6510157849)) (node (lf 9445872513900345000124) (lf 1044942872669356064) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 53330676293663) (lf 138551552344148) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 1135002771931119662) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1130533262130511942) (lf 1876163) (lf 1876163)) (node (lf 3375413) (lf 9076734923155465437220) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 1153052359779008582) (lf 2617319431)) (node (lf 1433647) (lf 7896107267041817853976) (lf 1433647) (lf 1433647)) (node (lf 1044945627757707400) (lf 918839882737614912) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057627309) (lf 9002947931467330224136) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96217938911367) (lf 107213927071788) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 9298059819944828796958) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16175079633) (lf 1135024762163740756) (lf 16175079633) (lf 16175079633)) (node (lf 8389566517) (lf 6125057705276382412822) (lf 8389566517) (lf 8389566517))) (node (node (lf 7896026205551422750854) (lf 1135012667535679552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516147) (lf 1008900880974118956) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 138004547862560) (lf 1728715) (lf 1728715)) (node (lf 141303352131776) (lf 140751447654432) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 88255274414894044026257412) (lf 6641539518842936737816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 864790089736650804) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 140754334580840) (lf 7315693637) (lf 7315693637)) (node (lf 3522881) (lf 9076626837863919976486) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 878307490654584856) (lf 9076861061328427384936) (lf 13356032135)) (node (lf 1071961176664260774) (lf 1080947480969510936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827885064449117683724) (lf 9298122889031309770816) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192090799) (lf 1153022669072302092) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 900827139535339566) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 9298239963929923944478) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 1130531058946473992) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 8560181045397803286550) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410057) (lf 1080973874818842696) (lf 3825410057) (lf 3825410057)) (node (lf 4362575917) (lf 7084369475098456277038) (lf 4362575917) (lf 4362575917)) (node (lf 2072797) (lf 140754334023716) (lf 2072797) (lf 2072797)) (node (lf 3244301) (lf 7231871364596804927524) (lf 3244301) (lf 3244301))) (node (node (lf 1035927981061849222) (lf 7527046284777389129752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026932878448541828) (lf 963869282075787316) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 666607513789169672) (lf 7047274535) (lf 7047274535)) (node (lf 3457357) (lf 8560172056890246201400) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 8560226100085774745656) (lf 90119)) (node (lf 466983) (lf 8855211858086892765208) (lf 466983) (lf 466983)) (node (lf 98531217785703672605851654) (lf 1080962874132299828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 8781325793804024987656) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268778631) (lf 107212584894488) (lf 1153055660595642472) (lf 10268778631)) (node (lf 4362461229) (lf 8855446045267516456984) (lf 4362461229) (lf 4362461229)) (node (lf 130305886871693) (lf 918844280784126024) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436268718) (lf 9076473702282449567758) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 46732801155093) (lf 1135002774548742190) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669463) (lf 7527055302971760164908) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038389123694614) (lf 140754333794312) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805928259766) (lf 9003074039953478221846) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 828746454143238280) (lf 112155823800387) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 8264961095818015064110) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 1130531060959739942) (lf 6510338079) (lf 6510338079)) (node (lf 3260687) (lf 8781397866791225835556) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3490145) (lf 8781541999571487998020) (lf 1597579)) (node (lf 1400875) (lf 7527082313574408159256) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 7896107283534492270646) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388489) (lf 9076536749378697986056) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1207006484530044932) (lf 918841536971112478) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 12282388627) (lf 7527055295275178770462) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465358) (lf 9298167929425630068808) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419363565) (lf 1153012773601722382) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 30238650343447) (lf 864791194952532022) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543159) (lf 8264961094718503436332) (lf 4362543159) (lf 4362543159)) (node (lf 794711) (lf 1130504671069667342) (lf 794711) (lf 794711)) (node (lf 2056435) (lf 1044926379994693664) (lf 2056435) (lf 2056435))) (node (node (lf 18144022421519) (lf 123158389325902) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228309023) (lf 9298059828740921819182) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 1130512371275055172) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309861) (lf 7674737337554715590692) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3506545) (lf 8707800060372300988486) (lf 11074084997)) (node (lf 59926403915789) (lf 7379562404179991855128) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 9298122883533751631926) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930637) (lf 8707745983091911983112) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43432789794827) (lf 810742501865848876) (lf 43432789794827) (lf 43432789794827)) (node (lf 103916265447589) (lf 7527136360068471586846) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716473473078771784) (lf 117653516222542) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7986896979) (lf 8560181044298291658772) (lf 7986896979) (lf 7986896979))) (node (node (lf 118208171532435) (lf 105564055699520) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719541) (lf 9298059827641410191404) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 1130512368188047382) (lf 761931) (lf 761931)) (node (lf 210014640521278) (lf 936857579513495584) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 303139) (lf 1080981565829988419) (lf 303139) (lf 303139)) (node (lf 141300197728441) (lf 8265105211006091182126) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 1130531063778312272) (lf 1892515) (lf 1892515)) (node (lf 3408183) (lf 9076843009546522525732) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764917767) (lf 3441023) (lf 9003056057440805912656) (lf 4764917767)) (node (lf 7449468943) (lf 918817892505059352) (lf 7449468943) (lf 7449468943)) (node (lf 15772262603) (lf 105558754050112) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368015970476) (lf 8781713103371979554824) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14026907785) (lf 1008900880973979692) (lf 14026907785) (lf 14026907785)) (node (lf 31339772796951) (lf 9298077834343338311710) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309215443) (lf 9298167937122211463254) (lf 16309215443) (lf 16309215443)) (node (lf 138554908754148) (lf 8560027923010472411158) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 18143619768329) (lf 109964249645128) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548459) (lf 9298122878036193493036) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 17180131355) (lf 6510321749) (lf 6510321749)) (node (lf 3219847) (lf 140753058463776) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682161262724) (lf 711652309242986520) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 55531042086981) (lf 9298023803242437673012) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443580645) (lf 140754334613612) (lf 16443580645) (lf 16443580645)) (node (lf 3260741) (lf 8560181054193896308774) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195219) (lf 9003056044246666379320) (lf 77978150488493595035746308)) (node (lf 7046897703) (lf 7084333434206809341976) (lf 7046897703) (lf 7046897703)) (node (lf 118210990497927) (lf 9298122882434240004148) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 828737101985218568) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490004101) (lf 1008889885857701912) (lf 9076897092324469669996) (lf 13490004101)) (node (lf 7583834159) (lf 6641602572536254922782) (lf 7583834159) (lf 7583834159)) (node (lf 130305886822541) (lf 109956800561224) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 6125057700878335901710) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981059645284720644) (lf 878307492533633076) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 135801968320663) (lf 8855220876281263800364) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1130494775330652172) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913385) (lf 747687700647411744) (lf 7986913385) (lf 7986913385))) (node (node (lf 101165338624136) (lf 1008918477656555596) (lf 101165338624136) (lf 101165338624136)) (node (lf 12685058221) (lf 864786791201767470) (lf 12685058221) (lf 12685058221)) (node (lf 778319) (lf 1130538757541249062) (lf 778319) (lf 778319)) (node (lf 3162391) (lf 7231952429390097743908) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3195235) (lf 8707800059272789360708) (lf 1089541)) (node (lf 15772000427) (lf 8264952076524132401176) (lf 15772000427) (lf 15772000427)) (node (lf 4899528713) (lf 918834384776822838) (lf 4899528713) (lf 4899528713)) (node (lf 128108541542600) (lf 8560036922513145774088) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11610988683) (lf 107212987596830) (lf 11610988683) (lf 11610988683)) (node (lf 64325255864371) (lf 8855220868584682405918) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412365) (lf 1080976068271784012) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363537) (lf 1153052356020912142) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84022336846697872777953286) (lf 963877534855512118) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 466999) (lf 864785691690139692) (lf 466999) (lf 466999)) (node (lf 712729) (lf 1130531059349127182) (lf 712729) (lf 712729)) (node (lf 1711436585663037500) (lf 1062950674377408544) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 104464276177038) (lf 117653516222531) (lf 104464276177038) (lf 104464276177038)) (node (lf 516127) (lf 8265060175009817395246) (lf 516127) (lf 516127)) (node (lf 140752589652176) (lf 1130534361507938372) (lf 140752589652176) (lf 140752589652176)) (node (lf 3309863) (lf 9002902910864219226148) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 8707908146763358076998) (lf 13221601413)) (node (lf 103915460010125) (lf 7896071238244798824472) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 7527172407557188288576) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016382146554406048989228) (lf 7674737322161552801800) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9961593105864873598982) (lf 864785690951942188) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134702591025317) (lf 9298023791147809767454) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 1080981565829988430) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 1153055654958497812) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 963875879145463872) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845495992472) (lf 8265060173910305767468) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 140754333909014) (lf 1827037) (lf 1827037)) (node (lf 141304224686273) (lf 1107994367903711264) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1368227) (lf 1080987068958376032) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 9298239972726016966702) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 1130537660848177232) (lf 1990851) (lf 1990851)) (node (lf 3391803) (lf 1153051257985663012) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 13086916643) (lf 9076861048134287851600) (lf 11208302727)) (node (lf 96218744414351) (lf 83568521494552) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 1135012667535769664) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 1153055654153191432) (lf 7584211023) (lf 7584211023))) (node (node (lf 13959807112) (lf 1080971124496269356) (lf 13959807112) (lf 13959807112)) (node (lf 93694038668630720082395158) (lf 1008893184392724510) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135158341) (lf 1130481580922486792) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980596) (lf 9076536757075279380502) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3825410071) (lf 963880277192015939) (lf 3825410071) (lf 3825410071)) (node (lf 2056383) (lf 7084360467899201519662) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 1130512369127571492) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 140753326932000) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120685952352403462) (lf 8855148807692109463576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 8855337974269622157364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1130538762775740532) (lf 15906676933) (lf 15906676933)) (node (lf 3211591) (lf 9076861025044543668262) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1153051259327840312) (lf 1335429)) (node (lf 860197) (lf 783709903683698712) (lf 860197) (lf 860197)) (node (lf 1035937878814244998) (lf 7379562420672666271798) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 1062924286098145288) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 774708756708950046) (lf 1153056760912593012) (lf 9597722763)) (node (lf 925761) (lf 774706002561171486) (lf 925761) (lf 925761)) (node (lf 8707854109071898132620) (lf 963880277192114248) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211049) (lf 7674584203072756809742) (lf 7584211049) (lf 7584211049))) (node (node (lf 10268876933) (lf 98961684193332) (lf 10268876933) (lf 10268876933)) (node (lf 9076626847213796245654) (lf 7527082324569524437036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 1130531059214909452) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986815033) (lf 936838887815544864) (lf 7986815033) (lf 7986815033))) (node (node (lf 12684796045) (lf 1080976073842098252) (lf 12684796045) (lf 12684796045)) (node (lf 16980091053) (lf 8855301942174068244526) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 1130517868027969592) (lf 15101321375) (lf 15101321375)) (node (lf 3359007) (lf 8707691955289546227748) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3244397) (lf 8781695121958818873412) (lf 1409392645)) (node (lf 1417261) (lf 7379517368183718068248) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 100061195911222) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 1153012773199069192) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758472325) (lf 1008893184392585246) (lf 13758472325) (lf 13758472325)) (node (lf 93091568025198314593337364) (lf 810734799982854174) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192783) (lf 1080976068271833164) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419314385) (lf 1044916484389994516) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 87421443301523) (lf 1008913531129298998) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543157) (lf 8855301941074556616748) (lf 4362543157) (lf 4362543157)) (node (lf 696393) (lf 140754333843470) (lf 696393) (lf 696393)) (node (lf 141304224719085) (lf 140749836845088) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999903581552427150) (lf 131948912214083) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819292335) (lf 963865983540903982) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 140754334285892) (lf 1892581) (lf 1892581)) (node (lf 3457327) (lf 8707800041680603316260) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3416479) (lf 8781713137456840015942) (lf 1105927)) (node (lf 1062944631225090188) (lf 7527172385566955733016) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044949476249747652) (lf 8265042170506912530496) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057823917) (lf 9002902895471056437256) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222791) (lf 900827139401121836) (lf 11745222791) (lf 11745222791)) (node (lf 134702322458773) (lf 7896107270340352737310) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353737) (lf 1135039055815114830) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007157) (lf 1044917583901622294) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551489900690) (lf 1080969474624847936) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105565532897432) (lf 1080958476085739564) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827027) (lf 138001997414432) (lf 1827027) (lf 1827027)) (node (lf 141304157569216) (lf 1071971067906097184) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 3557138469) (lf 1135039060579942512) (lf 3557138469) (lf 3557138469)) (node (lf 581699) (lf 8855256909476329340980) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1130534363923857512) (lf 7315726437) (lf 7315726437)) (node (lf 3375425) (lf 1153056755543883812) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 783715955561054232) (lf 1153055658985029712) (lf 13355835527)) (node (lf 131403384938639) (lf 1134990677303214104) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 1135012667535818816) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927759) (lf 7305649320498383061004) (lf 7449927759) (lf 7449927759))) (node (node (lf 3422740499) (lf 810743601377476654) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407757334) (lf 8855401012569777553438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852433429) (lf 1130511267736879112) (lf 7852433429) (lf 7852433429)) (node (lf 7986896983) (lf 7674674279463350894614) (lf 7986896983) (lf 7986896983))) (node (node (lf 1677893641) (lf 1008916280780783688) (lf 1677893641) (lf 1677893641)) (node (lf 1126004373065187498) (lf 7896017207143898185774) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1843421) (lf 1130534359360454692) (lf 1843421) (lf 1843421)) (node (lf 3326217) (lf 140753863868448) (lf 3326217) (lf 3326217))) (node (node (lf 819750800901554310) (lf 6715389545532692463640) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 918844288368394372) (lf 8855355988668131672116) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15369543845) (lf 6124958618387998687240) (lf 15369543845) (lf 15369543845)) (node (lf 3342663) (lf 1153055656166457382) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1153056756886061112) (lf 1335431)) (node (lf 860217) (lf 9297942723055982067736) (lf 860217) (lf 860217)) (node (lf 44535120453701) (lf 8855301946572114755638) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161865) (lf 6789140484234552836104) (lf 7584161865) (lf 7584161865))) (node (node (lf 909820592747806859) (lf 878307491057238046) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 92487031301390908245950482) (lf 8855211861385427648542) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028331806735) (lf 8265105225299742343240) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194641) (lf 9002749776382260445198) (lf 7584194641) (lf 7584194641))) (node (node (lf 810731505810817156) (lf 1008913530995081268) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953558581) (lf 8855247897879028072492) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839167561) (lf 140754333827084) (lf 5839167561) (lf 5839167561)) (node (lf 958521) (lf 1098968476816801824) (lf 958521) (lf 958521))) (node (node (lf 14765490324) (lf 13086916686) (lf 14765490324) (lf 14765490324)) (node (lf 4362592303) (lf 900815588623450158) (lf 4362592303) (lf 4362592303)) (node (lf 6510223393) (lf 1130537659237564472) (lf 6510223393) (lf 6510223393)) (node (lf 3490079) (lf 7305793448880598712356) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 1153051260133146692) (lf 4630683653)) (node (lf 59926403964965) (lf 7896026202248525037592) (lf 59926403964965) (lf 59926403964965)) (node (lf 7047094345) (lf 1008906378532257846) (lf 7047094345) (lf 7047094345)) (node (lf 16040943787) (lf 1153022668803866632) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988677) (lf 1134996726899245086) (lf 11610988677) (lf 11610988677)) (node (lf 101716973740197) (lf 819741998834958366) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901350691461298487368) (lf 9298122895628379537484) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1153054011731837136) (lf 6789140490831622602772) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 118208171548823) (lf 900827140743299136) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543129) (lf 900814489111822380) (lf 4362543129) (lf 4362543129)) (node (lf 794649) (lf 1130531059751780372) (lf 794649) (lf 794649)) (node (lf 9445872513899808129212) (lf 1071964470836232224) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 53330676293657) (lf 1008923975214694486) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592289) (lf 963865983540953134) (lf 4362592289) (lf 4362592289)) (node (lf 1876131) (lf 1130534361642156102) (lf 1876131) (lf 1876131)) (node (lf 3391797) (lf 1153035864822644772) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 1153055658313941062) (lf 4764803079)) (node (lf 3154468903) (lf 8265042148516679974936) (lf 3154468903) (lf 3154468903)) (node (lf 1044949476249747592) (lf 7896125303430559924288) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127393965) (lf 1153035862943596552) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783713206178758790) (lf 94568939421740) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 918821190637289502) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898653896) (lf 1080987063388209236) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7852433461) (lf 6789140491931134230550) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 1135014321366990912) (lf 1253401) (lf 1253401)) (node (lf 417835) (lf 1080958476085788716) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 130849265942555) (lf 2056403) (lf 2056403)) (node (lf 1157563658807279808) (lf 1062977062656868384) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 125906229502117) (lf 6715326495137909162008) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 864790090139303988) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1071986461069115419) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 1153022670817132582) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 900803493190197272) (lf 1153051262549065832) (lf 7305658333200028598407)) (node (lf 1071952929991475342) (lf 1134990677303263256) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947084) (lf 8855446067257749012544) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192058031) (lf 8560181039900245147660) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 95662746656814) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 6641611587432091074604) (lf 105015777091735) (lf 105015777091735)) (node (lf 7986667591) (lf 1130533257969762312) (lf 7986667591) (lf 7986667591)) (node (lf 7986667575) (lf 8707908120375079010326) (lf 7986667575) (lf 7986667575))) (node (node (lf 84122774184073) (lf 1135017065582231619) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389140541) (lf 7379517380278345973806) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 1130504672680280102) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 7305658340891777351716) (lf 3260685) (lf 3260685))) (node (node (lf 8486322024707295297670) (lf 774702704026288152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 1008905279020580916) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 675614713043927048) (lf 7986864231) (lf 7986864231)) (node (lf 3490125) (lf 1153029269094957112) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p32003 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x482e2f4862ea41305b402d8d7107aa00d404287750ee6214442787e30f1e0fbc1f8813308ee13d40798e791d86012c0168099032e0dda903c305043a3e4a8ffcfa7043a3e4c8ff920584123e02901c2d10dd947f602f83d70a0210243f687f3109e20fc3b9879523f9480604c802ca3ff017c1eb81cf0c1e451c0fe8ee505ca0c147de83190a0a1fb43f9884f107e1dcc3ca816d23fb02140028132a3f71c647de51f98c6e19928fbc2650cf547d618281fca3e713f42808ee52277060489d51f1a3da18aa8f7d1c90cc147b63588fbe8e1b0f5438651eb8bd20fea386c03507e245b427a870d1f760b4476151e984660dda8f3c03522d91c3601a916d1f76179c38651e58e721ba28f1c6c90e0947762da86ab23b947863079146a3bf0f0478b51dd8c6a3ee28edc3d70c0613fc20451d985ca3ef427e8708a3af44343f751d58faa1fda8e9c2d1023d47460af81851d86140407a8130a39f172434551cd860e3ef28e5c1791e2d47262e486e6a2db0f542ef84f307e114661ef844722d9145e28b85570a31471e03e912aa38b13d41f847a987ba1ea2098c3d7081204c48dd87f2a387140452e43198c0614142044317862e0dac18c51c18bce18ba8dfc8490f0946f600a801102a5104e1ef8412a37720fc3ca42e380ee105a16fc2e306ca0b7a8dcc5950b4d442e03e910aa36f04fc2cc851482b70dfc1bd837d1641055e0ad801d02ad1bc60e6804d03c11bae1a28341144519ae37885bb0dd5199e33585b90ccd46d63a685aa8f6b21143da51b38dba1b7c63b51b1833a03e485f51af8eae16b28d6c5f703d146ae081802c8d0718dc34151a986c6469e2cb81b4a34b15d43ab51a38aee46220ffc3b9077607fa8d0c3b70621467e07c8154a0cf16dc2dc8682a0131fec42b8802a00f4024833871f200d4026390871b2011467607c811ea3371c943ac470d8d921bb2384c7090b861c32865d0cb0ac5466630c81fea32f15dc2d345af86da09522d6c5af0a9e16b28cac86d0fa70d843ef87d2a3270bcc43387c9909a1f228c8c5b70d05463e1ee85f707f946363838705061e144a8c5c3070a2546262cb85a6a30f0744116802ca30b1824340518387660f228c0c01f0ba545fe303840787ae101a80dc71b0e42406a8bec3d700d210228bdc2a106ed45e60e786150ba545de30a806f03f545d68b18806a2e71fb44278772a2e31c3c6e8516f845609ea8b6c04907f51b3e2e987270d9e158a8b5c6090c55212e3118a608edb1db4425516986fe1cba8b3c56b0e5945961ea83ee88070f5c2015163909e1fb28b0d1611e4e080478c5161842e082c787515f98b22b6c0dc8a60a2bb09ec342515787061cba858c6090c510b0635385ed0e6e198c33087570eaa0e242b991570b4e09342ad868721ce42c486e86e905820dda8adc3d50bb210d41f751599eb61c547a951578eae0e2434390e72162437411586e9059e094a8aac4630ad211ea85dc3b92175454e0c883a7024e06a23edc191075603240d54547870a19343994483904e20a43ed447d88fa151c241473f8af21cfa1e9c1cd008e17d416781e687a30f4c1b183d08ecf014c1fb4765801e1d9c3b251518c7a11b28a7c5a10e9245368538822a29717a41fa51498bd618b28a3c1cf060607f28a2c5e70c55450e30b86c9060e1c2a8a0c2a906ed44fe1ef84490c1a106289ec2a1062544ee07c8158a2731114897483b909e20ea89bc5f700aa0fe289ac8210fd144ce364870aa2631124897c60d2259441607d8376902b20fc40a4797a20a1e5a20ac3df082944b61ef8416a2570f7c895511fa23e1e5a85cc66d05011e763b7879c900b42e4402512b8c36105a894c61903f9449e0e781fea24b03e40a951238996169a890c577213d447e4318822a23b1724374511b84560a0220dc3df0835446688385a0a22f0f7c30d841aa22b073c30d81fea2270e2c1e7477d90921df2888c38d079d200643188008f1b20fc3c64837909220da887c7250e7d443642887e2a217186c0fe5109906e21243f2476f8ede2012883c85510494416431885290271db440951038af644061c581a0a14315ec85050ff8afa0e640d050fd87460eb45c550fb8dba0e0c39850f9863a43de1c583c8a1eb429c3a350f38f82213442c50f18e4e1b2c2b150ef845609f2876c60b0c5143ae2db87068c6714e464d46318c6216dc31950e983ae3c42873c5c30b921a02872c5b70b721a02430c58f2165210e43088631085438e3a390e1a14e214a86fc58f0cde1d0a86ec3890791436e1a690a4a1b307440e98376a1af0cdc86ac58f074619bc868d0d10785434e1158258a1a3428c3a450cfa18a0f0a866c37f06fa2d1a865c10103651efe42b87bea1930f841f18562a18f0a84115838f06ed431642a87d8a187278c55990c1872204640cf50bf834206741c8811ea17b0a7417950bb827a06ca3eec5e70c511ea62f983fa8d13213c3d446878d0e170434447718ee21f72416c66f0b1e1bec3a147638ec620b42da50b9908a21a23dbc8450f6d42de33890b58b261d22859c66f0e9142c61d98756a15f03e4016485590ae2152856c7d72157218c3cb50a990d61e7e414879ea14f218c43050a5870e0f22851c86110c61f5a850c0c3213f0e540d0509d896e160c2d0509b8b9216e41cc857d033e1d0408c86eca13306442c383a10351) (ReplayFast.packedGroup 6 0x39e603b841a8f1718648fa44178d92186438243fb81ea0594099400d9f6a1e2c30683df001a10741fd84171c4114360c28e9687f73ed43c583df001a107421d8fa10bd20fec73c45098a1a1422287c3df00f6143c20c4ee58c1a3b0e1ef841780e2105a73cc78b001a10748978fb48f171e2c00880211f4e003420e8fb5084247ac7d04835894218d4349867a87f700441fd47ad90a220d23c5cfa7001a10747da878b085e108473c8e211f423e040249209039201a430380930c12182c0af8183030a3ee47de8ee51d8613fc07a82ed02661e5441f87ad04ca07ba3c1c84f0f0520f6424883c9e2f09142ee847723d91e2e7d38e790f153a5e0228092825f00240974e79801a3ed421784211c42482c7d047cd848a029a3d9c8630f9a0d82006c00d0f6601c4710807d24091ece0068fa70f6601bc7c0806b1d2e098c303806d1dca3c5c098c16b026120be4f187af14211fa607a81650fc713d401f810c8f6700343d98f81041238823d9c07501dd1ebe1dd81ae8f173e041038f928f0b1804250840685fb0ed40d7405d8d921c1a006c05d1c423ed400682b987be183422684168533073c885422587820a4c52790dd140504261c48252801b3e9c02e8e211f6a0a6400682251dca47847c082b908a63e84303806902be0f5c0478f1702e63b0c07c810908121fbc42887e305fa39e401d916d23a63eea17ec06901c23a5c13187e906ae47640a942b9844a3b940af91e11f0218c404980431cf201140248fa1005e0054303806907ae0ae420487ef0fea2144410877b0f5e0bf4172835506ae0e1c0cd42fd8c0e01a40e481ef04ca0a147dc91fb014d0ae627e8159060e1be47de422582d63c5a084c4fd09fe47340ac400d9f6a01747108fa7053200342298fa101220bf408491e11f02181c0348e7900760f5c112835506ae0e1c0cd82d123e63eec20491d722d9089603483070fd23ef413291db1f721fbc42887e322da3eec7df85e70d5645aa084cfb500ba38847d38299001a114c7d082fd1cf200ec047809107ae3b940338501044a181c20487ef0fe6214441f87e30f161e548b68fbb02123b0c168835505ca04cc079811e821300ec07a84f5021108967d38ee50a02019c7da805d063a0f5c7c081cf0c1e07f417283051f7a145c18c87f3044a1c4441f87b31f761e5442281330f8603dc07a82b91d860b4451642fd9f4e0a64006809108a63e840708f171d2e019417e8f810c0e098c0988ee50f0a1fa41aa8357055a20bc76180f9224a47660ac91d58b3247461da81b4905f01941eb803f09ea45b47dd882f08121fbc428878b021d20be27e84ff1f7a1fb630591328fd3181c0e482e5060e07bc7de87b123aa476a3c2c60703923a5c03283d70fd21f84410884f0f5e1fb40f7840923b64762098c06507ae14040d3840902621fc400488490f0a032a17ece971e2e3e9c0e7860f228e07f4772830505fa14040d38517035e27aa006c00d1dca060c8ee400d801a3e043038069105e39e48e891dd812601240228fa11d8613d452d51d187ae06140468ec30a0203d401b84090fde21443c5810909ee13d47dd8fa10bce3ede1ee83fa905f010c07080931e2e3a5c0d391d0801b18c41eb81cf0c1e451c0fe862f23823b9417283050baa17947dd80671f7a3edc36286030a0a0c643f787f310a220fc4178795026600348ee8fbe85333e4c8ef8298a3f711dc3528fb6a3bf05ec78b47b9a33e0564186c3b9234d0a667c982990baa0c342298fa10bba1ee47db4d71819a46fc3f847b98e323efc7de86b10f710c3690a8f9285333e4c14c8ee5061a485a3dcc60b0c550c360e7860f23f607f2185c38b03350a667c98299242d0b561b8827a85333e9c9078e791f26073c30781fd03f60a647d383d724163e8417280670a02481c76180451cf200ec04880ed07ae0b940338501240e3b0c6b8826f04ee3ee4300830d08120c2c3f787f310a220fc3f1879522da04cc7dd80f305aa047a1f7c62b0ba608cc33e82808533482c7d0803b0c1e073c0fd825d07ae18c4317868d0bca3edc23b83ef0fd220843dc824523be0a62907cf93241e485e1038f80a41f3e4c0e7860f03fa483c7d392170c1e073c0fd81fd076e0b949058fa107ae019c28092071d863c5c0908f930122038474b81af0782069c4f0833b0e3e0f244ee82d51f75485e30781cf03f607f41db80431f26024c31780e10bce3c5c74b8fbb0782485c772830f0e263ef290bc121034e06bc56290db06762aca90ac7191f7a1c7c30591c11f75484e1b3827aa42318bc2dd8704a41f3b948fdc30f23f5482e307920988a6482a903c03f09ea03d41f881330fc21e3e427878ea3970f7402791ca85930b241ac51ed8c6a193a186c30d1f79472e24783f88a1314242b1405d9f6a017490285d5039e183c0fe862b0c5e0b949038fbd043a3e4c8a38ee523963e842ee91ed1f6d472e22291cb1f4d481e3079206a3ff050c0c651fd80be476a186c7191f250c2e185830d06ed017602e8fb4a39705b430191fc80bb01748e5860f240947c6428882f0b69472e2f291f08e1b073c0fe405da40a47fc02e8fbd241a3e8430683df1f6e073c0fe81fb23f60b941db8f93228e0be47728503241101769068fa1006a483c7c0805d041a3e4c38687e310a21dd48e58084a41f1834903c1cf240e07f2906c60d088a)) (q (ReplayFast.packedGroup 6 0xf049038ac48bfb130441a92350a8600342fe818506021c2c3efd24100191c2e24e8ed11dba167c90b91e086033b8c7608f1510a2069c30591c1241218bc7d78f9f0b7613e43858ad5060206ba2fec00d243e490476f82071db9150e91a883501da010c0af84c1001a17f43ef8e851d323a542fd850100ce10243f98815247a45542a18e9309e61c543908e9f1d423eec74847df8bfa48d441a84c1001a1f7c8e28851093a3244920925589fe3bba428cee31e2a48dc91f81a7193e48ec56b484d909a3c523efc00d0fbe490478b47df9dbe087c77345fda46a20d40768043098221440c292531d0a3a0c74c8e8f1d2a17f4034850108121fbc88687df22aa3a4a929d235106a1304006922124823efe76e820b1dcd21464288fbf1d21214691a8835098221440065251877206ba428cf1710a2490476f5239a4723c52422c2a3020520d600688451069493e2a7819ea49b1aac31451e38c16478a925c06f0c1e07fa422d23501da010c0069233108949264288f9504163dea923cc9324762b4a922c5730926490e2ac85a6a48312742808c90a47f14042818fb0a137202c3f2484d834e167c56c4835909a01c441a909aa47b167c74447a18f4215328aac71b22a948ee2cb81b0a473140476852378b3e3c527d6c49f093a3eb291ac071082947ae8f58f9b0e2a3e52919c5e91f6d48c60388834a45f11a404f522d9ade158a915cee7034e3c62914cedf034e3c42913c04301d948962399164a44745942d88406a43f3dfc1038f908983487c03684c1002a05640aa83b9008601140da854f03393c5e78b8f90a4433ea41058f7ea43f0234260509b887e10cc7d144c180da003484d84150982024c0c18e911f223c442cf8427093a324c2d692051f321e1490bc6310fe23afe3469216898301b420a909b001a024c0c1817f108a3a447ca8f911e223afc2cf80650bf6127420387ef0fe2443440587df098e13047c7869b08de47f47cb521d86ce067a90dd20f22fd48662fd8406a42f202c26352158bf61a84203920fa2ea131a8e6c6a10d323f0a84dc00d213601b420a8e89239a3c5424e8c9109fe3c8418782071e1d456e239915aa3fb17bc1fc51eb8e3247aa8fac6a10d3e3f028f9c3b7062547362138f14a1370c74036800d082a473484d91fd0b5a481c8fa920523e5481e8c68630a3fb10548fe9207093a167c64f820709fe3a3c1878ea0a40f0c7474a83c1093e167c62b8fad07a248163558630a3fb167c64951fb876643da84dc00d21363244428830f1e2e087c27f8fc6a3eb0d0462851f390ae3a5424f8faca3d71c847e351cd801a2114426920b084e081c7bf51cb815200b284dd09b1e2d42c687290b0a31f439c899518d8ea60f423dcc0f90f7145567db85f31d3d426e24e8fbf8e423a6278bc7211f51218e2bb819c90af127424d8e9c90a3087c1038f82909f18540fd484d8866109c7cf484985ca055a007c78d001d211621f84271f5120fe30d8418906b183420c483182ca481a414c6192319209e03c91ca9043180441a481f80aa463a160c63705812076394909a90370f748e648198d263c5a18cc3d70631205e2579154835706440d541dd838e07721f5c3d507d50fb61ea83ec87e70f541f941ad832206b20d4c191035107be0e481ee88130f5c204440587ae1012205c3d708151f7e21c8fbe8f431f7c3d047cf90521f3a3ffc829104d1f5641487fe8f131f543c447778faa1dda3b5c8210ed51fd641087f48f0320843c047fd908a1ff23e0c84d0f811eee42b87ba8ed3215c3b447fb90ae1fea3e8c8630fa11f1643187c48f4b20fc3d2480b9092202a272c85109c90a7e428829e8ef721443bd4761909e1d822dac8310b69153640f854c901f206c2a647d1902e15323e7c81d0a991eee40c854c89cb203c27243618fa20d823b4c7cf06c10a7e3dd829e801f1da400747618ec2003a3b5c76b001d47863038069093a101a8efc61308251e160328784a3bb10bc8fe42e387be0b8a8d6c1cd235945fe034917ea2a30f848a8473f8e4a1cfa3edc5910fb51d9e1ee8766a3b30ecc86e514b87ba452a8a4c60f22911b5639386d4846b074411a41fb839e07ea0fcc1cf03f111b61f0846ca13306f484c41e9839a07a20f3c1cd03cd078e0e681e283cb07340f241f7839e07da1fbc3dd07ed0ff61ee83fc8e7b1c9439e473b8e4a1cea20cc3df08310aae0e982aa89d70f8c27541e1839a07823a0c7250e810fe61ee83f887eb0f741fa430f80f20c3a287c6170a1d475e03c91e0a22b01f488a513787ba44da8e9c06500d23a3a8e6c48d07f1472e0e7815701b207da8bbc1370059096e068802c84af095c1b3825a8f2b1e5441f8786a29f01c420d512b8c2e44b27dfc03f1f7d431e0388fbd8c2644b27c9c07122553e0631b86609c4317bc8e54271876e431a0fec06f039e45dc30a827104ea07f2164c3c705910036710800d0e421c547c98fbd238a453c7c051c580de1e2a3d8c7d50f61466607c802d017615ec234849683fb07f417c8376a29f082c00651338c221c12894c585229d0c3e0e7830f225107fe0e781ff035d442e0e783050c3207e23c5c1cf0f153efe1ea85d923893eee30c830522653ee603e911687e30f541f84fb587260dda7d3c079039e0c3c8cc4e21801a08847104e97839e3a5a7d0c1cf060a442a74bc3032215) (ReplayFast.packedGroup 6 0x46ec183860f23ae07ec38692391da21c4412e82e507f63c7c7918eb30bce0614164862b03fa1ac478e88211e35033e1608135238a07fc032800d093a0c0420e816923ae033c3f884050a024952067c06f0c1e07ec12e91d7237e202c067859f0c0a131a0e2c6f914e105a600682c1026a47140ff8065093a0c0420e859f242a35cc7e387ab0e2207f47e28fc905960f1c0488358826b07fc006849d07fe0b0403781cf026a3c440b4860f03f61c3438f8719076e3c7c79085e70d920c3c1f79239134505a67888f190e2e1c7479084171e3d04d600681ff058201bc180841d02d2183c22981fb0e1a097417287b10de60c3c0e2866d2276019424e859f026a3e3c7cb922908e2131209ac0650e3e05ec8ad81a70a0213043ca8134838b0974006849d0b3e1ebc0e285e50fe23afc31547b18602107416081ff02d2114c307800d00ca1ec489d859f0f723e6c7c78f9723b611c434f92050fe11ee638f87191fa63f5c2f386ab0c551ec618082c103fe05a4037860f0e1a07ec1db800d00ca12741408367079210742cf87b11f363e648ed8699241d1ec60bd83c10122292a3d7c49d0b3e07143f891bf101613042638eeb0d223ba20e2c0650f0a10142808eea82d307fc160806f0602003424e841d23d6167c30c830f03f609740e28f95078205a20e2c5fb0e4204c476f41699dce48ac0b484c1038a1e1e3d287868f5712747e191cd241e1e12385c5c10cc118fe31f85b1813208d20ffc2c10b620fac7d4922703fe1c2c7c841ff8c1e3c5403791d7238a07fa385c71f0e323ebc8f18fb08b630b0430e83eb1e2e1c548e28fb083ff3b8c0ff81a702d648fc4f544c180c23eea183c3071e310fae160806f222d0c1e90b8715238a3c8217fc3b5079d0b060068301083a0b0474782ff1d2a0c1c30391d31d12167c90d885709823a642298e9322763a6c23885dd09922024403910d22c60fac290840889831c5438d8e76860f1a8434f86991d323a6c89d8e9c85ff11341058e9885830b04032800d093a0c0420e82ff1e1e0c1c7c184531efa167c26084c71012201c8869163080e1e1420285b11f0e148489d83eb08e23e12260c00d0d3e1a647c2913b1f0d0c1e7878065093a10742fd86a1080e1fc4405859f098d0bfe00682c100ca12749138301083a181c8f087f10fee46fc3d8830708a6098c06782ff098201948f087f70f62181c13181ef05ca12743f891bf05fe033c066800310161fbc886916d0c0a131c2cf87ab1da1181634f86990c0a1c2c89d81a71e351eae17687ec8e1744ec77446059e3a069c77544c19e26069c770430786021074160800d23c21fdc3d887f1237e181c032849d244e098c06782ff041648aa17fc849019d0b06180841d001a0b047878f7f0b3e113403888351f061a8426388070f063f4438a871b1dba3e2c7c48061034e1c2c06782671f0d0b069138301001a0b0422692371e2a098c17f8ee3238605ac0d38fad098244ec2d6923b1f561aac34f89ee85ff0c0491382c1089a487c1318f15001a48dc229806d0c0a14bc0b98ec1008a0bfc3dc919f01f226fc4e18bc707760c1a302cf9f001a48dc20e86051f5a44ec7d584710d3e17742648809221a0fac29084f515021ee47604605801a48dc9088f9f1d8213d453744c193da1ebc50d4307a40209ea160c063001a0c0420e82c1102a115c26091610b3e082c773922b04c605ac06787870f061e9440381c5052e131a160d2492442018c00692270602107426091610b3e082c13182c102ae0d5c1da81b50b2e33342978a728583003417283071f8e181438881ef1f8a3f243d5880b098e47d416091cc9093069442481eea44f0244180513b8c121794352862a9f77069c0674e779f763a823f6cf210fda3c7a17fc00d1f3e39dc239919f0f7244ec17f8307036a3ec42a7855909261be465d515ba2b63bba260c07109813f469138f828983127c260841b0e2a185c3098fd0a44f1c847bd52179e321c847884815860200342238fa91e2a3b8c38a871b034e3ec47d7870b1f5a024440a43ed89ea0fb2908c7b914e548262f2862aa40b202c26451c3801a3c5477181a7102945d61b381a0a2b73bac3858eeca2ab0ecc1e651438c26106a76ecedd0e2a1c6c7c591431f113eee3858e9e906b127c20d86131f0d130624f841b0c263f0a180c4c100de0c047dd482fa2ea130a406c03b22b51c2e3649132898320d418084c1001a470c918870b1d2a203442b8e851d1220bc0b58a5c905f182428292111d41203638584c11d0a20d418091551d111c2e406800d0602130441a91c30e16003424e920514b1203600691c3246220348e192311efe130418088351dc63c540d3882f240b324409581291846494456951c3a4a61304742883506023a2491a8e9502d6470c742515582d62962417c9e3105e06bc0f683b9146d3eee91380929f670d8c18d4851809221362f483f8901b3eb49028fb2898b1a7c26247898c1618ba262c0cf098a1e244064815a46e05ac539923b13cd1f7e0d783b9077607da2a1c38b033d0c0691a83011d2a130474285010a8620d40068e890b3e327c2d68c91240a215a2fec03f22d90c062a19235106a130400685fd249620540c291c5060212743ef9255192120560068815093a1f7c0068ed11dbe167c1e08c93240e314240ac00d1dc63c547c8884d034e))) (q (q (ReplayFast.packedGroup 6 0xcec5f74f6d80a20782791c4d90c613c6609086f306293c5e2f581e29e2715dc8804f098aee0682775c07b08293b9e1d8834b07993b8e0bf919e9dc317ac76ec04703c93b4622692309d9b01cc8574ec18dda1b9c1508fb490231f4427dc81109f53afe07d82aa9d6701dc7de4ead8d5a18b2751c04d01e1089603a82249d0b1ecc3de82b69cd3012c0cb90d923951ec62e486ec825f01340f2402f825e39a40178e850f6241f410a8ea31f99213e028884e9d4717ac8b546cd8d9a0aaa750c079228d0b5e02885f505ae079a74ec46122593a6e53a84af150d3a5602783f69d270ec486d4e8981364542742c02f0f6241f435590929d0708d41bb4e818b9216e43764e7781f20b3408f4de58bee01547db4d718bd2113c40d4d2380aa1eaa4dfc0530f51206e027881a909f17ac424c2cd03cd20d603e9138904301ec89748158bc645923f4c60d10411e962f192248f1f0a8418a420f8c1a0b8a017d08b025e39a410787b120fa1fa40178e81009a1e9207ac5eb0c5d00be3d8907d005e00440978e690412087410a8fef202a3f3430791d700aa01443868f09207a3b34172805b02c603d404287750ee644343c7813309fa2054837913f0a02416240ac12f1cd200c440a9058904311241714815a26241bc23983008fd31fa47e685eb083a04bc73482091fde1fde307862e8fd304bc10a8e688f6304bc1108e6887d7186c0fd40318c02017c018849b07d6101a107c12f1cd2083c3d2c2151f99130602c84c0841f04bc73487a5202a083c1048fee8f4b04bc10e8e68841f422c0978e6904421e9483e906f0bd6183c107862a8f4b04bc7348de5044241f42f587ab23ae079c02b807d00ea3c2416690591d5a3b34215803302c613063c283eba2e60212127c2c7049d083e35b9092826317d40f3412f9bca04bc7e68047026201c41f5907d041e3fbc14c84c10c3607ec13887e889830fac83e812f1f9a011c3d881e6841f0fac107907c892b153c28a440b8b6e44b21f5c4030261070609c8102826307041f5849520b204bc7e680471bca17ac0f3838f0bbe3fbc303806902621084213903d20de44dc07280e709aa134c7568e8121a618b413180950c12422c25080cd177246fc29287f1081504c66f2812f1f9a177c7f780470bd6079c0988ead01c213041f5838f025e1e947e64131a0b237940978fcd0bbe3fbc3038047092a098c7b68131040e3c2480a87ed80da060c04945df808e01bc3d544998bd607921f5c12f1f9a011c0f285eb0bea0fac83e4495825e3f34023841d092a126483780e501ce11547568e8120fa02542ef87e983ca1ec62fa83ea8bbf40f4740803b025e3f3402382370bbe079c2fa908f22da1fb43f245df825e3f341c785df0f4b0b340cd45df843e405224cd059092a02240978fcd008e379425584570f5617ac7f781e703ca0e3c24c84c1840e405224cc495207a10740978fcd07a60b348478ecd0bbe00fc3dc87e122c6478475680e10335125622981c1a0fa04bc7e6871b211e1c841e99014825f04bc0e08453042e41f20e0c1c101ca41bc09780e103aa095c74082410982126424a44c180d6111c7de912f20de422c34c907d0d7a10fc5a241c1838212563d88f0883833ab40978061038241bc7b6859f0fd2130483e87a50fee109c24a47f78b3e069c09092468f4b127424a44c1825e3ab403081c120de3db42cf87e9034e048421f87a520b201c4923849f09811fa620e844708a6416483e87a5893a485224cc12120b2145c28084271681070675680e71d023db40b580a3834e0254120803900c2028c3bc877f0f061e94065828b038104be0e3903d0f623c2410b8201042641f47f7901500de183c09780e501ce11547568e810a1a470403080951d9a423c1588498825f1ec4784903d1eda05ac1008fef00de085c83e860f0e1a0b940fd825d03aa41bc219812f1d5a03847408257061e1fa4120847301222cea097c59f02d6069c09787a3038504be03087830f1e04bc06545578aae169a3f6c77d01451fa6255903d03aa3a0412b830f048211cc4fe47b989ea0fc23d8c2170402084c83e8fef23ae4052127c24f03c11ebe304924c8f57183c2f587958e1a07ec0f3827103c91c762fb81e68c770e241e4860586da0962263c5f703c9131602381e089833ef48454499807e0f5407a800f0fd112567729058880701c415c43ed872215ec0cf420f840a083c7e6901507a60fae38d908e86331da43e382f2861f12542a98498860300fc1f642c18cba1af212dc0f904b6467a112c277109d033e06782c10602107400683eb1d2a489c1878e8500ce140411291c51d420c643f991bb0806215c538816b1d11100e691806f0c2a07f438682e507f63a0c0cb80ec844b033c1f58e95061e3a14280800d0582489c748816f044a215c53842259d2201bc30a81fb04ea087c74c84031506089474444038d563a8a187c0cf0602003416083eb1d2a0c3c7508e89083a100c74c91d70e323a42201c30f1d4213fc2cf860300de100c30a870d0606087c74844039d3a215c34a920f0805105e1a583c887df140476f424d849a0c1e31d85b085970ec41e542c9807611cc0ffc4c31012201c8869163244505a6032878504ce35c209ac2330ba5033e160806f0602107400681ff07fe12740328135238a033c6a88f210c06101c3f887f3107a) (ReplayFast.packedGroup 6 0x2b4426885730b5615fc7e8508ba116463456c508b92e62a4c8618add070a2b5c562856b25322b441c5864d07920ec42c2873321162af295acf8315a94ace4b9829315254a36082819aa5170a7419282b4a2ab1b748ab50c392e62a4c9458381156615f456b8ac5071a067c8618adb0e9e1cf416883d0a18725cc549928b07022acc2be8ad7158a0e340cf8ad521861a348aa853515b145561c687510e7a0b448aa928ca5174a6494552b183c617d42f88740a55f0d341e8529995ae2b14881c0bb22054a3656d8aa5255e18c4310868721054a2e56b8ad1251a219494c8ad9158a1d441c6928b157a0ea437d83cf07662a943a292af8cf22b4a952c5851f994a364b98a93255e2b5c56287fb251a1d443a78ad915b615a432584bd25494a3656b8ac5071a4a342be873ca51b15f456b8ac5071a4a32957c0a121fd4a3636b87bf15ae2b141e8831d033e04141688ab3056e0a7494652ad8c9a15c439a52ab8732443a954c5710a8d2b5e56b9288a54f0d7c11c82b4a54b11fc2318ad2a547118c23f4ad78aee25cc54992a30b4e165456b852115a94a8e26e829515b54a862ca85aaa53f17b48fc529d8e9a16b294dc53915a94a662998ad4a51f07c48d0497392e64a3a329c6570ca6174a94bc08d01e14a561d192938b164982948c3a30e8d4a3e9029289a5122b5220bc3b1082d4a3655e928b87620f3a944c53315b14a1e8538f998b0a3f424b9cf9912e64814942d25d18ad4a0e1ca80b90336044408b8087230e492a940c52118a949fe1d79260a4f3134c2b985a6816b02d493c527da14e42ce2c883af216549ee3388748a4f302ac01652778ab2125a934c6f324d111a62349267892e497e249925b8bde3eda8f5c7cf10b925ce7cc91eb240a0e540de925b0172297c0d090ff0336159465381050232045c0888c9917da1b841e0837f0e6221643e0897322160af414e81d51852499c92f5275853a1b84885527390a6429c938c5931fa149be2ae84969f633ec423c526d88c611e2928c38f24a102be2bb9121033e012c0578111005949ae14e910b8706442a847c6fb0e8e423c3915205872a4812934c1430a29499e11583b704a602ac01681f101ae09ea932c0e704b1498e3a69220a4c31be43a3525f85162e8a92ec53318a5496e49f81bd12ed492e05c924aa4b3214c87d524b83360964129811723c548fe2c880c90359489e12991e38be2079a885c2b70f822164398509782320b727fbc38910953e668f19227071248fc77383cf07a20db41d9834d1fee15f47cc4ff7863a164c1d78ff7185a2fc49238ba69fef0c747fb8c2917a615ac05c83830dba43ec0cd825310b204140ea87c105793fde2c986fb0cd648a45b89097221607b47fb523fa4ae478c91383890eaa492c1a5834d0cd602e40cd8181030a045c07880e90d6e1ad412c90d304ae08b40f380df0b7616dc03b80750e0e145c91f922924823fd41059084a47f19ac91f5257817243fa925d24b24ab329c2998c9ca49749542c983af07120f241d891d916e2492c42990a70e923f4433c8c22a49748a49258c9924222fb2925d24b22cd49561c49250a4a707b417852518232493605c819aa497190405c863aa48f0a7437d81ed05e21f244338fd0a15f137485752418df21bec613523f985a2fc46518c9d0df604b436f8f0ca47b1b7c64e523988c6129a91bd243092d48c6310872296e32e9c5b88b9f16fe422c908522b8ce219bc5ce52298db61b745f45227a3d6478c90f522580d6037a911c753244313742d6521f94be486e2998a5aa41f3f4436d886510aa459a8f5c1b90376483c8f552178cba485605e8258a42315bc87d520fa3c647d2902c5771f31480636d872ca3eb14e464c51eba38615dc62b51e381723c4a8e9c26305dd47363ce84a6a3870e547cc51738b2e42ea8adc38d10953f061dd8fc0a2a30ebc3a39147a15206aa89fc805094544ee2c7913988c64292857c577215d445e33c8748a1c7219442a90faa15f08fc1c48f98a14b1d2440284a69f0715bc36d8730847f15dc26c823f070e067c08c8f82a1274384398508f8eda219a845d0e11fa141f63ea886aa0df16542d44fab8f9e21aa5abc5750ea20e345ab423f847e1d441c684d30aea2d5e39e910f0f6317b43d8866490970ecc1e7423f9096134c5ab8fab186a32bc5fb8cc50b1e08fa80ad0150f793f1e08285498aee150a11fc3a907020a7419286dd1fa221943df8855056a1cc43978549047e1da27d5cb5710963f1c7d58c4d182a0a741c0858f0aee0e2c0cf8105202a1ef419282b720b31b7c671503d8dfe1d1a80ad0a71fa13eae5ab8fc70c9a15c423184ab0aee0e2c7d581a09fdf163c7e8c3a91f9b1bec3a34fc796ae13642558c951802335c1c085710c9a332c1f286e10e6a216c3fe847d01423c4a7e0c0d9234d2d5e42584d316a22ca45ab8b6d163e15c42c783a90df6438c87d4fbb81b20a027dac60f03f1212e1d8884b21ed3c8e30b8ec2909713642698f231f5e16943a88f7f09560d2c1e38f99109615046458c95168a32a40d085710c9a118c7d5c0a11f56151a7d8c7d510b9212e3338a3114d62a2c4258a070dba075c326907b1f8217d40f14faf8762444a7d6c46d0ac53eae42d87fd08fd3e6605c81a09f2f08bc3304f839f0629847cac53714f93e0e2a086329eff0ec41a390a49efb)) (q (ReplayFast.packedGroup 6 0x25cc4f18191047e3df41d0859324c22dc436f837b0aee38143a3886510da1efc42a8f830fa6234c46b8b41168e46e487f92cb015202cc0738111005a05040c647d3a4c20dec19b8295050e4a9c8ca87d305363e4c2bb91b90b2a4b4426e90ff259625f44bc8c2b174a02a4059811102864a3c0164e0592e63df437986fb052238120f4c5eb03d13e4e6509263194538165918b410286145c0c68f93062d2dc62bb8b7109a602ec2d388630ab2045c9334b7192e62dc49318c9b052a2cfa5b8c97313c608fc1d0859324c20dec2bb92d10b2a32746438b3f1c0a48f45b85261a54a2fa495285770a422fac8dc84dd24c115363b8854ca5a3169c2d492cf89ba1d5a7becf7d254b15dc86050b982324b2a7bec23f13c625cc85c8f7ca53b02ec87f50b9a54a15d48dc90b9253a4b3c5a0829519414b3e96782950a422cfa967c52119354b3637c84e308c615b47d58746a54b137495290b8a5970e640cf52a5852e0a445a25261962a0a545f750b98aea314c85c922ba3724a0285cc4dd18b243fc2558b2b014202ec6278c510c96118c2b6847f1faf49f43fc4f7d863a3df411f897316562f6462d83850aee3f5c7c18c529faf075c36e838510b2216c3e087b51cce0ad4082835f033a0284124864d0176313a7bec97302b60a5c7be8291168d3df62bb89e3074225cc1488b4509ba46e45a085930df21d1c43288551f062cfa702d261192d329e26991ae974702ec0ce4b71a1c24ab211fc38b047d0d862ba8e04847f25cc4f1823f24562e8c2bb819f020a04645b8831d0696488c0c88b4519362fbc61583af0b260e0436f8e670df60a743de87c106c2429c3e2822704521d2c1788ba517a719b40f583b304f92dc62bb819f023246341e883c9082e3df45f7875107360ecc6158593248e2dc25d1c38b1fae4adc20b8ca707a20f3c18e834d07360ecc5e98c2917462fb42c9924697a742e45e94ca7882e329c1d992a5065e0a145bf52a5882e329c1d983c525960dac85c8bd3212f046484b819b05b202cc2fa81e4a02b18640fc4ca7882e0f2486d831d17a60e0485c8ca718521b742c9829d03ae405415a50b9870248f49528c2d220615ac0eb8c210e62193442c885b0f821ed485c52a5a47a0e041d3829d254a075c15a52a5a54a1ef2962c56b21f548f636e923c9faf4adc7eb8ca50a66326a7ebc74f07a20d341c6884b082e15f487f819f0e7a4b1437881850caa1bb43648fd725970a145d14fd79fae14cc6124fd78df63f5c10a8e7097a72fb45f88bd30b0e0e142b58fd12452424a964c4e902054b1e3339090a58b0e3488752c3871a1d441e752c18aee16a2189c593075e1bfc189522b847e278c4b992b9052648ac1468b04a457164c1d7922b168e0c6458a86dd0c420cec8478b23257b0e2c20b522b8d1a0e343a8884b0d0e18c491592bca57f01d40fb52bd8c42420a85ac3af21694aee3aa83d0a5730a4c95bcb430a662cfa644cc870a663222952d0a725494ad65f4853317d94ace3468754a1871b7485bc75521213c161d590b69ccf0e040eb833b05792b765d18533173d1ebe08c819a86330ecc86d423f93c625cc11f831903760e2c8fa85771e261ebc320910315ba2cec3238b471c0b1d448874add8aee0e2c324864b15ba1d446464d498ae21cca3d7d10312e608fc34689e3063206ec8fa838b0aee3c4c0cf92b30ea2199c025816b02f214e43d7922b0d0e3c14733806d01251ebe3a8838b0aee067c2c983af0d1a0ecc1e492b50e9221ac3cf81ad018a4adc87390e50f5e352413d82330d02184401787110e2a41ec16886e89a93430c6a481fd1c094ade78290c305054ad63378c8ea5671a34425922b0d0e4234333873d0bda19942e4929ba4060f428cac6fb053a46543a3529983e20d5218cc319243d430e181807922490c664fd90c30632298a861d10314ae15c42c9929886330e343a8884b05122842189c12d0e9642a40d6423f92e6278c18c838b047e27ec530875310960a14508423f92e6278c18c83130ea216b426e823e86273c4c054910324462d146458ca90c9a15c4654838512f225f4789838b0aee067c0258105075e164c399885310b2429c3e08fd10e8e30ac37983b121860d1c1508115062a0c4c03c802ca18732a464d86db070a2fbc19e8a3783ae0af218cca37194a297c5a1838b220632242c98319194e0e1432685710e66214c42c885b214e1f043da8fd118520ec47bf83c921862fb218cc38b075e06443a7857d0e7a212c1e883cf033e2e8c18e82d1076208a45f68c2907021bec093829d063128de0c88587037627ec530838b075e440c52b85692532298c3a7857d0e7a212c1e883cf033e284416883b10452289451b8381254a0a748ca52998c9a0e141c5873310a6216442d90a70f821ed47e88a3707623dfc1e48a2521870c7436e81d721730af415a810506be066c0508248a117031485c4add8c821924325910f0176323256cc07903ed2b5e2f881e293c72b5c56292b315b6278c18e908a956743847c149e3a5662b6c4b98a9321862b7456b8ac52536278c94c8ad91566161495a8853214e3f4455e83b121ed4ad64b98a9321862b741c292b4956715ac1c2834d06962acc55e829d03ae1b7487d90f3a1e60ad294cc9e315260e143a9918d069a0d2c5598abd053a075c36e82b50f7a1f048538859255a) (q (ReplayFast.packedGroup 6 0x4efe2f68662a77b01e413f53bb83a2073c13e5147a16a0ebc2c99146a773043459353b78dfe1d2a8f4c72923d14ed62f2862b0b82198a175d0a705d619b485a42eb874e064485590a726020bac06287b3044e0a020a5c14b028a00b29d9d3b100f209ea175c3a90b264c8417581a8a7630a0413d939d8c2a1c3284dd39d23d512fe84d84bea75f14e466c46d98db21d8a9d6c6c921d61b9a9d5c4e90ac5263e4c7899300594ea6864857b13254df6870937c9e33164c1d78f18a74f214c7c14f19a156429c78c42df8722047416f804d03354cc61509330a74b04147c9534f85b617c49a753a3870a3e0a9d0c86b0e9519662bc86590e810f361e682da84d30e9485387c504d21eca40ac74b0cf22d520dbc4711029053e2cc814f036d4e061da90da862b4e0418a539f8b1e31aa9cec2d11f254e6e3ae910ea14b15f47c982d10e8116be2c790a487970d041a28a5084a309440d142bf8b5e0f2a125c38f057e092a9ccc5c50b961a021e6c36b07994e5e3a7865b21714e563378c6aa6c30ebc2c9936121694e4e3378f72a723399410b8e28a71f1554953538d8df2310a9c5ce3704163992125c24b06ed4e260d9807303694e1e1c7811d017e066a9c2c853214e40f267accf5043e33f29c1c6e705c14e0630c807503f54dfe3058706a6fb0eb4949537b8cf2334a161c2c306ed4de60368158a6ef0cc4528537580de1c329b9c58b22a14dc609382f2a02b164c8a941f7a02a44540fb80790a2d4dbe1ce832907854db60a681b0a6d70dfc39853698a961d1a134c2690e894d9e2c78746a6cb197412b473f8cb21cfa88bc58f222d4d8e0358073031121b699a886c821f471c28b410b8282103c28b4005821e00140855361a15206a278cd3211e3206a29afc1f321dd4d761d1935ca11742d48459300a4ef153c93b535d90a6217c174c2e9266945de09d917684d30d7c13482f081bb215439940db81ba036a9adc1d505b10b0626682c0a21344243275359822a0474016535786860cac520535586e20d9c09a535386e20d9c16d40db81b600b29a8c11300590a9615286d4a69f0b6c16e805103c94d3647288e90ba527364e689cf0ba54d2e3248b4ea6930a8c016534384fa4d0c1404135a1b204d41bb5347809a12629a2c0750f154d0e03a870ca6830f741ef845683bf077c12b533fa5f6454a99ec04f07f9453e230914f08ad4cee03781f6a6730afc1bb5337859a095a99ac77107854cce1d081aaa6630ee41bb532f8c8e3522996c4c703ca011c23052a78722067a947c67d0cfe174a847c3a9211d4a0e92892828593107c164527b87024a9a907c585241d45461d6927a8f7312bc94747a58b264542018c42b006100e601c87a489cb00fc3dc429f87b613920e5c1cb053d4c862c99320a07b0ea481e4815808220520f1c5f503c5479e21d91e69dc701b477152ad870a4ab2127c04d049d4cae1da91a6a0371284349860104ce18d433d46cd8e2a406a162c2c50d994c562f99314898f01542634361871a0d828f5c57d23d521462298850907f01f441f51ad80aa46b2993c3af2156429c9935329876a296a993c593264206a437981210a294c962c988532156429c0d5932384ce42d2990c3af0e8d40f62c5903c85d3164c85590a703520ba43a340af872a02ba98fc38f017209c42aa81a2a63b0d8c12a400f812a00dc007531b8b1a04a40d451118e9e44428a6d14d0e8d0c4609e83b906214c660da823ea62f0dfc7c142f78af6068217ac2f706ba0bd21adc35b101d1b3607d86cca62b014c1fe531388a63b92988c06d01f205fc0ac530f8a8214fc2978c9ea3df17b48f7530d89161982985c07301bd46060109180a23344643995309891644da983c04d260d1dee2f2877aa60f17c412881e4a60b06ec0dc8954a60713e45da53018b2606aa97fc01101bd4bf684d9164a5f742b41e143eb80fa0faa086c59324e242a48a9400f801e043297cc6b30c554bde34b897c87f317bc024845107f14bd622a8630a5e7024431752f18936001e23980068ef71ac43154007883e00ec26182c91012001c3bd80a4a5df183c315527da13a49f44114169894205a2976c05f08114bae31b9178a5d30f741ef845ca5cf0c1438343f989160fe2972c5c10cd1028e0b080a2a5c7025405252e1907244d48b252df8fea21028dec30323794b7630781faa5b7080400652d987420f0a0f1c2cf03c54b5e0e881cf04f54b561b481a0a5a743fc0258f92a597051c0a6802ca55708c4140528f8ad24a8a93fc6550ca2174a933c6e30dca174a8fcc3b90b32053c0d9515f8b8616dc37650f188c21164306841a9efb0ee409e81ae94bb166409f81b094b7166409f81b2948f0ee40a581ae93f715742ac851493c71aa48fc4973837a21c23e9c241057908fe4f18a4703721f4c52d852113c608fc3e990f11efa291c0dc8a5d0b2a25cc4fd8577052a457c930c4dd0b4d48ae2db85c10cd21af28f5c3990e79291e11f87d3148e14e462950f1837606f45234f7d98ae06e452f47d3847e278c4b987d31ef942e62be92aa9f2715f49654f7da50a06f41488b429c0b1d6c84842838afa42e213fc28306da09fa3d7c3910f5d2dc632c84909683163493f47d3847e25cc3e9857718a648ac59584dd052631624bcd0f109d5151e8f5854691a747ac39944ed89da1f423e9cb710a42) (ReplayFast.packedGroup 6 0x1b3c2fa94cb8e363632986c7290e4a1a34350869d19f64c3467f54c98e3636c2a63c71b1b8153166e0870f1b85506e3938725059e506aa61c41d1bc9530635b8d06a7c31ca439383df27c152fe39485610ab615546d98da707be1b3aa5ec7270e4a1b9aa5dc66f174952e623b9164925f1be449754b7a96e33dc2178da6a96f108421d8cf8a6ff1c9c9bf54b5887210fc6d454b39ba21c5c6cb54b1885a10e46d3481b90360962a57c5f50dcd354e98c8d52a95b16dc38254ab8e521c9c0e683dd0bee174a6d1c7210e2a368aa54c7211b29529e6f284cb103d4bf623885dd25fa132225fc1b708e212faa49c38d2925446625e86472231000620f84710bba101c0009164a94b183431753a18b260eb43ed86790f3e4e82866d2052199528e3389128a9430e143249118a93f06cc11f45e186564f620eec597076a06ca01ec03d0bc207729e7c2cf279d5276a4e949f1cb15266a4c904d086640aaa4fc43b20555276210842f1c9952661ff8427293145f605d830e8c0f181c8be52e188ee00ec9708818a5bf4b7c80d549ba00a10847ff5499a06610848264e0382d6380aa0ed41d1821525e3378a76a92b2d7c3268cb6a29b16148a642bf87120afa1e6c3870799524e3a8873c82570a740955491869a4aeaa47c389082d1cfe1c6874f0e7d52363068412862b0dec18a4251875e06b2125c24b0aaa0942a41c1b9290516361d3858c999b16146665117875a445a9c7c5e725dd234e1bf88d2a32b0ea48ca524b872a492a0ffc41f03fd096e039825a90630f5441851198ad64462163c2cd271e0b1a992c39f2649522e0dd889ea91314fc4ec5487870a1cc206ec37f01b9521629285311361070608981c0a9070e8498d5353a62a4d4a99ec61b0ba538ee247933c9c7338e42118e3aa9033ff4212900284a30e3c1668250a8ff16dc20c547d87261d028a6d14d0b4151ee2c29290a8f304640c74e2d84020854716546d839a51b2a3bc57d0e8151d61d1912899eb33d410e82211b3151ce1f185cf0b8a1c1c2885471a6b2067aa37c3e30b9e1714383851aa8db074412a546b8be219a20e0c4e9038151a629f8a56a39317b48e4866885b7179c2f582daa8cf15ac2b38c76a8cb5194526852918e1519629a851d149d518ea318a7f0a523372a31c5350a3a2a12576c5270a662bb24c4c5690ace2622a30c39324ce1d02a2fc57b09213e9e7d38510816f02dc01642a38b7e173433441c185460702972c5b725c94d460259350a8bb17bc1fa533d8bde4cf2a2dc04526a2024aa21d4352885516629f8527267314cc53c42c7858e4ce2a2bc5270a6631c2a2ac5c309d5514e09f8512a8a30df41bf88f0a6930e4486c934906ed513e03880eea89b170c2db86e6a897189c1fe54498a7e511e29989e8a88b14cc57942f781760bdaa21caa3050a2a42867d31706fe433aa20c855255150fe2c383a1223f168488f81aaa87b14fca1b4899914e226495488c2a4bb14ec92e5253874a494aa1dc53315c150e62a88102a86f14cc526543585160a4454654338ad60dfc98b873314021934533508ba14e42ac11583b7211516362c6812d035950c62e785bd0dd94f260dc93c8a53f47ac94f90b8a3c7096402891e2a48f0c84923542f898e2b5c378830ea2a34544870932ea85b43843995415853a5052a15c6f11eda066aa14c37705f209eaa0dc5f50dd15006a0d94011825506e36e941aa7e74fcc6095413817e045c0cd46d18da20aaa92cd41324b103062bd8117018144e62c7866f2271509e9399210a84b0d2c1e85423825a0c42a10c321075a491aa0fc1a305ae094a9dbc3a9276d3c661db8f18a83b075c5b4541b8db63012a0cc37b056d0306060819c84d3429c9b48268a82f0dfc399541387064fa685393e90a963f42364d01f203a017436493d2a7df09f41ba85628d9f185c36750158b6e4fba3cdd0150f361f24a09541584520e043b454138df64dc2a08c57121f54dc614e832326e11cd61c18734a39f170c8e7540f8026008c08f540d9f264b4c08f53c787160bfa9a5d34b19862dac3258ceaa6974f1c323934aa78f4f1c5b4540b872e0ddaa04c5f30dd9501e2f88660a80b0c8c179540390b2455aa00c6df19c11b4e36984e905554ffe1e193fda14649c29e4c3af27914fee1db90eea1a30e8c86853f9a156429c84553f78dc215bc083910a999b162c2c78ccca7eb0dec9f353b78b164eda9f4c29d27d14fce18f8c4aa7e30e0c99753ef8b721a2a9bdd37b17964fb63378bb8a6f719c49bd412b82560c429f5c3b507120f3a9f4c6fb04d14f9e1d18314a7cb1f5c8539292a7c714040d453e18c1a174a0a7c3b9029d4f7e364915f0e0d464e1da9110862b0cdc1e1431187521bfc8c9903c827b3df409e831506213c6685590a71e320dc484553dda1c24a4a9edc79721f54f661ce83c2a1170ebc84553d78de614529eac29d10ca219c3df87c9056e059417953d38b6e1ba29e8d0e324e11c7602a871c86674f445ea833318394f46190832717c54f3e0268130a71b1bec9c653cd876644429e5c3a310c14dde2c983af03514c061d79300a6af4d5c9e551f58722425a52fca5f0a8247d252fca7b0a6e297a9abd35726ed4f2e9ab8c1ca7930f0c8569014a78f193466040b1846202c491753c58746163c1e190a31fa14f0e33693c1818a09fa175c2eb10a5))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc003849d1a6217ec68086891bae087c1058d9d1b160f4c8e294da8d131ac46f645fb87fe1c9c2ad855f044208741048dd71b3a362c8eb860f268a146c6a586531bd614144c642238bb2101c03185dd08e21a24680805f006a45943f087eb22c61ddc111821d041202146ce8d8b109e475c6a181631a95088e6808dd70bf6088c10892ed1b3a362c37c8d211bd51a2620384710c82190c2ec85db014e1af434680630e520dd43938369039a17ac770883d093a1a2469846438bb20ffc2ed8407014e1ca4393855b0abe073433d8de108e2190c6eb85eb0d3e265c2e9860b1bd61be42888cbc8c87101c2ec85db014e19ec6f0847107fe018c30e869b195e322c24e845b1a62011c32185b703ca0dd41b4868981c20962321c61d0bb60ffc03180a71916116c2ad855f043e082c6ce8d8b1d42471428d8d4b1bd6141465e45d98bb6029c20383ff0c86126c2ec80630fea19ec6ea869508ae325233dc7290e4a501a2ecc5db014e101c1ff86430936018c39487270e4a0734346867b260e17c43348237135217643298967130a116c239821f1a2221241e986891a3613e44cf45d9880e126c98385db014e1ca439285f10cd208dc4d485c50bb211cc10f8221041634446768d0f07a6186468d870f1a391766203849b260e176c05387290e4a17c43348237135217640318c851082459488687f09353001c68b48418be24c1c01f803b1a1653c4424821f1a211fc624d80631012130a33dc5db014e101c35e864389361ca439381cd0bd619ec2e9898508e61fc432184710e4e1c9442086e71bc5210639289ad0db6267a3f8c699135119ee2f5849b0e521c94307867b0cc21fd41ba836f04fa1fc23fac4710d2232ba3f8cd890d3209945dd467b8c1e17ac031872906ea1c9c1b781cd0d1a189441e847108e6190c6c4827d04ca2e72321d3071a81101e2ed80a70e521c946c98dab0bd6101c6d686610d6236da203cd931b56176c6d48729080e1a3434891851b5d101e2ed8da91a5236bc24d8d291b5e18042ed87f11b2636ac2f58da9014e018c3948727039a20f432184751082344c3fa840700be19ea694c7f10c82364c6d585eb0e520dd43938369039a18242e9801903ca09641128d81041219ee0708cf68c87364c6d585eb0bb6029c03187290e4e073441e86430bf218243078daf1b0218d48fb46438e521c9c39285d3230226b44d486431b6e1aac6d786010cf6097413292dd1b0120f66578c85130a18942e947f19b2636ac2ed8da900c634a424e8db3107a1fc26d9c0650e4e101c20285f90c0613f43828db2907b1ca441e901b1b5e182434086ab1b6d364e10f82210416364c67b8d8100de1e2ca79521980ca127490c54f38e2e36caa78c7290e4e1c940e693070be2345c2e986250cc153be394872529de1982a5cc03b297153be3588dd29a831ac468f468988e211cc6a093071a15176e2ed94ef1b560ffca73845d00c61c94a578dd9247a1c7c279871117d236646ed82cd0d1153bea7383ff0e4e156c2af871b0e2a52bc6818def042220a46c654c1844233faa5ec4ff1b1d4b9e037830301ca4ec499d4db1a93e35a20f7c1ef1b553486393861925cd1a266d58d3f03df17f43f0868922c634842fc86190c22361c6eb80690c0e45fc27e81ef0e11348639387050e0e13f418286071b0d07be172867903dd1d869708d168327064c0ca87609093014442449c59bba1c3c6f845db9a4217ac26d862b09b21c943aa860b1be634842f594bd09b618ac26794b70c1653c4a60916b29de18d42ed855b07fe157c28885f90d26271236cc6d90fc1176e2ee85db1b6127161eb84ff23ba27143fa86f50b6953c66f18711005d53be0318daf1bc237ac01a85dd23ba1fbc886916d09ca37a416b8d42a9db08246c84d2186d2155469080e3034153ae33c8671192934862ad85eb0efe0dbc031931906ea0a046b08d2104ce12845ce54c1a9821154a7586b30c6153aea6094c39dc249961ba836924c953062f594c12986340c315860b29d31c4468254c38bd652f2a5bc7290e4a1acc3304ead9d5a10ac2128da89d5b33ec20f8cf680c710746f294c300c652da3bfc6091d59029e2b0855509264c1c24840059ab605c405380050f1a1dfaa61c06329ce530ca6b54e781ce4b562aa92d4a9cb1acc31654e181ce039404f54d7a9ae10cc2108db8a9af369c2138da880c71074a7094d7008e01c404983df06ea15840e6806301ce039404f802d29c6070491a54e386ea0da40f081e70be20962031c41d00c65384a6b94e3296a5384a6b85f70a31538e023807101264f846d584c724a21c72a70c06327c2110c6d594dfa7c207342fb933d29bb08246c347178e2e1c3c6c9941b1b61536e6f5870f1bd1536631a868f0c9d535e03194c319ed53563878d02a8b7082c67940638872018a205c3df06ea15841b481cd01ce024c04f8259005a07040f04063a7c2107421d8cfd00e2102c9f0843b19fa1074038804707be073499e81e71b0e003c2198dc6801f0724156809302be0f541ba856101ca039c6978d17013e018c016945b01e634fc27a800ea7c307342f593e0a9a71c84a68c71b1b3d3a76255861b00fa3a7299ec7290e4e0f7c99e42778c2a1ca424e868b04ee33baa67c71f1bb152be3938725295d39de0288e76a99b0f7c39485610ab615540e687151b1e) (ReplayFast.packedGroup 6 0x183c0e48d831b8208341678d94800f003c25580a70002018c39483750e4e0da40e680070bd64f846d38cf91dc200ec03e8dbd04b211c40ff8dbf107a03840f741ff8e521c9c30485d3132e1aac6e2407d80024f8400784ab014e19ec3588dc48077000400393e1001e12ac053868d0d3e19ec6de40078002001c67c80011b7601f401d41ef893e34aa03ec0011b7652a400082768077082c6c14007807601f41ef800f0956029c39381cd295e1c6c38a8de31bde19ec00386170ca501f601d83df001e12ac05380630e520dd4393836f039a37546d58cfd260e17c468b933d0ba611cc6c386131bae09f41328b9b081a02445d68a130a462eaa01dc3df001e12ac05387290e4e073401d807d1b56375c23886130ba617d46ec84f30956156c2aa8d5b0b4e167c65a407d80fa36bc0e687270e520f7c30984c30ba501f60e6807d267a17d400784710e3637a411281cd267a17d4699800f0956029c2ad836f0aaa169c6b181b50b3e2b8c10f81a71b3e3a5c6a6407d87be1ca439381cd00fa184c2e985f50416532a03ec20b1b1500ee007803b19ee11c467e86910cda190425580a706ea0dbc11186bd176207fc13e8cf500ee1e2ca0d94d51a0900ee00786910cda190425580a700c600ec2eb86bd03de11c497081ff01c201f42fa871b1a3507fe336837506de0a041f58bb104ce17620f7c6910cda0dd41b781ef01c20a041f5820b1b0107be320837506d209646898475048a2d4203ec001039a07bc02381e5046e156c1ef81cd0aaa1ca42b086cf0bae003c23894d9107244d440687151a3900ee00786910c8236ac2388dab0cda003c25580a70d7a00ec2fa8dd909e632da01dc063001e12ac0538c8b0cda0dbc0e6933d265a361c87782651761003e00080630076003c32081ff00fa101c6dd8dab19fa177407387610815101e9f094c319f101f60ff803b001e0004031807d1b4e36ec1ea85dd0bd6101c427941b1a7637042fe87e10392371435b862a839317e4304860b0c1e36fc6e18d830c6a1b140e48762880f000410e8d9480fb07fc9f0808119ea082403e8d8683ff07fc01d82210002101ca5487290991101e39484070993102c68086130d021abc683440b80c6156c1b7844b218e039498c8d60880f506c00094c683ff00ec007864103fe101c023807108960394932840b28fe0792203c407044233da261c5f5299101f62ad855f0c360a6403e8e97060a145420d4407807607fc00785d700c64b84203822119da4f3c681870f1a0a082c7d08cf2880f187467a422384ba09941f58cf283ff000410f820b044236546c1827719f1003e000800f1b7a07fc6dd822319f2087c1058d951b0609de8e283d32989088e0ff82211b7507fe2f894b70d664bd467c82091b06133c8a4400f839a0f7c9f081ff1b5637542f8933d1b0e082467e804700e2112c00781e683ff07340ff933d0be2471c22594c083ff018c2ad836f04160884679844b01ca354a0f7c717297d00ee0008db927c2371c0f780011b724f846e383df0e5215842ad8555039a17d4367941b2965001e394872528d5000600085db000e371c01d81ef9b9e088410f820b19f6365c6c291c522e100ee110821f19f60f4c6cb40078bb6000405385eb29de17ac00084070bb6018c39483750e4e0dbc0e68dc9000e373430086350076174c305860f1ba236140f78d1504fa0994104820719f6365c07083d3109e34b46e78d3d09424c0a0f7c1c90bba0f5ca5c87e122c61d8c37b86068077006424c80010bb637240038dcd0c6a180420385dd07ae018c1ba83690e4a096401d8d97109e4f3c69e8dcf09f217f44de886f0db100ee010837506de08741038cfb1b0a038414092dc800f00042ed80070d56374a003c7292309000620385db014e018c3948727039a001c01d85eb0c12174c00c849903de1a041ba83690d1a1aac12c81ff08e2000469b822529da038468341ff8d56379a0f7c7290e4a1a94330403b880e00ec238847303de37549838d1683df001c203803b08e211cc0f781ff260e1a9c68f41ff880e00ec23894c1043e082c6cd8d89238a0f4c017870f1bc507be2ed80a70cf6375411181ee8077176c05383ff00c600ec33d81ff1baa1a7c22b8c8a83ff176c053803b0cf6001c1ff806306ea0da40f78223014209640ff804721ca07920ffd4c108b61a6c64541ef8e520dd41b786810d0e185413d403b800e018c346803b03fe4c1c68b81ef044634220ffc03b0d1a001c203806304ee375468b80011a5e08946c3820901c233f2000c5dd00ca127426181ff1012201c00187ad221a458c3c18001019a16cc142864e84ef001c01d868d00c6088c0f785d90442087c6778d27238a0f4c69a870f1a65088e1128223041608840708cf28447082c68741ef893a20bc90c403b83de101c34685fb0076028400385db00c61b0c1118221101a087c10587e50efa202c26184c90b3a466c32182250c2a09dc6939375008e0d1ca7146438f9a3622111c7271baa34bc2ee94b9044a1f846c391630c0e13f437c91331bb507be00386a70bb6029c2f88007044636441048d91041633f4031820b040e36641e988491bb2271469f81ef1bb517ee032849d05911766697820b1a49088e393822525d6261424e8d36800f101c2ed80a70e521c940e685d90c861a341118de1260e17c43348d19046e)) (q (ReplayFast.packedGroup 6 0x10741ef85db084212fa2fbd4851386147c4da45db8b7a171420e83dd07be390421686291c89176672085d78872394228cc3df07ba527225fc4390c52394224cc6db1ed5029e1dd81b4800315dc28c8001014e169c2ca8498814f029c2e585c512fa15dc28084bf0d02259c3378f568a0325f42e585c507be1a044b3866f1e9912fe053897d07c20f8c25f85010ac512fe2cb83f08003146400085ac87e3259c451849d0936451a000c0010a32029c1ef83e107ba0f8c3a983f1097e15dc2b1859512e2114437c8f431eb617647a743f18a3200041f883df07ba116422b92051dc10fc63a9868d014e16741ef83dd07e212fc22b86b10d563d5c79f8f691e3a010497e44bf814e0f7c1f083e3127e15dc8d183a30ac6228c2bf8595216a25c4228886b0df21e7c9f18f4e87e3029c1ef83dd07e23d1c79c8f15097e127c2eb93411e921c548d187a51145175e2f1868d0d623d2c1218471036e18d488444bf8d1a16744b384bf0bad0fc61f083dd07c6176c1f8849b0aee158c2ca845113461be47a145db814e0f841f185d9001a176c4b38577234612842b188a30b2a1e9427f89708bb7178c1ef83dd08b2115c3588f5525c2090c73985db0942038474545db817223722ecc3e107ba126c4b385d70c8211c4a2f89848baf0f7c1f083dd07c615dc2b1859508ae11444d186b100c71be401740018a321cac2de83df0b9e0f740008d691aae35446ac80631ac2126c4cf86e70db6358a031c6ab00c5146626e84d9014e172c2e2897d0a3216cc4b386812725146626c80a712fa14064b385cb0b8a1a043378d60814f140405383df1aae108c20f84f91ab5029e28c85010b660f7c21984f9014d16ce1f083e30b4616942b145198a020f7c2108f508a030fc41ef83dd084e3ce227cc41d0b8a16f41ef84f91e8e13347a844f9884210742e285bd07ba3d1479d84cd8d6e18a2264c5c50b7a18a2160c2c107be0f742638e41084e390a263c4330842393a160c43b0581130e8539116893317142de83dd0c56453a23ac09108b10fc623a83f107ba168c2d28d55219112362318fb088eb0f7479d44518b8a173c382440b870e0f3a203c52713610fce257853f012222121f8c3dd1e890b061ef83dd088210bc810427789f20fca127c5b70b821992125c06f0a19088e1c5884a841b1774a5c41ef81c2060c04880e7238e01bc3ef823f0a1a4714021851703de033c0ff8c97042e3adc27b84f51ec61ea479e41ff83fe3b542818f4e83df471428b806f0a1a00146f29307049e0f4c0fe86bd03de326c64b915903fe3d2434a8f4c83ff140427f8eda83df07bc75a84f31d7107be27b84f51e81072689b80bd098d029e0538f53085a3d1a053c43f084e3d2203ec3d107920e343aa4063842e356a01ac63723221982018c6210c463292007c04107e1001e2ba9492800b001c002800129561c740188d97059e373c38d8711001d00c638c8721001f37443058dc6800b00042fb84c706ea0da40078001089e114438e8005059e33d2002c0010e3a131c11b80310bee2124a538de508a2113c40f846f091a133400287250e361d546f84005855a34fc6ec8cfd1a2e13dc019800480630004018844f006a53446cc4035800200c422794d3299d00c600083690bee131c1ba800fa612206a003c55b000217dc01885190abe52ac00386190a22131c6f2800f0c3a207c39483dd0e4e45e416086a1006a018c66d807d043e36741e988491bd213dc6a1407d800217dc01885192956001c30c800f006a126c38a8dc280c7156c2af8511043e018c24d849f1b2a370c69585031a8e0c0c0c1882680c736fc27f8dea806b003c00085f70062146440f94ab000e186439483dd0e4e45e42ad855f0a221a842638de50c3a0b0466785211995001e00084c71bca003c30e881f000e0b0435085f70062146410580c31b06362c1e988490936363403e8d38800f00042fb800f000e018c05382d71092534a003c55b000217dc01885190abe52ac3088511103e003c00384c70e4e1c94373803480c700042fb800f0e4e1c9427b86e700c5030e105821f1afd029e1058d3880c7082c6c640358e36378c32e86a119b6082ca5e8d82801f00c400380010e3a131c1b7800f08a6375412580310002003c22994ab1b32081c6c386190e32376a018c0010062018c05394df000252ac6dd860f0412360a018c001295600d43078cf5000217dc42480630e520f74393803522f252ac30780a7000e37546eb8d3f1ab64c1c0b880311a2d029e11080638956001c67f930701e100d600094ab0bee018c01a930d0d3233f43048d00806b018c3508699006a00040f794aa80c7018c00094ab014e030c0e481ef8c1253720e4c0070412361c6c48d8b260e08746878d7f0062213c0bb8d3881870dd41b78cf319fa182413e8d01093609945ce86251775029e110945a80fb13dc665403b88a6379201ac2091b15003e6f28000800f000440f84c70ac2155432084ab0186125a000c001006a4f8400380811d3a003a01ac00700024f84a6e82112999000600080351b7608840034035800e00046d38035001e12ac0538063039a17ac03e8dbd0bba11c48b287e5106e00ec11b81c91b7e07fc346916a83931a448f6403b8002369c007807d1b7a11c4003803500c617748b287e10bd60f543948727039a3c5c24c80190ba6) (ReplayFast.packedGroup 6 0xf7c2cc813f23f251ba3e6c7cd13a616cc48f83930dae172c2de83df07ba495c2be91eb05ee51f433286b10d6a115c40446ef8b66247c1de857911720a0c377480d8b9617142de85cf09b60a2c1488905269a0364405c0b901d9201e2d9891f07220bdc2e585c50b7a173c4e78661052a0a3c9a689050e4702e486946efa60a22422d9c80713a60ab41f185cb0b7a00ac01080190b9e009c4da86ef0dc21c8c08f84930e1e19a44c785b31d951c8e40389d3136a1b842b783e307be0cdc98b910b10b20a743e0876d126e148439189c30de6050c28b4809814625da403d257052223a2391c33706f60f8c15e82170e451cee1cb865b0e7515e62bc85db936a14e444845798fea176a1f8c4d50af20fc23fac0a308a225da36cc6d9290238f23efc3370dba0dfc87d910b10be0d7499a4493805600641ca87de87c30f841ee857b09aa02ec24947df81721eb608f819a8f534cdc31d461b8b9616f4881861a8bb7172c2de87a922061eb433085db0fbd1fc625892a28fbf274c2de85cf0dce3dac3e6c6db13691eb64e79257052623a23d4c9cf052e25523cdc41724e224da3c1c3b50e2f1d541e743e38e2e0f8c0b988908e2f0f8c44881050b7a173c38b854f0aaa15f42bd93a913a626d4083891f07221b9c36d87828f17431496c47838b9616f40cd80b90b6619a47b54717820a0f8c44889b5020e1c5a321c3a30c851d861cc81a285970d1c1654717a54e247a387c57b17451bde997864710b61ff423e46d99c7210c421e8ff88d13109470a464386f64f949f344f19f12082471243e3820a0f8c1c5819f0a9e105c4da83df28e6190a1f1c0a312ee0f744da83e31172064408285cb0b8a16f41ef85cf12aa3e4c4e98451012215bc1bf89cd08b212ac26789930bb6269c997859108c6216c42e87cf0ffa13c423c464f8c8626d21f1c9b507be0f8c321859928a5190e29089c28c031c942be90c88a031b6c28045f786fe4dba2d9c9d30c9a23a2280c6dd123112fe4128855242111d64a580010a662552228c3df07ba136c23a43f187c20f745b840018aee12fc28084d707be0f7422c85a72312165400088b3012214bc438400187e212fc28084d70b5a1aac3a691890b4e165422880010a020f7c1ee84bf09ae11643a980910c0216cc297887c8b6706e4902829110e9000600089ad1186272c37c8f5b1ee2127c3d24501897e028c2bb85010b5a46243a6864e8a03137425fc3f10b8a16f431543f18bee12fc1ef83dd07e2136422b43f18146172c2e283e107c625f434487250aea259c340866f07e21404321823e8a0316cc7b943f1814625f44b3866f0b9617143409189047e14041f88f568d13028c49f897d1302000411f8fc1051e23f22fbc4bf014648843a685f7127e2604000823f1f82259c47e896b222e438498b45f787be0f7426b8456897f12fc8c684bf07a2028c1ef83dd0ea217dc2b984d32312115c327467b8cf6265c32688ee8cf7191c32488d88c9f260411f80008bef1d4425f85f70c9e0f241b785b28c9f0da42d945f78b9616f433080a307be173c1ee845712fa26044b1864712d61b9c36d85f7200d12fe05185cb0b7a0f7c2e783dd097e115c2d687510ea626044be8001047e46242b9896b0dce258c33086db0c8e41b42fbc6a120f512fe26c84be8bb30a74a1144f98b2a144a25fc0a30b8a16f40108019097e0d341a581e70e1a458411f932912e214844b544bfa15e3c4c071932b097d13361d3879a897f028c11f85c50b7a0f7c0108019097e079c8b08ea10f1607fc28b8970897f08fc4518881005600847bf892b02a6049c3108ed681471b6425f84f9083a17142de80a30bee1332051c0a308420f7421684f90db236ac2d986f68a4b1494448852d13851496292853d111912fe25f85371295028e2ec80a307ba0f7c8118da70b8a16f40108019042e3e7c3ca820b1fc1028e1ef84391b7617142de80210032028c8018213040e3ea43ca8fe685830ecc8b740a3887213e4160841d07be3d2407280e7014513e61ef85d90cf6108421c8433208913368c68628897f133425f84f9085a133434483dd0c9e36ac387464f883a193c34444f987ba13341ef86891b4e13e4387c5b30db314ec29b89b489f3133425fc41d097e19ea266c421087210cc27c83c1099913e61ef84f91e9113362198439084210742e285bd07be13343179044899b10e4210868907be133436c85f71e911b6616080e701ca10e42108689083a0f7c26685f701473aa41ef8e7f0b7a008400c80930fda143477e8ec701463ea43d781e6899b10e4210841d0b8a16f41ef84cd20051a2634486f70db217de20e82c100321fb42e285bd07be18b43c484dd0a2e17da37bc3dd0e1d1b6636c83c10ded1c3e3878421085a40e2387c3df07ba40ac21c90548def0f7c7a883dd08423d1236cc3df07ba526a367c59725811a261ef83dd293119ee1ef83dd0cf6408c21f90208cf710b4213902c8c9f17142de84cc8c87165c2b146378776296a312c94307ca252a30dd2570cc918064468951037222ca2ecc41d097f17142de862e85830f741ef84bf0a3210742e285bd0c520f741ef84bf0582146435b949c8a3310bc221843b204512fe16084bf0a321adc1ef83dd0bb217ee210842d1c8917e64de86df1249176e2e585c50b7a173c4e689930c8e274a25fc5bd0b8a))) (q (q (ReplayFast.packedGroup 6 0x1896002821b1af9186e6d28005042635f2300c001039e1ca4393842d084237746db860f0bd2174a2e7c0051afa173c1098da48b9f00146be82150402341c1258d908a4b48f49148bf0816f03f48658363033d02b600080ad016d114600080b323950f8e71d94090e81028ea3280a287bf00042f892ea87bb327c2908c98814731cc63c852314a1006600c8e1504123c9a00cc22104163832000c00107c6006405188b284eb445c85487da84e70c7478c401988a2006413984cf107909ce000898907c5006600083e3003209d430d8273107a12ac2d088232156429c1ef83dc89070cdc24142758a4a000413a83e284e700041f185cf003206f4139445188a214922e7c52504eb202413a401980020f8c00c85331295172e06c8f7c8b8b03641dd911a8b7b0dec2de45058a0a37ca2dec335078516ce1dd8fba8927166405343df87460f7c94886f30a2e048484c88ab10c222f2031c2151a0100862bb85aa8033124c01080630b9616f405c910324ae198403185bd003218ec12b834d03cd14a62b291c28a030ec4294402b868e44f2013c3ad294500862498063071200ac2e2841700420ecc1159342804317142e780630712124c20b87070b6616f40108019224e009c1da932921b621d40f394310a023fd41008fd2804f180424980630042009c06f80b9061603b407486b5030a18ea300c49300c6176e1c492af079e0db492544c98172094a249c00107c6018c05c910109263dfc2a783df099114a61a3878e80c7018c292c0010dde0f8a264d4730bb5115e3aa93c6880f4924109821704023f621eec00107c609d6299840684e714cc457406380c616f42e28273012221c2139d10300c60f7400084de80c716f41ee84ab00020f8c1de85c509aa136c2c282750c5e018c99484570e9e09cc41288550146235c4b192a91301115e1ee84d50056172c2de85290d75018e2d983dd09b6135405185cb0b7a19a42e285cf0e0a115c031897087bb440c00083e30c02221c30085c50b7a18bc2e585bd07ba149433243dd8992180401583df07ba411c835902f20c6108c29292f689931324300802b0c82193c33d80a30c4919ee3a786b88c9f1324292867a89931904300802b09921afc3a780a308ad132630084c88c4b235c4b1864b12f917762ee92e08c0300041f1860101221bba300c3df07ba1162294c5b30cd1149601585cb0b7a1b0435e874f0cd111d60028d6d09e635e222bc96311ae19344c043f39c5a00321f8d0e1255100ae015800107c50f8610a8201042e38ba13ccf7b0412387a015c02b07e60f842ce93990cda09e432783f11146115c1dd88910b32232c292852888af206ca3a9129075e227a1f8c5cb0b8a1a2c9cc83e104f200ac1f98585117219b42de83b304461aac353884908ae03641f844578c9e0f7c1ee886f08ae09ca1f8d1d50bb5053e06c814e84f300ac9cc85b304f214fc43e4279a73216cc30083f307c219b429f88850ad251d440d85990bb509d632785b307e109ce47485a080570fcc45c83e10cda172c2e2868b04ea031406c827304f2189401590db08e900ae2e285bd0032173c92581e7001a234487b838b069600ac383880d06ee1bec6e846258b0a0e8c3a4886b0f3e1894a3a93010ad2229a312c3a3077a201c0de913b115509d62e285cb0d160fcc45c83e10cda03b4077809111ba23641d982750b7a00641ee80b903ca262400688ef0c4a08047f148d987c217142e5868b117203bc46e809107e619b42de80191016079446c800d0a9e43044c488e111a223be474947491a3243c0eb88d091c3150c0c290f68c4b189449f48d98b9616f400c83dd03ca0034300866911d23cec7aa824311b2235c1f288e091d3028c11f48dd80420eec4488f7d14ba06bc2a793b1262248721f9c3e107e6221e44389850972259a443c4af0966258a1f9c8b907c24e641ef83dd08b211441f9853f110d232e22885da85970e1c16548c39f92082c7c648b9a732028c26d88b38a6625aa451c5cb0b8a1a2a440ce4d1102396244cc0c5228d029e06c80a6912303640da43e187c24e62446c385111750b485a45f981b24ec2280c5010bf122062118e648cf719ec4eb88f50c96266a015c02b0b9e105c86d82aa90930e5405c819b04ae212487b48758df624ba438c62b25d113be27787ba90df208c41290a710aa42d444c4841800a0dd41b48254907b17142de83df07ba18ac22b48378122137a417c37f265d209ea4190ad25b114a629488809037206c4b9887c903706fca4545298a5225c2406c90b03ae232a403c943037a229a3fac4010945120e24183c28f9b12bc2d0479b89b61e5604880ee8ddf14fc299888a87e315ac2b4895f07e2250a327c56b0ad2266a30dc5830b0e22aa2edc53f0a4e22322d9c74f23d616f42e7929b1f250f8e1f189550bb626d41c585b30a42270c99488b910a6429c3cd45b387c625542ed89b50c36274c36d85b28c370e2c2be8283286247ac3a0874f0c3516ce1f189550bb626d400c802b004e00841c582f7131e172c2e285bd0b9e4ab49a692512422247a2bcc0050f290f8e3e685b3123e0ef42bc83e30b7a173c32788b90dde4c14373889102323b3c3fa875e8c9f1f342d9891f077a16f401580210032173c1ee80270c9e1d641c882f7136a1b9c4c7904307ca25dc40688068c9f18042cc864e9013) (ReplayFast.packedGroup 6 0x12ac615809101e121be620883d0a6a31220fac1f504fd215e1dd80d9035d21264148c1f01720a44594483fa15a1f6a41ecc410aee148462291b909b214dc61548338b2e193c06a81b0905331044148c490aee42bc8dc8521188920a62998c4083bb0e2c2bb8f0903ba067a413c51d188907760ee87ed26550f7e115827b21a60f7c12948218b2e469c00081b290371654960480d8372209a404d0ab0fb5201e26c85ac8fe7091405247ed812e012c000478f836a1e261b181a089eb15d42cb8399033e3c2496991a70366025c00042e784564c74877400f8bc613d400741cb80ee105207bc0f705ce072c3c881328ec70c3c8d6800c8ddf1794a7246e7809e38ec1fe85f30e811b1631c809b08d900060008ecc8d770004a3846b98002518233dc0012691198e00093508ca700049ac414b8002052a327c00122ed036e00080da826b000409a463b80024d52057c001015d18d600086528c4b0004947461b80024b2a301c00124fd180600092668bf3000473440b5800202d22eac0012505096e000825a8ba700048cc45cf8002461a28dc00122f1140e00085d2805b000401644c3a25a170423641e7808e079a061c04907ed01a6261885280c7030c03480630a061c9c2ad855f1052368a281d1c7018701a403180c286df3c8c28941ef83de0dbc58b8647163d0dbe326864917ed07be5fc8b210c963052034c1ef00d2018c1b744ff80923eda248c329279111d6022919c86df0dbc1b483c90ab61554392875723361adc2d344298bca0dce358866283df018c0028d7304263662031c06303de0dcc21494e719f910a600282151ae50dce1fd81ef08ea34842ad836f06e610a428194b1293e1c546b2442980de0dd41b7830303061fb48de85f926750dce000824b00de073c1ba856106de0dcc2af804925ce53848d542eda8821f620f7c2ed03de388496a41ef85da124402480630ac2155421485cf09fe024c0f7851a89ff018c17684910a0a13fa2e7c06305da124427f806f0a0b085c1008d868853018c17684910a0a01c40378429040213fa282c5050921146e24b83f68853361c6c184291b09143e44d8285112d14161b485550a1a067a281c55b0abe471428a883e89ff0124002800d1ae610fc002855b06de1fb4a4f8d508923018c2488503042e12460028d73044233c2176c063000a12446b98dc71b560bb427f8503842a33f227fc37506d20014129855b06de03846ad843326310bb603184911b56371c219806309220bb403480051ae6085467e82011b0e092c69f8dab06ea0dbc27a8b3f0526090414284ff1a2e2e7c35380e1050113fe3948725277e37642798c9a89230bb410b800509221c6c6bc44918e4e1c942f686e688eb0884002821719e10fee002820b042e35aa176c063000a0bb46b682171b550bb603182ed0aaa158424883fb000a0dd41b4825500c635cc6e3824308e210cc59d43fb8aaa1584248800506ea0da412a94b5000a085c0068471167609146868221041633c46b5806f008607bc04942ed800a35d410b8dd480c7000403480050e520dd42b0872706d2156c1b7855500c6073c30791d70ba618c43bd91c10bd21aac35b825509220bb41fd949f1aaa35740028d5104862cec10a847108ee33ec0708d1487f701d423a83fb1d5a471c6d3447580021c9c39481cf0ba6175469084751b92373c6e886c51b9a001400681c707aa18d42ff87631066206468a821501c233ea23ac41f086e01d41fd91c719f10fee1b485550a1a03840d142ed8002018c30780690c620dd4355836f05024b7403786b7238e1c9c39481cf0ba617a48e08d2105da0854a748d0285db535c2af8555000a15842ad922d001a11d442b8c8e80c701a4394837506de0bb41fd806308131adc31843fb8c1a3acc355915c80c718348e0920d1dca0dd41b7827d0812018c1fd843b086633ea1fdc3fb000a35ac23a8265173d018e00280631aed10266c0820919ed0fee100821519e50bb603482ed08120fea272d4eb29762e72204c55f0ab61444002837506d20dbc31886ab0d621adc13e8255081236146c78d8b084e126c27f8c90881310240028201050a00346bd84ff084e2e82204c005040235dc6bd84ff04ca2c2a1fdc0051ade08046c142ed8ab6157c31d4069800a35f42818dc50a1e37742e78d4505da36dc2f1842109ca1f848b183fb1b2201a430391db09fa18946f943fb8c36140c6e2850f1bba173c6a280051afa0bb46db85e3084213943f0916307f6341c27a91d70a3647146a78505192d0fee0028d7d040647746c88d211be50bb600085031b8a143c6ee861b0bd21e246f986030b9e35140028d7d0e521c9c2ad855f0a2213fc300840912da1fcc2e991bb0c1e364410180691a0e01243f68d4f05da0fea300c5031b8a00146be86010402364231dd37f23161896393860b0e09146e2ad855f0a35102630384091b22019c8eb8d4e8a37475c690851a8a1f193c30d8d2104163642281c50f1be6156c1b783730abe18946db863b1a9e1454281883f1b220c6c1768c27087210ec6ee8ed11a0d18ee2878df30e2a20846ee46258a1e1894306863a8c9f1c546f9463b8c7637ca312c50f1be6189431dc7151bb9189639487270bd24604896450f8ab60dbc2878db10c4a377430b912b0e521c9c03891811a0e17a421d8db68c4b185c3128ec31a0d)) (q (ReplayFast.packedGroup 6 0xde2ef81688067084c79a4003806e386c0198f650006482c7954003800600cc7b282011e42213c1038f34806f000c01b8f65042a3c8442781c9843a3cd2098c71f1ee901562f483fc806f00dc10d8f20807708047904033842e00ea001c0031eca00cc01dcf21006f015438d87211eea04c479a403391c6000e0018f4f088a20d479582011bca3c82001c03b1d1a3aec0018f5b1ae2113c73a80370066214489b8e1b012b085479040339ae239d404a844f0bd211bc245802f0fe61de441d877f20363dc2001c03b1d1a01942f48ebb093a000c304862f07fe10742298e1b006608240bb8f2b010a1dcc8b1840503fe01e48eb87ab02d33cd41098f20800700ec7468ebb1ee2072420e845302d2386c00181770981072601d84ab039217a43fb41c99e56080479080ef01da114c0e4403b807601ac03a88eb1c3500ee3168f210076386c3d588eb84123caa316c62d1eb608540728e1a8c5b0804795862d08a6239610a8e1a8c5b183c0ea85e9042a386c98980e110a218b41128f4f1cea225c7b884270482126c59e48e3842e3d92470c39928ed237e1a587088f1306c40d7854f0f1104c616781308a370054008815885530edc96b822b04f607c428d82a88e53229c96c430f8e3a0c3a28dc3b7045609ec88d87270e52210428d865721c9227e928924a84ef00fc13b45fb885e17ea095c32302551eae0028d228d8b00143d544f5913e13d2015c3b100550ac60c08e76807b0ac401e42518b2609421bac36d06e9177e00285de890f121c36241e78bd6079a225c44b218d233619293d491930edca144269874a09a2463c395283d1aee1c886ba918b06f4a1f463b874e4dc21bac3750c7522f61d89110914f3c643eb48099012208a32fc3970cbe4852439c87311330e5c46f4897817a4d92439c1d103a62384439426784ce3abc1318ff290e71c94a05437386e621260e881cd09930e5426443738472233414b828b11d6231411c88cd079e09f41b983a3112e171c0e785d103a60d0421481bd11ca15dc26e92a52372231c47187052526219c3e4884911920edc18d88ab113e060c45e4429914e4b621b9d45105060dca13ec239119a225c0e781d110e606e421483b704fa09ec336889891fb4c8c98048f98df609a247bc4d9231123d631588d1839e2344478c201042e3fb2470c3630b9a16fc2e888e10afa495c17b86650e82429437648ef839e073413cc2790402085471548e9863e0a74a0c48df8cb651b246cc2d106a522fe0e781d30de61bec37c8927129a050c1db831a8d531aa413f48b5a8da1dec1fd48b389a622ca453c7d72156429c28748a38402085c7f54891a4e64c5a43bc56b037a1e2e1bf83370f1643ea3b0c29d27ed1ba62b5936a8a1f4c049e190b4885321cc464810d112d0f3e0e781d1077623621b9c37b06fa231a190c57d0ec108e62e883730762171c383832104720ecc1da801f00520f3c1a681530a1e073c0e686fb085221dc0938eef04023bca214c1cf050a07b443981271de50f3e1b985d10762171c3838321039e073437d832f1fba08047cd432186e60ec446483b107660a1447c423986e60ecc1da82390a1d0a8e85387c50f660bc42a588a68473164c11c837307660ec41cd82a3118a23dc47c8381053a075c19082b50f7a429c7e688f885470dcc1d882a306e60e6c1e78285118d0f3e2c99246862719e4064831285470a14464426784ce099475342398472231c36f88de84730a8c2e883730762171c38386d723d60ed41d883b30dae001c1e7874f078a08e449c828911f108e62c281cd0df610a41928da1047110a647b8289124108e637d8381064a465411c8f9a879f22d44998901079e246a151c373114610a488182a288530ed41d883b3220617442e3870708521ba4326802f0dba1bec48446e98dba244a214c923117e24ec48383cf870206442c9822923290dce2df85d1110e1c941b483730dd223a41e788910e4a17340e68d790486378c21482171bb123a60e683730b7e174444387250dd2228c6bc81cf04023632282c1cf039a23a21b9c88706d20f242828347110e17442e387070b7e18ac0e781cd06e623a66c882011af90dce39285cd0b7e073c0e881cd0d560dcc13e88e91aee35ac6bd82650df623e2474c1cf0402363c6c486fb04862322282c88707f7073c0e683fb0a0a35ca470c1cd039e101c2e385bf0c55237612282431cf522f62df85d10dd2073c0e688a309e1226e71482091f19224644d86dd112113c645e84f091b3036413d48d7839e073446548d1839e073446148cb9f8a082c7c448bd842a080471a48b982e605e40b58dfa916715cc91b48af82420c42455c1cf03a647ca2dec3a3242243142de48a784ca1d2a44fc725113d228e46386dd11e1227e1cc90d89137248c36f89b891231b6c48a4887871643621efc29d28090aa61db822b05020e541bb82a7055202d41ef4885896248e243ec60d1cf121d62ce88751d3629aa43ac4b7097a2992263c519098e21c62fd8e4090df0ed49614849825a0c9437e83a7217920f697d81a89067006c0088832905315bc3dd4827987621244378a430f5e43fc5eb8c4d1882484442990a7104e445c5c448279052307c41e8c4910e206f45618c410926209a438c84910de290c3d78bd7188243fc626921110ba1ffc41e8c490ad630ec2c185a10a62) (q (ReplayFast.packedGroup 6 0x11de2028595139214844dd41a98f4206a2228c59103220f6c1ec875313aa113e1d78fab10c110761bf936b0e264b62202c57709b2169a1ffc38722f504be150812f05c10fee1fd9039084a41521fdc43d086240aa1e9d0ab214e23f21e7c3d907b61eea1b9c3950e450da61958331064a288a193c5750e810c261129175013d0c06088822485cf165c16cc14b03650b3e245945c859315ac8718f9885730e8c1bf856b07861c6438f909328f502de05b856284fb19e48944277841208547c5425b8462027a125d257253a093c85c424781b209fa120c66f1845005e00b87ec8473005c4194237802e20820eec01703b9089600b8450815b005c0564001802e000210cc0170d75083600b86b883ff005c33141d3802e194a0a5c0170295074600b864e81b7005c06d41cf802e18d20e6c0170c49072600b861a82c7005c30140b5802e1802057c0170169017e00b80ae8083005c12d402d802e174a014c0170a05009600b802c803f15cc2d385590176497c45940178082007c0ff805f004a086401483b727761aac1fd80168083007c0ff805f06ad00a61b9801f03fe07241498956803f074c0e781cd080e017c01285c70b7e007c014862b0c5e074435886ab11564eec17383b3077601040a9827d11de0a44226851702c5074e0e781cd080e00942e385bf0ba218ac35581d127760edc38341d186e6086411b823880bf017c1a081cf039a083420385c70b7e4bcc477405f839e07341068407004a17342df81d103a608e402f946d017a21cc358866083a709040e881cd041a074c08c82d883a3073c0e6820d080e171c2df81d10ba20d8c1b48887048e0e4c317809111de0cbc4938ec1044a13c2123c36306d2221c120c90d039e073410684070b8e16fc3178091067623ba112c95b0db6251a10cc1c9043223ea106c20d0b7e17440e981cd07220464141938284330a141b9420d83fe00940e483730526255c14288fb041a0fec48681d70b7e17441a883b721b2479448688d70dbe251a106c1ff004a1aac1a883b7277507fe01285c704720e2445a8025078a221a0f1c19b033a0d8c0b4c54f0365009601285c70b7e23d2012c1c9004a226411c81690b8e16fc468862f012221ec29c894683930a441b94169839e05a410081b7842a38da0b4c1cf039a226a033c2091c51009603381cf039a00940b4820704263e320b4c1cf039a3e741008fde804b0dcc2828291050a256c47d8385079e227400b88bf2642219442a8f83128d005e00b81d1003e00941ab8359076e19ea020c04102d2249a0bac4d70b5905a6196887a82c721ec297894c826313748d14109899e03c207ac5772371029637e8002812b165c042c57509ba46d2033c8490471017e0e881cd021208e202dc4c7047d01661c882f6809b06e48a94041864e0cfc43c403fa62e214c8539294807b424c5a0403b83ae3c7a01cce1d04123cb201bd24f0365000e0018f650442085c10f8e1b1e423cd41e98f7500061c6c7b240338e6e47ba007c2a7259100262e486648007003c795803b00063aec4278038800700243048f710066386c2018f4f006e000c7ad845501ca18c474686b30f0a4b7c0174003801218247b880331c36100c7a78037001e3cac0018f43093645fc3f7910d00820c02004c0331c36100c7a781e7055a3b8411b8037001e3cac0018f4301ea11547ad803d109e0f4c75d8f75007e17f43f087e50fce458c3be878d0c0e478474680e11cea11cc05280090a5e1f8a01ecf35001e081c79540399e6a0b5c09840378066386c0018f43083a10847728f4e806723ac007c03d0066386c0018f43006e3aec01f80391d1a016400787eb0eee10ec042400f801e00cc0338e1a8073003c01e80331c36000c7a180371d7600fc03a82250fd23dc47a7842500be02143ba910d0bfa3dd401c802f042a17747908e75009a1b1201cc5e7001e183c97c400f8066386c7ad800f1e6a0864790803900ea3a8c3624039806603ba007c0331c36475c76d805b00063d0c21b803d006e3aec01f80850eea44342fe8f75271e00e473a93cf001e3c8201cc0031e8600e41068f21005e0b3c0f1865b0cd500f60198e1b006e3aec0ba81631e6a475c76d403380063d0c01b8ebb007e183c2ef8f21006639d404a8e8d007a3a3473a8f5b00063d0c239824125c61df43f28433007100f622a86ef005e091c0018f4308ee00fc97187810f4e470401e8f74812b00cc73a80031e86177c79085e300de183c01b8ebb044a3dc404a8f5b08aa1bbc0178477103220e489a91c104ee3dd204ac24100063d0c34c92f102d100ce07380e11d1a01bc7ad8033012a05a615c8f4e812b3b6c03080031e86177c79085e30c1e4dd417280371d760ffc20f81ff106100ce2ef8f2123ae00ca01bc60f039e359401b84fd012a386c0379375008a3b4496e83b703fe03e40bf8ee3061200b412d81b5046215641bb8197013d01062388473005e4c1c73a4037806e213c7908041042a386c22a824a80cf019c35b8f7880cf000c7a1938f23ce3dd2020c037109e3c8402092dd00de2392020cf5b00063d0c01b884f1e4201048eb8edb0c1e025470d824b030a10742268f4f00ce05a4746849d080a1fbc88681b722da00bc7ba877b05a2088c1ac416980063d0c11280e11ee239d434c849b0591025601b884f012900de01b81c91c35) (ReplayFast.packedGroup 6 0x18aa2a6c5330c9e18bc1ea83d70a7625a47c990ff253a153418084c1081e3ce233dc1410cf5022e045867b815a43fa331c22521fd179e2f385e511c1194e2998948835306a4327c5270c9d134638780bb0af6030408884d08c9f14cc4d741a98a6606a231ac11903821ebc1128141010e06220d4c62f0b0a15ac1ed83d90a7625a40d4854d12924ca445681910fa2214c04890fb122e0d34a3c454d837a22b40f1c1e314ba045c0888506835316142b5872b06b60f6c1ec81a912921d6415c8d670a9906a61ed83d9265222b40c883af03521f443dd812110a6219487d874724e2245c3798501125918be29f8533111118b61ca924c83c704fc52d8a5d03c60dac1b180d5033e50e411246038b32141c0d886030f1d120687f80a11f260f541ed83d923d642e498a86411b6a1202312c59923aa0ed487f8f93002e06ca301c0a9039118061eb83d90b06128a2f1c4e9028e045442244a98cf2445c40284a88bbf0dfc2f044a587ae0f642c184a489031f443fc84808b8f0d6c2e389b30ada26422eec5070f11171e2b38569130d13460d083630a0e06bc3c7813b09a20742283c0d501a2009227bc0d5148d13462ac830889830e642be86e70642014c98a83fd0bde23820b4c3b502d2150a244c1050e1d10160f682f486b712241ad8405098214dc4b744c18a4212261ad89af080a14ac4b4447d87b60f642e34451a16a127c980435b88a215dc0ee85952582169c2a390af09561d4c78980a106b6481423e8507115111f6260860113550d6e23e835b0b2a10141ea8f450b5216b424483f50ece261c2f98ebd09ee3dda23ec59503ba11f493c88a488fb15dc2a181050ea206442c984d108fa26621adc59509a215dc2d485a708a2150c0ee8547020a0d6c4cc88a50322164c23ec44f130d0d6e78980a10ea6077425583d507b60f6423e857108f61fe41ad85dd11750d6e1ec83d50ae211ec3fe8405047e0f6c37b835b0b26178a23ec1dd13aa230426089aa88a316542bb85a709561344228840507aa24f44a0920509ba233c4ac89450c96180c4ae90ff0142187c337847d0bbe1a8a301c3d507b215c47d892a88a8f15d43a885a889a3165493c44518c0614dc30184510a8e2672228c6250c0614dc228852b0c5a26dc26889868c5b15dc22884052372007c4c546258c0614dc44485410c07101422889610c0608fc30dc59724f1180e202845112c249e4202859512de14bc3218602803f030400f4547896a151a303c0630ac5151e2c783d707b2151a300c571080a0f541ed83d90322164c3e7880f10ba1ff4954847b11aa12b446d45138a26185c17144518c02186c2cb8451080a14dc4bd809512fe181c85d93171252214c8538fef12c9186e300859708a210144db896909ba46242a885410a5622244d78239236e04fc89585128c0318044568451136e10144b4852b135e164c26e9263237226ec2b2849a8c0f14dc29c887e8c030f641ed8601032215b42c987d10fae101429b823f0a724fd4301c87f254a2442300c4050a6e22822fec487016d17760c885c78b261f42052c2e5014916fe37d882688a317741d084510b8e0f541ec83db0bba164c0c887d10ff217f423d80a10b7e43fc30045fd880a12ec14a920511a916fe1ed83d90b7d17762ee85fd09ea0eec1cd8451051e23fa228c3d707b212c42c7845110c117762ee8601a40a0a5447945dd880a0f541ec86470ae20dfc997885b0ffa177423c45fd880a22842f1c5371159177e3ea88468bbb12ec25889648ba746e48d285ac880b13642bb91b90809029638480a4880b10148d188b10a4222b2265c7bb0995174625885ae8b9b13648d1450787aa0f5c1ec88c1117615c4323866f0b1e11e480484a2880b141c2e68405253a260a283c4d9080a17342c9857507ae0f642e9866f2166219c43488130ede12a42e881a72372141c94e898a8a0f0f6c1eb86f90a0d1746202857509b246e42e9866f21660f641eb859310d21dbc25480c50b9a1e54435879f075e4a742e845d3880a201c3a685cd253a26522e8c8832636262a2e6c807080a1d342c98575032213648dc85cd0982271c5a08865079e15b44db45cd8b2606444d08b4110ca0f3c2e3c56d133913062c983d707b213022a3c4512795130625890b308a319bc89f440589b210142d641a983220f6c1ec81a8880b101426084510a5e2722228c4d9098226ac260854712ba11442b291b889af135c8dc4547877a1d5c26b80f48983164c20285770982151c2978191089e26ba2a3c4d92371132e4329292898306441ed83d9020a05947e384c126ee1e64414894906fe0e841a1883c898306441ed83d9037215dc0ce92050176233c4a085710a8d11de1bf92d8880b130420284d70b5a1d4c4a4852101ea253a227c3d507b60f642b786db1021101623b84c1080a440c23b84c1080a132c8d7440583220f6c1ec8593080a153c2ca85c71282256422789448b8f064488092050142171c4c585210915171e1ea83db07b215c43e887f910a61204954864711d9113e2b8844e8983201c2c984c08b7f15c432388d28a0b1f449d345038ae6448a260c3bd08ee1d5c26b849b0aca15c42b791b90b4e1304281864122d2214c8538b41135d140e26b8987017649da260c6dd11124a9448b449b83220f6c1ec87d10f76214c432936b0e224c82245c0bb130d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x285a454c9db0a6a2aaa277d26d09de459a13ec53f051609f2408c3ab102122961438a06914314fc509414d873e15a40a6489d804e29d23f7c37d0bc11e862ce87590bc61fba13eca4b141e292444e8569075a09f20a6d1f90b32178c45085e323f2166445280c5036a06c41b18147029a08943d0819b0392011407448a5914a12a451d831f1451229614384a9147628a453789ff0dc20a741ca80b9251a442a450ca77148a28cc18f829d0952445c062886703621f2409091d2913b50f40de81bf288e50f40df859d23f2223c2f1836906a61d6444c889b8cd6407436e86db145522662998a7e911f167444780b68bc716642f18899016602a428381c9036122662cc85e3112a17740e485070f4122561c8811d033502de2cc8725217215f487f92d3090e02dc301488f8b321d648cd857d21fe3e4c9698603022a02dc444c79d090e1f3a443c6fb1469220e7cc89f6910319c463647a1836a0db43d0878e90ff074c1904099804a047c04c8320901f15a4407487ba22a3e9a43cc775224d088611082091fd921ce11082151f911036206862a90933e6451d42c7858e094a341c66f14291036206860b0a2d08be341822e908f207c9a94845876a4ca48fc8355079120ee2dd90ea8e033c941058f528d0b47f44df8740845f08bc34240298e0200a2330c25910521982369d1c71e460c5a007c149001d1b461bb86d30da21452385c5b70e1520e641a90630d2e41aa41ac6930d3a4192419c56b0ad229b2418ce3b08c120a612c85f104a51b4e2af86d306ed208601280af013d1cd687987349033110c21c8e42902714cc63a481181921f8a407c4bd004d2026404909c900f14cc65547f7a422441c84e447d8b0a11f23f9c53b15a5144e09f85990a2646da3f7d1f90d130d4c1b48f36887b41a43479070886310c421e84230d1110f67a4843d1c2510c679c8f3d086238423f6c04900a606223f5d0ab06fe0f8a02ac45f00aa1162117c22f04b10c561d083148fcf096412b80510b9d1f8e2c3911e8f9f3a0447043698fc60da43e747e58a662e423f1c3690fa91f860a8814900491f561a1833714411f3e51a833d17a11eee8d98be70db62f7a174c3a310460ba441544958aa212523d5c5850be50b0e150831a800b001416143fb87f622023d3c6b504ad1e862a9809e8dab139c36a479d804613a47d6478182821e023cbc53318cd1e5632d90d289070dec24185a08f1b14fc2998a6e8f1347ac470865b0eb91e162998ac889db0cbc929447988c613b423c4781827200923bfc40f08b11df61d580c909511dee12982570bca3e5a3bcc11f06151d8619187608eef14cc63b41b7836e3e32162c38d082d00261628ebf11c216ec0044775803a004408f40fb804603ec7414773950619bc538476ba8b24ebc54044f5877613d203cc07904f516d62998b5a83b707640ed85b48ce719cc44247658df6306a393c6fb18891c8e3aa9112806f04dc08880368e43214c853911718d11c6e1f2847a8e2f1b7436d8c028cf70e54a0945b58cf616d2389c56b0b42441c95447078f2e1f6a37ec6fb18611bde3238649169902fe08b80bf06151bbe37d83311df51bb62c790d08dd31c9c8a046e7820600920c9d117198d022e04581928b6b022c2da46c5811647c233dc08b0ed5194e04587648c9f445c5a9462f9d2a1d9c43144fb872213ea300c58314e117ce1c191188bcf2d4c0eb8bfc8b8f0ca499f454d87160ecc38b44fb8aee3c240cf804b05cf0ee41738097234d12a633c84af227512963a7909b07a1126e7c1848ba1c23e62240c5910ce603243ed879d11090f6e2c284af08c61f6c0648679239901e607f807882b315ac1ed407980f2056223ec5a110561dc49fa444f896e52821f1c7d710a60f0c38f86e887b74aa488387cc87b30dfc7e890a30bc10f5e3a9822287ab1d447fb43cf8f32219499093770de60484280435b8be60fd2152c4e7054906a6388873081170d6c0d4808b116e26cc29c8521111e078c4e0408b83520d6c2c983d5111e022c4e883d912a6126c2b789b281170d6c0d489b3011647ac36b90ff1f2602ec08283ce87ab06a41ad844e81b706e49fa408b86b606a406d88b708fa27444d985390a42223c4e08f930506022c0828111123a19ec36f83cf8b8e0f3a045c1a906b626cc29b89750a42270429c888f01b622dc1d7859308fa274487f8f9305060414088891d0dbe0f3c2e390a1015a022c473840f031a0e0428b831d0de61d1c43287bf07aa0adc380829d12690f561ad81a91366247436f853712ea0e642be83d507ae0f8c22e90290bce1bb21e7c3d507b60f3c27d40db83520d6c23e89d1136614e4290888f13823e4c09f8599022e044406d447d83520d6c395875907b2223c227c53913650f660d4835b07b60f644d9852113824ca445b81910b26113c414810510ca150c93893210aa2153c9348934879f064423e40db86b606c44d2858f06b60f5c1ec80c501b612a448141a98b0a06a41ed83d9090226ec2b385350a62147444a897f1392078c04888c103220f3c3e8879910061fe44d5848b133202ec267910301d6257406281bd2601122e1ea8817095e180425280a10cde03144ea84db01d512062c2857d0c5e193c2a686532202150c299848b0a76440c1808569090225a426080870282103c3a7845d0a2e1aee30586b98bce) (ReplayFast.packedGroup 6 0x532419c27d039120a654f864d15f9201e35f86c10bca19a23f5c395045602e441444c984561322374d105023d073e1db8395045602e486988290dd2073c0e6935e8f07034c06b80248efb0a848f4875d0cb715f485c824f116919560d18822816b1c941cc83b705420ddc11891e90afa07cc0f8820d016a21fc0e98655025d001698f800509910e5e05c83968347429c99086f3216a19b4855937702424c04062850f076e3c640f893f925560d641b381d3001e089424a81a2854b429c85583b727f24ddc990850f0466048437981f3016a0a940b18495041914d619c86ea89170ecc1f5d11324ae1d52163cf7f04560cb213ec22b028e0cb20a6c6df1e3d051e05c82c6804f009c0a6814704fa284c0dd8aa70c4a178c8fc8bb316e62e043b08baa84fb09f4380814c84fb05341f5814713ca06441d6827d24ae27f4114848b051229aa245d25713fa3e4c082857d07161d3c88883d10e7a0ec418e909b0dae28e4513829d07023a1213ec3eb028e0534536883304fa27f4533838509163e0a13ec0b90616299c13e848b90a6429c88b8a6484fb484451382598f5219049004147828e0964013814d04fa12f424591f923aa031429a8a0d0cb6285229ad1d5018a47e43be85850cde22143b78869105a14d45c2477d8a6a2ed232dc3a92271122e0a6802704b2051c13e848b13b6196c87f9257014227cc3258a150e7742cc83e87b88d1742cc50a465b8916051c50f814d004e276c12c827d142e285432bc647032212f42c2856908c642cc43284ef8ff62154277448b804e06ec0a388a884fb28740dd8aaf0c4a47e42f18bcf17122f0c3b08b7a828f09640a68147091647540628585095218942f18a7514ee09f4514448ba8921df43c64147829a009c12c83eb23aa031425483b50b3206cc0a391f9271218942f182250a0e1a1c45b830b22020114338855102f214d443d8e3303da30da1ffcf930e4a0e2c1d883ff220a50321f5c657004d09f61c1915084b309640a6870104fa22aa1e4c1d70dba0ad615a82bd06be041412480a1061509f601381bb115209660a6827d23260f2212ac74f071a1cec32d8259279e09521e4c14d04fa1d3c88883d1076242e48f58f9321fe426c32880a922be21e43ba868b01be099a13ec14d0e0209f41e483eb09161e0c4f8448b8f06276424589de8f071df439143eb8f061df41f5427d829a09f4380c38b0e0109f63f58027079206ec13e81bb075a1614a4492a910a6429c88b87470df62afa3f5c02703760f243c1d1f904fa47e41f5911707e252221f5c28507d51c8e4ff8a7707e221221e4c14d07121c8c1e48701289202e418587830f5219043be8a771476483c53747838efa29dc51d82c914511c8e0a680270712195c380c5e31089195e0dd9448879302e41858389076247e47bf83c90eea0cb411680df01da03a426d850c865b0e2c05c84c923c60c2a190c32d08090b5e1d69414804f0b5c013814d11420c842b3856b195609d429f8a6d0c4a2792190c3ad064219e43f59128896750ac8b042d7804e053425982d714262ecc8c98aa70e9e04347d78b8085af12cc013814d05ae464c29f8a6c85af195c3a7870104ea0b5a380ca6515be04347d78c2e8caf32c413a8ae68967009c450814d004e1c041da859923f206cc8ea81470a0e15ac39184ab064212cc32b94688e470eb42c285a12252208c33c90a71f3230ba380c02705ae09d419040278f42009a1f5c53f13fd09f629f89f0839314fc2998a00804f053413e81c907d6009c1c584570b3a1e0a22bc5331555009e0e4827d029a167422b83eb039215a4013853f13dd160e29f88aa889b167439143eb839206942c141c98f9a053422683eb09b622a41da859923aa03440d981c90caf023c05980f0889b15a41d691290cf21e321f5c5690b0e168441190a721564ddc99081210de6145c41190ab2602031426d80ef07d6113438041df8cae077a3d3c7a701e11fce50392a9151514f6323864b14110bfe323864b154109f617f853d097209f229ec2ff029a14f441a8569075a44a433c85850b42208c8c983d30fe514f617f8569100e20d41d6912909ca19e429e889c906b14fc29d8a10900f12e425e853f14c10bfe3d082fe8fd714fc43a42ff829a1fac17f84db1eb90bfe1c682ff0b051fae0a6874f0b0618940a645838a7e15a43f58807113a208c25bc583096d20863378aa8900f429c3f5911711391fae4ed8a1524fa28723e6c53f0a76486a342c0530d091e562e7882089530eb425444b78ad21f32169c69f106900161698004889f160c22743ff87620ffa052c4fd01490e5e1cb8794858f476411583b307120b1a151c3ad05450e961d288f888eb0e8441e417f82fe11d213ec4af0a7e29620a6c8b1029a223c13e81bf037a279213ec88f04fa0c8629f8a6484fb09f4447814d11620b5c29f83a1142629b43f587da84fb223c13e880685af279429a8ae084fb09f429f888f04ea284a13ec27d096e223c0a688b1154e2b941438a950b3a196c05c878906420b5c12b488f84fa1e86257878c829b22c40a6888f0f4206fc8fc8a390bc6289c1648a6c829b22c413e84af111e1e840df814d142922de4138cd718021d8466547a1911e1e82245c48b255122c613e853f116122d61c980b50e7922c652484af149522b6323941684fb14fc13e88ab8a66)) (q (ReplayFast.packedGroup 6 0x11320d1ca69034600d21cbd3fd27e9068e528850f03460e5c544837f0b6617143368a730b1e0f2c86845b394a22a244f683a1039e195a1cbc1a3072e143a0d1c50f14a228141be81a315124aa4429885f0ee2178452083e313da09cc23b41a394a228141be850f04ba068c07d8a410bc21f5c85385b283472944502837d13da0e840d18a4126ae4ffa329c86d2521068e4f6850f14a228141be81a3145e02d41e584288347294432193f503462a02287ca5114360e7c28786531511143e353850e8d53445c53946a794a20a1c50d46258c4a286a32bca5126ae433c53d465394a229ec1e590ce8c4b27b413a8a7287ab21845394219814a2a0201ac0350ca60f5432b862504322a040528a408caf0f544f6803514d22a1c92b8a0521fe192c0508a73216621943fd87f10ada29ea329c3d5150e294401a82950a1f495c50243d5806a195c34583d50a1e28743a893eb258627bc53a83b10ca64e82287c68b07aa143a345c00706c217b43a886650b924a6c2a4450f8ea2143a341c75122b5195e902865514a60a445034655852e0a4c4fc46538df6290a328c0030e221c547b14645a05a10ec72d45ffa25a0b8ca2745df83961262287c6870b623dca280c51910e1126630991c704fd11ce230860d08b107f619d86ea82673ffc73e8473201500d601a81fd0ea900d60fe8a6915122a1c32381330446286c338803483fb48140fe89fd052629aa0fec133240a199c28781fd140e1fcc32688532156429c0ee89ef26ee49c4990812114861bcc2808a7d0cd612620fec50f240a199c0ee81fd0bbe4aa442990a705121a2c4ed45df8c8e15c44ec89f31e0a219442a872d0b7f1b6c50041fd8c8e0e2c8c18f131aba18847af93470c623c6c26c8201042a3d547948e170d3207f47b440359ede00d47b945b18ce21a0a287d20514120a4c54541338a1e04cc5448a55240a11ee14a8a088267143c23d8a51149248144fc92a910a6429c90289f9026627847e08289141d11ee287847b14d24814270c29513f911ee1bf83a3265e0a54429885f051e429c3b893cb07860c742d884e108f616ce249847c88f70e8c14a837f265e214c14790a72796217c3b883c3063a13842d9920513ee11ec4ec45b393da11ec52044e18b62138478c89ed240a27622d8ca1b240a27ca287ca6b14a62a1c287882715160dfc9028a070fe64d744f782871f822872287ca8b06fe0e8c9028a070fe6214c42f8771050e0f0c50e831d1f823c644f744e1942a3f0406c82a9140911f624d903d08fa290224dca811f82286223ecfc1141911ee2b8837f26ba22b2232d49715150ffe5438a89105e294210cc57d21fe495c27b83e301520ffc12685b104321f3a07dc72524ae0f8c07d423184620092226c39501720f9c44a819b238604542a7850706791076557829515190fae2998a9887d312bc40843e781720e549c3909f033613dc2aa81150b9e4cc21f1c0d902890f261d883ea867b06c4174d31101d10b9635486af217105161dc81b5035e153c0a242b981b24ecc42b424790ae16cc12383670606460a0a2c4f7028a089485f80e9008a0672158d2d3233a3e4a066d1e904fe19fc06640fba1fe02a47c983990afa0ee427b8225043203ec32887ce854b0ed487b93c70172470c185854f23a206cc0688001056201143d3429f8b3a1daa0d4c37f07460ae41f187d9214e21540d4947a847b19bc9b041a383461f5a11dc3850935002e005853f0a66299a0e4c64b190503ce27087d0819b22d4353820c804f0cf41c08a368017002c2cc80a7004d002ea24800b21fe0284066853f01e60724325873b0f1907262998a7c81e7495c0e4400b819a002c0de853f01e629545298a4d0cae292a0a6c853214e04ce8598a4a81e7009c1d9844d019b002c01380cd279a06f4a1e40cd801606f4a1e80270766033429f80f3095e29dc4ff92a90c9a0e1442c885b0f821ed439190f71efe0c741e48a2881e70334005853f01e6072444c92a90a66214c9438a3c81e70e2c7bf942b01e6072207bc53b047d03ce299853b047e136c00681d7145503360138397001606f429f802704fa29540e78373146a19049078a4c813328242ef89f6801703dc29f8875013214fc07b814d1046429c990800b004e068c441888706fa0a541748826813314fc07b814d1046002c2b48027211608ac2ce841d0afa02e44638788801714fc07b800a80c34eaca06400b90ea05344118027104a1fec11d90a7264215a411e800b109249f42df400ba1fe028496990a726421bcc85a85ff21564c049bb80610242143c1d993f90b0e06442b4825d09fa0b9428081f1013203cc09987910f2646fc00580cd24fa205c4498a7d07d2194a005c00b08ca1f4423d847f0d8e0a7c1f386450d8908f61d993f90456072211dc3b3089905362c3856910ea168207bc655004e053429f87a1054a0ebc2c381910ad213f42d0914d0fc6208c412882b2156429c3fd877126ee01840d1888706fa4b6417487d5055a1bd407b87b3109208f411d87b8854b0e5c2b482a5095e27fa152c9f9075e161c2d0914d08fa208c37d89f5054a27da32ac027029a14fc2b487a10b0e168432a841d875e161c2d0882b0ee2209442a914d110e107437d8a44829b009c29f93cd04fa20cc3d0838b075e161c2b4914d0e261bec5228f7f285628cc3358a7f03ae) (ReplayFast.packedGroup 6 0x19cc3238571272a222a339c383070a2f8c9288b348caf0f0480c46558172141c2ee813b0f2916fe01a85bf052e18941488b688c4b08ac44f45e1822e06722dfc5b1006a0a5c6758bcb0bc2494466f8c11242216fc42945e1850e2da2271c4e31f564eda2e8c737269d171606282a48b7f429c88b8cd287ab1d741ea45b1806a495c3ae8464881b1034318458d85122e5229ec0870049143e15091f48a0b0a1c5bc44ed819219ca089c11302360092270cb5d164e1b7c47444658afa43041ead0b90f6247aa15cd2d907860e7c556426d864a496212ac6dd070600f2010c59500410536326888a807719e41ea4035807604c491181310076053401a90af0b2a09545358a7d14ea481454586db140e1fcc4298859214e1f047f78a431efe28c47e38e6684ab15d43a885aa806b04c401d81dd029a04c401d803513ca299412a920513f9095612a8a6d2166219442a8649070a1ccc2b78a6684ab16542ba868306c21d442d88a130c8216ac7828843057100d601d814d026200d4902848b0a7a03d426c823f04aa14f42b8853704d909562328a7713e242cc421825484db27a4537826d1401122e2ca8546829b00ec902814c88ff40f4854858c829b04c401d81dd026200ec0a68a6b13fa279453290b310ca21541448a130d0629b41c2848a829b1a2c333814c84db19bc446414d84da0534541847f13dd053613685710a7a05345018773111a27aa0a6c5710b161be423f802f13b2279c4f4918f070a118c3378ddf029909b653b8a8513e229fc231858f03220ebc136448b9f06299a23fc3af080a11f62908a0084334f7410c447b875e101215cc4ab09b21a8c30f8a56829b138c28241318262053415c803a880b0fc494942b989ba29249318a5501ea293c20289e11f82283c1d682b8880b0ebc524926314aa293c15cd20513f20e14949886510aa0ae210cc571255243ec4fa4131807604c4902829113f904c601d9205029a00ec098821887b301a4954421984320dfc15c885307b216542bb926087b3429c1d19293077f0a445014219a4c608621afc28713fd0ae62b892a90b7e1cc20e2d117038a4a4215ad3852551053601d920502990a96231866f0ba1095625d861f0d45053601d814d054a3f0412a8a1c854b0a947e08255141d0a967e0829504aa27ca0a6c2b5054a00ec0a68a070aee294c326837f0ae24aa442c885b0f821ff453a8463057212ac23f80a10342218c1c8810514621b7419b87d285731cac8d7414d854a0ae44f089f9029a4aa215cc2a50ae222b442990a727960a544ff42a5854a0ad652484e114d50a961528a8b08f62952152c0350076195453a89ef054a13647ca823e854b118c2c9819114a60e8c2ba8a7d04da46e454142738ada118c256871a84db15b4052425584aa22945294255851e0a244fc42478ce2118c25883d4807700ec1398255054a09cc12a8a0504da2a2453482b51436124c5408ccd0df24aa442990a708fa1d0c3368246856b09cc12a8a73140a09b45448a69056a29041f88fee856b47e47bf8a81145e1b749be92ac84db09cc12a9193007509564f68273006a095415a8a690ae20ae41df8a41065e27b493888690f6e219c3e486fb075e07b420284ed034e0d7c245826c877f09f450d42b993da3dfc51790fb10a6429c85a8a730cf20b1c50d42b594d209cc50283850c9a171451786dd255a216442d87c10f6a0cec0eb82b484ab09cc01d8a890e9e44441e8836d04aa2a24502827300764f3432b427394d20f645448a51006a09cc2f083bf0a1e2a245288625143608ac1dd82b88c4b1aa44328855262e29ea287c57123f2143c54045898b12118c25687f48a1f4a4c4328855282e43ec3208a2f108209c428745e187b22a2452889ed14f617844488a408bc32944139803b039e143e1458a1a891719e453943ff83d609fa12dc5530332074c069825a87b3495c139ca510522281201dc03b0132122c13943d5819216ba139ca87051a286a04cca870526281201dc099007629445438a6924ae470c1ff854f10a6029c85389ed07420f5204cca51150e0a3c50d403b94a22a1c14a8a04806b026401d9223006903ce2c9819101e64c9a04cc03b240a00ec01a80990a1e3f044f2859314920e8c9318a6d07b228e45339317219e09cc429450f89ba143c4fc926314aa3f044f083af2552214c2bb90a7252646e4527450f8522143a2efc5df0825143e9318a0907462804265c341219d126e1c892a7022a08940d0421993e2164c0c883a30aee137453b846314fe15b405291b91509029627184ca8133026452489fd050e284a04cc03b0432143c2b88099141e27cc1bf864d07461ccc429885f214e1dc494985e1093647e450640998e5618944fc837f13f2029450191f90bc602644fb836913ea13ee9f487d6814b190c05289f509f627da312c2872552214c85391171495143e2878a0f052227ca287c50f13f2276499293171401143e14389e107a74aa41e98852843300ec01a926314aa28240d1c287143d00ee0d1803b04fa068c01a803b054a189201dc1a314d200d4502850f007628bc9e68a891efe290436289ed09260862362c38507660bae17592a88077068c3628a89140a0ab41c586dd285619ac01d46c5806a068c9e6850e8caf0a1450d450f8a1e286a2e2cf7f148216ce1f892708a1f0a14502444d8bc6))) (q (q (ReplayFast.packedGroup 6 0x26414880cd172a02d42be91eb2172126c37286e301ae058c0e681f4816b0a440668b95016a307456586fb0b260e9c02b839301321d1c433886b0f921e7c07d813126ae049c17982f50afa094414d81eb018a09fc1ab85d10cfa19fc10640fb8506015a066c291016a307456586fb074e02dc09385930e8e31ac43580c90f3e094205bc057050600d205ac29100ae0a841c980990afa126c1428b95076e02d406b80cc80af02dc04c8057163a03ec8c9874f071a0f44888884b082e2a7418e839b161a2c9c0f68593053a1bec17887c910ce205207dc057016e057c94e8b3504e62d3a063c0d32555022e29b8c5680af02dc04c83990d8a3e4c87f8301010e015c3a7884b082e47ac8af93df03f2022c1428b7881170a145c386fb03ae09dc713405780ae0a445f14057816e031c0458123016e057c94e80c701f60ccc02b8124811702dc04c86c5018e0ccc87f8f930602021c94e84c101ae03bc1a884db0522075c62b8c7318c20f947c7405787520a741c090ff1f260c0402b8105253a057c11485b103861e8c0a781e30df6333413487470f7a219415982d7038e0764045414f8dd616fc56541258d8a031c199835121d1048e3418b9481f730741398c32818f02dc04c82e5050a19cc5ca40b78132031c39f803501f602dc5939193153a049c3a7857d0a86088c8f590b9281a4f7c3ba8b0d22be03e437d8163224e3bcc8e782651e1503ee07d8099018e02dc39f80350e9e464c2be8543044647ac9ef83d121fe4b4c08286d722be1dd48ce831d0152449c0918ab916f2049c37d8ef304c6037c743412387020a7415b87bd0f8a048c55686fb0c75048e11486fb054503ee04c80c7016e1cfc38d8034818f02dc0638a05163a2c9c09180fb092604ac5b140fb816e03ea091c0c7163a02dc59a83a5161903ee5938b1d140a2cd454e81b9072d031e7c992d3018e03ec8ce885681f70a4407d40c7818e02dc1cc82f70262048c5f181b91571048e1c082c5183a2b2c63983a70df61b7c4669320818f02dc1a993570d8a090c0638be3145e2f5455c837d0921031e04c80b70d8a4d5c1a98243029e092c1218381018e2b04565839d27b21bec3eb90a726ce2ba2063c381099a0ebc2c98c1d1262434423a83c30852049409187d7187242ac85386750cee4c0499080c70942127c37a81db001a3e4426d91c684972944520839713d9053e05b86c526ae0d4c121814f0a0a2f8a121c57d0e4a43fc9698f110e6e090c2cc86030bfa3cba0a7c6a7070202dc9ab814f15822b2c55684fb27b1053e05b84cd0e2a0a1c60e40b7813222f4125814f166a2f8c0eb8a51067202dc1db872507320f8c3628f9325a60d64565940d233a0a9c8828edf234209bc0d38e908497053c59a8be303ae294419c86c50d8d053e05b8291140a053c0dc83e31539053e05b829107462c741bd8a05066a0d6412586a3029e2a7205bc0b7166a03ee1428b94816f03ec1cc82f7016e04c207dc3cb013203ec1488b1d161a2a741bd82b8858b06e4391424b963a190c5b140b7813203ec0dc8aad050e2a7204cc0990506092a04cc09918222da405b8c7f0496507419d82c518920a741428bcb05b62be49948857115e339216dc29d0df60cec1c0932110ca1efc9d282b2858b026405b8c7f058a092e04c8a870a72337a04cc24b071a026416d83192306105c18e8293163a2c9c3108b550b1e1cea1a3c24f24110b6e149828d161900ae1a382a105b618ac977860b0055026614980990a722d72375cae3186616c60c88593232916364668746849716c405b857d07320bdc2c6824b0dd6093c60e83990afa4d5c3ae86fb0e7a426c3a1424b94a230745f18323073215f43ae83530df61cf4125874380ba407a2c6c39905ee16341db877d07320bdc1ea458d816e163459a473ba11e1b7c5ae47378e124e3400145b182be4a742d8424d846a093440e47238a722bba38dc539187d1c565c384cd16f11c4e33893ec8b8f14bc3b5446f873a06e42e340b788de02dc94e8cc085730ae45aa46eb87264e6a16ec091099e03aa089c11305b91b1e1ac8f108cb71c44733446f816e0e6414a82f7169d02de1de846f0b62057c363865b26ae1bac62480b715f11bae1de846f0b62057c32d93570d8e0a545938a9d016f1d7437d91eb016e3e4c38488d9203d1b1e1de846f0b6206e432d86c7021a3122363c3bd08de16c40dc865b052a4ee232dc6c7077a11bc3ae829716d23044143839305422f2c1db91e90cb51b1e1de846f055a0f5216ac2d506351b161cc857d25611aa6048818c8d174edc40285888a27144c52e42b9907e0ae22dfd25704e513860fd831a84e71aa42d8868b006a09cc14885be84e70a442be8399033e43fc5ae810501420c04270808701ae1f0c07787fd09b62d541398b428d5300d42d882e50d151a8e45383c285cb15f41cc819f21fe0c0404380d703e203bc172827e8d170a2c3394683970e1bec2be8399033e0a0c5e0810516f21b7c47485210f7a2f1c85381e326422ab2339c29116190e962be8399033e0414593831f053a0dec1d287bd09c116fe1418b1c8b6300d42d88cc10b7e19cc3128bae8ce70a3c63045bf98c2330414a8b4e8a1f0d2428745b1806a16c42df8c7f190219cc9978853214e1a0c565939f22a22e5431b85cb18f240f460e46838b6216fc6408c7f006a) (ReplayFast.packedGroup 6 0x3ac3c194450fbe0a1c10c44cb806e1562058c0b10f06132a2c4c2f706ce1c3c08880c1017600dc0de858909aa03ac3c194348b1300dc0de855985ee0d9c3878111018202ec29e878305c914f691784cb804a021c07440eba45e14f4075449f98ee16c4598444f8a662c621f4cc6507d22e6220ed0ab214e114220bc28917310fc62278c5a874b08644048bdc85e7149c60142e584ee10720fccb3103ae07e2125c29d063e0c420c9cb31051231d201bc1e309a20994179853328ae0b9401b852703262d6a01bc3b5071600dc96986630a0e092a179c1e304ca14cc17282870b690b962938bbe832733740c983f119650996053885701b2153c2ac813b026e089418485e10049002e02c81c501320b94005826500b206f41799456861f02c42c480d7015a4a5c012426585b2440c0e2400b855a0994005428387520a92132c41705060994172c63515d90a0e20b850f0506127c1d0830f05ca149c62384cb18790b962c38527061e105c860856502321c3c14185c70b420b9425783a48b8f209441588550ee21fbc2e3449f882e0c6424f45d196ca1bdc5b345c796b64c5c5b345678ad6159c5b045b58a4e16d2227cc51089e31622dfc813089e1e5a2d8cc75089e319a28ec5330a39160e14c870d0c1e117a1b8c29906e21c32039c0732779146642b813b026e172c06c83bb011a08c2280c73d0d6a1d02266c533166100161db822b000906a629981a914fd12962b5856714fd0b0e0f982c2829f053c3bf441780b207121b8c6190a2d0b8647888c280fb0ecc03e42db8c8e1fc2162c5010a3217ec2eb429f8aa249ba13dc87327210886110938a83cb0794170423184624ec2139c233050108ee7dc823b04fd01e61b8807884934b6c7f4423b84f6439c872861306e908a60e9819a8017149c00541bb801613f4a2c400b84e6002c0dd822924a23dfc1c39397017214fc542819b147e29e43d48641241d08a616c8f7f094a14fc5018a85147e08ec53c41bb801609cc10c811b05b608a40dd824924a24ce2124c2db0376092416282db03760a0c124ca0305122a0a114c21904e6002c2ce8229053e0d341e8875521b60db41c384170cbe1c240018727101e1bf2114c219023609cc00582db075606441c384cd0b060d34141880f16ca33a411481190f5e028412445838a7e203c54144cd843209cc0059103197a0a245a642db95ee0b6c14484cc84934aa41c2864d0491002e13985830015162607780ed010e02b22c1c34d030d1606299853b1935147629d8b3e830f070408c87af015202cc1128781010e061a005c2732206002a282c08d0a7913ee00b818c894314cc57844758cf219c4575424990a6216c3d987b505364d6c1244273861e086408d8475093e128427d81bd0ad20fa4928827289f749441438a9a899b494454d44a18ad214fc4f581bd07d229c224fc30f28ad11d61878059074b14cc659439b8a6614ec64343978a6631721c9c53316c10ce6076922501e10cce2b5856715e50c3e1c882f705e718d400542e58a66331a16dc53f13d509de13b828f050e2a7a13bcacd05122a4210cc2190a662dd2084c0910211086610c827724a20b6686d836b069a0e1c84b42c58b3a524213bc11b04ee1f940de845684ef09dc2b581a90fc909de10c82830a662f1210cc27705c9046e08d821905b202645b7932905e509de02c800b04ed0ace2e193d284330acc16c821904ca0ae499482db05120b1216dc52718190b6613282db22060ace132811b05660c3a10cc21904ca0b6499485270a66300a16cc21904ca046c159c1e317c214745ef4219861e099410c82d90712211210cc30f2326099488187010a7e289c1598a2d075a0862187c265023614fc51142658132099217ac67911010a8e37c876484cb178ca2c411b82360a8c13281e305e7149c5bb42e58a7e282a132c11b04ca0b6e00582d98a7e149c51642a382360a8c0f1828705720b162938b1a8547046c132800b0a7e289c51682a30566495c14389f484cb4a741de859d0eb20b1413281bf145a148451542658a7e0992162c3bd23f20da41a98689037e226c51942b98c5a470c33d81110aa61952159c53f14650a8e2c2837f22a228c451484a9222e19e4062886510d221543b792a90b1227d451284db1015046e08d80990b0509de29f8527143109ce1438b528237026408d413d87720a841a4813c8237046c0e242698df21c9a08dd29d0236071600594588237428402c853f001609a408d81c510ca2154a1942698b02180208dc5e328c5026686087af016602a404c40b5816a046c05a813f011a0622132ca330ad606a2131c4d5017a19741878896849704ec17e424789aa02ec0764243875648fa108c38b285507fe04681850dcd07e60068ad70ec5034e1088e8e8163034c05841f587720b620f6c3651f6507ae00a801102b9076e0ed88190c89076e219843f088239120ecceb102da37f20e3ce5b085a393a0b1ca9d03ae2ae2009c01325fd053e04780890049016e230841300b504c62f6911d0cd10496a00901c8207040c091c29705162f2a081cb95051a31fa07dc15f0b8d033604384db0efd02de1d78246816b29740e08506813307442a8854f036606c41b580d50a0e07fc0814057a4ae015c1c982f701322d7429c80b68133015c04c84a50522015c05a80b70bc6057c05140b580ae)) (q (ReplayFast.packedGroup 6 0x50f21cccb970cde2e3a1cbd12f0d790e4e07e811e871b0b240e28a190e1e47e408288e914190de688181c4833b1bc47b6819c86cf0a1458f4347882a3bac03b81ae866748d420a830f80ee03a2184d29d08c90bce06c824680d702ec26a824700d603c2170ca55037a27c2164c4fd00125162157c9d9037a27e210cd29d038b00240e2411b80da03ba02dc05b0236277209ac475026a2aba07bc5c514b9002e0e8930a8013002400585d5017203c425591c30aca0abc2c380f70b42209442a862501d203143f183ab0432136c92b853b258a2e9a157c0090016175405c80e9018a03c426d839505ee189415c853b15a62a942548ad081ef002400585d5017203c426d82b901ed098636c83c10861002e004859d001609843aa85da84c3495c004400b80120b2415c91c324a2189492b90a10aca002c13088130b0e0e941cb85f307d231ba130cab1159a2b3c3d58ac68017002405c91c30aca428492b862524a2175416482af05c20bcc184830f07b6335c0058260861f2eec5e78bc3097e12da184cbb1198a32dc657870724210bce10c8bf707b63002170c3090b3a0b8425e88c5018a0bca170c28f17662eac3fb8ba8855f002405c8395033604148e1856524ae494415c82c9055e2aec3ef8afc855f002431282b9061d09862b583a10b0e06441bd88c50b420984412882b0ed221543b8936b055e4b62164c2c905c20ccc1b388130b0e0644004925724a218948e18565068e0e5c1bc877727e2214c40084ed0f2d0de625e8b991722191c9f8885310b61ff423c8b8e86cf0b841998784868f2f6c5588be717ca2f7c10c8bdd0c8e161c0c884bd08c613b4277880286670b840de84a1001218940de830f851e115a184c28f04310bce074883701d90b8615c80088593428400441d991720762015c38700550aae2b79274849b48141e44037803600da11dc26507c507de3e68a5e83774944287413d8b9604f203ac21916f1016e15681ba806f008c184401f89a6007a005c4ab01e1002603a80370a662a642c3800b1632016c00481f716c24af41648b2483ef0e343a793cd1dce2c24a108b24801301d4299800b1632016c2ce8b5f00122d8488186671696191c33590c2801301d402d800b001214720c9c1d7181104d623a882082170aac09a40b19eda13140c7407580b6002c0589103257a14cc0c9809109b61e6c06682f3042201d408541938a66016c95e800b06f2064c29d8c25059232720c9c05b016214cc293830f00160de495e838b0afa1b147c990ff279a1d3c887830103ee0b8435980870215060627d818e8217075c1f9859f1c16082478740b180b6002c8818193001219ac3338211052614cc6718c07292a02c2004c0910716440c3928f9325a643fc260846502160444054822506660d2c0c083c500120ddc12687830476117403f860f0d710cce7c9811121fe08942608091031a01ec22e86b9068e457c470419385261602066c09109b61e6c078809701661e040c48301019a103c1fe862708bd01d603a858282b30e149548f8317e5042665b8537191502c636e81d71f95016e08484cd00b60424058803728ae49743c281930216161c3bb81590f2d016e08480b10016167402d872b0326193492e80910cd61eec2cf833309b641b483b86b1106203c20c9c10901620e5a02dc1090eee016c08480b10216497202dc1090326016c3bb4193801602c408483670b3a064c333875f039219ac3dd909086cf317c2908c5c839319340e441ab8702075c945410986ce0a440d5810910ee0e4a1b3c291006e0faa199c6671c0906ae1998569035602c4005836702160e64299839b097212bc647439b874206f42c38482873314cc1bcc53b17d10d9e0d580b1006e042c299853b15a9042e7c990ff0602021c260810b019a103c35d845c8667002c01b80b1066650ec1b3853310ee32e21b3c53317e50cce7c990ff060202c4260800b035616741ea80cd07350aee1808f92835706ac005859d0a4e0aec3ac866b1eee1c5c2998cdc857702c4005859d07aa130415d830f8a6614ec64b42bba1fe3e4c180808709b6116403b879a83f3193467441ab837a00dc576405b816200dc2ce90ff01523e4c0888399098215f4392859b00b61d0440e846d12f2158a02dcf9321fe0c040438111073215f439284870ac613ac2e186cb23d61404358805a832702c4005859d07a90426005844e81d7107442940c1883a1f5a058c03700161c3c94e811106661614a3380b101822a445898b2f16722cc4908885310ba42ac3ff87db0b422c0c255830e818302c494e833328ce00dc2c282f706ce0de43878111020a030405d800b0212135407580c50f061ddc0c987850356319c5c893db0fb506ae370921110a6216485587c103560d740eb82ba832714cc5ef410981624a7419981090b7e105c6414109866602c494e849f0e1e044406080bb0f060b7429883f081630ccc26680b1021213540c9859f066602ec005853303f1064e1428218821302c41998193006e02ec2988109047d064e0c98b9081631c3c08880c1017602c2199c2f706ce1c3c08880c1253a02ec2bd80370b120ccc1d082910ace14f406287830fc612ac08480f1010e11a406f43338b121c3c082929d006e002c19984cb151e1f7c55044cb806e4a74199858905ee0d9c3878111020a030405d84cb09aa) (q (ReplayFast.packedGroup 6 0x13860e28b608757041415542ff8cde3f0a17ec2fd161e19345d842fd8c92191c583423585fe2a543248ae683bb20a457241b3a4c6015a000c701000105a634486770ec201d20a5c6db0a65010e0228043061503fe290863a80030e2c00080ff029606842a790bb03b90006000823505fa05a406a8301036508d600080a9016607440d941dd8dce4f1a0d9d103006a077407d4001876a0e2c0cd81a10a9e47440d980d10002045c28d414b876a0e2c07f819b0342153c85d91d103660eac02040ff89ee08ec1da80b3044a02e4054814b01fe0a9c11a85c90b821c1427046e783ba015c3aa9103006a136c98740ff876a0e2c37391d1036603fc00083770aaa150a373c3b50716153c2ad91050a851b961e083cb00ae073c28786e38eb219ac3658f768db3057c1e546a180ae1d7a34cc67125164ad22b4c5e90bde1b0a27fd44d23810b4e16988390d321a8483c44af897a191c2604453858a08fc00c41ff830607fa1b4c45309fd0b0e1db870305850bce5e18313104d0b862b482e115760bcc60a830910de2f92184c2f3182a0b8455d856909ea495c1848b7a85e70bcc606856905c22aec0ee84af17c90bce60382e1157647e436c82f30e5615a40ee866b06d20d4c36d901c8db31cac2b482e1157607743ab400980124dea36bc0090e25048e00481228207002408140578012015a01ac00900690f7600483dc8063002401846cd80125072365c00928011b1e004934a879700241e546c58012310a35dc00913d91ae60048a048d6b002458646a780122ab2351c00914351a260048bcc8d070024675467f8012330a33ec009195919ee0048cd88cef00245c3467580122f52339c009186519c60048c288cd3002460e465f8012312a32ac009193119160048cb48c870024577463b801229ea30cc009187d18160048c728c0700245e04601801233822fec00916c517ee0048c9e8be7002457a45e1801232ea2ebc00918f1171e0048ce48b87002467341c38012070a2dfc00915c516d60048ac08b63002455c45ab80122b2a2d0c00915f1167e0048a508b3b0024640459b801231822c4c00918fd161e0048b1c8b0b00245fa4583801228ba2c0c009180915f60048c0a8ad700245f14569801230422b3c009182515960048a808ab30024520453f80122a1a29ec009151114ee0048b268a6700245b5453180122a72293c00916a914760048b4e8a03002459a44fd80122da227dc00916b913be0048cd489db002466944cd80123322265c009187113060048bae897f00245e344bd80122f2a25cc009177112de0048b948953002466044a58012337a250c0091891127e0048a7289070024574447580122ffa234c00915f50d9e0048c9285c300241708c110aee470c23a8be522060d9c3a884690cce07bc3358f6a86cf0024608847517ca15dc8e1822306ce2dea23ac4750906303223ac3af05e628c41708c070686433c23a8c1489070024608857723862c7c1be82f314620cfc4064309850e2c7a179c2f3001230442bb8595090616a2170c009182215dc1848c0d0b2a16a424f82e086131294518848309420c242528a31090612a45f28c15095f00fc60344a9894a28c4600838b04463b9c5bd831317ad12960048c110aee06e45f2838b215e12942d5884b180216545bd8c0d06263ebc5eb44a5801230440dc8be5075e440c5fb84a1163e1d4460a8405093e3032250c009240a304224fc009182215dc2ca90af0b4d120e0048c110aee120c55d82e1215e46e4179c2f31819120e0048c110aee301c47b81e317de147c6064475801228c40dc8343182216542ba80610aba002460885750b2a470c58f837d25b24c9c3eb42e1980e1d5c1708c0d001230442ba91b9180e136429b8bee85c30ebc2c98191253a0b845fb4469982a1b6c603444f802200743d643ef87de3e421bac7570a921d52140c44f001232042ca857725a107360e683750501113e2278c7c88cb00248d18c8088af11cc8a7444f8a4231da21ac5eb0c5510c61b18604883b15dc9534417a6e6218481e8b8287e301dc8a143eb886a08fa1f4cab3222d0f6e0048b1d16d648445ae43d58b264cca1d2c3a50d9a403c38c9084874b1b5c38886cd0e3e4042045c009011631ca092c0090cd604920b1c00902c50e6e004834106762f8a1c6c00918ae0cdc5f64139822204e40c440af872a173c057825286f33c0475581a71ec10d7e00493f285e71484603415982b22c62170d2cd18010b262908c74855f00242908ce084334e1439841c5a92a19243238b4a837f0c949f441bd80124e320d4c6490c8e2cb20d1c00921f648442b88cb480b731ac004c2c9038a00240d48379037e06f402c81a300b60e944ee41a38352071485082c900120de40df81bd0346086424982f314060a541cd4219835207148508379077a06fc0048291055d068e0d1821905c20d7c0e281a9214200241bc81bf142e0a1c500435f801206a41bc81bf24221b844298859214e1f0488b838c85c307140d490a100120de40df835f142908660d481c5214200241bc81bf037a0ef4157828713b5068e0e281a921420864164800906f206fc1de82e1150a282424981a286f30de429f8009286d0e6617a839887930d8c0d943ab808a03c21d2c493145901863928060835314fc0d4439b93de124c54141a984320de400484a50352) (ReplayFast.packedGroup 6 0x7cc1a58f7f076e440c01a866b01f61b540e68517238e05ac313865080870cf41a5823b0262440c01a80fb018a0cf4021830302a2052413f82250d5e03b2021c33d069609f47bf8211018a1cac1db83ad05aa07cc17c86cb0cd63bb436a81cd042a085c7048f030086189c0494131867a3dfc1be872b04fa440c10886cb02610eb619e834b1efe4a6406b82d482631cac1d6816304a21e6442a81310b0e504428e41318262075c2c243ad8cd63bb2098c72b0c9a4ab442990ab04a2058c77481311dd90df61a59103006a09f41e38f7f06fa16c429885bf0dba14bc95685f310b205440a487c1044a4a34013437da2061cac128879910aa1b2c1ed9487255215bc322433d876e43da176c293152d0b561db82d485bf183491542dd991a192c5a3421b85be10f4348869520fd05a619483350ce905162b5859d0c0a1d84334413b87460eb425b4137a56a1b7492a41258d4605a430140ad86fa0bb41e140418eb20492012c001004a019415c862d238602e42a780ad07ce178c9c38115067a01042ee40ad8d1a000415c90a1006a015c3ad83cb024a0d4c8fc80fa804b0a5c0128001014e1402012c00101b205142498857004a0a542eb80ad0b3e04dc1f18668826f051400082b50256166c02c856a815b3df409d81370cd20ad42cd80ad05b9051600080570b3a051402b8493055e170a102c09109b203c2101c62b08e618c2069c0d31bf23a941018e9881a7034c6fb82051be9034e10d80d2838f071c220843f084e3942245c4b709721a24353867706fe11ee2c8846e838f071c221842f208911c6343875b1ee511ae70c816d1db104d609a81b907310fae2a8855683b3496c45941778b2645420b2c8b903b205dc0b28dfe8663120462842f38976328216fd08d21061a6c83a42cb8a0e48ea164cf7720ee421c1f59042845b154c92140ab892a46e204fc22d0156027c235866082af0bcc1658157059206e4857881b18f50b2e0ab81b905920b2c1c3884b05be171c5e49205050a2d9216fc15703720b24165838710960b7c2bb82f38a72129216fd1c3254212f414284fc859716240108c7a82af06e40ab853918e9055e0af81a5035e42bc7bf82cb01ea055a165c2cb059206bc3a88f7f104e049c857854905a203d43938ce90e12336c36d8f0c859706bc3a88f7f104e049c85782cb0dde20ec9d6810906623bdc90282df0cce0ff477c84711de90b2e85785770a923c4c24d801702350b260dc8109059606bc16487510a42338c902847b16bd0b2e0dc852318ea0e1c165884b05e6332a084ccb7021214e401a41098952042495282e08213122c08484bb19790426254857723721364084448b8952318c271932909162b946628cb70ade4f4495e8c3489c732f42908cb6897712ec902852105222d7a268d2a500b200d225dc521094912d625185231f8248145e1828716bd128e29184a4882f015c341440b8746194a174c4e9023d0a8e14b82930a01070e2c386b90bfa04ac29d41af80ae1d52012c00100ae0ac4346875b004a1b5c34380652142070a0a2c28f0d11009634680570eb603641dd8057004a0ac424980a7028a06bc151870f01760ba2151c68d05450bd61da813f8eaa102a032c065027d070e34684df038641d209fc6b5051e1402032c289052a12da02fc82d0cd100c682b869d20a1009634682b100be015c01893290c6e04fc52e85130eb61b5c34380d501a213a428280251cda1fb421d904080631a3402f82f500ae1d54a1283d111be00c403242f58d1a0ac402f80570eb60ae426882a38d8e199c26f9071038712d425d867c80cb06f4318908880bf070c00080b522e600040328fc10d1a0bd4343805f0c621c24151908085630ac420b40b5a3f2297409f80b50a260344274850506a2063220bc41715ba128c95b80a7814e153c8e144a380020a54942441780020a3c94242b180ca00040e182890507481459541c3851e01920d8c2390b2e15dc18081170a0e1e3a02fc1b10472017a0d8c0650002187c14782891655065634f9072820f2d9c7c18b5a81ef013c078406580020192065d205160901960328fc1172201947e08295240a2c22032c0650196186c01a40cb8196148407b91f900ca3f0490285e300c2041c14a8b00820f041c3b0829515fd041e14a8b1080c3178c2bb85970e4a4a74a068061111243fa07bcfc1240a0a5458540cb819647e47e085211725032e7e0859716fa032c0d880c5171e0a0c30d8b8c8197032c7e08065141e178c2918b92819701947e08a0f16de041c5be832305620aac140406589a201947e080cb03c62eb2065cfc10a06147c2e68b9a80cb08e48b98fc100ca00045be829500be2c02032cfc10d1a1a1c03280cb03c62eda065cfc10d1a1a1c0328001171e0ea48b9841710ca21544178bbd0aea23dc2958b9c80cb0ea403280f70b8a4caa032c4630b1e19bc25883a90a0615b40af81a527960a541528869018a1dbc52e84a300ca1a2c27181951abe070c3c380ca8d1708e47e0805f161503de33784b10752140c7e0868b01ee2e4a345c4630b1e15b434584e3171613646e545039f822ed47e0850322e62e141d4852b177e297430d80c5054a2eaa281c5031f822e7a281d1731f82165c34684d90a0623dc5d58b850aea16b41d48757265603141528bb48a37015c29944f789ba2cda0c0c0e10301))))) (q (q (q (ReplayFast.packedGroup 6 0x4843549254825b0ea427782630cfe118c000827d01721754234868901e2032433c84ab0b5d020e02b80830b86148c3004083825a1674041846909260a2c34440d58b3203549b6412d8106015c091c00108d1020e041812d0322015c32f83a7024e048c2b3829d0646088c889868906da055c17787c705ae0cb429941578b261a2432f8127074e1bec1ef87cb0f921e7c43381ad04d61d2a091c057070e197c093884b0d121bec19087cb0f3e048a096c057050206e4086865e8107015c3ac807d0e9e020a091c24309dd01f620b812d0246128403e853f0ec21292096c2e100fa14fc09681570b1206e42d085e30946171a0abc12d05c2015c03e853f02ae059a096c2e1025a015c0b1816785ea16820b1c07d0a7e048c08684a0825b105c2c48123094201f429f85f70fae429c7f784ec80fb01f409682e1069a49442c4829109f904b6252807d063a04b40b18166825b04b425e807d063a058c2c4828709f904b609184a1053a04b20b3c4170dc215bc1c1812309420a74156805700fa0c7488186cd0d8e1cd2096c07d063a048c25081670b8e0c4409184a1024204b442b85a082cf015c2a686370b42105c09184a10b1222442524163882e048c25080b9072a066c1d584a480fb059c03e816702c6171c09184a1030213f486e84ed076a0c4c2d04181824612840b185c702ce105c15a91030211059e0c080570eb61624343800902cd06060b185c70b12162c09184a10dfe4a444328855082e189427e8181056a0b8402c810882c7048c2508163097a18dc2d0818705c249cc0c0c4172422129203ec07d0979058e0b180c514ba168406484ec82c70974004805704ba1a1c0b185a1265216243ad81678cae11c20b1c057228e05842c4875b0cad058602b92ba82af440c0ab412382c2059c29f812302c616220b3c12302c216242e5828b0979048e0b0858902ce14fc09182910c4a13f20b3c1610b12015c2d081b902cd058602b816082cf1a0c0b085890db2058c2d083a1219e12920b1d1f9096a171a0b0c7551f5d0566334812b0bad05160a2859e829312647614129810e07fa017c02f0d260652082c5bb2959011e36e9058807b011c1d980271f8200f437990f704fa0c74082812902924c8486f82ec82931b74433876d246104a6082827d004e0ecc9618fc1029204a40b0414987660e2c01e90f705f647a40138f13016602a418285770a924af488183d71efe165438182e908da1a049f74129807a0ecc87b8305257a440c01a802707ae4b0c094852f197d04a6379932110d61e7c1d78593231e09fc06281ad054a04a46684105804e152408283b321ee0c74881827d1efe0f5c02392c31f8200f4379810902922db457e838103ae4c8443287bf20b20af20a4c3830dba15c4398885310b2429c3e082bd26420522023cf7f02c60b841d980272586011c13e82931641011e7bf9103257a09f401a81591efe058c01382e11f8200f43799321008d056643288550a7205620b1c3d7004d033e1028091030203ba023d0df1569009e0c98167008e00f43798f7f0766440c88992bd21ee09f401a830500020e2c01385b102c614c42df848307061b742b892a90c9a163c39a885306ba43d2013d32110ca1efc42a81b72822147436e802702e6033a0dbc587255216120c9c0570a99059e1d990f882370cec1a28582808f440c95e80470069033e25987a50d564f02023c057010500f60238057007a0cf41a5853d010714e43004047867a0d2c1d992c3007a011c04183d70a72338a023c33d0696011c041d1030069011e1d992c3007a0cf47e0808309b2046c7bf834b058e03d41c585491e2615dc8cf8225054e0c6c0b380470b4e156c882826f01de033c29c819282cf14bc5b3416185262a82041c33d007a0d2c7bf816107664b0c310868d0c6219ac0b38bf10106440c13e85490cce07bc3ba850d1cc1059e1d992c30c423f040b385410dbe08fc7b1416784fa0a4c5b0416187664b0c531853714fd052617081d7153d046e06b811b0759019e2ba8056808706dc1008066807b052402182230ea60cf47e0872b06963dfc13e8f1322060dd42bb8667016600d40b082e102120e0c36e857102ce077401e81c482cf19ac8ce8166838b0424395864d237217420b0c33d0696440c01a827d0086088c3a981610a7207120b0c1610dba0e0c02182230ea61cac19e8375020a440c13e866702920f1c18e8f7f076e00bc39786f910a6216485387c1056e0af414d835d23d221840e68f13016602a42bb910304fa03bc3c1846d0bce19ac2ca8de32755073619e834b220600d43a9827d0cce0dd47e08f7f232e1654771866b02cf3dac0b58f0682c3010c19e816110a6429c1a59103006a3f047bf81670a722ada0b3c34b220600d47bf90b30a722fea0b0cf7f0086088c0a4827d22061cac3a981ef0cce00bc37c8711232e1cbc2ca83851635052619e834b0086134c11184d900c61d4c2d185a5078e1cac7bf8f1306ea02a405980e3119208cc23683930ac5011e0f086f1008e03c2049c2b32381010e111872b25661cac7bf804305c209f488182110dba1b3436386670cd63f2a021c33d0e560d2c7bf8043012609f48818211006a1b2c3358131029214e42c04149806a075c74f8f1f02ce0584712802701c21f0446e9402826314e427d4093867a048406282d505f2) (ReplayFast.packedGroup 6 0x7ba001c061004242bc2bb875322264a841d88002804300fc9428c89000208fc94480b515ba0ecc02b827d004e495495b8021070a0baa05ac03f250a322405a80bf03ed02d601f928500ae49540009289047e0f4c95b406180c2322401f928500024a2411f80cb00c200fc94280b5028e4ae2065cadd09020d9a05ac061256a00fc9428001047e322434680cb016a214c42c87c100ae495409b838301e6009c34c81d50992199c09e40f3807e4a14853800125123c1456e40cb8c8e073205ac06122aa0732030c06101e6000411f80cb016a1a3409e92050ccd01860d280f3000208fc05a8577218200d40308ad1024621540864061a40a069407980610aee430401a8001047e152406580b50d1a199c0df8855021a2b5454986db1ed60a2416891fb1549043608683cf004106fe954872d0db62cfa0d2c0f3000208fc06580b50d1a48143338c9d027a14e4268413d8cd614947b5412380c21cb436d8c8681e700fc62780cb18b602d4628803f240a2cac954885b0ffa214c34680f3158a06442b88591096211e462940f3807e06fa065c0cb0d1a00fc3a880f3037e08fa079c03f01961d44627868d01e62e2c0df8331158903ce065803f0ea2313c27a8ac518a6069494040b5819602d43a8803f189e192c14140b5a40a02d2065c68d240a032c94f82b1047e1a3401f8f730cde13941118c5081970ac411f92050d1a199c7b780b585ba191c3248b3a80c315bc2b88c86807f02d414a803f0196134490280b500c22c541bd90d71679032e05a8295007e481429c8b3e816b02d4079803f09ba03d406540f3807e498c05ac061007e048c2698109192a118c1798595016a2b6c3198035193615b407987d7062a4a9418440b585e600fc03083bd1f8247e42728687004202d453083291e62178c1a940b5877a02d2091c2f3007e0ef42e9406180c208fc01f81f30b2e0ac404282f280c308fc01f81e300c207ca01fc12300fa00fc1478add0c4a0a5495b412380ae04f401081c5027a00841958057077a49541bf8122827b015c1de9255044e04f494483a104222b7437281fe8423084414392b6827b00fc2e5813d04322b72113c211256e00fc11f85cb050e2b72108c03f04220ae411f4211807e08443128adc8423084410cc39f00ae0ef492a838d03fd0846928803f807e015c92a823f07460ef41e581ffa19e195201fc05703e60ef401f85e30dc507ce11f81c5004247e41de803f0b2e15dc2d392cf0d9d00fe92a85fb007e19520e2c23f03fe07cc1088219240a0714143826d0ade2cfa0e2cfc11422078c0e242199f822e9c1439205168d08460ff81f3047e3f049028211174e0a1c5a3421186f61bec19583a30dba23347e8854502e649aa0ffc23f03fe487c29c865483ff078c1ee41f3847e0ac40f984d1144a2fc418484dd17d200fc5f583eb0a2507ce11f82b10aee07cc2f182f309ba46220f9c53917d106962ca81a5047e0a0c629856d232e15dc26e906f18a231643ab84630c9643fc07980a10ff21fc20e6c05724a9032e1a083a30196328c0e690cf192d073606585fb047e3f041458ba081970d042c586f90522032c92a92b706fe0a2c2058add014e08fa065c6f90b160d04065823f219a102a065c2911f820a2c06541c5973e14845d041bf856231620b2c165006900860108c17038a308c0108c17037e30b43388fc116fe0dfc1f48c24837f19c40df823f0562025461541bf8ce2008460b81cd037e30aa0e6c021039a305a010c001047e19c40f9875309ba008400141f3a20630843388c2b056208fc55e81f30ea230b42b88647240a2c8c1c28241111507ce1118b7f220630841588abd0902308a0e2c23f038a19c40f7c0f500050736338874d0aea071433892a10005071633884dd185619c40dfc295240a2c8a056c3a3015906b6236863d04e5000e38492410005059e02b875881b71b741c1872b055a059c25b80db066e06fc33b81ad03c6071410c84be837f47e425f85210c0506b63ac867706a61bec364416780021a9c0d280db035a1a8c29c860281b71a9c2c986dd07061cac25b8759066e06fc35180db03721f643c590d110aa15c4336872f098219040b38008837f12dc2c981c521f64f4412a81bf10a619dc25f86b5214e050c8e192910aa2153c9eb41c58ade180a0dfc291096d06b695e8603284e19da0d5c483222e1a9a0d3c4af0d1106560d38fbe817f176c1c490a1000202fc02b85d50c4a02e4a4780f1033603a4088889f257e173c03b875509b61adc1fb84528327489c21841818df60ea4192829d214e1f140df87b30e8a0bc4353822717a5011e02382e0819f1364067416789aa1afa0b1c37f070a1402096c6fb0c31048e1b39285278a19c2041c0570246020c29e812d0b3a055e92882910a6504b602b8123010614f409685c30b3a0d7c32f81e308d2164c0c88567053a16741bd839d0df64a448ca886510ce1efc3e482f104be1a2431285330d9649ea096c057055d048e02b865f010614f40ab8567025a170c19285d9024504b602b80830a7a04b4433865f0df64ca49908468825b015c041853d0cbe055c2b3807d025a14cc3e086cb0355055e1a6831927021a2423484ef0626061c2e1412d871213bc2c786fb025a0d3418c90db27021a241b684690cf24c8490b80c910d221ac33f876f0f3e118c2538243095a)) (q (ReplayFast.packedGroup 6 0x1af436180b520290bce2bb91c31e2643fc0bac28105222d9a00fc4dd09a215dc8e1872b02ea044408b87170cd6007c05d80a90602141407780db039b01dc22c809901b317a406c41758e1e1cac26e84d10e2e19ac0ba8091046207340e0417590c602a438784dd0aee470c07780db11ee05d49b180b501bd036e077823101b601dc1f882df0831007e0788205246a007c11881c0832315dc8e18191077e293a026c59100990bb61768cb10c962d62136d0ff0ccd092e2bb849a847709b411d824b1c9909b672c826d2055036e06d90491cba090c81841f9a04e09747244109821212ec0fc8b6485e30bc412a82351ca50bc6730825d209d0bbe1778e4704ee3982177c003046a40d2176c6490c8e2d22161c2c31ca608fc72342c38006097481241c985aa40d206dc0db2052092c72540db84da036a0d4c28103522cdc32481c902110ade15b8e1485070b0c06f42319d2a030c07841e583ca1694141823085d3153c2a882e885d7181401f859a85d3462c28842d584ee08fc82740a381460b542cf40218df61b741c1802085cb14e415042dd88d2049c32f42db9cbe090c826427180fa064401a807d253a294c26985730eae12ec9508a82845708ac1db82710dd10b5e1b1921285ab028c33483230ad50b463768482858f03ac80042c59cca09dc72642bd9c9209dc73142b784ee384215ad44d07490abe04d82ae81b7395c11d8e5c80eb036c03a42b189ba18c2157c48508d90ab68ce8516846308c479e41cba46a072c07742a78ec219120b6ce0f02da3b4a00cc01902f205ac1f08e00854b15a487242a1853e2bc4150829315310a869028642853f190c14f920515310a7e321829f0ea60a44564429fa442190a14ed2930bad0a6e88b85268513180c88b84cc83b7076c7a4823f1e790a0e13b82291e7508c60e38f5283cb3d1413b8f6683b7095413b8f3883b341bc2a884951e4613e20e0c1c1048e08fc81841c1a052071c82441939f5208fc7d141858b2a0fac1b780aa8307076410c412980ba024e0c28577033e0d9443180e701520fac094408b86da0d8c0c9405d812201741a585d504de022c14884fa80bb024402e826f04c219ea02ec05d069a02fc2628057010e02440c18371012619ac36588a31195024e262805701261b2c0ed81c100ae19ac36581c7047e0794204913120bd0796201904883833e941008fe480bb1754048827d06a20a0c043808d030606140a4826104de19ec0e083710a2e08c413f861106d60d8c02e883b03c90a0e07087ae84fb071413dc501050a12da001c43b000509de21c800284e712b4001426f8a6e000a136c437000509ae220800284cb14b400142618a56000a12fc51f00050976217800284ab10b4001424b8856000a123c4270005090e21280028483108c001423f8842000a11dc41f000508d62218002845310fc00142278c46000a10cc4d3248904ae095846a842313dc280420d872a113a101c57105b507fe1c8822883e7057c29a41b1822206c20f7c4550811078e307843483bb019c10641db8bd20da20eac57710c6011485f41cda46a523407941c78866000a0b4c37f0ec2190c23d84cc814705a4051415182a2035c0f882d4838b0a4414586b48387122c35141bf84ee0b9455140a78eba1d6434680a6836b163c241418187521bec85393690301008601085450a961cc40c08852834b02ec01a4191806a02ec7894165846a0772014c29f24ee125c28a8467005105660428eb30d81055614582971785051e0369379061a055209ec78304fd0406a2a813c81fb03f40808136827b000c3148413058904de0c48164813b121c236809d01d104ae0bc816b1c0d048e30f80028243080c07940238046007406f410d80ae1d441e840f383b6118400140eb8802000a06dc0db0d1103661b483fd017603c2065cfbd072d02d626e80910f36081406b80b521e238ec027944b0d7902d635591430131029e3958082814b000c1fd913704f5028e2ac831f0b05026622f81c7000502562b48fb680f301ec8a14073800201cc04c80a480e7028c11d83bb01b23f04012807d10ae124c0528079012a06d42ad854f00b20e44953849b06ee4c44423807b00e603bc35684db04c2000a051c4931f82028a052c23b04ca215c09084931f8202d47e08493014a03647e0849302be029c0e1802500fa091c0b4808307460eec0da857f10ae048406586c50a461862065c0cb0bc215f4954829d10a6429c3e2874905de19b41ff40cb82560ad42c240b58b06167c2ac824b0ac902960ac856a812b124c06c88571f82009403e80570eb208ec1ab81bd0e1214643cd8e7100063bac217906080f30a8403c408588b6131c0014061858a000a01fc3e50005009e2a0800280430ea42c640038006440c01f8003250a4a7462d805917b21b740108ac5047e134c6288c530cd648440758f58804300fc001861b2509000e01f8003047e0004010806118b2313c62892051f82137404a8b2b17160f642324003800600fc6288003004e00fc0308c59004243f49028b2b1716313c0528c550b2a02141ec8c5a814b00fc20286f918b64e8404a8ac4804f00fc0018c4f0042018462c8c5108c63f0456283af0b26064426e857718a615b48dc80a518a9000e0308021240a000c5a2800115b6322c01383b1007a4b0c5d283d31951009e0308021215e) (ReplayFast.packedGroup 6 0x1d343ee8e8100c61e743409173022201848e382e304fe458406983e1032a510a069c061238e034a088c0870cc5043695280c98076015c3358e930eb100ee01d8057037619aa052c23b021900ee0528349007619aa052d1ff0286076201dc57520dd000626e84d509b600041378644800312ac26d811109aa1374064868d0106067c00080730076149c2d984828077137426d8111007609bc27d403b800201cc26e868d0192020c25584db022213540cf92a924e60672000c0a50002137434680c9010612ac26d811109aa067c01d92a910a6429c93881aa8193137405284db257a07da01dc51d0a4e14c435a83af0075029626e805709aa04440648015014a053c09d81c50ae2058c28085ab022a0532064c4dd09aa044426d84ab0d1a020c064805b028e1402064c4ab09b6044426a84dd0d1a020c0cf814b006a0684148851d09f614c42b8803f00e603240b5419f8996067c29d41a185221374088868d0106224427d414b89ba0444346814b00e6029404181630342084429d84910a61068626e814b00e60294088868d0106058c0bf84d509b612ac0cf819d0922051e2cd82eb0ae2051a0cec4dd09aa136c255829f033a16fa0cfc6190ce606762b7803f028d05fe02d84cb0922120a0a5c4dd00ae135408884db09561a340a78015027615c40bf864d2552214c42d90a70ffa0a2401f814a82ff084429386b50a6206e413a416b89f6097c2fe414f8a6616741438688829749b425c828700b504ee260851d050e166a064c13b0296193429386b508c619e42d780c501922974298414b82c61ccc42d87fd24da12e402d82870a4d051e954864d0919029601e811109ba015c26a84db0eb202940a382eb0522147401f84fa828f136c26a914b0d66044426e8057207e052c14881470b39052e27d814b09fe410a0a3c2910c9a166a052c03d09ba015c3ac814f0222135426d80a501ca0524061805d028e143c1cd414f89ba136c0fb40a58eb2029203fc1510fc2142403f4147a0263ffc12090048223044426e84db0baa07da088c4db09ba07dc26e80bf00ae1d6408840a5814a471c11041118c4a04420a2c3af074616aa092cfd10b6900ee231803a8223137405f805709aa136c92880750222471c02182210bd65292088c4db014a1acc3568111226e35c412b411182220a2c08a411d8a521cca08ac05b0cf212da07fc0f1016603bc0c481cd0601021671d808481f703ec070c0ff0ed502a6054814f0449034636d82a0804b4284148853a802b009430d8015004a165c2bb81b110c6067c05980a903a20f2200ac025002a00d420e8115023a178c28382cb000e051c07784d904c901be1bd83830b39005601a8001002a00942cb8577033a038487f8f0910c61e3c1b180d1046e011407884d909ba01bc8fc8265000d01be01a834f03e601ba070c0250aee049407091a9247605fc0cf4125804a02cc00082e7069e01cc00a8577033a00d40f98125257e09e2092c001006a00940f9834f00e600542bb819d24762b6413c406f8eae3e7410a8e3e804b005401280730389009600a800100e609ea00ad205072a18b48e180b90572153c2268775281e01bc012807d077247e40fa8015008a014c3f380f10d66136c1a3806080df113403982b900ae00040a2828b024901b603686ad25e901b6037806d02d6136c26c81a10c2a07ea0d0c0e7089601bc036816b0122136c26c84cf006a080c03e80251ebe41fc0d9817302f63b248069125233e0f1c17481a08407090c04884cf006a136426d808f00da039c03e80250366082c0b98ec501f244947bf877882d7112c0ad406f889605ac0ad861500de136c26c81fba6ea07ec01e81b282d7056c04884cf006a080c7af816b1dfd080e101824384163ca2101c16b04163bc20e4cec30b6e039c8908edc836705d41b9810282eb0a8c03e415b85aa072412a90248223410482e82431cd9043616d903282131a4c82e823f2081041e013803481b7036c12e80032055036e72c823f1c9902860508e4304ba4082050c003047e393a00fc5a50c0d001e2bb91c3003e1a3406d8093220200040508007020e2d4c5a68a9b16ce3f5c10140078aee150c8e18361000e04342f686650b92480a049c0930aee470c59981078526007a06dc4d3253a440c00f80d98d1a46ba049c297003f024c06c801f244606cc14087210aee470c59993a318e1007e00f80d9012614e463883d7177d024e00f815f077a036c1a181090cd6044438b810701262efc03982a103720d64799410781b604242bb91c302b60a1c0838853214e193a088c01f0a723372084c5770496007c06c84dd23860444143810901ae03bc0448026822314e45ad41098a722efa06dc1b301b1021636083f10109036666d80938a72007e0c8801f012633a466d856f09a20b8487d8853214e19ac37085772386333c7f78827257a31ec3ab8ca702124b1a049d29d0322007c2bb91c309a2336c5ab8c7b21fe02a47c981110a0a0c045b282871792035c07784d904dd007e268801f05e602cc17980a9017613742bb91c301b205d404980ef05be06cc06d42df90fa116206dcc0f0cd6337436f80da82eb137417a80bb0152024c26e8577238603bc042815900ee0fc420c874d05bd024e2bb91c3012614148c681111f2605d217ac09108ad036626e80d905e602ec71d823107fa))) (q (q (ReplayFast.packedGroup 6 0xa0405d859b018210142eb401b808a0e3c020800f0002005402b8f7f07961d6417b81cf0172202c9c3859b0672008c0ef819b00360ff405782cd026501160228389007a010400080150172202c0cd820d281e037a022c041001e167c00780f680830004056402981763a22007c3bd0002005402b83a300de1d6400786c10d8619b43208029079601040528853214e42d40da874880830dfc1d183c321a21f642a280dc80530ef402b87590002003c0128041009a00a2020c3bd005900a600086c301de0214078400f877a003c014802d804a06ec02b81108053000405680250376015c3ac80f1016607a4365866b1cde08547ea400f8082003c00a80e1037214bc2f9400f877a015c3ac80250002017c020800f0cda1a943048045037200d48be857b01761c3c0358569010200b40144045877a01bc1bf83a3002a120c2c7874910ca21547c182a0801f0ef402b8759001e017c0208015004a000435f8641014a214c853805d008200041de80570eb21afc32080a510a6429c0dc9321006a1bcc02c80bb0e1e03c402282ac814b0ef4037837f0e6645a42b78069037218ea034c01501a101061de83cb00de0dfc1d18001002a01041e180c50fae42ac1ea90cf0541017e1de8025000200dc0a1809101fd003e1de80250002100c007804d806e050c07f400f88060ef400083cb021a103c222804d077a0f2c02b8759004a38fc1ac80f1093602a40cc800e809b0ef4037837f004a0e8c0008015009a01041e180c50fae42ac85383d500bb06ac14881cf0a6101360bc81a501e10106037837f002a010402684830d761a9c33c833f05a101362c9804100de0dfc1d180570eb20f2c1e190d10fae1f643368009214e215435f8641282e15bc144404180de0dfc1d1802500ae0edc15480410b260f2c39483c321a210a43eb866d03e24fe406382330eb20d640e983ed100e05d2020c0250552035a012c0250682017a012c11d014a028c037805f009a0324020805d0d8a00943128673080a14ea02ec62500ba031423f82910bf90176000862501de1e6c076814900ba0a4429380690bfa09cc16340418082013402e80a3000203bc07880bb019a08c4053813a808301340c380570081047602f80a5009a189406bc015052214c2056c0b90baa03c2052c04d014a494413e40a580be0a2c05240a38206017c03e8295009a005405186250a61028e02f807d052a013403780a30c4a149a051c37f00ae42cc4328855265e189403487af07b501a631280bb0a39017e302804d00b601bc2b780150b5619a47f793d110ca15ac42a925102c63e0a026c04d01ee167a026c04d00de0dfc0a5858f00be005402b8291051601a41b981c280bf00d402c80a2809b013402f82910d71028e01a855900de028c2c1863b09120aaa02fc05f00de005402c80ad0b6a19d40dc85bd0c3102b602c806f06fe005424881690b6101a600a853108de14ea02fc14b0b1e0134320806f002a017c42990a7079602b4092404d8c8201340a5806f002a015c32e803501ae017c034848a80bf0dfc6a4805e81af00d4026800100de0dfc00a805f0ae21ccc42f877101ae16d40dc83cb08ed035e1bf80b9072a12440a291c301da066c06b825a80bf005433984910b7d0136037837f0296005402b807d051e0a540e1805f10ca21ac42a879f009a0dcc320811c809b005435c8531009a14ea0a5c05b093e01bc1bf801502fd02b6037814b037214ec0568672829701bc0b18490828f015c33386c7202d051600a85b50b621d84150410f8a764aa433940f78a721812060c0cd006d01be02b801508d20a04277806f01ee14f40dc80c101060b7411e40c180ae0a04277806f002a11a407b853d037209d43448005018103de02b815680df015c00a8469050201bc0dc853d051601d431280c18522146a037c0570ace01bc27782810182020c1af90d48183015c277801508d203dc02b856700de13bc140810f0a7a189428d829500fa000402b8281002a11a43ac86e525b203047ae410f80ae159c037801508d20a040af833506b21ca207bc2750d11032600a8144814b015c03a4081809203da02fc07d2796017a03fcdff02de05b2027c179010205f40b6403b903e095c2f78f80806f032401b92bd02cd00de2ca9279028600dc0c48767007500de064804f0b4a050c09480e50da613e42ae84e9006e141201dc143009e000431880c90b2a49e42d2917300c600ec0c6806106960294087801b002201dc9028123076e06b403f4123844e06fc3438379073209bc0aa410f800244b4381875703da0c9c92b824e8193206c02780010c62013c000807d0246015c01d908703761b2a052c305021d025611a80032071013e05585ad015600ec0a180c900ae025403e80f101de025c00a804f014a17fc03b860d05061b2c164404f9c42013c9198fb7054a086a04ac0c9015603bc078813b009e025209dc0a5041e0562064c0ab007647ac06481bb022304a41cd804081935094055c143015603240c6834b05d246e40b340d384d6091c0e38e40819303241d8812921ed03260b38143030902ae0a180ab02521b4a055c143238e032418b834b03da1254055818901a603cc086c60d0bfd034e01d87590eba196434240c98e0617fa01dc0c90076043433587510192165493c835b021a19ac2ba803b0e72050c92b92b122be) (ReplayFast.packedGroup 6 0x12049c093000902d605a800481af075400240d183060012067c0f50009033606780048193465c00240c789a20012062c219000903061168004817f488400240bd840a001205cd279000902de26b8004816718bc00240afa5820012056c547000902ae11c800481533c2400240a79e260012052d0af0009028e91d8004813b481c002408990c60012042d1a90009020e2ca800480ff1d34002407d8b2e001203ac753000901ce3a8800480df1364002406b89a60012034c5ad000901962d4800480c3169c002405f8b4a001202ec5a30009016e2bb800480b315cc0024057800a0244158403f800a013c0269279025202442d3857500b2071c13b90450782481c00281c7046216b402b803f04c21c7c38c8c710382412c05593ac80b30014118902104520f04811920700a209cc02bc26f18b901461378c66809f001493c81290122013c02890010462071c7fc4051800a13740288ff910a244dc80182171f21014613b86312005013e0029279025202441238255047e013c26e80c30c623ff2027c129012208c47fd404d800a013493c8091009e001404884dd018618c40ed404f8462013c7a3823f1e75013e12381c71e710136201800524f2024402685a704620792026c005238e07248b0402d805a09c2022c18b02520622021c24f24ae1c2a020c639013900ee30e82ef046a1a3c15e4039a40a0012003c007000900b6002803509a64a7488180d8805701cc3434025800a134c07880ef013249e407980770b2a123c8a182d2804300142af85550ab615842d484d9003d003e22e80608013013c004817b00fd00260b6804f1c050016012802d00ae001403a800f00fa005402b800908d2008433f80b709dd00260048021a2060092004c0250042003c03e802b049a00e41c1817700120a9c3394039801e0014015807d0b0a02dc23a402b802a0014007807d0b6216fc1c181b522a10096002800f00fa015c0158025051e01d2012c02b004a0082015c0210012057c00783950172066c8e1855501461324028822a804b01bc00780150b560e54002856b0706164c03e84b722a20bdc2cd40238c26003600d912c800b003400780050205006e038830e801b00841c7800f00ae04fc1b6800d04a6006c166830a801b02e401040058042003c0068005014500361d9800c80430084007829300f900860988009801200d485080228013008400490a1007100260108009001e01f402b802500561b1c33386a1211a1a5c83f402b804a00849288009001e01f402b86a10d9619ac843869721290096004800f00ae008c3128395017208bc05685d509be00ec309845c8047003c0ba8021a20600d40078057004204641ba92ae8043015c0079103006a02fc33386c70cd61b2c85b400d80ae003c09f4009801e015c3aa80090c1e0034010800f03c618c48a29209004601f4146802500560e1c4258fb4804b015c1aa803d00e9008e007807d079a0afc08d8147202e133c34f900a80430024307800f004218ac3f581748043003c081400d801a008401e86250071008600692bd001e00240f1807d00860192006c021004a00241118fb48013003402681e7008a3dfc02080bf080617ac007801500ae04fc1d9863122d61d5422a808901f610340a980230012099c757905d20ea127425c4045801e01342f58025008245ac022404d80860102022d3fb0205010e0078057072a02e4850877a80830034007863108aa010477080570eaa003c03e80430d3e0922021cff104023f3a01cc00f02e900b61118021801e06ba00dc00f02c10036007807d0c62003401684cf004203c41f980bd0d3e01047188201003500b6007807d051a015c01c802d0eaa39aa016c039001e015c3638373001e015c0d3400d801e00b403e8057043a0854104804500720134349869f0d8e0164021800d1f0e095c350916b01c60b048334059801e015c2f5916b0eaa3fca026c039001e3fc47ed8f850d42213c7628171006a02fc1a68f16808b082410a800f0c6201f4267802101e20fcc05e869f1f0a01060078057276900e600780570e164822016c00f00ae1d5401c4021899e03c405e93468037388c1048f84801f003c012868d01060054881801b005a010403485bf004215c4954872d0a62190405c87a90615010600780252206011432280450036003c3468083004a00b4020812700024aa4938886b0f3e0944062880b09f5011629c801a8083440c339810f0ae2504405c86750616096430c402d8036003c01685390c3100b642990a70036005493882e4804300542da80210b61006e007802522061a340418015006a010401685b10b6a0e0c0c08853003500b60078025008202fc881868d0106011442990a7005901160d181b6808302fc16c402d801e00948819321037a04b4066826e803700549088642801f003c7bf8057001e00f403a801b220600b442990a7050a0a6a016c02d036e5044142851c805b0a1428d400f8036003c02b828102c600b44298f830c0900b600780150b56429c85a81150002015c3ac800f002a16ac85390b50cda1afc36085e50c824c8437983af053a00b42cf801b0a020a041db80c702a2016c02080450ad61b748ab88590f8205cc32d404580ae0e4402c81ff03a647240974041a14e42ac2288f5c805b0004020802d01e1010600d800f0a0200542d583af00ae)) (q (ReplayFast.packedGroup 6 0x4af40028015031e06341e880f900ba057403d8098801f09a400e40098032001600f800900e6002c318800f004245ac977802321b6006c26781210e3a02f424780050039006e02d801b0012002c3188021004e0174090808100a9009e000806080470f1406640218016006c31885e90002116200fc60b002a002c082862a8037006c2228449002a0b7c077401d805e011c278401b801618c200cc00101e5005600080ce800f0004067852f000d004e00c80130a5e024a009c00b09b603c40478019002a00d40628263285e111c005803504c601640fe80d923620fbc009829108f9005600583588027288c0eb89f88017000c00a80bd0f3602fc26d801d001602ec05a400b8066006c009800b01fd0076001801980b602da008c07300d1003ea269144800b1c442784003800602cc05d800500060124068400d800201d40344005800203c40018081001a001404c80bb1099003602c8e948007000c3188003000200440794009800201a2001c0030002030403486b128be041c0008033021a00ea001c001003a000c002c00100c2020c0e54003800201a4079801d00e2016402880ca800300040378003216200dc00180050012000c037806b00560fd400781ef05861a4c0144009801e0024037806b00560fd4084905b047e40fa004c003000b002420187e901d1000e00c8037003e01bc035802b07ea003c00480230062017402f8063001a0ccc2e0879d0006001406b400385de1a4c81b80031cc5006601b806f00d600ac1fa800f001200040ad803f03b600b40108027003200240534037801201ac000804e803f01bc035802b07ea003c000801f00a2010c01b800d0d2e00e201bc06b00023e0492b89e2803f01bc00f803700da0bba01bc69d001d007e007869d001e01bc00f4031806e41fa015c00f000243940158031006e0024035803d009e41fa01ec00f0d2e003c00090e5005600c401b85b700de4234167800d00734104120905c806f1a7434990828057000487285b7001e01ac0378051001a00ac318802182b61a4c34e8021047e40da015d14b01860132013c0010055008e004806f0045003e0078009004e014c0444027801e01ac03783f6801f009c00680310012003c0728037000201ac004804f00710036004806f001900e6000806f00d600fc01680a50012076c00c815a806f0214054402780d600c4004806f004e00fc19984110079006687f8018804f000401b40118066009c016400980de002402b80e701060044a46805d01b50046004805d00210026004800100de18c402f801180ae039c03780950589002600480e700ae000403780110c62003a008c2af0b8216e40358e8901ce010404d805701c6000403784c3238e104c03d827f13f6035487682ef008a00e400880348073039c000812b0d26029409a4037805a01bc0134009801200c6000807e805300a411f81f8803301ac00080308013000401b802d00ce00e402b80e701c601bc177800f00123bac8ef85df014604ac34980a5026a0112004c06f00ae039c00791c700d603f4000802d0a1604dc025811f001204dc1668018802318d4008803c806f00e402b80e700d60004037806501fa021c04584eb00de015c073800f0a1600dc0c6863506a1022e037805701ce003c03580fd0abe022c2858137031a18d41e280110bf1022e073806b01fa13aa043c5bb09ce040203fc06f0c61019e037806b00a2019202bc06b00de3a5201cc06f0c0d00c601c803080a3517402886b100fe000400e85ff00724b92028c631020e057c021803f225a104c0638010809f00e41364045856e08d40018f3c8077034c050403182ca06e40d4402983f2000c72a402180621a5c349904e803f09dc34b903a800b020c002401d803e08a400e401f803e091c0e39022803f40b411f9044803b095413b9020803702f404b80ee80230044041800502820634022803f0036104400e804f238e000401b8197007202bc0108057007604f4014801f09ce4394028810a80af00440f0403b81060014027801d0282011401f801b032e0084057803900220fdc0c68077015600dc02886d1060e00ea028c3c506a100ee02791c70042000404186d10c7e00ec091403d807e020c002804f238e00047de912d007200f409c8043044a02cc053808905de06a408b813d05160a5c17e8bce80770bbc05680a505da00ec1f082fe809f08c4079404d85e21a74349905104ba398a01fc0330166003a01ec2bb21fd00ce0028083000e02441304005825202440438033007a44c48e38005080d00f60488033007a018403381290bfe185c15a403d880600ce02680b902520244027803f048e095411f8033046240b404e803c806700fc027804d025200cc1e88091007b0f040284033812202e40618001007e08fc12a804f009a0f043188051014a01cc01e90370d26056c0198666807b03940008129010e1a1c8c1803d273a0b5a028c05101d609bc638832f006e306201fc087011a0244027803f00ae02e4058800100860fe410f820701be3f9c2f885788067495c073808d01ca0004094808707a243741c4803301160dac04f81128163013c05c803f00ae039c048800101ba056c01c80df025202c476e85b70b7217d40ee821f204639fc829824509e6138206fc213043e064a06ec091018500160e48004803f007c00240d98322) (q (ReplayFast.packedGroup 2 0x16002800900020262004c001001201dc07740098012006c3f6801900224af414c834d002a106c20a91430b6e0acc008800900320d3438e92bd002a1c24002800b001d006e00892bd00320a64004834d0e3a0054384807d000a002c0f5807b1dd601e420d85b70566003e1fe80bd004a123c007401980fa) (ReplayFast.packedGroup 1 0x1c0018001005a00d400680c70176004a000c005000200cc07f8002800b000c019800101de02f400b8069000a002c7c98756800b00cc00280010191)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32003 : (runProg 6 (evenMask 217) (s32003,get4 s32003 0) p32003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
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
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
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
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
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
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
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
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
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
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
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
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h60 h63 h64 h72 h78 h80 h88 h103 h106 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s32003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,Z7697,(R u1 Z3 1)⟩,⟨(R u24 (R u20 Z990 20) 24),(R Z4959 u106 106),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1770,(R Z5628 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2587 49),Z6765,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z141,Z4084,Z7838,Z141⟩,⟨(R Z1198 u88 88),Z5042,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1949,Z5745,Z1949,Z1949⟩,⟨(R (R Z2834 u103 103) u127 127),Z7029,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4402,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,Z5419,Z1393,Z1393⟩,⟨(R u44 Z2198 44),Z6016,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3041,Z7384,Z3041,Z3041⟩⟩,⟨⟨Z594,Z4584,Z594,Z594⟩,⟨(R u29 Z1505 29),Z5523,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z6412,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3378,Z7493,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,Z7733,(R u65 Z27 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z4979,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R u44 Z1820 44),Z5663,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6798,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z247,Z4215,Z247,Z247⟩,⟨(R u93 Z1281 93),Z5220,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1996,Z5775,Z1996,Z1996⟩,⟨(R u24 Z2859 24),Z7093,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z512,Z4454,Z512,Z512⟩,⟨(R u20 Z1415 20),Z5441,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z6112 u80 80),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z7409 u80 80),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4627 u103 103),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1556 29),Z5545,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2459 u64 64),Z6525,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3467,Z7523,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R Z7765 u64 64),(R u1 Z45 1)⟩,⟨(R u24 Z1107 24),Z4997,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u44 Z1836 44),(R Z5689 u106 106),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2734,Z6839,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z291 78),Z4247,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1337,Z5253,Z1337,Z1337⟩,⟨(R Z2052 u8 8),Z5807,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R Z2891 u88 88),Z7206,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z547,Z4519,Z547,Z547⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5467,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6216,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3209,(R Z7450 u80 80),Z3209,Z3209⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4675,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u24 Z1623 24),(R Z5567 u106 106),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2511 113),Z6592,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,Z7552,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R Z7796 u64 64),(R u1 Z99 1)⟩,⟨(R u24 Z1151 24),Z5017,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1870 u108 108),Z5720,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2781,Z6869,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z380 72),(R Z4344 u106 106),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1358,(R Z5278 u106 106),Z1358,Z1358⟩,⟨Z2083,(R Z5845 u106 106),Z2083,Z2083⟩,⟨Z2965,Z7310,Z2965,Z2965⟩⟩,⟨⟨Z566,Z4555,Z566,Z566⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5492 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2325 109),(R Z6336 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3317,(R Z7475 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z930 u84 84),Z4926,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5602,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z6676,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3632,Z7588,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,Z7709,(R u1 Z12 1)⟩,⟨(R u24 (R u20 Z995 20) 24),Z4964,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1789,(R Z5636 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6776,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4095 u106 106),(R Z7842 u64 64),(R u72 Z174 72)⟩,⟨(R u24 Z1205 24),Z5049,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1961,Z5756,Z1961,Z1961⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7068 u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z481 u14 14),Z4422,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1400,(R Z5424 u106 106),Z1400,Z1400⟩,⟨Z2229,Z6032,Z2229,Z2229⟩,⟨(R (R Z3048 u124 124) u127 127),Z7390,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4596 u106 106),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),Z5528,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2393 45),Z6432,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3390,Z7498,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z7738,(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),(R Z4983 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z5667,Z1824,Z1824⟩,⟨(R Z2675 u124 124),(R Z6805 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4223 u103 103),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨(R u93 Z1293 93),(R Z5227 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2003,Z5784,Z2003,Z2003⟩,⟨Z2869,Z7139,Z2869,Z2869⟩⟩,⟨⟨Z519,Z4475,Z519,Z519⟩,⟨Z1419,Z5450,Z1419,Z1419⟩,⟨(R u44 Z2249 44),Z6132,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7418 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z747,(R Z4636 u103 103),Z747,Z747⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5551 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6540,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3498,Z7533,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,Z7773,(R u65 Z65 65)⟩,⟨Z1120,Z5003,Z1120,Z1120⟩,⟨Z1850,Z5698,Z1850,Z1850⟩,⟨Z2749,Z6844,Z2749,Z2749⟩⟩,⟨⟨Z320,Z4322,Z320,Z320⟩,⟨Z1345,(R Z5261 u106 106),Z1345,Z1345⟩,⟨(R Z2056 u8 8),(R (R Z5818 u103 103) u106 106),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u113 Z2921 113),Z7278,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,(R Z4527 u106 106),Z554,Z554⟩,⟨Z1442,(R Z5473 u103 103),Z1442,Z1442⟩,⟨(R u45 Z2301 45),Z6276,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7455 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4687,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5573,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6612,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3575,(R Z7556 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,(R Z7807 u64 64),(R u1 Z104 1)⟩,⟨Z1161,Z5024,Z1161,Z1161⟩,⟨(R u109 Z1906 109),(R Z5726 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,Z6876,Z2785,Z2785⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4352,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1370,(R Z5287 u103 103),Z1370,Z1370⟩,⟨(R u109 Z2122 109),Z5858,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2994 u124 124),Z7315,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z571,(R Z4563 u106 106),Z571,Z571⟩,⟨(R u93 Z1488 93),Z5499,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),(R (R Z6348 u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3323,(R Z7479 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z934,(R Z4930 u106 106),Z934,Z934⟩,⟨Z1730,(R Z5610 u106 106),Z1730,Z1730⟩,⟨(R u113 Z2551 113),Z6692,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3639,(R Z7611 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,Z7721,(R u65 Z19 65)⟩,⟨(R u20 Z999 20),Z4969,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1811,Z5643,Z1811,Z1811⟩,⟨(R u113 Z2612 113),(R Z6783 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z185 72),Z4104,(R Z7847 u64 64),(R u72 Z185 72)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5211,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z1971,(R Z5762 u103 103),Z1971,Z1971⟩,⟨Z2843,Z7084,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z486 78),Z4431,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1407,Z5429,Z1407,Z1407⟩,⟨(R Z2236 u108 108),Z6060,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z7400 u80 80),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4603,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5535 u106 106),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2397 45),(R Z6448 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3424,Z7513,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,Z7745,(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),Z4987,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,Z5674,Z1828,Z1828⟩,⟨(R (R Z2679 u84 84) u124 124),Z6813,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u78 Z282 78),Z4231,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1327,Z5236,Z1327,Z1327⟩,⟨Z2033,(R Z5794 u103 103),Z2033,Z2033⟩,⟨Z2877,(R Z7173 u80 80),Z2877,Z2877⟩⟩,⟨⟨Z534,Z4493,Z534,Z534⟩,⟨(R u60 Z1423 60),(R Z5457 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u44 Z2253 44),Z6156,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7440 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4652 u106 106),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),Z5555,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z6560,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3506,Z7537,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,Z7783,(R u65 Z69 65)⟩,⟨Z1140,Z5007,Z1140,Z1140⟩,⟨Z1857,(R Z5709 u103 103),Z1857,Z1857⟩,⟨Z2762,Z6850,Z2762,Z2762⟩⟩,⟨⟨(R u72 Z328 72),Z4328,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1349,Z5268,Z1349,Z1349⟩,⟨Z2070,(R Z5826 u103 103),Z2070,Z2070⟩,⟨(R u113 Z2934 113),(R Z7293 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z558,Z4532,Z558,Z558⟩,⟨(R (R Z1461 u84 84) u124 124),Z5477,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),(R Z6296 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3306,(R (R Z7460 u64 64) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4703,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5587,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6624,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3593,Z7562,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4056,(R Z7811 u64 64),(R u65 Z118 65)⟩,⟨Z1187,(R Z5030 u103 103),Z1187,Z1187⟩,⟨Z1936,(R Z5732 u106 106),Z1936,Z1936⟩,⟨(R u63 Z2796 63),(R Z6883 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4362,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1382,(R Z5294 u106 106),Z1382,Z1382⟩,⟨Z2145,Z5976,Z2145,Z2145⟩,⟨(R (R Z2998 u106 106) u124 124),Z7327,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z576,Z4568,Z576,Z576⟩,⟨(R u93 Z1493 93),Z5511,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z6372,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3339,(R Z7484 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z979,Z4935,Z979,Z979⟩,⟨Z1736,Z5615,Z1736,Z1736⟩,⟨(R u113 Z2555 113),(R Z6708 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3645,(R Z7626 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R Z7729 u64 64),(R u65 Z23 65)⟩,⟨(R u20 Z1003 20),Z4973,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1815,(R Z5656 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2616 113),(R Z6789 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4196,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R Z5215 u106 106),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z1976,(R Z5769 u106 106),Z1976,Z1976⟩,⟨(R u24 Z2850 24),Z7089,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4444 u106 106),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1411,(R Z5436 u106 106),Z1411,Z1411⟩,⟨(R Z2240 u108 108),Z6088,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z7405 u80 80),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u78 Z715 78),Z4615,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5540,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2421 109),Z6512,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3462,Z7518,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3816,(R Z7758 u64 64),(R u1 Z41 1)⟩,⟨(R u24 Z1096 24),Z4993,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u44 Z1832 44),(R Z5682 u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2713 113),Z6829,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z4236,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1331,Z5242,Z1331,Z1331⟩,⟨Z2041,(R Z5800 u106 106),Z2041,Z2041⟩,⟨Z2887,(R Z7199 u80 80),Z2887,Z2887⟩⟩,⟨⟨Z542,Z4498,Z542,Z542⟩,⟨(R u20 Z1427 20),Z5462,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6184,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3197,(R Z7444 u80 80),Z3197,Z3197⟩⟩,⟨⟨Z783,(R Z4666 u106 106),Z783,Z783⟩,⟨(R u93 Z1591 93),(R Z5561 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z6572,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3550,Z7542,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,Z7789,(R u1 Z89 1)⟩,⟨(R Z1145 u88 88),(R Z5013 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1866 u108 108),Z5713,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2774,(R Z6855 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u72 Z334 72),Z4336,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1354,Z5272,Z1354,Z1354⟩,⟨(R u72 Z2074 72),(R Z5838 u106 106),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u60 Z2947 60),(R Z7303 u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z562,Z4539,Z562,Z562⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5486 u103 103),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),(R Z6320 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7465 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z900,Z4922,Z900,Z900⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5598,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z6664,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3615,Z7582,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4074,Z7833,(R u65 Z128 65)⟩,⟨Z1194,(R Z5036 u106 106),Z1194,Z1194⟩,⟨Z1945,Z5738,Z1945,Z1945⟩,⟨(R u63 Z2807 63),Z6951,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4374,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z5303,Z1388,Z1388⟩,⟨Z2156,Z5996,Z2156,Z2156⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7348,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u44 Z583 44),Z4574,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1500,Z5516,Z1500,Z1500⟩,⟨(R u109 Z2363 109),Z6392,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3372,(R (R Z7488 u64 64) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z984 u84 84),Z4955,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1761,Z5623,Z1761,Z1761⟩,⟨Z2575,Z6742,Z2575,Z2575⟩,⟨Z3671,Z7688,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,Z7699,(R u1 Z4 1)⟩,⟨(R u20 Z992 20),Z4960,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1786,(R Z5632 u106 106),Z1786,Z1786⟩,⟨(R u49 Z2589 49),Z6768,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u20 Z161 20),Z4087,(R Z7839 u64 64),(R u20 Z161 20)⟩,⟨(R Z1199 u88 88),Z5043,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1950,Z5748,Z1950,Z1950⟩,⟨(R Z2835 u127 127),Z7039,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z455 u77 77),Z4403,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1394,Z5420,Z1394,Z1394⟩,⟨(R u44 Z2199 44),Z6020,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3045,Z7385,Z3045,Z3045⟩⟩,⟨⟨Z599,(R Z4591 u103 103),Z599,Z599⟩,⟨(R u29 Z1507 29),(R Z5524 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2384 45),Z6416,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3382,Z7495,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,Z7735,(R u65 Z28 65)⟩,⟨(R u20 Z1009 20),Z4980,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1821,(R Z5664 u103 103),Z1821,Z1821⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6801,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4216,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u93 Z1286 93),Z5224,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1998,Z5777,Z1998,Z1998⟩,⟨(R Z2861 u64 64),(R Z7094 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z513,Z4462,Z513,Z513⟩,⟨Z1416,Z5444,Z1416,Z1416⟩,⟨(R u44 Z2246 44),Z6116,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7410 u64 64) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4628 u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5546,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2469,Z6528,Z2469,Z2469⟩,⟨Z3469,Z7525,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R Z7767 u64 64),(R u65 Z62 65)⟩,⟨(R u24 Z1108 24),Z4998,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u44 Z1838 44),Z5693,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2742,Z6840,Z2742,Z2742⟩⟩,⟨⟨(R u78 Z293 78),Z4248,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1341,Z5254,Z1341,Z1341⟩,⟨(R Z2053 u8 8),Z5809,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2892 u88 88),Z7207,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z548,Z4520,Z548,Z548⟩,⟨(R u60 Z1432 60),Z5468,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u44 Z2264 44),Z6220,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7451 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4676,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1629 u64 64),(R Z5568 u106 106),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2512 113),Z6596,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3568,Z7553,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,Z7803,(R u1 Z100 1)⟩,⟨(R u24 Z1154 24),Z5019,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z1873 45),Z5721,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2782,Z6870,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z383 72),Z4346,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1359,Z5280,Z1359,Z1359⟩,⟨(R u45 Z2084 45),(R Z5848 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2979,Z7311,Z2979,Z2979⟩⟩,⟨⟨Z567,Z4556,Z567,Z567⟩,⟨(R u93 Z1484 93),Z5494,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6340 u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3318,(R Z7476 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z931 u84 84),Z4927,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5603,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z6680,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3633,Z7589,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R Z7711 u64 64),(R u1 Z13 1)⟩,⟨(R u24 (R u20 Z996 20) 24),Z4966,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1791,Z5638,Z1791,Z1791⟩,⟨(R u113 Z2603 113),(R Z6779 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z176,(R Z4096 u106 106),Z7844,Z176⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5052,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1962,Z5757,Z1962,Z1962⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7074 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z482 u14 14),Z4424,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1401,Z5425,Z1401,Z1401⟩,⟨Z2230,Z6036,Z2230,Z2230⟩,⟨(R Z3049 u124 124),Z7393,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4599,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5532,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6436,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3413,Z7499,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R Z7740 u64 64),(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),(R Z4984 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,Z5668,Z1825,Z1825⟩,⟨(R (R Z2676 u84 84) u124 124),Z6807,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4224 u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1304,(R Z5228 u106 106),Z1304,Z1304⟩,⟨Z2030,(R (R Z5789 u103 103) u106 106),Z2030,Z2030⟩,⟨Z2871,Z7159,Z2871,Z2871⟩⟩,⟨⟨Z522,Z4476,Z522,Z522⟩,⟨(R u60 Z1420 60),Z5454,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6136,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3158,(R Z7421 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z748,(R Z4643 u103 103),Z748,Z748⟩,⟨(R u29 Z1567 29),(R Z5552 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2485 u80 80),Z6548,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3501,Z7534,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,Z7774,(R u65 Z66 65)⟩,⟨Z1128,(R Z5004 u103 103),Z1128,Z1128⟩,⟨Z1851,Z5700,Z1851,Z1851⟩,⟨Z2750,Z6845,Z2750,Z2750⟩⟩,⟨⟨(R Z321 u8 8),Z4324,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1346,Z5263,Z1346,Z1346⟩,⟨Z2067,(R (R Z5819 u103 103) u106 106),Z2067,Z2067⟩,⟨(R u113 Z2927 113),Z7284,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z555,(R Z4528 u106 106),Z555,Z555⟩,⟨Z1445,(R Z5474 u106 106),Z1445,Z1445⟩,⟨(R u45 Z2305 45),Z6280,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7456 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4688,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u88 88),Z5577,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2516 113),Z6613,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3578,Z7558,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,Z7808,(R u65 Z115 65)⟩,⟨Z1167,Z5025,Z1167,Z1167⟩,⟨(R u109 Z1917 109),(R Z5727 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2786,(R Z6877 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4354,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1376,(R Z5288 u103 103),Z1376,Z1376⟩,⟨(R Z2133 u106 106),Z5864,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7316,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u44 Z572 44),(R Z4564 u106 106),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1489 93),Z5501,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),Z6352,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3325,(R Z7480 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z936,Z4931,Z936,Z936⟩,⟨Z1733,Z5611,Z1733,Z1733⟩,⟨(R u113 Z2552 113),Z6696,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3641,Z7620,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R Z7722 u64 64),(R u65 Z20 65)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z4970,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R Z1812 u103 103),Z5645,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),(R Z6784 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4105,(R Z7848 u64 64),(R Z191 u84 84)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5212,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z1972,(R Z5763 u103 103),Z1972,Z1972⟩,⟨(R u24 Z2844 24),Z7085,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z488,Z4434,Z488,Z488⟩,⟨Z1408,Z5432,Z1408,Z1408⟩,⟨(R Z2237 u108 108),Z6064,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 Z3056 60),(R Z7401 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4604,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1533 93),Z5536,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6496,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3425,Z7514,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R Z7747 u64 64),(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),Z4989,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1829 44),Z5675,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6814,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z4232,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1328,Z5237,Z1328,Z1328⟩,⟨Z2035,(R Z5796 u106 106),Z2035,Z2035⟩,⟨Z2878,(R Z7188 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z536,Z4494,Z536,Z536⟩,⟨(R u20 Z1424 20),Z5458,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6160,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7441 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4655 u106 106),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),Z5557,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2495 49),Z6564,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3512,(R Z7538 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,Z7784,(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),Z5008,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1860,(R Z5710 u106 106),Z1860,Z1860⟩,⟨Z2764,Z6851,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z329 72),Z4330,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1350,(R Z5269 u103 103),Z1350,Z1350⟩,⟨(R u72 Z2071 72),(R Z5828 u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2939 113),(R Z7296 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z559,Z4535,Z559,Z559⟩,⟨(R Z1462 u124 124),(R Z5482 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2315 109),(R Z6300 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3310,(R Z7462 u80 80),Z3310,Z3310⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4704,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5588,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R Z6628 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3596,Z7564,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4062,Z7813,(R u65 Z125 65)⟩,⟨Z1190,(R Z5031 u103 103),Z1190,Z1190⟩,⟨Z1937,(R Z5733 u106 106),Z1937,Z1937⟩,⟨Z2797,(R Z6938 u80 80),Z2797,Z2797⟩⟩,⟨⟨Z406,Z4363,Z406,Z406⟩,⟨Z1383,(R Z5296 u106 106),Z1383,Z1383⟩,⟨(R u44 Z2150 44),Z5980,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2999,Z7330,Z2999,Z2999⟩⟩,⟨⟨(R u44 Z578 44),Z4570,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1495 93),Z5512,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z6380,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3351,(R (R Z7485 u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z980,Z4952,Z980,Z980⟩,⟨Z1737,(R Z5618 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2556 113),(R Z6712 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3647,(R Z7629 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,Z7730,(R u65 Z24 65)⟩,⟨(R u20 Z1005 20),Z4974,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1817 u103 103),Z5657,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),(R Z6791 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4198,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,Z5216,Z1254,Z1254⟩,⟨Z1983,(R Z5770 u106 106),Z1983,Z1983⟩,⟨Z2852,Z7090,Z2852,Z2852⟩⟩,⟨⟨Z499,Z4450,Z499,Z499⟩,⟨Z1412,Z5437,Z1412,Z1412⟩,⟨Z2241,Z6092,Z2241,Z2241⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7406 u80 80),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4616,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1553,Z5542,Z1553,Z1553⟩,⟨(R (R Z2433 u103 103) u127 127),Z6516,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3463,Z7520,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,Z7759,(R u1 Z42 1)⟩,⟨(R u24 Z1098 24),(R Z4994 u103 103),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u44 Z1833 44),(R Z5683 u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2714 113),Z6830,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4239,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1332,Z5243,Z1332,Z1332⟩,⟨Z2042,Z5802,Z2042,Z2042⟩,⟨(R Z2888 u88 88),(R Z7200 u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z543,Z4506,Z543,Z543⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5464,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6200,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3206,(R Z7445 u80 80),Z3206,Z3206⟩⟩,⟨⟨Z784,(R Z4667 u106 106),Z784,Z784⟩,⟨(R u93 Z1593 93),(R Z5562 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z6580,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3555,Z7543,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R Z7790 u64 64),(R u1 Z90 1)⟩,⟨(R Z1147 u88 88),(R Z5014 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1867,Z5715,Z1867,Z1867⟩,⟨Z2775,Z6857,Z2775,Z2775⟩⟩,⟨⟨Z340,(R Z4339 u103 103),Z340,Z340⟩,⟨Z1355,Z5273,Z1355,Z1355⟩,⟨(R u72 Z2075 72),(R Z5839 u106 106),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u60 Z2958 60),(R Z7305 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z563,Z4546,Z563,Z563⟩,⟨(R u29 Z1471 29),(R Z5488 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2320 109),(R Z6328 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3314 u127 127),(R Z7466 u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z901,Z4923,Z901,Z901⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5599,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z6668,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3618,Z7583,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4078,Z7834,(R u65 Z129 65)⟩,⟨(R Z1195 u88 88),(R Z5037 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1946,Z5739,Z1946,Z1946⟩,⟨Z2810,Z6956,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z440 65),Z4378,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,Z5305,Z1390,Z1390⟩,⟨Z2161,Z6000,Z2161,Z2161⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7351,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u44 Z584 44),Z4575,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u29 Z1501 29),Z5517,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6396,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3373,Z7490,Z3373,Z3373⟩⟩,⟨⟨(R Z985 u84 84),Z4956,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1762 u106 106),(R (R Z5625 u103 103) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2578 49),Z6748,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3672,Z7689,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R Z7704 u64 64),(R u1 Z5 1)⟩,⟨(R u20 Z993 20),Z4961,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1787,(R Z5633 u106 106),Z1787,Z1787⟩,⟨(R u49 Z2590 49),Z6774,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z163 u8 8),Z4088,Z7840,(R Z163 u8 8)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5045,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z1954,(R Z5753 u103 103),Z1954,Z1954⟩,⟨(R Z2836 u103 103),Z7054,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z459,Z4404,Z459,Z459⟩,⟨Z1395,Z5421,Z1395,Z1395⟩,⟨Z2209,Z6024,Z2209,Z2209⟩,⟨(R (R Z3046 u124 124) u127 127),Z7388,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z605,(R Z4592 u103 103),Z605,Z605⟩,⟨(R u29 Z1509 29),(R Z5525 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6420,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3385,Z7496,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,Z7736,(R u65 Z29 65)⟩,⟨(R u20 Z1013 20),Z4981,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1822,(R Z5665 u106 106),Z1822,Z1822⟩,⟨Z2660,Z6803,Z2660,Z2660⟩⟩,⟨⟨(R Z270 u8 8),Z4219,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1287 93),Z5225,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1999,Z5779,Z1999,Z1999⟩,⟨Z2867,Z7101,Z2867,Z2867⟩⟩,⟨⟨Z517,Z4464,Z517,Z517⟩,⟨(R u60 Z1417 60),(R Z5447 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u44 Z2247 44),Z6120,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7415 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z724,(R Z4631 u103 103),Z724,Z724⟩,⟨(R u29 Z1564 29),Z5547,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2475,(R Z6532 u64 64),Z2475,Z2475⟩,⟨Z3472,Z7528,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,Z7770,(R u65 Z63 65)⟩,⟨(R u24 Z1111 24),Z5000,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1847,Z5694,Z1847,Z1847⟩,⟨Z2744,Z6842,Z2744,Z2744⟩⟩,⟨⟨Z300,Z4314,Z300,Z300⟩,⟨Z1343,Z5258,Z1343,Z1343⟩,⟨(R Z2054 u8 8),Z5812,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u49 Z2895 49),Z7222,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z550,(R Z4523 u103 103),Z550,Z550⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5469,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2297 45),(R Z6232 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7452 u64 64) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z802 u8 8),Z4677,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1639,(R Z5570 u106 106),Z1639,Z1639⟩,⟨(R u113 Z2513 113),(R Z6600 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3572,Z7554,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,Z7804,(R u1 Z101 1)⟩,⟨(R u24 Z1155 24),(R Z5021 u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z1880 45),Z5723,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2783,(R Z6873 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z386 72),Z4350,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1360,Z5281,Z1360,Z1360⟩,⟨Z2107,Z5853,Z2107,Z2107⟩,⟨Z2990,Z7312,Z2990,Z2990⟩⟩,⟨⟨(R u44 Z569 44),(R Z4559 u103 103),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1485 93),Z5495,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R Z6344 u80 80),Z2329,Z2329⟩,⟨Z3319,(R Z7477 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z932 u84 84),Z4928,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1723,Z5604,Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z6684,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3635,Z7594,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,Z7718,(R u1 Z15 1)⟩,⟨(R u20 Z997 20),Z4967,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1799,Z5639,Z1799,Z1799⟩,⟨(R u113 Z2604 113),(R Z6780 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z178 72),Z4100,(R Z7845 u64 64),(R u72 Z178 72)⟩,⟨(R u24 (R u20 Z1208 20) 24),Z5208,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z1963,Z5759,Z1963,Z1963⟩,⟨Z2840,(R Z7080 u80 80),Z2840,Z2840⟩⟩,⟨⟨Z483,Z4426,Z483,Z483⟩,⟨Z1404,Z5426,Z1404,Z1404⟩,⟨Z2232,Z6048,Z2232,Z2232⟩,⟨(R (R Z3050 u124 124) u127 127),Z7395,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4600,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1530 93),Z5533,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),Z6440,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3417,(R Z7500 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,Z7742,(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),Z4985,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1826 44),Z5670,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2677 u84 84),Z6810,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4227 u106 106),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1307,Z5230,Z1307,Z1307⟩,⟨Z2031,(R Z5791 u103 103),Z2031,Z2031⟩,⟨Z2872,Z7165,Z2872,Z2872⟩⟩,⟨⟨Z531,(R Z4487 u106 106),Z531,Z531⟩,⟨(R u20 Z1421 20),Z5455,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u44 Z2251 44),Z6140,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7422 u64 64) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z750,(R Z4644 u103 103),Z750,Z750⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5553,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6552,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3503,Z7535,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R Z7775 u64 64),(R u65 Z67 65)⟩,⟨Z1131,(R Z5005 u106 106),Z1131,Z1131⟩,⟨Z1854,Z5703,Z1854,Z1854⟩,⟨Z2754,(R Z6847 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z323 u8 8),Z4326,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1347,Z5264,Z1347,Z1347⟩,⟨Z2068,(R Z5823 u103 103),Z2068,Z2068⟩,⟨(R u113 Z2928 113),Z7285,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z556,Z4530,Z556,Z556⟩,⟨Z1451,Z5475,Z1451,Z1451⟩,⟨(R (R u45 Z2312 45) u61 61),Z6284,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3304,(R Z7457 u80 80),Z3304,Z3304⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4694,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),Z5579,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),Z6616,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3589,Z7559,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,Z7809,(R u65 Z116 65)⟩,⟨Z1174,Z5027,Z1174,Z1174⟩,⟨(R Z1920 u103 103),(R Z5728 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,(R Z6880 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4355,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1380,(R Z5292 u106 106),Z1380,Z1380⟩,⟨(R u44 Z2138 44),Z5956,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7317,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u44 Z574 44),Z4566,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1490 93),Z5504,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6364,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3333,(R Z7481 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u20 Z941 20),Z4932,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1734,Z5612,Z1734,Z1734⟩,⟨(R u113 Z2553 113),(R Z6700 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3642,(R Z7622 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7725,(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R Z4971 u103 103),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R Z1813 u103 103),Z5648,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),(R Z6787 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4115,(R Z7850 u64 64),(R u1 Z195 1)⟩,⟨(R u24 Z1216 24),Z5213,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1973,(R Z5764 u103 103),Z1973,Z1973⟩,⟨Z2846,Z7086,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z491 78),(R Z4442 u106 106),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1409,Z5433,Z1409,Z1409⟩,⟨(R Z2238 u108 108),Z6072,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z7402 u80 80),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4607,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5537,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2409 109),Z6500,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3427,Z7516,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,Z7754,(R u1 Z39 1)⟩,⟨Z1091,Z4991,Z1091,Z1091⟩,⟨Z1830,Z5676,Z1830,Z1830⟩,⟨(R u49 Z2682 49),Z6815,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z285 72),Z4234,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1329,(R Z5239 u103 103),Z1329,Z1329⟩,⟨Z2036,(R Z5797 u106 106),Z2036,Z2036⟩,⟨Z2880,(R Z7192 u80 80),Z2880,Z2880⟩⟩,⟨⟨Z537,Z4495,Z537,Z537⟩,⟨Z1425,Z5459,Z1425,Z1425⟩,⟨(R u44 Z2255 44),Z6164,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3183 u61 61),(R Z7442 u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4656 u106 106),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5559 u103 103) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),(R Z6565 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3531,Z7540,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R Z7786 u64 64),(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),Z5010,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1863,Z5711,Z1863,Z1863⟩,⟨Z2771,Z6852,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z331 72),Z4331,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1352,(R Z5270 u106 106),Z1352,Z1352⟩,⟨(R u72 Z2072 72),(R Z5830 u103 103),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2942,(R Z7298 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z560,Z4536,Z560,Z560⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5483 u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2316 109),(R Z6312 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7463 u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z883,Z4715,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5593,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6656,Z2522,Z2522⟩,⟨Z3613,(R Z7565 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4064,(R Z7814 u64 64),(R u65 Z126 65)⟩,⟨Z1192,(R Z5032 u103 103),Z1192,Z1192⟩,⟨Z1940,(R Z5734 u106 106),Z1940,Z1940⟩,⟨(R u63 Z2801 63),(R Z6944 u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4364,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1384,Z5298,Z1384,Z1384⟩,⟨(R u44 Z2151 44),Z5988,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7343,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z579,Z4571,Z579,Z579⟩,⟨(R u93 Z1497 93),(R Z5514 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),Z6384,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3352,(R Z7486 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z981,Z4953,Z981,Z981⟩,⟨(R Z1759 u106 106),Z5620,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2557 113),Z6734,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3649,Z7630,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R Z7731 u64 64),(R u65 Z25 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z4975,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1818,Z5658,Z1818,Z1818⟩,⟨Z2628,(R (R Z6792 u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),Z4210,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),Z5217,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1984,(R Z5772 u106 106),Z1984,Z1984⟩,⟨(R u24 Z2853 24),Z7091,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u78 Z502 78),Z4451,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1413,Z5438,Z1413,Z1413⟩,⟨(R u44 Z2243 44),Z6096,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u60 Z3067 60),(R Z7407 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z4623 u103 103) u106 106),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1554 29),(R Z5543 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6520,Z2435,Z2435⟩,⟨Z3464,(R Z7521 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,Z7761,(R u1 Z43 1)⟩,⟨(R u24 Z1099 24),(R Z4995 u106 106),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1834,(R Z5687 u106 106),Z1834,Z1834⟩,⟨(R u113 Z2719 113),Z6833,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4240,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1333,Z5248,Z1333,Z1333⟩,⟨Z2044,Z5803,Z2044,Z2044⟩,⟨(R Z2889 u88 88),(R (R Z7201 u64 64) u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z544,Z4515,Z544,Z544⟩,⟨(R u60 Z1429 60),(R Z5465 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u44 Z2260 44),Z6204,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3207,(R Z7447 u80 80),Z3207,Z3207⟩⟩,⟨⟨Z787,(R Z4668 u106 106),Z787,Z787⟩,⟨Z1606,(R Z5564 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6584,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3563,Z7544,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R Z7793 u64 64),(R u1 Z91 1)⟩,⟨Z1148,Z5015,Z1148,Z1148⟩,⟨(R Z1868 u108 108),(R Z5718 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2776,Z6860,Z2776,Z2776⟩⟩,⟨⟨Z343,(R Z4340 u103 103),Z343,Z343⟩,⟨Z1356,Z5275,Z1356,Z1356⟩,⟨(R u72 Z2076 72),(R Z5841 u106 106),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u60 Z2959 60),Z7307,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z564,Z4547,Z564,Z564⟩,⟨(R u29 Z1473 29),(R Z5489 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R Z6332 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7467 u64 64) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z908,Z4924,Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5600 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6672 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3619,Z7586,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4080,Z7835,(R u65 Z130 65)⟩,⟨(R Z1196 u88 88),(R Z5038 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1947,Z5741,Z1947,Z1947⟩,⟨Z2817,(R Z6991 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z441 65),Z4384,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1391,Z5308,Z1391,Z1391⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,⟨(R u60 Z3009 60),Z7364,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u44 Z585 44),Z4576,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1502 29),Z5521,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6400 u64 64),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3375,Z7491,Z3375,Z3375⟩⟩,⟨⟨(R Z986 u84 84),Z4957,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1763 u106 106),(R Z5626 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2579 49),(R Z6749 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3675,Z7691,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,Z7706,(R u1 Z8 1)⟩,⟨(R u24 (R u20 Z994 20) 24),Z4962,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1788,(R Z5634 u106 106),Z1788,Z1788⟩,⟨(R u49 Z2591 49),Z6775,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z172 72),(R Z4092 u103 103),(R Z7841 u64 64),(R u72 Z172 72)⟩,⟨(R u24 Z1203 24),Z5047,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1960,(R Z5754 u106 106),Z1960,Z1960⟩,⟨(R (R Z2837 u103 103) u127 127),Z7066,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z475,Z4414,Z475,Z475⟩,⟨Z1396,Z5422,Z1396,Z1396⟩,⟨Z2215,(R Z6028 u64 64),Z2215,Z2215⟩,⟨(R (R Z3047 u124 124) u127 127),Z7389,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4595 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),Z5527,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z6428,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3386,Z7497,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,Z7737,(R u65 Z30 65)⟩,⟨Z1042,Z4982,Z1042,Z1042⟩,⟨(R u44 Z1823 44),Z5666,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2666,Z6804,Z2666,Z2666⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4220,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u93 Z1292 93),Z5226,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2001,Z5781,Z2001,Z2001⟩,⟨Z2868,(R Z7106 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z518,Z4470,Z518,Z518⟩,⟨(R u20 Z1418 20),Z5449,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6128,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7417 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z729,(R Z4632 u103 103),Z729,Z729⟩,⟨(R u29 Z1565 29),Z5549,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6536,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3495,Z7531,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3831,Z7771,(R u65 Z64 65)⟩,⟨Z1114,Z5002,Z1114,Z1114⟩,⟨Z1848,Z5696,Z1848,Z1848⟩,⟨Z2748,Z6843,Z2748,Z2748⟩⟩,⟨⟨Z315,Z4318,Z315,Z315⟩,⟨Z1344,Z5259,Z1344,Z1344⟩,⟨(R Z2055 u8 8),(R (R Z5817 u103 103) u106 106),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u49 Z2907 49),Z7259,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z551,(R Z4526 u106 106),Z551,Z551⟩,⟨Z1440,Z5471,Z1440,Z1440⟩,⟨(R u45 Z2299 45),Z6260,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7453 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4679,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1645,Z5572,Z1645,Z1645⟩,⟨(R u113 Z2514 113),Z6608,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3574,Z7555,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3883,Z7805,(R u1 Z103 1)⟩,⟨(R u24 Z1158 24),(R Z5022 u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z1905 109),(R (R Z5725 u103 103) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2784,Z6874,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z392 72),Z4351,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1363,Z5283,Z1363,Z1363⟩,⟨(R u109 Z2121 109),Z5855,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2993 u106 106) u124 124),Z7314,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z570,(R Z4560 u103 103),Z570,Z570⟩,⟨(R u93 Z1486 93),Z5497,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),(R (R Z6345 u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3320,(R (R Z7478 u64 64) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z933 u84 84),(R Z4929 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1729,Z5606,Z1729,Z1729⟩,⟨(R u113 Z2550 113),(R Z6688 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3637,Z7599,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3699,Z7720,(R u1 Z18 1)⟩,⟨(R u20 Z998 20),Z4968,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1800,Z5641,Z1800,Z1800⟩,⟨(R u113 Z2605 113),(R Z6782 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z180 72),Z4103,Z7846,(R u72 Z180 72)⟩,⟨(R u24 Z1210 24),Z5209,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1969,(R (R Z5761 u103 103) u106 106),Z1969,Z1969⟩,⟨Z2841,Z7082,Z2841,Z2841⟩⟩,⟨⟨(R Z485 u14 14),Z4428,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1406,Z5427,Z1406,Z1406⟩,⟨Z2235,Z6052,Z2235,Z2235⟩,⟨(R u60 Z3054 60),(R Z7398 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4602,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),(R Z5534 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6444,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3422,Z7512,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3767,Z7743,Z35⟩,⟨(R u93 Z1077 93),Z4986,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1827 44),(R Z5672 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6812,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4228 u106 106),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1311,Z5231,Z1311,Z1311⟩,⟨Z2032,(R Z5792 u103 103),Z2032,Z2032⟩,⟨Z2874,(R Z7169 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z533,Z4492,Z533,Z533⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5456 u103 103),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6148,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7439 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4651 u106 106),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5554,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6556,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3505,Z7536,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z7782,(R u65 Z68 65)⟩,⟨Z1138,Z5006,Z1138,Z1138⟩,⟨Z1856,Z5708,Z1856,Z1856⟩,⟨Z2757,Z6848,Z2757,Z2757⟩⟩,⟨⟨(R Z325 u8 8),Z4327,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1348,Z5266,Z1348,Z1348⟩,⟨(R u72 Z2069 72),(R Z5824 u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u113 Z2933 113),(R Z7291 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,Z4531,Z557,Z557⟩,⟨(R Z1460 u84 84),Z5476,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2313 109),(R Z6292 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3305,(R Z7459 u80 80),Z3305,Z3305⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4696,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5582,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z6620,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3591,(R Z7560 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3946 u106 106),Z7810,(R u65 Z117 65)⟩,⟨Z1186,(R (R Z5029 u103 103) u106 106),Z1186,Z1186⟩,⟨Z1924,(R Z5730 u103 103),Z1924,Z1924⟩,⟨(R u63 Z2795 63),(R Z6882 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4356,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1381,(R Z5293 u106 106),Z1381,Z1381⟩,⟨Z2144,Z5960,Z2144,Z2144⟩,⟨(R Z2997 u106 106),Z7318,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u44 Z575 44),Z4567,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1492 93),Z5510,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),Z6368,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3335,(R (R Z7482 u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z962,Z4933,Z962,Z962⟩,⟨Z1735,Z5613,Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z6704,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3644,Z7625,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R Z7726 u64 64),(R u65 Z22 65)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R Z4972 u106 106),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R Z1814 u103 103),Z5653,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),(R Z6788 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4194,(R Z7852 u64 64),(R u65 Z221 65)⟩,⟨(R u24 (R u20 Z1219 20) 24),(R Z5214 u103 103),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z1974,(R Z5768 u106 106),Z1974,Z1974⟩,⟨(R u24 Z2847 24),Z7087,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4443 u106 106),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1410,Z5434,Z1410,Z1410⟩,⟨(R Z2239 u108 108),Z6080,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 Z3061 60),(R Z7403 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u78 Z714 78),Z4608,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1535 93),Z5538,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),Z6504,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3460,Z7517,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,Z7755,(R u1 Z40 1)⟩,⟨Z1095,Z4992,Z1095,Z1095⟩,⟨Z1831,(R (R Z5680 u103 103) u106 106),Z1831,Z1831⟩,⟨(R u113 Z2708 113),(R Z6817 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4235,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1330,(R Z5240 u106 106),Z1330,Z1330⟩,⟨Z2038,(R Z5798 u106 106),Z2038,Z2038⟩,⟨Z2883,(R Z7196 u80 80),Z2883,Z2883⟩⟩,⟨⟨Z539,Z4496,Z539,Z539⟩,⟨(R u60 Z1426 60),Z5460,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z6168 u64 64),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3195,(R (R Z7443 u64 64) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R Z776 u77 77),(R Z4659 u106 106),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1590 93),(R Z5560 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R Z6568 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3540,Z7541,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z7787,Z88⟩,⟨(R Z1144 u88 88),Z5012,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1865 u108 108),Z5712,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2773,Z6853,Z2773,Z2773⟩⟩,⟨⟨(R u72 Z332 72),Z4332,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1353,Z5271,Z1353,Z1353⟩,⟨Z2073,(R Z5833 u103 103),Z2073,Z2073⟩,⟨Z2946,(R Z7301 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z561,Z4538,Z561,Z561⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5484 u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2318 109),(R Z6316 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7464 u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u20 Z894 20),Z4716,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5594,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z6660,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3614,(R Z7566 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4066,(R Z7816 u64 64),(R u65 Z127 65)⟩,⟨Z1193,(R Z5034 u103 103),Z1193,Z1193⟩,⟨Z1943,(R Z5736 u106 106),Z1943,Z1943⟩,⟨(R u63 Z2804 63),Z6950,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4370,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1385,Z5299,Z1385,Z1385⟩,⟨(R u44 Z2152 44),Z5992,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u60 Z3002 60),Z7345,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u44 Z580 44),Z4572,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5515,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6388,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3359,(R (R Z7487 u64 64) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z983 u84 84),Z4954,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1760 u106 106),Z5621,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2558 113),Z6735,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3651,(R Z7631 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R Z7732 u64 64),(R u65 Z26 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z4977,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1819,Z5659,Z1819,Z1819⟩,⟨(R u60 Z2645 60),Z6795,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z244 u77 77),Z4212,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1278,Z5218,Z1278,Z1278⟩,⟨Z1987,Z5774,Z1987,Z1987⟩,⟨(R u24 Z2856 24),Z7092,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z509 u106 106),Z4452,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1414,Z5439,Z1414,Z1414⟩,⟨(R u44 Z2244 44),(R Z6100 u64 64),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z7408 u80 80),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z4624 u103 103) u106 106),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1555 29),(R Z5544 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u44 Z2453 44),Z6524,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3465,Z7522,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R Z7762 u64 64),(R u1 Z44 1)⟩,⟨Z1102,Z4996,Z1102,Z1102⟩,⟨(R u44 Z1835 44),(R Z5688 u106 106),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2720 113),(R Z6838 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z290 78),Z4246,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1335,(R Z5250 u103 103),Z1335,Z1335⟩,⟨Z2051,Z5805,Z2051,Z2051⟩,⟨(R Z2890 u88 88),Z7204,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z545,Z4516,Z545,Z545⟩,⟨(R u20 Z1430 20),(R Z5466 u106 106),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6212,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3208,(R Z7449 u80 80),Z3208,Z3208⟩⟩,⟨⟨Z796,Z4674,Z796,Z796⟩,⟨(R u24 Z1614 24),(R Z5566 u106 106),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u113 Z2510 113),Z6588,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3564,(R Z7545 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R Z7795 u64 64),(R u1 Z92 1)⟩,⟨(R u24 Z1149 24),Z5016,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1869 u108 108),Z5719,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2780,(R Z6862 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R Z352 u103 103),(R Z4342 u106 106),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1357,(R Z5277 u103 103),Z1357,Z1357⟩,⟨(R Z2077 u103 103),(R Z5843 u106 106),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u60 Z2962 60),Z7309,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z565,Z4548,Z565,Z565⟩,⟨(R u29 Z1477 29),(R Z5490 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R Z6333 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3316 u124 124),(R Z7474 u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z927,Z4925,Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z6673,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3620,(R Z7587 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,Z4083,(R Z7836 u64 64),Z139⟩,⟨(R Z1197 u88 88),(R Z5040 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1948,Z5743,Z1948,Z1948⟩,⟨Z2820,Z7003,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z446 65),(R Z4391 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,Z5418,Z1392,Z1392⟩,⟨(R u44 Z2197 44),Z6012,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3018 63),Z7383,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z593,Z4583,Z593,Z593⟩,⟨(R u29 Z1504 29),Z5522,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,Z6408,Z2382,Z2382⟩,⟨Z3376,Z7492,Z3376,Z3376⟩⟩,⟨⟨Z988,(R Z4958 u103 103),Z988,Z988⟩,⟨Z1765,(R Z5627 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R Z6764 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3677,(R Z7696 u64 64),Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32003 ok32003)
