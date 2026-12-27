import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s28392 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195235) (lf 286725) (lf 286725)) (node (lf 10551960965571011592206) (lf 5829873772398985314328) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 5704818693) (lf 9371954901322555981888) (lf 5704818693) (lf 5704818693)) (node (lf 15638257831) (lf 81373255860236) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187435657) (lf 810737553325326360) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745468587) (lf 86871887822876) (lf 11745468587) (lf 11745468587)) (node (lf 1495254454881517580) (lf 1130534357884059662) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1153052362330144944) (lf 7674728322658879438870) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 26939175854089) (lf 11677319203) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751783085) (lf 7379508364282998194206) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134423) (lf 1130504673351368752) (lf 14430134423) (lf 14430134423)) (node (lf 25502253116) (lf 1153012775078117412) (lf 25502253116) (lf 25502253116))) (node (node (lf 117110136283269) (lf 5756068777307456864272) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466523) (lf 9371756733043346669614) (lf 1466523) (lf 1466523)) (node (lf 2089183) (lf 7674512142180183867400) (lf 2089183) (lf 2089183)) (lf 3326245))) (node (node (node (lf 1335435) (lf 3277173) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 7379409281792660979736) (lf 1466531) (lf 1466531)) (node (lf 15503909063) (lf 738675560167014408) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 1153035863212032012) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140957189) (lf 878296495806578716) (lf 1140957189) (lf 1140957189)) (node (lf 95119232770189) (lf 95667980976156) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074081079438) (lf 11812429872) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7852679253) (lf 129753513033766) (lf 7852679253) (lf 7852679253))) (node (node (lf 97316511015049) (lf 1008905279020367907) (lf 97316511015049) (lf 97316511015049)) (node (lf 1089970077883973778) (lf 7822320294045380313118) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14430052505) (lf 1130517868027969592) (lf 14430052505) (lf 14430052505)) (node (lf 141304358772929) (lf 8707691956389057855526) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 87421443301511) (lf 7379400270195359711248) (lf 87421443301511) (lf 87421443301511)) (node (lf 499741) (lf 7896161322331974303790) (lf 499741) (lf 499741)) (node (lf 843843) (lf 6125057697579801018376) (lf 843843) (lf 843843)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 6912532487) (lf 7379481339386699038744) (lf 6912532487) (lf 6912532487)) (node (lf 12101424440460528091144) (lf 1130534357481406472) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1958123) (lf 8781587005880947834894) (lf 1958123) (lf 1958123))) (node (node (lf 774704907278172292) (lf 774706001822973982) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026184060971) (lf 123155772080156) (lf 61026184060971) (lf 61026184060971)) (node (lf 15101206673) (lf 15973179502) (lf 15101206673) (lf 15101206673)) (node (lf 16577880279) (lf 129754720993336) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422740499) (lf 15033172035) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424759972) (lf 9371729710346070769708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 1130517868967493702) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 8560181059691454447664) (lf 3514795) (lf 3514795))) (node (node (lf 1261038683667218452) (lf 7822194185559232315408) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953575583) (lf 7822320306140008218676) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 8560081958509419560968) (lf 1990851) (lf 1990851)) (lf 3293511))) (node (node (node (lf 10134610055) (lf 10939924496) (lf 10134610055) (lf 10134610055)) (node (lf 7046750217) (lf 139648178307096) (lf 7046750217) (lf 7046750217)) (node (lf 1663051) (lf 882790748511567884) (lf 1663051) (lf 1663051)) (node (lf 16040927441) (lf 1153055654958497812) (lf 16040927441) (lf 16040927441))) (node (node (lf 9731956871) (lf 1008913529518686238) (lf 9731956871) (lf 9731956871)) (node (lf 7010555477762724118670) (lf 94568603549726) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1531270608053633044) (lf 828753601303609382) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105589) (lf 135253889826896) (lf 2105589) (lf 2105589))) (node (node (lf 46732801187861) (lf 1008911876090257472) (lf 46732801187861) (lf 46732801187861)) (node (lf 499755) (lf 8265006130714777223212) (lf 499755) (lf 499755)) (node (lf 14832803997) (lf 140754334613612) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 8560181070686570725444) (lf 3293463) (lf 3293463))) (node (node (lf 1286299) (lf 109960827043856) (lf 1286299) (lf 1286299)) (node (lf 1153027620231151800) (lf 123158724870216) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 7674737322161552801800) (lf 15906676901) (lf 15906676901)) (lf 3408215)))) (node (node (node (node (lf 548883) (lf 3342691) (lf 548883) (lf 548883)) (node (lf 855771350710796430) (lf 85772107743256) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 954873085387358340) (lf 9371954905720602493000) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781927) (lf 101164465455116) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803497552822404) (lf 13087473688) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8633859947400709554314) (lf 7895918118056491204636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027415695) (lf 1044920335634071572) (lf 14027415695) (lf 14027415695)) (node (lf 1153051262549885104) (lf 96768029491236) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 44531361882121) (lf 954858784151683107) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953460911) (lf 9371756724247253647390) (lf 12953460911) (lf 12953460911)) (node (lf 14430036119) (lf 1130512369932877872) (lf 14430036119) (lf 14430036119)) (node (lf 1720444884563509310) (lf 8560118002699601379364) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7822230218758660702340) (lf 6641512492847125954576) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056347) (lf 117659421818926) (lf 2056347) (lf 2056347)) (node (lf 193520556818512) (lf 8559964864919107715080) (lf 193520556818512) (lf 193520556818512)) (lf 3375405))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6778429477) (lf 9371657641756916432920) (lf 6778429477) (lf 6778429477)) (node (lf 1646665) (lf 1130500272620437512) (lf 1646665) (lf 1646665)) (node (lf 7315742765) (lf 91268994875406) (lf 7315742765) (lf 7315742765))) (node (node (lf 1946263557) (lf 878300893853155356) (lf 1946263557) (lf 1946263557)) (node (lf 130304007577765) (lf 8264925057125391384604) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 13153894427) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 101166881374256) (lf 7852433461) (lf 7852433461))) (node (node (lf 114908697043081) (lf 12885426211) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412501) (lf 8265096195010743402526) (lf 64324987412501) (lf 64324987412501)) (node (lf 1745097) (lf 1130538758749208632) (lf 1745097) (lf 1745097)) (node (lf 17248821441) (lf 8707908129171172032550) (lf 17248821441) (lf 17248821441))) (node (node (lf 711652314142883974) (lf 6420178585559972954128) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12685058221) (lf 9371909855430677545006) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 1153011673687425032) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 9371729699350954491928) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012103) (lf 140754333794312) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 96766955749396) (lf 16040911023) (lf 16040911023))) (node (node (lf 25839664226315) (lf 810734798842003486) (lf 25839664226315) (lf 25839664226315)) (node (lf 61026049810447) (lf 7896071240443822080028) (lf 61026049810447) (lf 61026049810447)) (node (lf 5839151123) (lf 2097307) (lf 5839151123) (lf 5839151123)) (node (lf 140204310421719) (lf 108864805060676) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14161191059) (lf 17047249022) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 7896017206044386557996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827027) (lf 1130534361642156102) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 8781695110963702595632) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462613) (lf 95667175669776) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325151) (lf 8265096207105371308084) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 1153018270757289992) (lf 7852597349) (lf 7852597349)) (lf 3391821))) (node (node (node (lf 13355901063) (lf 900799095143686160) (lf 13355901063) (lf 13355901063)) (node (lf 3825508361) (lf 8265006119719660945432) (lf 3825508361) (lf 3825508361)) (node (lf 1663115) (lf 1130531059214909452) (lf 1663115) (lf 1663115)) (node (lf 16040730801) (lf 107762206408726) (lf 16040730801) (lf 16040730801))) (node (node (lf 96217938911371) (lf 810742501865848876) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715618958) (lf 7895981169550786134046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443416773) (lf 1130512369261789222) (lf 16443416773) (lf 16443416773)) (node (lf 2007225) (lf 17181769832) (lf 2007225) (lf 2007225))) (node (node (lf 117108257235091) (lf 963880284506996808) (lf 117108257235091) (lf 117108257235091)) (node (lf 516123) (lf 9371846803936382615596) (lf 516123) (lf 516123)) (node (lf 8523620447) (lf 6051162634893771505672) (lf 8523620447) (lf 8523620447)) (node (lf 3522841) (lf 8707800059272789360708) (lf 3522841) (lf 3522841))) (node (node (lf 1286173) (lf 139647641436176) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 123159664394326) (lf 1597507) (lf 1597507)) (node (lf 9003074085041038983332) (lf 8560226073697495678984) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440987)))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (node (lf 8191210140077751713934) (lf 7895909108658213191704) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 9371954913417183887446) (lf 1630279) (lf 1630279)) (node (lf 7047258185) (lf 17181016076) (lf 7047258185) (lf 7047258185))) (node (node (lf 5033287691) (lf 900809545872900120) (lf 5033287691) (lf 5033287691)) (node (lf 59926672416781) (lf 6641602571436743295004) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040845521) (lf 792718756635082774) (lf 16040845521) (lf 16040845521)) (node (lf 7986896979) (lf 129753378816036) (lf 7986896979) (lf 7986896979))) (node (node (lf 10035389073414974177288) (lf 1008913530592428078) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11879686289) (lf 117658348077086) (lf 11879686289) (lf 11879686289)) (node (lf 9076798001593970114710) (lf 1130531061630828592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099733975230) (lf 7231916401692590342182) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 47830433718291) (lf 7822104113566684741648) (lf 47830433718291) (lf 47830433718291)) (node (lf 4362575917) (lf 7822284274044454305838) (lf 4362575917) (lf 4362575917)) (node (lf 23623114832) (lf 101164197019656) (lf 23623114832) (lf 23623114832)) (lf 3359023))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436549) (lf 7084324427007554584600) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874311) (lf 1130511267736879112) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726061) (lf 129751902421006) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293049483) (lf 864780749122306076) (lf 95118293049483) (lf 95118293049483)) (node (lf 6936768500368374268044) (lf 7379508363183486566428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750363153) (lf 13288824902) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443416757) (lf 127555160834096) (lf 16443416757) (lf 16443416757))) (node (node (lf 936828446616682632) (lf 14228414548) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987297813) (lf 9371954882630858309662) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843353) (lf 1130517868833275972) (lf 1843353) (lf 1843353)) (node (lf 3219847) (lf 7305739412282139934768) (lf 3219847) (lf 3219847))) (node (node (lf 963857191877664902) (lf 7379409277394614468624) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1564735) (lf 117659824472116) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 7674593206973476683784) (lf 1876131) (lf 1876131)) (lf 3506497))) (node (node (node (lf 4764803079) (lf 109964249595939) (lf 4764803079) (lf 4764803079)) (node (lf 3825524773) (lf 7822230218754297856024) (lf 3825524773) (lf 3825524773)) (node (lf 114912455598217) (lf 16845471756) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718443) (lf 127553281785876) (lf 17114718443) (lf 17114718443))) (node (node (lf 25840603750411) (lf 864780749256523806) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318524510375) (lf 9371846795140289593372) (lf 97318524510375) (lf 97318524510375)) (node (lf 16309215443) (lf 828752501791981604) (lf 16309215443) (lf 16309215443)) (node (lf 2023669) (lf 135253084520516) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 900827140743299136) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 109962706092076) (lf 3825639449) (lf 3825639449)) (node (lf 1728715) (lf 1062963871671484496) (lf 1728715) (lf 1728715)) (node (lf 3375377) (lf 7305793459875714990136) (lf 3375377) (lf 3375377))) (node (node (lf 12416393367) (lf 8264925050528321617936) (lf 12416393367) (lf 12416393367)) (node (lf 11806208975238779568176) (lf 9371954894725486215220) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 8560117987306438590472) (lf 7315693637) (lf 7315693637)) (lf 3539277))) (node (node (node (lf 1677860873) (lf 1008885487811190800) (lf 1677860873) (lf 1677860873)) (node (lf 7046897713) (lf 9371846792941266337816) (lf 7046897713) (lf 7046897713)) (node (lf 7315480589) (lf 1098963530625744908) (lf 7315480589) (lf 7315480589)) (node (lf 17248919761) (lf 135249997512726) (lf 17248919761) (lf 17248919761))) (node (node (lf 10671480967) (lf 864785690951942188) (lf 10671480967) (lf 10671480967)) (node (lf 26941189365777) (lf 7084333437505344225310) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003002017000365523092) (lf 1130531060959739942) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1908921) (lf 17181802604) (lf 1908921) (lf 1908921))) (node (node (lf 86321931657349) (lf 1008922871206674467) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548459) (lf 8265105209906579554348) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 7674476113383164837896) (lf 8523603999) (lf 8523603999)) (node (lf 3473693) (lf 8560226107782356140102) (lf 3473693) (lf 3473693))) (node (node (lf 1279055281468424204) (lf 9371810759746200797200) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 680003) (lf 7896107289032050409536) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 8707908112678497615880) (lf 7047274535) (lf 7047274535)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 6420178589958019465240) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 1130484879457419272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908937) (lf 6789194529629104635916) (lf 1908937) (lf 1908937))) (node (node (lf 7453250302387237781643) (lf 1008913529116033048) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307651596) (lf 7895981168451274506268) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966907023) (lf 11007123492) (lf 14966907023) (lf 14966907023)) (node (lf 16577880243) (lf 101166210285606) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389090457605734408) (lf 878307492533633076) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11289920812058490978322) (lf 7822284265248361283614) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 14430150809) (lf 140754334122032) (lf 14430150809) (lf 14430150809)) (node (lf 17249067233) (lf 1153018272770555942) (lf 17249067233) (lf 17249067233))) (node (node (lf 10256524826167014998022) (lf 6420169578360718196752) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4094074909) (lf 7822320302841473335342) (lf 4094074909) (lf 4094074909)) (node (lf 17248821469) (lf 127552476479496) (lf 17248821469) (lf 17248821469)) (lf 3309875))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682161262724) (lf 9371720692151699734552) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120437257) (lf 1044920334828765192) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324271) (lf 7674593210272011567118) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95118293049477) (lf 954852741669879836) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 105563585773596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206673) (lf 15570526312) (lf 15101206673) (lf 15101206673)) (node (lf 69826975162455) (lf 107764488110136) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 936845489248239752) (lf 14362001475) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 103916265447589) (lf 7379481350381815316524) (lf 103916265447589) (lf 103916265447589)) (node (lf 778315) (lf 1130533261996294212) (lf 778315) (lf 778315)) (node (lf 3326211) (lf 8781478938181588418608) (lf 3326211) (lf 3326211))) (node (node (lf 31337759301653) (lf 6641602564839673528336) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228243487) (lf 7822284277342989189172) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 6789194527430081380360) (lf 1892515) (lf 1892515)) (lf 3195205))) (node (node (node (lf 9597689991) (lf 878288798419763216) (lf 9597689991) (lf 9597689991)) (node (lf 3288653833) (lf 105563317338136) (lf 3288653833) (lf 3288653833)) (node (lf 14027399305) (lf 792718755963994124) (lf 14027399305) (lf 14027399305)) (node (lf 16040960233) (lf 17181081620) (lf 16040960233) (lf 16040960233))) (node (node (lf 87420906365067) (lf 954870333990141982) (lf 87420906365067) (lf 87420906365067)) (node (lf 96218744414351) (lf 9371909845535072895004) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 1130533259848810532) (lf 1744981) (lf 1744981)) (node (lf 2023657) (lf 135253218738246) (lf 2023657) (lf 2023657))) (node (node (lf 46731190542357) (lf 954870336271843392) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 139649520484396) (lf 12416622745) (lf 12416622745)) (node (lf 1663131) (lf 1130534363923857512) (lf 1663131) (lf 1663131)) (node (lf 3522833) (lf 8560226100085774745656) (lf 3522833) (lf 3522833))) (node (node (lf 12416393353) (lf 7379508356586416799760) (lf 12416393353) (lf 12416393353)) (node (lf 1441187618913452080) (lf 123158187999296) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638241477) (lf 7674728314962298044424) (lf 15638241477) (lf 15638241477)) (lf 3391829))) (node (node (node (lf 79791760533807327459983364) (lf 774702701744513048) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920940896786848202788) (lf 9371909843336049639448) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 7315431437) (lf 1130511268139532302) (lf 7315431437) (lf 7315431437)) (node (lf 17248886961) (lf 7674593214670058078230) (lf 17248886961) (lf 17248886961))) (node (node (lf 1187857) (lf 954857684640227372) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 8264925058224903012382) (lf 4362477613) (lf 4362477613)) (node (lf 12618104422856248672326) (lf 1130537658029604902) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056427) (lf 17181884534) (lf 2056427) (lf 2056427))) (node (node (lf 117110136316053) (lf 1008923970718318627) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564843) (lf 7084360467899201519662) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 6493893499862860808200) (lf 15101321375) (lf 15101321375)) (node (lf 3408159) (lf 1153049061915164752) (lf 3408159) (lf 3408159))) (node (node (lf 990895282651873428) (lf 8265096187314162008080) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1728707) (lf 8265096213702441074752) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 1153049057083326472) (lf 7986798663) (lf 7986798663)) (lf 3490145))))) (node (node (node (node (node (lf 548871) (lf 3228003) (lf 548871) (lf 548871)) (node (lf 10551960982613777399830) (lf 6346382606463792283672) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115941660810297348) (lf 8265096218100487585864) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 90169349013516) (lf 16040911047) (lf 16040911047))) (node (node (lf 684626317392527492) (lf 10200834072) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611234443) (lf 7084261378811794538524) (lf 11611234443) (lf 11611234443)) (node (lf 1495254455284170764) (lf 9932333076) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 1071986469257216176) (lf 8560172038198548529174) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 44531361898505) (lf 13087653934) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318524526737) (lf 7822230222052832739358) (lf 97318524526737) (lf 97318524526737)) (node (lf 14967038151) (lf 882802294390292528) (lf 14967038151) (lf 14967038151)) (node (lf 208914994790460) (lf 6789194542823244169252) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 6641530511650192507012) (lf 5829855753602429288464) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056371) (lf 105564793733166) (lf 2056371) (lf 2056371)) (node (lf 1826975) (lf 82472499068936) (lf 1826975) (lf 1826975)) (lf 3326247))) (node (node (node (lf 1597579) (lf 3162487) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 7822131139562495524888) (lf 1351717) (lf 1351717)) (node (lf 14430036103) (lf 747682759421771784) (lf 14430036103) (lf 14430036103)) (node (lf 9224444023324234301610) (lf 1153049057351761932) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957921293) (lf 783715955829489692) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125925) (lf 7084333436405832597532) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978771065159822) (lf 16845766704) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7852679221) (lf 130853024677926) (lf 7852679221) (lf 7852679221))) (node (node (lf 114908697059465) (lf 1008905279020490804) (lf 114908697059465) (lf 114908697059465)) (node (lf 1482805) (lf 7896107270340352737310) (lf 1482805) (lf 1482805)) (node (lf 1761433) (lf 1044936279022436408) (lf 1761433) (lf 1761433)) (node (lf 2105569) (lf 1153022670817132582) (lf 2105569) (lf 2105569))) (node (node (lf 118208171548823) (lf 7822122127965194256400) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559221) (lf 8265096203806836424750) (lf 12953559221) (lf 12953559221)) (node (lf 843811) (lf 6493992579054663139336) (lf 843811) (lf 843811)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 7822203197156533583896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512069) (lf 1130537656016338952) (lf 13490512069) (lf 13490512069)) (node (lf 16040943791) (lf 1153035863346249742) (lf 16040943791) (lf 16040943791))) (node (node (lf 774704907479523460) (lf 878296495940796446) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941189316623) (lf 139648446742556) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 16846274670) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 130854232637496) (lf 17114783975) (lf 17114783975))) (node (node (lf 5570224147) (lf 15033983072) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424759956) (lf 98967589650476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 1044943975603830854) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 8781587024572645507120) (lf 3547567) (lf 3547567))) (node (node (lf 1261038683667218440) (lf 8264916043329066860560) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 17114341567) (lf 8265042163909842763828) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 8707655911099364409352) (lf 1990819) (lf 1990819)) (lf 3342663))) (node (node (node (lf 11208351879) (lf 9664225296) (lf 11208351879) (lf 11208351879)) (node (lf 3825606693) (lf 7379562404179991855128) (lf 3825606693) (lf 3825606693)) (node (lf 876619) (lf 891797947766325260) (lf 876619) (lf 876619)) (node (lf 16040927409) (lf 90170020102166) (lf 16040927409) (lf 16040927409))) (node (node (lf 96217938927759) (lf 1144021518340046878) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715651750) (lf 7084324430306089467934) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531287650685304852) (lf 1130504672680280102) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 17248985273) (lf 17181573200) (lf 17248985273) (lf 17248985273))) (node (node (lf 83418980840614172431630340) (lf 1144021520621748288) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 499739) (lf 9371810775139363586092) (lf 499739) (lf 499739)) (node (lf 123160135106716) (lf 5239505895649074839560) (lf 123160135106716) (lf 123160135106716)) (node (lf 3326231) (lf 8707755023276515573828) (lf 3326231) (lf 3326231))) (node (node (lf 1302683) (lf 116557896908816) (lf 1302683) (lf 1302683)) (node (lf 1153027620231151792) (lf 139651399532616) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547845) (lf 8560181037701221892104) (lf 16443547845) (lf 16443547845)) (lf 3424599)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999886538786652302) (lf 7084252369413516525592) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1026930679425286276) (lf 8265105231896812109908) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 114358605185036) (lf 15503777959) (lf 15503777959))) (node (node (lf 900803498022609030) (lf 864774695634100248) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1417261) (lf 8264852999531353325596) (lf 1417261) (lf 1417261)) (node (lf 14966988999) (lf 1130531059751780372) (lf 14966988999) (lf 14966988999)) (node (lf 7986913395) (lf 101166076067876) (lf 7986913395) (lf 7986913395))) (node (node (lf 44533509398541) (lf 1008901980485435427) (lf 44533509398541) (lf 44533509398541)) (node (lf 11879702673) (lf 105563719991326) (lf 11879702673) (lf 11879702673)) (node (lf 16577650839) (lf 936845489918836784) (lf 16577650839) (lf 16577650839)) (node (lf 1720444884026638398) (lf 1153049058962374692) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7822230220957885309060) (lf 83572547584016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9224227824150015983770) (lf 123156980039726) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818512) (lf 90169080578056) (lf 193520556818512) (lf 193520556818512)) (lf 3391789))) (node (node (node (lf 872488965) (lf 3277175) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 6420241640352802766872) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453701) (lf 828747552714588168) (lf 44535120453701) (lf 44535120453701)) (node (lf 893029) (lf 96766553096206) (lf 893029) (lf 893029))) (node (node (lf 3020136461) (lf 10940022812) (lf 3020136461) (lf 3020136461)) (node (lf 130304812916909) (lf 9371729701549977747484) (lf 130304812916909) (lf 130304812916909)) (node (lf 6510223433) (lf 13154607172) (lf 6510223433) (lf 6510223433)) (node (lf 13724904574675183108148) (lf 107763951239216) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114910844559501) (lf 12885450816) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339638464533) (lf 9371900839435329765406) (lf 31339638464533) (lf 31339638464533)) (node (lf 1745049) (lf 140754334187576) (lf 1745049) (lf 1745049)) (node (lf 3162371) (lf 1153049059096592422) (lf 3162371) (lf 3162371))) (node (node (lf 7895918115861830975622) (lf 6641539514444890226704) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058205) (lf 9371954891426951331886) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 6494001586253917896712) (lf 1892581) (lf 1892581)) (lf 3408193))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 126455045701766) (lf 98966247473176) (lf 126455045701766) (lf 126455045701766)) (node (lf 13490512009) (lf 698136016963354636) (lf 13490512009) (lf 13490512009)) (node (lf 2089199) (lf 101165002326036) (lf 2089199) (lf 2089199))) (node (node (lf 17043571204103) (lf 10940039198) (lf 17043571204103) (lf 17043571204103)) (node (lf 61026049777679) (lf 8265006121918684200988) (lf 61026049777679) (lf 61026049777679)) (node (lf 102158438002440724053245970) (lf 2097403) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140204310323415) (lf 114362363281476) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12013723795) (lf 900825483422728227) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 8264952087519248678956) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 140754334302278) (lf 1827019) (lf 1827019)) (node (lf 3211535) (lf 9003056039848619868208) (lf 3211535) (lf 3211535))) (node (node (lf 10268893333) (lf 7084333429808762830864) (lf 10268893333) (lf 10268893333)) (node (lf 1144019871287591070) (lf 9371900851529957670964) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7047258181) (lf 7231952413996934955016) (lf 7047258181) (lf 7047258181)) (lf 3440973))) (node (node (node (lf 13356032135) (lf 900827137522073616) (lf 13356032135) (lf 13356032135)) (node (lf 7046897701) (lf 9371810764144247308312) (lf 7046897701) (lf 7046897701)) (node (lf 5436432453) (lf 1062934733606715404) (lf 5436432453) (lf 5436432453)) (node (lf 17248919785) (lf 114359276273686) (lf 17248919785) (lf 17248919785))) (node (node (lf 10671480971) (lf 810742495423397932) (lf 10671480971) (lf 10671480971)) (node (lf 1450033) (lf 8264916051025648255006) (lf 1450033) (lf 1450033)) (node (lf 14295802005) (lf 936839992360697894) (lf 14295802005) (lf 14295802005)) (node (lf 2105577) (lf 130857722298476) (lf 2105577) (lf 2105577))) (node (node (lf 99516339626131) (lf 1008916280780783688) (lf 99516339626131) (lf 99516339626131)) (node (lf 11584834534455200006170) (lf 7896161321232462676012) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338079) (lf 6124949611188743929864) (lf 6510338079) (lf 6510338079)) (node (lf 3375389) (lf 1153035866970128452) (lf 3375389) (lf 3375389))) (node (node (lf 10478020865789331144716) (lf 7379562399781945344016) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 565315) (lf 139652339056726) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 8707800026287440527368) (lf 1892455) (lf 1892455)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 8264843990133075312664) (lf 303139) (lf 303139)) (node (lf 12027736550504451858498) (lf 698134917183275016) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1621353597059760200) (lf 6493992581253686394892) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9597722763) (lf 900827138058944536) (lf 9597722763) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 94568469331996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14966988943) (lf 1130511268676403222) (lf 14966988943) (lf 14966988943)) (node (lf 7986896947) (lf 135250937036836) (lf 7986896947) (lf 7986896947))) (node (node (lf 82209907429028706310520840) (lf 1144021519413788718) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 12953460881) (lf 123155906297886) (lf 12953460881) (lf 12953460881)) (node (lf 15101255893) (lf 1062946279485440048) (lf 15101255893) (lf 15101255893)) (node (lf 9445881521099197104318) (lf 7674638259462424887334) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 47830836387863) (lf 9371630615761105649680) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575901) (lf 7896071250339426730030) (lf 4362575901) (lf 4362575901)) (node (lf 15101321425) (lf 107761266884616) (lf 15101321425) (lf 15101321425)) (lf 3408175))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 810742502000967812) (lf 7822194189957278826520) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453641) (lf 1130512367248523272) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676909) (lf 130851414065166) (lf 15906676909) (lf 15906676909))) (node (node (lf 86321394720901) (lf 878307490923020316) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486564) (lf 7896017197248293535772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712329) (lf 16845946950) (lf 1712329) (lf 1712329)) (node (lf 1103514964915290292) (lf 130853695766576) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7674638247921714299016) (lf 14227767363) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93091568025198314593337364) (lf 6641611587432091074604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1646745) (lf 1044942876092203076) (lf 1646745) (lf 1646745)) (node (lf 3227907) (lf 7674674293757002055728) (lf 3227907) (lf 3227907))) (node (node (lf 963857191810515078) (lf 8264852992934283558928) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592303) (lf 123157382692916) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 8560036922513145774088) (lf 1925351) (lf 1925351)) (lf 3522881))) (node (node (node (lf 1543626759) (lf 117660831105059) (lf 1543626759) (lf 1543626759)) (node (lf 2617548809) (lf 7896017195049270280216) (lf 2617548809) (lf 2617548809)) (node (lf 15638012101) (lf 738675560435449868) (lf 15638012101) (lf 15638012101)) (node (lf 17114718439) (lf 129752305074196) (lf 17114718439) (lf 17114718439))) (node (node (lf 25840603750407) (lf 878307491057238046) (lf 25840603750407) (lf 25840603750407)) (node (lf 105015240155303) (lf 8265096193911231774748) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 882795697320525860) (lf 14430134419) (lf 14430134419)) (node (lf 17249001705) (lf 17181474884) (lf 17249001705) (lf 17249001705))) (node (node (lf 46730922074131) (lf 954868679756480547) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362543129) (lf 116559775957036) (lf 4362543129) (lf 4362543129)) (node (lf 2056403) (lf 1071971070926241872) (lf 2056403) (lf 2056403)) (node (lf 3408145) (lf 7674728341350577111096) (lf 3408145) (lf 3408145))) (node (node (lf 101715094446217) (lf 9371729694952907980816) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187619047702584) (lf 109964048269376) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 8707691939896383438856) (lf 7852564549) (lf 7852564549)) (lf 3195219))) (node (node (node (lf 40133852274697) (lf 1008913528579162128) (lf 40133852274697) (lf 40133852274697)) (node (lf 7046832137) (lf 7896161310237346398232) (lf 7046832137) (lf 7046832137)) (node (lf 7315529797) (lf 140747891376140) (lf 7315529797) (lf 7315529797)) (node (lf 17248919729) (lf 17181098006) (lf 17248919729) (lf 17248919729))) (node (node (lf 11745222791) (lf 878307491996762156) (lf 11745222791) (lf 11745222791)) (node (lf 4362477615) (lf 7379481342685233922078) (lf 4362477615) (lf 4362477615)) (node (lf 1761367) (lf 1062940781927301158) (lf 1761367) (lf 1761367)) (node (lf 1153056760913526968) (lf 135255903092846) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 99516339658901) (lf 1008922871206674499) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548443) (lf 9371909854331165917228) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 8559919828922833928200) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 8707800060372300988486) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 7822320286348798918672) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 8265042170506912530496) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 8781695088973470040072) (lf 7986864231) (lf 7986864231)) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 6641539518842936737816) (lf 1351843) (lf 1351843)) (node (lf 14430052551) (lf 1130485978969063432) (lf 14430052551) (lf 14430052551)) (node (lf 7449976939) (lf 7674638245168773726220) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 1144003925751349272) (lf 1155085) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 8264916049926136627228) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040648847) (lf 16845668388) (lf 16040648847) (lf 16040648847)) (node (lf 16309182643) (lf 107763280150566) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724190736521) (lf 900818892459933748) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170899) (lf 7896071241543333707806) (lf 12148170899) (lf 12148170899)) (node (lf 1843415) (lf 882806692436803640) (lf 1843415) (lf 1843415)) (node (lf 17249067201) (lf 7231952430489609371686) (lf 17249067201) (lf 17249067201))) (node (node (lf 10256777027746147745798) (lf 6641530507245635469328) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 499765) (lf 7896107279136445759534) (lf 499765) (lf 499765)) (node (lf 17248821457) (lf 134149546344456) (lf 17248821457) (lf 17248821457)) (lf 3326259))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 6641611576436974796824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 1130531058946473992) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438291503) (lf 6789194530728616263694) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 702640716170477700) (lf 954870333855924252) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8707709976289488437388) (lf 109961632350236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712273) (lf 16846225512) (lf 1712273) (lf 1712273)) (node (lf 1684415537856004198) (lf 108863999754296) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 1543675923) (lf 14362894422) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 7822203208151649861676) (lf 101716973625493) (lf 101716973625493)) (node (lf 680011) (lf 1130537660042870852) (lf 680011) (lf 680011)) (node (lf 3350935) (lf 7305793455477668479024) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301641) (lf 94567664025616) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523341871) (lf 7896071253637961613364) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 7231916385199915925512) (lf 1990891) (lf 1990891)) (lf 3162439))) (node (node (node (lf 10134560903) (lf 878296495001272336) (lf 10134560903) (lf 10134560903)) (node (lf 7046832167) (lf 109961363914776) (lf 7046832167) (lf 7046832167)) (node (lf 128107132035209) (lf 1130500272888872972) (lf 128107132035209) (lf 128107132035209)) (node (lf 17248936173) (lf 7674674278363839266836) (lf 17248936173) (lf 17248936173))) (node (node (lf 96216999387275) (lf 963857187447791646) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971407) (lf 9371954881531346681884) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 140748495478820) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577798329) (lf 17181491270) (lf 16577798329) (lf 16577798329))) (node (node (lf 46732801155093) (lf 963875879145439267) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526425) (lf 7379562415175108132908) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956932425629850) (lf 1130537662458789992) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277077) (lf 8707908139066776682552) (lf 3277077) (lf 3277077))) (node (node (lf 828746454143238280) (lf 7822230214356251344912) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197695665) (lf 139650862661696) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638241445) (lf 8560172030501967134728) (lf 15638241445) (lf 15638241445)) (lf 3424597))) (node (node (node (lf 84122371432583) (lf 774708756306296856) (lf 84122371432583) (lf 84122371432583)) (node (lf 10920940896786848202760) (lf 6346391615862070296604) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1495254455284219972) (lf 1044920335231418382) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 15638077617) (lf 1153018271696814102) (lf 15638077617) (lf 15638077617))) (node (node (lf 9346855575561) (lf 1008900880973979692) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288702993) (lf 9371729702649489375262) (lf 3288702993) (lf 3288702993)) (node (lf 12617996332616565440534) (lf 1130538757541249062) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7852630077) (lf 6494001601647080685604) (lf 7852630077) (lf 7852630077))) (node (node (lf 99516339626117) (lf 1008923970718318659) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564827) (lf 7379508373079091216430) (lf 1564827) (lf 1564827)) (node (lf 1827031) (lf 7674485120582419595272) (lf 1827031) (lf 1827031)) (node (lf 3440927) (lf 1153051262549065832) (lf 3440927) (lf 3440927))) (node (node (lf 990895282651873420) (lf 9371900831738748370960) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 9371900858127027437632) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 78074720927756) (lf 7986798631) (lf 7986798631)) (lf 3514795))))) (node (node (node (node (node (lf 286731) (lf 3260771) (lf 286731) (lf 286731)) (node (lf 10551960982613777399822) (lf 6420169582758764707864) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907571875973) (lf 9371900862525073948744) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 91268860657676) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379382255801213173892) (lf 10939990040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15772000427) (lf 7379409283991684235292) (lf 15772000427) (lf 15772000427)) (node (lf 14027415751) (lf 1130494775867523092) (lf 14027415751) (lf 14027415751)) (node (lf 1153052362329948336) (lf 8560226081394077073430) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 44533509398543) (lf 878307492130979886) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879702701) (lf 7896017198347805163550) (lf 11879702701) (lf 11879702701)) (node (lf 14967038103) (lf 1130511270421233712) (lf 14967038103) (lf 14967038103)) (node (lf 2089087) (lf 8560081973902582349860) (lf 2089087) (lf 2089087))) (node (node (lf 7822122132367603810436) (lf 6346364587667236257808) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1400987) (lf 109962840309806) (lf 1400987) (lf 1400987)) (node (lf 17114587295) (lf 7231799291609604079624) (lf 17114587295) (lf 17114587295)) (lf 3457321))) (node (node (node (lf 1335443) (lf 3211639) (lf 1335443) (lf 1335443)) (node (lf 3557138469) (lf 7895918115857467949080) (lf 3557138469) (lf 3557138469)) (node (lf 15503777927) (lf 1130494775062216712) (lf 15503777927) (lf 15503777927)) (node (lf 1941613) (lf 82472901722126) (lf 1941613) (lf 1941613))) (node (node (lf 1946296333) (lf 878297595318222876) (lf 1946296333) (lf 1946296333)) (node (lf 103915728511141) (lf 7379481341585722294300) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978771065127054) (lf 12349300792) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7852564565) (lf 135251071254566) (lf 7852564565) (lf 7852564565))) (node (node (lf 114910844559503) (lf 1008913530995081268) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339638579221) (lf 9371846796239801221150) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843413) (lf 1130531062167699512) (lf 1843413) (lf 1843413)) (node (lf 2105537) (lf 8781587019075087368230) (lf 2105537) (lf 2105537))) (node (node (lf 118208171532435) (lf 9371648630159615164432) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559213) (lf 9371900848231422787630) (lf 12953559213) (lf 12953559213)) (node (lf 876611) (lf 6789140484234552836104) (lf 876611) (lf 876611)) (lf 3522875))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 95668720124038) (lf 7895990173451506008088) (lf 95668720124038) (lf 95668720124038)) (node (lf 110514274869385) (lf 1130538755527983112) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718439) (lf 82473304375316) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 783715955963707422) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 7379562406379015110684) (lf 61026184060967) (lf 61026184060967)) (node (lf 5704933395) (lf 16510050422) (lf 5704933395) (lf 5704933395)) (node (lf 17114783959) (lf 135252279214136) (lf 17114783959) (lf 17114783959))) (node (node (lf 10134659219) (lf 17046986878) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 7084360466799689891884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056413) (lf 1130531063107223622) (lf 2056413) (lf 2056413)) (node (lf 3178761) (lf 1153035865627951152) (lf 3178761) (lf 3178761))) (node (node (lf 1261038683667202056) (lf 9371720687753653223440) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12819226783) (lf 9371846808334429126708) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 8781442887394336833544) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457353))) (node (node (node (lf 13355835527) (lf 864770297789153296) (lf 13355835527) (lf 13355835527)) (node (lf 3288637449) (lf 7822284261949826400280) (lf 3288637449) (lf 3288637449)) (node (lf 614411) (lf 936833944040112140) (lf 614411) (lf 614411)) (node (lf 17248936145) (lf 96767089967126) (lf 17248936145) (lf 17248936145))) (node (node (lf 10671497359) (lf 783720904101576748) (lf 10671497359) (lf 10671497359)) (node (lf 8781442908838841073806) (lf 7379472335485979164702) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308434414017740820) (lf 882796796832153638) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007273) (lf 129757942218856) (lf 2007273) (lf 2007273))) (node (node (lf 86321931657363) (lf 954873083104755784) (lf 86321931657363) (lf 86321931657363)) (node (lf 516147) (lf 7896107278036934131756) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 1153030369411907652) (lf 3408153) (lf 3408153))) (node (node (lf 1269907) (lf 117657408552976) (lf 1269907) (lf 1269907)) (node (lf 1153027620231119024) (lf 123159530176596) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 8707754990291166740488) (lf 16443547813) (lf 16443547813)) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 999903581552459926) (lf 7379400274593406222360) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670170696942895236) (lf 9371909876321398472788) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 127552744914956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900803498022609028) (lf 864780748853870616) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26941055082509) (lf 9371657643955939688476) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730823) (lf 10403102742) (lf 16040730823) (lf 16040730823)) (node (lf 7852679251) (lf 114360215797796) (lf 7852679251) (lf 7852679251))) (node (node (lf 44533509398537) (lf 1008901984982138926) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751766673) (lf 109961766567966) (lf 106114751766673) (lf 106114751766673)) (node (lf 118211661586583) (lf 1130517867491098672) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099734106334) (lf 1153051257985663012) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1237015) (lf 7084234350616960499728) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 139649654702126) (lf 1548349) (lf 1548349)) (node (lf 23623114846) (lf 91268592222216) (lf 23623114846) (lf 23623114846)) (lf 3457325))) (node (node (node (lf 1409359877) (lf 3309943) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 6641602569237720039448) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 1130504670667014152) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693613) (lf 101164599672846) (lf 7315693613) (lf 7315693613))) (node (node (lf 86321394720907) (lf 10469531676) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812884133) (lf 98966515908636) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436416017) (lf 16845930564) (lf 5436416017) (lf 5436416017)) (node (lf 16443662517) (lf 108863462883376) (lf 16443662517) (lf 16443662517))) (node (node (lf 114910844559497) (lf 13087801408) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325255864357) (lf 8265105202209998159902) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843401) (lf 1130512371275055172) (lf 1843401) (lf 1843401)) (node (lf 3187075) (lf 1153051258119880742) (lf 3187075) (lf 3187075))) (node (node (lf 963857191877664914) (lf 86871082516496) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12684992669) (lf 105565196386356) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 6789149491433807593480) (lf 1990885) (lf 1990885)) (lf 3440961))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (node (lf 1035923583015338118) (lf 7084360455804573614104) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147913) (lf 698139315498287116) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718383) (lf 107762072190996) (lf 17114718383) (lf 17114718383))) (node (node (lf 25839664226311) (lf 10603749406) (lf 25839664226311) (lf 25839664226311)) (node (lf 91276186993368266130636814) (lf 9371810766343270563868) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430150867) (lf 747687708499165220) (lf 14430150867) (lf 14430150867)) (node (lf 1144050111280365782) (lf 127556503011396) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 14161207443) (lf 900825489529700416) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 9371756731943835041836) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 1044949473161969744) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 9076843016143592292400) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462601) (lf 7379481334988652527632) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581121) (lf 8265105214304626065460) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 7305739390291907379208) (lf 7047258149) (lf 7047258149)) (lf 3457357))) (node (node (node (lf 1122313) (lf 954870333050617872) (lf 1122313) (lf 1122313)) (node (lf 7046733833) (lf 7822320290746845429784) (lf 7046733833) (lf 7046733833)) (node (lf 7315529803) (lf 1130533258238197772) (lf 7315529803) (lf 7315529803)) (node (lf 15906709713) (lf 127553416003606) (lf 15906709713) (lf 15906709713))) (node (node (lf 11745222795) (lf 11544059948) (lf 11745222795) (lf 11745222795)) (node (lf 3288719405) (lf 9371720695450234617886) (lf 3288719405) (lf 3288719405)) (node (lf 16443416725) (lf 1130517866820010022) (lf 16443416725) (lf 16443416725)) (node (lf 17248886969) (lf 134156257230956) (lf 17248886969) (lf 17248886969))) (node (node (lf 117108525670547) (lf 1144024264971190307) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564861) (lf 8265096202707324796972) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 6493884492663606050824) (lf 8523604055) (lf 8523604055)) (node (lf 3391773) (lf 8707908145663846449220) (lf 3391773) (lf 3391773))) (node (node (lf 1279038238836817932) (lf 7822284257551779889168) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 581699) (lf 139653010145376) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 8781587002582412951560) (lf 7449944167) (lf 7449944167)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 9371648634557661675544) (lf 319523) (lf 319523)) (node (lf 12027664485213765386246) (lf 1130480481410842632) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908967) (lf 1153011673955860492) (lf 1908967) (lf 1908967))) (node (node (lf 13624254603) (lf 954852741401444376) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 7084324429206577840156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040681671) (lf 1044920335768289302) (lf 16040681671) (lf 16040681671)) (node (lf 16443662547) (lf 17181212708) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389090457605750796) (lf 13087703092) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 864788446912544912) (lf 139648580960286) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150857) (lf 1130533260654116912) (lf 14430150857) (lf 14430150857)) (node (lf 9408965512754617893054) (lf 8560081975002093977638) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 47830836371475) (lf 5829873768000938803216) (lf 47830836371475) (lf 47830836371475)) (node (lf 532541) (lf 8265006131814288850990) (lf 532541) (lf 532541)) (node (lf 17248821471) (lf 108860778528776) (lf 17248821471) (lf 17248821471)) (lf 3195187))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682631049378) (lf 7895981166252251250712) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259986953) (lf 936833943771676680) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307833233580) (lf 135249460641806) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 95117487743109) (lf 900827138327379996) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707655931444491223180) (lf 8264952078723155656732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399313) (lf 13959913552) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 135251742343216) (lf 2023543) (lf 2023543))) (node (node (lf 936845489248256140) (lf 14228676692) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101716973740197) (lf 95669054717996) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008923978503880856) (lf 1130531062973005892) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3260675) (lf 8560118009296671146032) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 9371657637358869921808) (lf 1253401) (lf 1253401)) (node (lf 4362592287) (lf 139650057355316) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 8707610875103090622472) (lf 1990887) (lf 1990887)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 878285499884830736) (lf 4764852231) (lf 4764852231)) (node (lf 7046750245) (lf 8264952076524132401176) (lf 7046750245) (lf 7046750245)) (node (lf 13490495625) (lf 747682759690207244) (lf 13490495625) (lf 13490495625)) (node (lf 16040911023) (lf 134150351650836) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961448974183116652550) (lf 900827138461597726) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524477583) (lf 9371900838335818137628) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309182611) (lf 1044925283906158628) (lf 16309182611) (lf 16309182611)) (node (lf 2105591) (lf 114362497499206) (lf 2105591) (lf 2105591))) (node (node (lf 29139004465171) (lf 954868685058244672) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115288703129) (lf 117659287601196) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 1062977065811017832) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 8560172056890246201400) (lf 3457297) (lf 3457297))) (node (node (lf 10268876937) (lf 98965710602256) (lf 10268876937) (lf 10268876937)) (node (lf 1441187619047702576) (lf 116561118134336) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564517) (lf 1153022668803866632) (lf 7852564517) (lf 7852564517)) (lf 3277139))) (node (node (node (lf 4899086345) (lf 1144021517400522768) (lf 4899086345) (lf 4899086345)) (node (lf 7046897673) (lf 8265096191712208519192) (lf 7046897673) (lf 7046897673)) (node (lf 5436383245) (lf 10403037198) (lf 5436383245) (lf 5436383245)) (node (lf 15906513073) (lf 6789140491931134230550) (lf 15906513073) (lf 15906513073))) (node (node (lf 11745353871) (lf 900827139401121836) (lf 11745353871) (lf 11745353871)) (node (lf 3288719377) (lf 7822203200455068467230) (lf 3288719377) (lf 3288719377)) (node (lf 65426781003799) (lf 1130533259983028262) (lf 65426781003799) (lf 65426781003799)) (node (lf 2089211) (lf 17181818990) (lf 2089211) (lf 2089211))) (node (node (lf 117108525703317) (lf 1008922877850550356) (lf 117108525703317) (lf 117108525703317)) (node (lf 2056381) (lf 9371954890327439704108) (lf 2056381) (lf 2056381)) (node (lf 1843423) (lf 8707493781512778776584) (lf 1843423) (lf 1843423)) (node (lf 3522845) (lf 8707908146763358076998) (lf 3522845) (lf 3522845))) (node (node (lf 846763051944411276) (lf 8265042144118633463824) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630403) (lf 9371846814931498893376) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 9003056017858387312648) (lf 7449927751) (lf 7449927751)) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 86871619387416) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 10402988040) (lf 15503794375) (lf 15503794375)) (node (lf 7449960523) (lf 1153029266142167052) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140957195) (lf 1144021517937393688) (lf 1140957195) (lf 1140957195)) (node (lf 90673421238059478307602444) (lf 9371720694350722990108) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1071978771065159878) (lf 11141341222) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9224480056519836713138) (lf 114360350015526) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 97316511015053) (lf 900827139937992756) (lf 97316511015053) (lf 97316511015053)) (node (lf 16308936883) (lf 8265006123018195828766) (lf 16308936883) (lf 16308936883)) (node (lf 15101255833) (lf 1130511270958104632) (lf 15101255833) (lf 15101255833)) (node (lf 17249067233) (lf 7674674288259443916838) (lf 17249067233) (lf 17249067233))) (node (node (lf 87421443301523) (lf 85771570872336) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094009373) (lf 8265042160611307880494) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942032) (lf 135249057988616) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 95667712540696) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1062934733338279944) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648378493627318318) (lf 7674638246268285353998) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 774698310208405636) (lf 1008892084880957468) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 116558702215196) (lf 1433647) (lf 1433647)) (node (lf 15101206729) (lf 15838961772) (lf 15101206729) (lf 15101206729)) (node (lf 1684411689229664342) (lf 114361557975096) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 3422724115) (lf 15033172003) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025317) (lf 7895990184446622285868) (lf 134702591025317) (lf 134702591025317)) (node (lf 1558297153620230170) (lf 1130538759554515012) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3416479) (lf 8560172052492199690288) (lf 3416479) (lf 3416479))) (node (node (lf 31337759285257) (lf 7084324422609508073488) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341855) (lf 8265006135112823734324) (lf 8523341855) (lf 8523341855)) (node (lf 1925315) (lf 7305703361494888349704) (lf 1925315) (lf 1925315)) (lf 3211591))) (node (node (node (lf 11208302727) (lf 878297594512916496) (lf 11208302727) (lf 11208302727)) (node (lf 3825524745) (lf 117657945423896) (lf 3825524745) (lf 3825524745)) (node (lf 15638012041) (lf 828747552983023628) (lf 15638012041) (lf 15638012041)) (node (lf 16040960177) (lf 1153029266679037972) (lf 16040960177) (lf 16040960177))) (node (node (lf 9731956875) (lf 963877533244899358) (lf 9731956875) (lf 9731956875)) (node (lf 105015105872015) (lf 6420241643651337650206) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135043605) (lf 792724804284579878) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023609) (lf 127557308317776) (lf 2023609) (lf 2023609))) (node (node (lf 29139004465157) (lf 963875884313002048) (lf 29139004465157) (lf 29139004465157)) (node (lf 105565532881048) (lf 7822284272944942678060) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101305045) (lf 140754334580840) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 1153049060304551992) (lf 3211543) (lf 3211543))) (node (node (lf 237595) (lf 9371756716550672252944) (lf 237595) (lf 237595)) (node (lf 869299194305118384) (lf 116561655005256) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443613413) (lf 8707745983091911983112) (lf 16443613413) (lf 16443613413)) (lf 3539285))) (node (node (node (lf 110510650499207) (lf 878296495538143256) (lf 110510650499207) (lf 110510650499207)) (node (lf 3154485291) (lf 6420178592157042720796) (lf 3154485291) (lf 3154485291)) (node (lf 1495239061718728716) (lf 1130533258372415502) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 17248690353) (lf 7674674279463350894614) (lf 17248690353) (lf 17248690353))) (node (node (lf 26939175854093) (lf 1144008874291871788) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416605713) (lf 98966650126366) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104422856248672278) (lf 140748629696550) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 25502318700) (lf 6789149506826970382372) (lf 25502318700) (lf 25502318700))) (node (node (lf 117108525670533) (lf 1008923977362178134) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056383) (lf 7822230230848925761582) (lf 2056383) (lf 2056383)) (node (lf 17114587351) (lf 8559928836122088685576) (lf 17114587351) (lf 17114587351)) (lf 3473695)) (node (node (lf 8117414155484147122316) (lf 9371909838938003128336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5704851525) (lf 8265105220901695832128) (lf 5704851525) (lf 5704851525)) (node (lf 16040927463) (lf 6493893502061884063756) (lf 16040927463) (lf 16040927463)) (lf 3539297))))) (node (node (node (node (node (lf 286739) (lf 3309923) (lf 286739) (lf 286739)) (node (lf 105014031999119) (lf 6641530511643681980440) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026937276696404162) (lf 9371909869724328706120) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781959) (lf 96766418878476) (lf 16577781959) (lf 16577781959))) (node (node (lf 900799099506311300) (lf 10201096216) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452171) (lf 7822131141761518780444) (lf 11745452171) (lf 11745452171)) (node (lf 16040730827) (lf 792718756500865044) (lf 16040730827) (lf 16040730827)) (node (lf 1153052362061512880) (lf 91270471270436) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 26939175837705) (lf 900815587817930787) (lf 26939175837705) (lf 26939175837705)) (node (lf 106114751783057) (lf 8264952079822667284510) (lf 106114751783057) (lf 106114751783057)) (node (lf 16577650887) (lf 891809493645049904) (lf 16577650887) (lf 16577650887)) (node (lf 1720444884563640382) (lf 1153018272636338212) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7822230220957885309074) (lf 6420151563962208682000) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2056363) (lf 116559910174766) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 7674521149379438624776) (lf 1843297) (lf 1843297)) (lf 3195179))) (node (node (node (lf 1597587) (lf 3228023) (lf 1597587) (lf 1597587)) (node (lf 6778363941) (lf 8264852997332330070040) (lf 6778363941) (lf 6778363941)) (node (lf 8486466154191170060422) (lf 792718755695558664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893035) (lf 90169483231246) (lf 893035) (lf 893035))) (node (node (lf 3020038157) (lf 810737553593761820) (lf 3020038157) (lf 3020038157)) (node (lf 97318390243469) (lf 7895990175650529263644) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770662473870) (lf 16845832248) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7852564533) (lf 17181229094) (lf 7852564533) (lf 7852564533))) (node (node (lf 97316510998665) (lf 1144021519816441908) (lf 97316510998665) (lf 97316510998665)) (node (lf 64325255864371) (lf 7896161313535881281566) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101239449) (lf 1130533261190987832) (lf 15101239449) (lf 15101239449)) (node (lf 17248821441) (lf 1153035864956862502) (lf 17248821441) (lf 17248821441))) (node (node (lf 118208171532423) (lf 6346391609265000529936) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559197) (lf 8265105211006091182126) (lf 12953559197) (lf 12953559197)) (node (lf 942147) (lf 8560027915313891016712) (lf 942147) (lf 942147)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 126455515504802) (lf 8264925054926368129048) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912455614601) (lf 140747891343368) (lf 114912455614601) (lf 114912455614601)) (node (lf 1958119) (lf 7674521155976508391444) (lf 1958119) (lf 1958119))) (node (node (lf 17043571204107) (lf 878297595452440606) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026184060943) (lf 7822284264148849655836) (lf 61026184060943) (lf 61026184060943)) (node (lf 7718232147) (lf 16846340214) (lf 7718232147) (lf 7718232147)) (node (lf 16577781975) (lf 17181376568) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 17046683715) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 7822230229749414133804) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 1130533262130511942) (lf 1810587) (lf 1810587)) (node (lf 3227913) (lf 8707908134668730171440) (lf 3227913) (lf 3227913))) (node (node (lf 84122774184073) (lf 6641611572038928285712) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325167) (lf 7896161325630509187124) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 9002803816279254106120) (lf 7315726437) (lf 7315726437)) (lf 3375437))) (node (node (node (lf 11208417415) (lf 878307490117713936) (lf 11208417415) (lf 11208417415)) (node (lf 7046832165) (lf 7896071238244798824472) (lf 7046832165) (lf 7046832165)) (node (lf 1925323) (lf 1044920335097200652) (lf 1925323) (lf 1925323)) (node (lf 17248936113) (lf 101165136543766) (lf 17248936113) (lf 17248936113))) (node (node (lf 11745239183) (lf 878297596391964716) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715651726) (lf 7822194193255813709854) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1531287650685190164) (lf 1130511269750145062) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16443580601) (lf 135255500439656) (lf 16443580601) (lf 16443580601))) (node (node (lf 99516071190675) (lf 954873085252239432) (lf 99516071190675) (lf 99516071190675)) (node (lf 516139) (lf 8265042159511796252716) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 76974940848136) (lf 6510338135) (lf 6510338135)) (node (lf 3424537) (lf 8560226106682844512324) (lf 3424537) (lf 3424537))) (node (node (lf 1269899) (lf 123154966773776) (lf 1269899) (lf 1269899)) (node (lf 1153027620096901296) (lf 139652204838996) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369543845) (lf 1153030365385375752) (lf 15369543845) (lf 15369543845)) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 999903581552459918) (lf 7822122132363240767512) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026937276495052932) (lf 9371954912317672259668) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 135249326424076) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 878307490654584856) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416805) (lf 6420241642551826022428) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027382927) (lf 16845553686) (lf 14027382927) (lf 14027382927)) (node (lf 7852679219) (lf 127554355527716) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035244958226898321416) (lf 1008901980485607470) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12953460909) (lf 116558836432926) (lf 12953460909) (lf 12953460909)) (node (lf 135804116066455) (lf 1044931880975925296) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099734106302) (lf 6789194543922755797030) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 17044108140563) (lf 7379382255796850196496) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362575925) (lf 7379562416274619760686) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818512) (lf 96766150443016) (lf 193520556818512) (lf 193520556818512)) (lf 3506477))) (node (node (node (lf 4630585349) (lf 3342711) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 94568200896536) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 882790748243132424) (lf 40136939708425) (lf 40136939708425)) (node (lf 892973) (lf 114358739402766) (lf 892973) (lf 892973))) (node (node (lf 95117487743115) (lf 13087506460) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 7084360458003596869660) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223377) (lf 13288128539) (lf 6510223377) (lf 6510223377)) (node (lf 16443547829) (lf 114361021104176) (lf 16443547829) (lf 16443547829))) (node (node (lf 792713258540826760) (lf 13423370312) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64325255864341) (lf 9371909846634584522782) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101141145) (lf 936856485035114564) (lf 15101141145) (lf 15101141145)) (node (lf 3195139) (lf 7231952435987167510576) (lf 3195139) (lf 3195139))) (node (node (lf 963853893275631750) (lf 7084261372214724771856) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 864795044384964764) (lf 109963242962996) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1876163) (lf 7231871349203642138632) (lf 1876163) (lf 1876163)) (lf 3473729))) (node (node (node (lf 2617319431) (lf 107212047671312) (lf 2617319431) (lf 2617319431)) (node (lf 3288653861) (lf 7379508360984463310872) (lf 3288653861) (lf 3288653861)) (node (lf 14027399365) (lf 10403020812) (lf 14027399365) (lf 14027399365)) (node (lf 1958063) (lf 114359142055956) (lf 1958063) (lf 1958063))) (node (node (lf 25840603766799) (lf 13087522846) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 7822320292945868685340) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916691) (lf 792723704772952100) (lf 14295916691) (lf 14295916691)) (node (lf 16577896681) (lf 129755526299716) (lf 16577896681) (lf 16577896681))) (node (node (lf 7748434236364146507923) (lf 900825483422752832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 105564659515436) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 1130531063778312272) (lf 1826971) (lf 1826971)) (node (lf 3326223) (lf 1153051258790969392) (lf 3326223) (lf 3326223))) (node (node (lf 10268893321) (lf 7822203192758487072784) (lf 10268893321) (lf 10268893321)) (node (lf 11806208975238779568176) (lf 9371909858729212428340) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852630117) (lf 7674674271766769500168) (lf 7852630117) (lf 7852630117)) (lf 3490125))) (node (node (node (lf 1677795335) (lf 963877532305375248) (lf 1677795335) (lf 1677795335)) (node (lf 3825606665) (lf 7896107267041817853976) (lf 3825606665) (lf 3825606665)) (node (lf 7315480645) (lf 1071941932861472780) (lf 7315480645) (lf 7315480645)) (node (lf 15906709681) (lf 134150485868566) (lf 15906709681) (lf 15906709681))) (node (node (lf 96217938911367) (lf 864785697394393132) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622125) (lf 95668115193886) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704470204565) (lf 1044926383417786406) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105529) (lf 135255768875116) (lf 2105529) (lf 2105529))) (node (node (lf 117110136283283) (lf 1144024269602144328) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548467) (lf 9371900847131911159852) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 7231754255613330292744) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 1153055658179723332) (lf 3440925) (lf 3440925))) (node (node (lf 1279055281468424212) (lf 8265006115321614434320) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 614467) (lf 7822320312737077985344) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1153035862943596552) (lf 7047274567) (lf 7047274567)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3260783) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 6346391613663047041048) (lf 352291) (lf 352291)) (node (lf 12027736542807803314182) (lf 1130481580922486792) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908965) (lf 1153012773467504652) (lf 1908965) (lf 1908965))) (node (node (lf 11476787339) (lf 963853888912646168) (lf 11476787339) (lf 11476787339)) (node (lf 90673421184014633310388236) (lf 7379472334386467536924) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13624729743) (lf 11006148635) (lf 13624729743) (lf 13624729743)) (node (lf 16577880275) (lf 96768163708966) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389090457605750792) (lf 864790088998453300) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1466419) (lf 7379562407478526738462) (lf 1466419) (lf 1466419)) (node (lf 1761493) (lf 140749300785200) (lf 1761493) (lf 1761493)) (node (lf 2105599) (lf 9002803832771928522790) (lf 2105599) (lf 2105599))) (node (node (lf 47830836371463) (lf 6346382602065745772560) (lf 47830836371463) (lf 47830836371463)) (node (lf 4094074925) (lf 9371810776238875213870) (lf 4094074925) (lf 4094074925)) (node (lf 15101305041) (lf 114358336749576) (lf 15101305041) (lf 15101305041)) (lf 3277107))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284114751620) (lf 8264916047727113371672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 1130517864806744072) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 17181032462) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 954848888546943004) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 9371756723147742019612) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1843409) (lf 16846028880) (lf 1843409) (lf 1843409)) (node (lf 69826975260759) (lf 17181311024) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 936845489248256136) (lf 14362632278) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 99517816152213) (lf 7084333445201925619756) (lf 99517816152213) (lf 99517816152213)) (node (lf 778323) (lf 1062957274601717828) (lf 778323) (lf 778323)) (node (lf 3293443) (lf 8707691961886615994416) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 6420241635954756255760) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523358271) (lf 7379562419573154644020) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 1153012773199069192) (lf 1892547) (lf 1892547)) (lf 3178821))) (node (node (node (lf 4764917767) (lf 878287698908119056) (lf 4764917767) (lf 4764917767)) (node (lf 3825606695) (lf 9371756720948718764056) (lf 3825606695) (lf 3825606695)) (node (lf 128106595131529) (lf 1130494775330652172) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718383) (lf 135249863294996) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961448981879698046982) (lf 954849988058832926) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131403519221927) (lf 8265105201110486532124) (lf 131403519221927) (lf 131403519221927)) (node (lf 8929188018558074372242) (lf 1062939682415673380) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249001657) (lf 127556637229126) (lf 17249001657) (lf 17249001657))) (node (node (lf 29139004497941) (lf 954868679756505152) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526453) (lf 123156845821996) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 1130533264412213352) (lf 2056395) (lf 2056395)) (node (lf 3490065) (lf 8560181064089500958776) (lf 3490065) (lf 3490065))) (node (node (lf 12416393365) (lf 7084360451406527102992) (lf 12416393365) (lf 12416393365)) (node (lf 1441187619047669808) (lf 117660629778496) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906709733) (lf 7305793433487435923464) (lf 15906709733) (lf 15906709733)) (lf 3375445))) (node (node (node (lf 4899151881) (lf 734172511369134104) (lf 4899151881) (lf 4899151881)) (node (lf 10920724719606016802824) (lf 9371900836136794882072) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 7315529741) (lf 747682759824424974) (lf 7315529741) (lf 7315529741)) (node (lf 17248886993) (lf 6789149499130388987926) (lf 17248886993) (lf 17248886993))) (node (node (lf 6420178585566483398790) (lf 954857689941966892) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416622097) (lf 7895990176750040891422) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426780905495) (lf 1071947981182058534) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 17181868148) (lf 2056435) (lf 2056435))) (node (node (lf 99516071190661) (lf 1144030866671910996) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564851) (lf 98967723868206) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 78074452492296) (lf 17114603743) (lf 17114603743)) (node (lf 3359007) (lf 8707908152260916215888) (lf 3359007) (lf 3359007))) (node (node (lf 990878240020267148) (lf 9371846788543219826704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663171) (lf 7896161332227578953792) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 9076842994153359736840) (lf 7449927719) (lf 7449927719)) (lf 3473761)))) (node (node (node (node (lf 1204363) (lf 3178869) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 7084261376612771282968) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 16845438984) (lf 13490512007) (lf 13490512007)) (node (lf 16040960235) (lf 8707800028486463782924) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946263563) (lf 878288799225069596) (lf 1946263563) (lf 1946263563)) (node (lf 97318390292621) (lf 6641611578635998052380) (lf 97318390292621) (lf 97318390292621)) (node (lf 999913480043151502) (lf 16845684774) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2007157) (lf 127554489745446) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059469) (lf 954862087988478004) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308920467) (lf 9371810767442782191646) (lf 16308920467) (lf 16308920467)) (node (lf 1761481) (lf 1130512370469748792) (lf 1761481) (lf 1761481)) (node (lf 17249067201) (lf 8560118003799113007142) (lf 17249067201) (lf 17249067201))) (node (node (lf 118207768879251) (lf 7084252365015470014480) (lf 118207768879251) (lf 118207768879251)) (node (lf 499757) (lf 9371846805035894243374) (lf 499757) (lf 499757)) (node (lf 827459) (lf 17180983304) (lf 827459) (lf 827459)) (lf 3522869))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 6912598055) (lf 7084333434206809341976) (lf 6912598055) (lf 6912598055)) (node (lf 12101532530700077023300) (lf 1130533257969762312) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 17114718443) (lf 8560081961807954444302) (lf 17114718443) (lf 17114718443))) (node (node (lf 774704907479523466) (lf 1144021518205829148) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941189349391) (lf 117658213859356) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027399313) (lf 16846258284) (lf 14027399313) (lf 14027399313)) (node (lf 17114783987) (lf 127555697705016) (lf 17114783987) (lf 17114783987))) (node (node (lf 5570207763) (lf 15033720928) (lf 5570207763) (lf 5570207763)) (node (lf 6936804533563976614036) (lf 8264925065921484406828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827037) (lf 140754334285892) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 1153029268558086192) (lf 3449251) (lf 3449251))) (node (node (lf 1261021641035644936) (lf 7379472327789397770256) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953575599) (lf 9371810779537410097204) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 7674638242969750470664) (lf 1925283) (lf 1925283)) (lf 3227975))) (node (node (node (lf 13355786375) (lf 810737552788455440) (lf 13355786375) (lf 13355786375)) (node (lf 7046897703) (lf 123155503644696) (lf 7046897703) (lf 7046897703)) (node (lf 8560226109437932765320) (lf 1130504670935449612) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17248936169) (lf 1153035863748902932) (lf 17248936169) (lf 17248936169))) (node (node (lf 87420906365063) (lf 1008893184392585246) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384938639) (lf 6641602572536254922782) (lf 131403384938639) (lf 131403384938639)) (node (lf 1531287650685304900) (lf 1130500274633703462) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17248985321) (lf 134154378182736) (lf 17248985321) (lf 17248985321))) (node (node (lf 46731190509573) (lf 963877535526600768) (lf 46731190509573) (lf 46731190509573)) (node (lf 516157) (lf 7896071249239915102252) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 1071986464089030764) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 7674737355146901635140) (lf 3227927) (lf 3227927))) (node (node (lf 253979) (lf 105562780467216) (lf 253979) (lf 253979)) (node (lf 9445602264933595545776) (lf 117661166649416) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676933) (lf 1153029265873731592) (lf 15906676933) (lf 15906676933)) (lf 3359063))) (node (node (node (lf 84122371432581) (lf 783709901133471768) (lf 84122371432581) (lf 84122371432581)) (node (lf 90068884478223274941366282) (lf 6641539521041959993372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495254455284219916) (lf 1071941932995690510) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 1153052362330144976) (lf 8560117995003019984918) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 44531361898509) (lf 1144021519279570988) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477585) (lf 7084360459103108497438) (lf 4362477585) (lf 4362477585)) (node (lf 14430134471) (lf 828759098861748272) (lf 14430134471) (lf 14430134471)) (node (lf 25502318652) (lf 8560036937906308562980) (lf 25502318652) (lf 25502318652))) (node (node (lf 117110136348821) (lf 1144031966183538774) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466539) (lf 8264952088618760306734) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 81372987424776) (lf 14967038111) (lf 14967038111)) (lf 3522847)) (node (node (lf 1302559) (lf 9371954874934276915216) (lf 1302559) (lf 1302559)) (node (lf 6778691653) (lf 9371909865326282195008) (lf 6778691653) (lf 6778691653)) (node (lf 15638257863) (lf 7674485122781442850828) (lf 15638257863) (lf 15638257863)) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p28392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fb62c08fec81871bd40614fc980d63f223c0c3f30f01092601485b70491091610e81ad01c60912857c19d005142b609380828577036401442b5856a0dc415d50ab8a86128a854c64f0d05429e0908082a0d3112c1fa850720d1429629f8543093d42262ef9088a1470174125c21d0c0a092a3c1c7a70f051cb62f7872ca1430174044509f8aa21442304c21d0c12091a7edc21d1fb542763f987d990761f6284dcfab079d100e1f58402a11f17bc20b5063812a156a7f6c6571fd9074e0e9908ea03301a48314ff38932156a417c61b100318f42d48813106a200240bc82b1032205a3b1c3b7094b15a47f940078be6186c35e8825105e20d43d388010ec616a4003819a894312842a584a4905300f42ec90190a56022240ac829102942660ea908ea0f3176483c50978e3a15dc2ce507989d641e23d0c8470f420daa84ac3c30e3e0f8a20ac3ed0829424e0ea9091807202127e2c21d1f89423e01c8088881b0fcc206508d81aa1d343df508b8ac207da844c3f30086102a843c2bd0c79418e2ff83f50892418a842c5b70b7200a2841c5f5082d420635f85c49fc720d440085a890471af440f8833104500be1f5802f080507260e48fe2a0f30fcc83c507f81ce04da83ec76d0ef141e60239078a0f718047f4507988a6103283bc1d9011541d61e490738b0a13f2282c7c120e6184a280c5050a02156a839c7ef101d41c6807880aa02f0fd4222901689d3178c2749018a0df17e427b8418a0db073c835c05b011141a6303805f084d419e01b811b20651d36414874ca0cb17042da90638a12109a830c011001a06a282fc00d0355417622e808a86931b140d6434586920dbc1a24fc580d63f1282dc4b720b315d42ce50578b02192c3864fcb878e3f2a82ac395073e2d120d8c0370106005c05e41ad836200640d65053a0a6415474782691d7d415613682751d15414e6cc8d9104d6362a828cef71d2a0cc472c504f9afe366c1988d8aa09b086c0208232a0970ed42b58ff8a0930d441a68a58a08f05140c15045814e3ffc3178299208720fc3c6c81d0f19083e1b9836d0af2083a820c0eb0051387e0538e1e849b0f14126503f828a06aa3e8c75909061ed43e8503d8a9a127a106c1e3200a0832396c72d101540ee0a28188a07305fc1a15037812603da81ac57b0ab540ce04980bca0630874304824c8f4b14fc2a1849c841b160c10644ef86d61ed43d2440f87e6178c207856109de0f62817c2b305760a0c05d4fcd878a3f320fdc1e103f540b604980baa057087c1418028a0530efc1ee47bb81c204da396c72d0f76105a813c01b0b89105e1f68416904320644104ff5839e3fd2812c21d0c0a1712811c14d0a02135a810c575093d407e302805d049140763dd88330e89406e26f8831907a1f6e41887daa0330fcc22a9017807a103280ac5c50dee1a5c2ad483987660f4239ec8390e7a404e3f9858ca0230e4c1e9441387da104a807c8330f754036806900f1d3e093c747500f84ce096c743500d9d123ac412a8e96a017016c042500980b2017c24f46958dee1a542ad50078502025c07b5005828a0612801c1a30afe0842061c58507921c4a05fc0bf001e030a800c4af02293fe67fc858c9fcb0ecc7f24fff873e18bc3804ffd872a159c7fdc58f1ff30f547fbc7f90ff61ec227ec1e304190f9e27e873f0ef5062e23386f90b02194438983790c45061e0c3801103150f9610d803b0bca0cf411c408d87ce0db41f2408b811a00340454ff580b6022a398c04708111cbe00587310e5d3fce2c78ff18e163fbe42287f09f6b0c047da476790621d9a7f6c3c70e293fae2ec84069fd308741254fe7843a180412442d9812e0b6407b4fe5872a0f527f1c145035d1c5637a87149fc308741224fdf87e6103a7e9c3f3043601240144c818bbe101a408c5df081d1436419881089171214245850d0ab531fe6408c7f0ab51e062f380490815051e0a3838a8e771cec3c042d3805202660f3809885a30b4c168838a8eff123c24682e68e871dfc2c787430ff91dde7e987769fbb18dc1734fdb8c12092a7ecc21d04993e2e2af8f8a9faf03d41734fd5875a07e27e9c8470fe13f460be816d005107e62b081f89f9f3abc715848f1d593f362c181e301ea083a7e5c6f50b02195c3894fc9843a182c1264fc7874e0f8a3adc8190eb51e7e3a1879e8f7320d43dc4fc58c16092a7e1c7f10fbf211c3ef4fc18eda1fca3c5c83b0f153efe7ca87f28fc71f7c42388368e7f1cfc3f1470f8dea1c3a7dec7b9106a20323cec79d106220f27ddc28105c53ee63b988409f6f026c3128fb09f6b0e941ee4f8d86aa3e327d9c21f04420e2a7d8c281056d3ebe12a8e929f5b3e841e94fab8f561db641d876c8eaf3e841e847418e821d5a7d4c0ef041d3e9e1fb83f90ab53e9626184fc9f470a041d4838a83df07740f74fa19f2a1eaa7cfc3ab1f3b05cc1ec4f9b83f607dc1d581888f671d0c3d947ff8e5a1ffc2d44791908e1e427ccc14500513e5e0f1820e9f2b20ec41c4f938f523e464238776908b211c4224f8f81360ada7c6c3a307b93e2e1d681fa9f130ecc1c981dd05de0f5405187b103e21dce3a087729f0f04547c2c76d10761d4a0fcc1e102ea07e21ecc1e103f10f5e1ec835f07ad3e0e0ee839303dd3e060ef856b076a080a7bfc623070a156a7bec4670939) (ReplayFast.packedGroup 6 0x468e1d591a2a3871c5c3629056a3831b147f651bfa27a3ffa8dec27d053146ee38e91b98c9a0f1c38951b78f220b328dac33f0d5e444a8d9c09b03e946c613e82f10ff546be269814ea35b0d6c8d6519186b646428d6c72707c146ae1d1835507c146a60318fe0a2ff3f14250483da2fe20f28d3c3bd0ae21c2a8d2c4690131468e0b981f4a343178411b519f82a245228c5c3bf231546761ce91290d521dd442191888d2f1a5c26b4fdd818a3f728cdc55f20b146661ab83e0a32f178411a5195862620aa8c9c71b1f9546461d383e08ee71e3c3b981eaa31f0efc18483e2a31b1044253518b860e3e328c4c62f0e05461e2af9174a30b1eac8c1cf951ffd460625d918086670d9419951818c9e039c251517f8fb6138a8b4c46922d145f639b87e6a2f718cc31885c4a2f30edc3845177869a20e28bac72320b544e63929138a2e70e6c35486fea2e30c3c84a5155875a02dc0fa816502e2448c2a1807b005240ac8aa8121013145be3258684a2d702d48b5516d85020c0c07386578cae0f1c173516b815e00a28b4c0dd0131459e3ab86fea2cb0f448b1cfa10e011e761cd879d0dfd45863028246a2bf19341e382e300c60b9a8abc3ad22ad4576422870a899f133c0a7515b84a63c528acc7750fb9455e2af9122a2ab02dc0fa82b7056205c48a9c5e1047145461d0914f8c4a1c028a6c173068544ae1d283012255452e21085c4a2931a7c1a15147816e07d28a2c30f22871c948a0c35b0119416625c9058a26f157c89b513f8e4a0f8a89ec84122771f3c2c4513986ae023289bc72920b544d68218294a24f0f14893513382ae07ba3cec79d066544c61bf82b2a25f05fc1ec512d8fb6137a895c3bf07c544a61cb80ab02c207aa893c0e3108d44963008246a24702dc0fd51218eda1d9288fc045046544762ed8234a23708d411985ab001a3f6288cc55f03f5400605380cf05e2081480091178eaa1df288ac5db217300ec11b444d889a42e27ccc0611f31435626e90d4a187114c86142df80c60b7a889c041046d44462f28234a203179c880510f8afe3e5a886c0430811442e2f380491fbd44263d583d2a20f188414451058ab6052426b5103828a0cec0c4510180921032281c50309fe156a87fc4eb0e613fce24b8ff2a1fb0cec11c50fb90861c0a87cc2a51fd216ac11c901d866a0b447f042a5854a0ce4119404d809a420c80e8078a1ef073c80550f587523ec20cfc19f029d43ce2ed8236a06b133481a50f1838e020a877c5e7047143b62f38236a1d70a9c11b41cd80b6073404150e9807608ca873c05d010543962c184fca07f00f422b80868577051415d903e85bf0b7c41950e38b1a1e643f9508d80aa420c163908ca1c315242a884a2a1bf153c2ac849ea1bb11ac3d14fbd9f7a184a86dc3c307c543661e083e2a1af171c30950d58ba6100a869cbdf03262c3285fd0bf01a9430601e90c0a1a3152c2ce50cf874e0f62866c3c10411432e18d814ea19300dc04350c780ba021a862c21d0051430e295840ca18317642054835906a3c2477e825b1e0542fe3a68732a03f0b5c80f42d38416152416950bd8af2082a85dc80b0c2542e602f880685a70824105837706f2152c0a782d2a16f161410850b58b06082a856c011035d389e71380ff1c05429e3018426a0df177c20550458a92154424f4fa988d200a27cdc0ad00513dfe394808c908f15e47cb483b8abe07da41ac8351e0a095c77f483584be09c477d48338c0a3f62415c725011920a62c183c91f2d1d6e3ad800a903b160c7cb4819902a18f2404c60b084d201e2ff8426848b019c122480583c23e6a401c45310511fee1cf90448ff31be47bf47ef806e42b23f6c059214d1fae1f6906e840b077c102422b842608aa0f8c1dd03e107ae0ee81ea83db07740f6420383be080a100c1df0401090e10a824288330fb420c47b5878a3ea23bac7b50ee91da63da87688eb31ed43ac479b8ff61e6a3e7c7fb0ff11e9e3fd87ce8f0f1e9c3c347398f4e1ce23a7c7a70e9d1d263d387488e6f1fbc39b47c18fde1f023b0c7ef0ec11f3640e87cc8f8b20743e24785903a1e123aac81d0ea91e6641d879886d720ec1b547c990761f223d1c8470f451e5e40c87968e6b206439a47e9903220aa265c83509951e5641a879484ff20d413f472b90661caa2d4c8090b511f9e40385a88fcb20142d447d5900616a229ec7ed0a791f4e3f4853c8f471f9429e479b8fd614f23ccc7e70a79132e3e984ca8f2f1f54265436b8f460daa18cc79906311e563ca83188f0f1e6c18c47358f2e0c6213fc78704fd002e39a800a8e671ccc005472b8e56002a39bc73700151ce639c800aa1170784845508380aa420a832c06920c941760ec905c849b0874126501f843a407a811c3f92045415e37a9056a007078c801473187e61cc27dac3bf1f6932061f98c8090230fcc4084feb87e63faa859c0671fd10b6603182d89f1707847c5414f83ca053a34ec6f70d390a2610f82888e1b1bd438647118dea1c42389c6f50e25091e10e824683eb07840fa41f783c207da0fec1e103f908ee10d823a8473086c11c4235843608d211bc21b046d10261f984088c471be4311442787ea109a190c2210641135e1fc84d68467086c119420b83c6082a108c1e3042108260f18208a1630e8437f440b87e6102a203c3f3080d)) (q (ReplayFast.packedGroup 6 0x16460e44518bbe00f4228840a851b304c2a3803b051a31746504547851a328412d85471fd23272146ccb918e2092e146824b189931761338c9898a700a41fa849e989b335c609828d043a32840f281e718a6353462683f5005200ec1338e8c98a7304c146821d0ab207942a781e718a600ec6754c539942304c1468cd7043a317462984751a66099c6694ceb805233961fa849c98a748046294cd7a0f60a3263fc15b23a130d664c826319490a36650828d186a47ec3358cc898bb07940f383f3007a00a262ac9a1015626fa61cc5bf0c6930d665a8c4f03ce07947e98475195530be01d8d2e98270a346508c5d18fe304c6178659189930be6338c391a9a07940f384751a663f4c3fc4c139f8a304a611c619100d304e62a8c7f186a304c65081e503ce308c7e98475185d1b9e2eb83810aaa187c2e286e70db61a7262acc7f194207940f38259184631546758fd308ea3392668c26f1a4531fe62e8cb918e319b41464c6f8ab2153c2534c6b84ca09bc6684c61a01e13cc20c4c5d994209cc60e45bb8b7618d2626c5590a9e127261ec08f01fa423220cc05108312d1e12a8cce952f07940f185090355239e11682b0809f01440278d071f8a337242dc27504da33fc87e8cce889f177c227840a8a8f07940f39084852316cc31a428d851a3282147c0a5152d0a3665e8373070a0adc1478291183a0a3401e885a851b304c01e803b00720a34629826718ce151c36f8c728a8f31346298c6106e6151c1c0855518e20d1c2788b468523313c147829104e611e469980490ff3099466a4291852201b461181e503ce3f4c12c847919c90a4614885fd1fd10fee356834285230a3c009801506e60e1415b85590a9e0dec2a385550ff20a4417183fb04ca09cc13788e7070215546298c6718ba176c3008fdb18d5239e2a38559051e153c2aa87f9070a0dec14882e307f60994139826f11ce004c00a8373056e30f423c8d32987b30f423c8d1a987b18041c085551fb630f42ed8c6b8b8a47dc34e48e7802600541c085550092335463f8cd087f70e141bd829105c6151c2a785590aaa1fe41478013002a0e046358c6f07f6239c1338263187230ac63fc6010bb23f6c2e28c778dce1a72637cc6b182611e46174c6b870a0dec14882e701ce0a3c01e8c6b11ce099c1318d3320ba346a635c28f007631ac23c8c5298d7099c131847918ce417462e4b4789ba0cc45a348e791ce012401e8c2091cf30bc01d8cd285230a444738c6b1842308c1398fd90c023352635c8e70522308c13282671fb2180461c4c638ad60d82473cc4f051e0a4401e88e7187b11e466948e7807a099c12784791a663f9c672429183ce07947e9828f00760a44609825918aa3f64300827318cd0a4623c8c2f04b233947ec860104e634ca147c373070a0adc6978d5506e60e1415b81e506f6079c685828f05ce0b8c10e802907e60a4463288e718c6319c33b8c7291cf0fcc42dc47919550a4614681e111420fcc6358cd71a6e029423a885b1aa2048c1328c3c851f0a340f281e711ce0a3c1488d5f058a33cc124c21d04910a46473855903ca153c0f3847718de0a446a9849d058a0fd48628cea98df15640f2854f03ce31dc10e802918970fd4253429183ce078c25d80f6851f239c0f281e703c631ac63782c5058e3154625821d01ee00a41f984bb18c90a36146828f18d50a36146829119ad31de63b82c7058633da63bc5590a9e151c2aa8c77058a31fa685cd131a1631626aacd551a2631648fc8d0b999e07940f3847708f2342c68183f3005208742d88cdd081611441298c26a3f30dcc1c282b71a5d35561b98385056e47e46aa91ff1a5e47ec33091fc9a5f07940f38d2ea3ff3154127825b18a643cc63351fd83ca079c63284771fa633ac1278e8c9a5f08dc10d85af005133361da83d298cb319423b847318c1319663284791a5d308e666824f04ca308a666cccd04b230828fdd1fb04ce096c66651fb99aa093c67751f986e60e1415b8d5503ca079c67991f90052086c8fd51f986e60e1415b8d5519e647e48fdc24f19ad35560f281e7043a00a42d791fb18d6355411b8cd69aab0fcc69b84751aa2099c3308d54a3f747ec8fe91ff2403099c63351ff87e647f463084730cc231928fec3f308f211dc69782670cc234ca8fdc5af07e647f423c823719a5318e1b98385056e31ac3078c590d06318c8fd51fd846e314a8fdcc5904b63152473c1e503ce239c472802898c707940f3821d00520fcc63091fb18c60a3e1478c52a3f708740f281e704e6304c01d802923f316bc11b4c6387ea318c21684b311e908060c98200a3ef0cf411a51f5815607c27d6cfad0e0147ce0d281a7005147c62b481dd0f3147be14382e6a3db0bec0388118a3d7159c2b48bfea3d315fc0d1820aa3cf15fc0d184fca3cb47647e0858ca3c747648f0cfc10b1d477e2c881150eb31d643fe51dd85f601d408c4361840a0a763bb858c852f0a741b08296a3b721147c883bd234e081431b80c5094d427e2bd909f094d47661ce80a303e1475e2b4856b163d3d9e7b38de9085e3dc28eac0e1084612828e9c6350d05474635487031062473e26184e2a39b05cc1a251cb8a7e150c8c051bd87220bbc8de51c98b761aca8e3c53b08d613828e2c57b0846129a174c6c50afa1c42172c2e906f20b92845c1752115) (ReplayFast.packedGroup 6 0x312e1fb8c4aa40346241bf837123f547fe52f8be903262c4a8fec31d0d3947ee1a08343008a08da8fcc2ff07a9188e2338622a3ef0a041d48fbb05ce43d4159821d0126018c675822d1fd23e8c2db91f5863600a28f6c6190cfd1f0e1cf87c323b147463e48752a33f1a7c1a350c18e821ec2697cbed1a5e3f2c32584b3062a43028c4c2e321da0b9a8aace0d04aa38128a6cedd1d1a095474e50eb87b243ac0fd513385ee0bf459f512f808243ca891c3b3171543b60318fe8a1d700fc05e50df83f60f6401f9032a1ab3eac1eb50c99f2a1db47ff86e71535431617e83669a5f34bc31886332186197433a86730b02415c672893f0bad430e259864b2183186438b8686a16f1c5c60e508d8212381a844c31d0715421606782049abf357c1a34ce587ee3392841c22f056934be38b86190c9634ba840c80b201e420a83dcf93079d417600f81aea06301747f04289812e0a22813c335071516162c283c90e2905fe0bf81fca04b0bdc7f24c998ac232626a9c62f1aa53f2e38b8fcaa0131ecc1e950018ade08121b3c3951ffe1fec42183670f660f527f7c78d23793f4e17f83d69f7f01048754cd5875633523dac7b500513eb61a983d69abf0dfc15c4d558d3e1bfa6a9c0a7053135463d3878e9a9b190432385c49a870eac1ec4d378af6128a699c3a9060a08bc14082b29a5f12cc33f4649814e47b2321c6430c921712691c3b92001346e63591549a2f0e547d64d138bb2430a687c5e3080d0c361e0830c9a1717b486b4cd780a2335a63fc39b18fd08062b782009a0f0eac8a64d03873244ca67fc14b035d1e5e1f8879689970fc4265431984320c623c3c2190f0d1cd610c87348f2b08643ca427f842e09fa67ec39d23e932462b88c9090b7160442d454f80be153a54bc069152d00d601a90d499bb0e7c8c44cdb875a448a66ac561225d1fae02b87ea99a30f0442345f58bea0b1c30d863c8f6b078c3da4ccf874e07e263ac58318e932f602490ec88af115c860480980d6202265cc3c123cd329684d91f499430f4c7d591f4993b1e0484482b099330f640fd80931fa105f60be81fc992b15c441b88431f2221143d98205234e0b1c7f24c91877a1c22644c3a10eda3e540f7919f2161321e0ac8c7b874207ba63ac3c501ea0842637c5690b1931ae05b91a298cf159c2c64c5d8c9a316638b80c287cf0f9c1014c53840a445c08b4163811e00c40b14c4d8ade064c1014c4781ca04c2186c30d07c530d62c18c2f81ca3e5a615c58d184f3fbc3844c218b0a0f243884c1d8c96030a609c3a922620d0242dc6530d861c323fcc3c317a51f0e3ba88430e011d6e362870c8e9b018c818474b8ca217123a4c3a103e11d1e1d086e7814a07c2322c3c70c9a1c3a2ebc6c32101168e1e4858501861c4432290808ab30f2485b454f888e334a2a3c5e1055a08da227c05b028a071c0d7438180c206ca1bdc01d204d0cf619e898902b2266a19ec16102b626020f3cfbf0e01013e65e8c2f03ce113c62e833d055e0a3403581e7089e0cf4157828d18ba018c027433d867a343c1368cce867b09cc3fc404f889e15642a784a70c3e079c1c0855518ba18141bd90b3009e09cc1328d4318f6325466a83ed00a204042f082af051a319c00e800d0056023c812823906760cf4644869d036e04ec30482bd01aa1d2c3a6872f0f7e1d1c2d18cd700f234cc20bc4290f01013e0f38c131922341c687804f04da17bc66784170bc20abc3e1828d0a8e31643a4800d005601e442d81b7190d0dee1bd827504e633fa1bdccd11a1d079e32c8c21055e0a340f38c1d06f61d6c031806b18dd0dee36d837b03ce3074300875b0dda31d21bdcc21055e0a340f38c1d0bae1bb43738c75070a0dec03182e7048d175e2eb8c21055e0a340068239003a079c60e821b070a0dec1c085550eb6018c12382e70c3e1714356869c8eb7309c3ad8cdc984f096412e8cfe855f01041574c2183ce311c6138c2103ce098c61a8c2a988f311c6678c6b0dda336a623c26904ca33fc3768d16986b1bb46234c2f989a32f2227c1e718390abe2f082af046d079e629866f185e327402e81e719420a342278c34985f079c652825704a230ba629c1e7194a32e41358271185f32641258ca083cf07640f3444f855e30ba125c03b19ed079e0f38037089d079e0f3824b0fde113a5a3c185068d092e02f81e70fda33f486f41e799fa342c6818cfd0112020c125811b03ce11745a341e78ab207942a781e7043a314a685c5590a9e40225a3d1fb1a1e2d1c66e4d0399fa15642a785e119ee08dc1579009051933f667e8129025a0a3402e866d18e133f622c808a99ef0aa48d04cf38de20d0a677c663094d33ae1c2837303c2079c05d80bf19c301041594cd7885e105a669c1292191313e2b88204889f113c626c6731991113e2278c4d189d33061d0870098eb345c12c8cfc989f0a3403285590a9e1274146806300b230743368c5c9827343c21a8d06889f313460986750cda12cc62784bb051a003483b8c1d197210ec139844f1a05313e1c2837b05ce328463a8c4f198232e412d8c3d193a3f246584c13989a304a638cca11972096c64e4c5d98ba33741398cee98bb09641308d0e989b196c6644c138ab2153c251475b84de3382373c01b003a17f437341638eb6058a2a3c28d1942313c07e810718ea))) (q (q (ReplayFast.packedGroup 6 0x495e92b8d911d32098475f52a383b6148c0d952a185ea0bec59f515b8fb2138a890cfab07a50f9e261856f07cd3c1689081c49df7068485a4da39b463c148ad8dc09b47368c130826d1df54a7e1c9929d82b207ba94dc2551d31195632a8fe905c14a6607d8db8a52f0bfc17a8b949e33372478c82531e0d49e61d4833524f1368e6d182551b554a567ef910b00860ac26f3c3a9045a379a91cc3a9045a48e2949c015004e0612948c3c107c14a3e00b8fe08a97152c946c0b101314a2e137827304b23c7a944c2571b5d49ee93d877aa50f064c6c1528580ce42d211fc82b047d4a0e82090b4a5031074250482b86ae0c3c415527f89a21b0435691fca4fb45ec311c6230b8937862168de0a4f71d9c0e1527985460e2a93bc58324eb13f40308f96a4e70ea40bd80b903e949c6041926f007207d2759ce971c560b2c759526f806e020a6fed041041135e66bc8dfd021238f2936d269185a09c461d526b8a7e150c2534e3f9af238fc71d52699852340413a8d10a06f35e46b680ff1b7d38fe13a8e3ea00f401c81b82b6a4cf15ec24e526584ea3ac2931c037010936a66d48db6a4c3016492e8082a4bf0164043925d801e03da92dc71b07c13e1626b855a8e971d247c2810e8e27160442d874b0e25496692c826904ba3a1a92ccd8d04a2362a92bd25704be09746cc52579d3e09d46c6463f8b0613f431f8f96a49b09ac743423f847e2f62925c05b035d48e601b82b0a2470f0c1f0470f8c121c3a3b2c7d90ec908fe1e6823ea1770c147ebc2811fad34ce3198d32847f0bfc3629219047e0c1475486ef1d6d3f5e1e28fd69bcf02e4158427b895a045a0bfc56102fd08fe17f83950d8a03e48919219079e1ea43d587af0f5a21147ca87550f0a1f143b392392496297c85d808b171601c47ca893d12822f8492b8be904f608fc6f3924d0c22045c16587070e021bfc34586bd104a189c7f14de78dde37246fc867b095a37ba13dcde704f5495e2b68709038613dc2568701023211e42204de78dde36dc7e482471fc2379c2d5800d0a2e10b42068ddea493458492450bb80e22e2c214893d1282147c5f4856d0e121c2c35c86b70c7242ec1659255821e045c929c4770e0142ee13d82770b9a1ffc85d52518c1245847e48fe12352019c84f524f801a3f82925d23922460bfc1ca86c524320f3c3d687670f563e543d48f912496297a926c4ad17c1492e5c58071075224446aa8943127e2c4c2c181c502a20d141a1822d242148e689182ff072a1b1490c83cf0f523e445f690b7171648e458952499f9246a42504da99b5209546fc52458e2e47328cfc151233d48fe8188d9ea47b03e486b842900ea022c6c85235872a1bfa38ac64b0e291df63c6877ca45f2bac4888b3e9faf193c7eb47a78f1e12b43d3521f87260e4454d521186ee0c6c8208f968c7f067482045a3818618fc2d151dd895a47727ddc30505023eea8fbc6b520ad473632592329fdb0e4c37346c586b21b127ddc64f22be0f1c7f68fdb1f752136804884c8d8b1b148a7c2ff06ce2d5a864c41b09413f7625683fd09053e8e3b682fd1f3b1eac1ea4c75844247d2362c2ff0d8923868d38fdd189d1ed60d18c748d8b1b1486483b701f242141ca83b707aa1eac7ca8ac102e61ea4422830524821ed47ce8377070623827cec3951aaa341a470c1e107523e8c7d9831d1f3a18dc32191a711c13e768a791f68f6b07841d483c523463e7465180b1017214fc4a1922d1f661ed28a4cfb90e91432690886c4a10b0e5492383d4921b1be4142838a903b0ea411786af06811e9e1fe87a709051b1640e91332416448c40e9133072a0f543d58f950d8a03e44869085247e448c899839507aa1ea47c88bed189e48f2842c3ab23463e7429f86ff0d3e341c8e68377245d24462b89084921b20748919133072a0f5486487aa903b2e2c40e923505ee3f943d48f91103a448c3628bed189e2c4a40ec3a9243e031440e890d122245248d18f9d016202e429f91f9841642be0d090aea293448c1ca91f8903b487c06283a9072a0bdc7f287ab1f2a20740b98f9d0a7e3e5c37f83772291207617b8fe50f561db41ca924505ee3f943d58f95243e03141d483951aaa0d0c1bb881ca43f487c5c591a3017202c404d8173072a0bdc7f287ab0f5e3e543aa86ff021e1a7c0368d0703b6088418d81a1128600a290fd123072a487c8fccaa923f2491e3d5876d0dcd49160a881ef1581490e02c8086a43f0bdc7f287ab0eda0e5490f46c58c961b12920c22f0d5e0d1291fc0cf247b0d9c575523b819e2bac7c48a8aa47340048e18be8a46f2cfc8ec8aa8a44348845ab44cf833a133a820c0f120811b16362871720ad1b1617f8c590d8a2e2c91ac0cf16251b1636280f90e0a34bc62c912317c22c4c5f480750ade12b462952338b021c4a918c3b9040948be7cb8041206548b60f2831b1f4548ae1d0922503dd48160779204a45308b40bb8344a44f088c19f5001819e0ee480052259f7242c2911c78d0ee148868ec8ac0a43f1b9c560521d845a40b290dd037001a40ca90cc35314bd46de1d98fe504fa46dc3d4521782d605ec01451f7860a47da90acf9307a940e61d59038a4273e4c10252119f962fb2907c3b3076a2be2906d1f309f9482e1b38b3ea4130bfc75b520786fe0dc41a0520581d200a2901c1670051) (ReplayFast.packedGroup 6 0x2bc29a2c4af23bd4d0e57882ed15c54d069a08add05ee269a9a0c2ef05fa26a299fc56b076a1dde2c7877704094cf657182fb135d4cee17c89a6a673277c9988b4ea66f2b8c99889aea66b46c44d753338772318a461cfff11854cc625780a705f6477a997c4bb016e04e2996c2f305f22b721b0c56b076a0d82995c551094d4ca617982f9136d4c9e03984b108814c9617b82fd145513e62b384f8a0bb005c82e532385ea0bb44de5321946228fc8d8898ca63f158466d531d8a821a7298dc0e523d14c6667e8fab24414c5e1db83b516614c560728828a6270ee46265153856e01148a9531186960232617c583078230ba987d04d223e07d286dc3a721b54c362b081faa4bb016492e80848d331a641c552b5a5fe4ad2985c35d1d514c2605c930782e207d2982c26d1b1d4c0e7038d8f01f638aa980c03b01054bfe00f801901ed1a660a5869906414bf67f0903100ce076a545c1dd03be2a2a97dcfa1107148362bf920ca5f30ddc1b3417d8ac20eb405c817ca1cb0f04872491187762442972c15725c91c1e1128e888bf70e3c1c88b4a8bef17dc2fd8706a5ef0e5438050358ac240d2931d08924c53bee8208efb00514bd6269814f0706156a80ac60720294bce2568118a39f056c8e750d9874e4362381c39b0e054bc6007801f03114bbe05c81fca00341f480052ed807e060a34dc69b09a60c82969c301077e0e9496950ab8a7e42aa975c3b71099135626a869c9c13382475e810b1d514ba636a86e10d394b9e00f8011017523867c8884511c11e76354815b0f394b960ad8ad29f734b247dc9172a5c70d3c8908d02a013057480452e1876e2fb296fc1611c014b362b78c108bff17fc2e242db86da3e5a0aec3a12599025e16d809682ab05540ae8738a5bb0ed41ea52d58bc24b5296dc2b325b3010496bc5db04714b5601d8238a5a70a047db88490ef22382968c6250d114b3e7c89000a59b1db47ca81ef25970cbc85852c9873205840f74fb787421db47ca8fb691c30ef447052c78072060a7dbc7491f6e1c02877c04921dd4b1618483bf07bd4b0e5d9834d17b14b060088019010543ee1d090fb0e914af6010801301754a6e94d8ebea567010401f833ea543040c6c752998d8e1084306525b82b235fa71dce19253238ea91ec5831f4d42b684490ad017948de0068184a18f0d0c0228340a113005c00680bca01715c41de82029d8700dc8634c4f877a313a760d08900760cfa14bc17306ce468a11fc297047e2d5c8628bd8852f0d5c14b46c5a0c2402a14bc23f24b648dc36292191d522d5c14b82bd24323b1c33386730cf23b0c7608ebf0c5217b491e880b0a1a18f290cd21917b1496e14b83a3248f0efc18483dc8d8b1b14923829706123e32923c297077e1b126dbc25f1b6d48de17f82fb16c1482e31b80c505c946968bf82e4846305ec1188344909b21343854287850e4692883c21f043a0b8a844c33f242208da32ac65500ce0b8281bc6f72111386e01f80410689195632a82e69b1736646c682551b1538167028e0d04c2359a3fdc54308d243aa04bc097220d0a5e14b87fa8d8b1b145ec429786ae0a5a6bcd0371af203ec0818e1a8ff708fc9058b5704fa445c3fd520b972a08fc88b920aa45f134c2ad522187220f528a5c21b04420d02889c4a30942119c8a54297852e46c491050398d6240e21b3d21122260cfa14bc23f167e0a5c392911706ce2e52908c33f0bca0d0a8dac6b50a2146ae23484a6a267160c9085123875605ec1a2804103e92c7603481ae852f08fc14b911701f22c7288bd133246e2e52382cf9104010a5e38283ab22460a5a51bc3410bc247ea14bc2970e0a0eac9488b12852f1c141d583e117161c141d592912556488451b823f25420ddc1a0911704461de43c580a70c5e0a5a51bca37014e488288bc91117d928de04682eb047e1c148d58b8b07564a44959869f047e28dc82192ab15d62dd4067922f00e2445a51bc69f047e28dc178904384fa410a8d5c3ab02e6468c8d583772369445e88b810ea46f0bdc1788b60973b488c14c4705a4b61c145658aa9047e2a6c178836696cf0c547544b1d862a3ada382cb67173a3e245b38b9d079a1b1411f91331a5e2dd458e87049a5f0e4c92392be973b0f34362823f22660e4c59f923701461dc43b687550f564afc5d58a47079a03e495e8d2f10522e740628073021d4afe1db83d4a57b483c1ea4b6796ce2f6295ac06103514a9e0b78342a4770f0c953521f84fa0a4a5b3c72507462e2c90f83c107be0bac5b381dd07424884051827d23b21dac3b8878d0526088c1a083170f42473495a5221847e2d5a90fc725074608fc1f083c3244135561e1871f23552d9e95e925b047e2b2c899921f15520ecc56583d50f563e546aa474b9f420f52382c705047e03e45b08a37226634bc5b38073014a1d2a58ec0c5019e20a491d8b1ca57b496c34f823f244a2d8459f839322660ecc1ea92bb9f4242c295cc3c11f2d4ade35786ad1a99410e1cf8cdd2086354a95ac3bb17d94ace1e191cca44b48948ec52b187861c7c1ef52afa4460a4a954c26b1e2943ee3ba90faa4b70e8c92d83c125514ab6051874aa5570ee41dd8b30a4b70e8c95583c324b536866d68da104d636ca955c23f24422e2a954c72507c14a9e38f91cca44348845f68b13254b1dac1dd8f911221)) (q (ReplayFast.packedGroup 6 0x6042db8ce50cee4cf20c0c3a910220d041a28221030244ca408c3a901e203ac10d822d208231d4953428f81da1c9407a8811095212cc33e867719aa0314991828e902303b439280f101ea204418a872519aa263c898d32326c1263e392861526463f649b487812685204629480ec82ff0eac0bf46d3817608b489892b28893086c8064381932e481c4d2420d9326263c2b484ab237e26120d4c9b1266903b607686ef10220c1433c86d281db1c94408844901da0d640d486eb041a12a433885230dc20e0499c8da0870305cc68381db06360e02106c0ed06b206a4375872526d906a607683590dd603d436940ed8e4a204422485870dde08343759371092619c424792650a6a1b543708c13045a4d2407980ed26724dac1fc8027035214429a4c0c526924d1a9b8c6ef0dd61c94106936d8892031493289b11b2e09cc76e5359895e12ac435420d8dde03d410686770da54cf67ec9256841b03d42c186ef1022339410686d3a352495a106c0f101d6185436986df0cd6304c116936b041949b6936826f04e634926d5d21707b1135e26b8daaa6730ea4076828121ea0acc02080baa66f0e4c0f8421f843e0aca982d30524ca4cc699e82ff26b14afe1ca92bea6531bac34153058ad64cfc2c787f10fe6476c7ca8eb19ffe2d8a4d8c4af136127de25589f6936312ac4d8836113d5204639280c50dde204433e86771d624ce49324eb181ea3286991926490231bbc39280c50e2e3ac43758ca10d06499482982af0a8e2042758c4490dde1c942c180f501d603c4672831526463ac434182911fb236aa758c6df26da448c9b54e979b1e3ac41308e96a343003c99191a12609477e2b48ff89e130a447ec46238c2a185c36f866b23f608841bf8622833f134c0cf45ada3be4ca478485ad0ad216349aa87f2a65312ac4df4f09895627ac78489cca3bf12ac4d04fcf9f9e2a5417b8a8e9f9f0bf41788aa298ab33f43ba88431ffd0a3e05f8e071b1e3ac47e7828f086a3152147c5910fee1d548ef8117266201d4147481190224ca499b936f877a318a9b6cfeb26d302fc2a38e071d563abc6c7843918a94cd675e8edd04ea365a94acfff134d4a2e17f92659d5249946c745e38f02101c39885e3068936fe6df825d1e25481e2b491bea18f16ec204508d959a02944f845df876e1d2a2d6c9c513a60bbc4f844498966112430c86ef0dc2117c2d685df0ce6357c8858fdf0b5643b41344f858ad20edc78ac3951ff1357e0248d5e8bbf0ea434185df252a442c90345ad889212cc30c845f0dc21bbc3928cbd068a011c2d68ca1862a30ae16a9256903b0e746504811936a0d844f84449889219e461583051f922042106c3a901d631d440e8343030a1354106818506f2009493e4dad8cf2495a615c725089219e418a82d510231bbc92b47058ad230aa2ddc3ab02f6010c0fa44498a6611222a3d08d1e29135e94584d704b609c46d644d7a51636cc12b8dd088931c94224449986361c12224c4490836107424c849707ea12cc06285870c321a0c312804f09ae1bbc36a86e1102216ec2a38fc520192046110837706fe0c74899918922f64cd22ddca3706820d0c40e86310436061426a85c48b5b204434144d78836004437786e11f0a431c1ba83a90ac6156c26b85ad0b753e1600885630e0b0e0c18e8f84889314cc20d806507ea031438b936908921c9437786e126d603ac0768fc91b561c149a3536b875631d41a183410436485a9b4c6ef26cb1b8489147058ad6318c2c683bd0fe22fac3828a60a6bf0e546665345a6ca269a99ac0bf26be4cd49a083951c0e3abc6c7810926894d9e3c08344a6cb33f44ca5363814a29ea9b0c0bf1d62381c7578d8f087a042462a535f8ad6318c1b083b90b1a2e4c51f87050fe14d763178ae8987316c461c50b98bc242e20cfc31b033d0a462d58290a05f0ad4159902f06fe4aca9adce2b020204146cb4da18b221ff43d987f30eda1fc47c880c5001e490c9ad93471b423ac46c7827507ad4d6e2b5820506be0ed41dc8aa30dce272a9acc9a705f24cf294dd29b1d154c1674493051d61003e007800d01ed4d5e9ab82ff05ea2e3a9abc9eb05e62732760c37706da3b02901c03f24054d563b68cfca36f0bbc8db53538072480c04453439d2e3a241298d8ea65b4cb49a14ceb820203f46b3428d890a140c2118ceb05194d1682589a9132a269c784c3b32631040e78481031c1603ec6cb410381fe040c6b352a180be409e01d80869e1338bc6fd81091aed38ae71592a11d5d3bfe2b5829d04053bf601d92429b4f0ce48134da5969e277c8f28ab89b4326bc54180a5268909a61348da71b4a09541368da09b4f09a413a825f1b4136966d282611df909a66d38eff04a209a46d04eff9e3e094c6e84da79e123bfc12e8da6a69f05dc0b390409abf0ea402180471abd4d069a0934ea11b423470581071b2d4236085810d1acd3c56757908d1b1d36ae9a98f0f1e2a09d46d55353a6a6370412f8db8a6a7098412e8f34a677109c2da84d6a6734ce417f932986c24cea991d329264547d61d581e11f673ecc8fa838aa66b2b8c99a8af0a6a30b1c1618ea2a69f2b8c57882f1135d4c8e9918b3705f6272a9a6c3d726530bfc994534b872a0f4a3a5c3950e9648d29a4cc6306c20ee45c15347a6920bfc9a3534993520bcc4d7534785ea) (ReplayFast.packedGroup 6 0x161c25484b30ce2164429a87f30ffa15ec7ca87b318960e040fd841f0a8649ac8e287bd26d635f4106828706a64d321c0c0ed0b0e06cc0028cd5096614d433886e10dde448c36a86eb070214d42bd8c4b24fe0eac8a58c13016208bc3de936b050a427c033860c870315ec1d587fb066e129a10fc58d0fe63e5497b8d7c800b1bac10f86830c4a1b8436a80ed21c247f425083f5000a1c940d9816f0dde1c5c4fe851f08420e041d4914b22f50e061c091a50b5927f64ce83a10e0221043e7858d18ce15a44fe46d3876a31321c0c5910ffa1ecc3f98f950eda1fc47c8820d07024d146be935f1f0206e47c1421f800a1c940d984a90b221fc47c887f30ce212cc36a86ef0dc21bac07687170da615ec28b8c4b1b7a107c6e083a9043e40bc11782b7045a48741bf909f200a0d0a6e0c5910fe63e543b6820d070235f41ca929d13c536f62bd8c4b257a02fc70d80bb205e08bc90e91aa8da73e543b686d3133a36f410693451afa0ed462689e49b7b1db43a4809b07520adc1bf8c888da7107c04d87491b8106ce37786eb01da14cc29181b309420c6e40484d68367148c37786e10e4a1bac00280ed095219c40d941db85e63f920d9c6d31f3e05cc683926b03b60c6c03481b28da716443f98f950eda36f41d486d3133a370e644874906fe3e3a369c3a9083e026c3698017003e4a8c0a881ed1b834a2c55c4dbd817e107c9a28d7d072a412c17c89ba9b470ed48084d7d9ffe26f26bbc8090941358e06792309a171d1c54e4ceb9af2040407e81051ae12c761fa8d3708463ea24b6c54d0aae128a4a5c6770cbe1282408c10d0216358a2a4c5492655190603484268ba3182c2e244998ad61dac3b68f910fe60814082858e883f4c0c6758d77020e37ea19bcfc524ad0b6e1de84a482df38ac9ad8d77021a38ba002c0ed0b060b6c1d480050cb6199432386410cce087c0b786ef0dc21b542958517182612641179045093e47f41fb85c482df0cdc002866705b60ea432d821f0cca197c2c180ed0b0e1bbc0b79045093e178c1fb86e10daa17a48fe8d4c82df199c1d4865b043e0fd495b8c130ba208bc0b78d4d24fe14d219bc529000a199c332865f0cb60b6c37786e10daa14cc4088c13045a08bc1d4821f07ea107c2e88d4d066e13540c28029205602c415b45d18752087c6098343045e368a0b7c1cb2169001616d83a90b0603b42c38c4b0dc21bac37786d522960014339867d094612842a8846923fa05bc2e887bd0a2e468489847bd9abe14d42f4921c8ba3128494084430bd20a12002c2db07521b84377914b0b0603b4625858724ca0014338863309461284234921d02de126429a416f8752452c2c1922923f10016076858305b649941d486e10dde452c36a86eb1896304c11780050a56145c24c84a70aa244c48fe816f050a4a143064499a3420d0c1bb831b16390016076858305b6499437086ef18261e0411786eb0d063f5c1d4914b0daa1c9462581ff0e2e161c24c84a70aa247f414285eb0ba21ef400280d704e244ea06bcdcb085a3732002cdc11bee37d46f98d7d1bb637c46f182c70d16173c30d83eb00aa17d4409881b1fc61d3c00280d68f7b1ef4139827508763cba3dec62304de1bee79e842f1e81188e7aa842f1ead17469ab8f371c7e17446e08dc51b8636f48408d0a8ba309d47a38f4d1e7a3d247a08f4b0d160fac2e8861b19ae1ef47f18907129625b437d83b323bd12661d4914b0b06312c0f18485243a14d43118563093242d40e58342a4cb0ea437086ef22961bac62584b32502128c341917b0aa20c749744f39895e3fea79bcf351e6e36e479c8f2f1e62342c8388cd6a43b49fc21082848bd31abc2f44d5f9abe10222f4c22f0bd10a162e2828524f940be1d4902ea40315a47fd51fb87263fea58ecb1d041144c62a88543226146860b78069216944ee6dd842d1b7944c69b384f09b4316ac213416f82f205bc0d790b485b703b42c182db0cb619c42518467094219cc33592b90c6a46947e285e11b410b6e076858305b64ae4854cfcd0629212e89d884a984f309c2c74ca185e22d8a36fc2f705fa2d0216dc2db0dde19dc3928fcd1941188e68383771f2d0b6e39286ef01da480436f82db215244c216dc58305b6188a36fc6ef01da160c1d591a10c47185c36f865f23f6312c18e8622a4031bbc30c91a18d0642a4814d16109ad401e1bb836d0681368e18e8d4c9b434c8c6d14c2b9f2a26c67ff89c4931f3fdc1eb40f5803e004405e40ed81da199c37780f49023117c370910b1825087e10d821e83530ea4159921d056d03d632f80f385be135a076c0ed01e606a433e867101ea335499c4493a4da49a207ac0f3035219f437786770ce20ea407a900700c6135a0d4c0ed01e603d437780c50e4a124c66a88110cd606a2408c3052671124e39280ed01ea3354249866b0ce6031429489b11b41124e07686ef01ea1c949948679018a06a629481a888170fd4147c54d0aae1272079c0f50dde031438b80f3095219f42498677091e1224392930481e71bbc14780f30cf230aa079c0ed0dde0a3c07986b1102242a4148840b1fd2178480648118d62185430b840ba4020ddc1b691fa851f1c9418a80ed01ea1c9466a800f051e19ac8d0428f8d06186430b840b26464da20c0c3a3205103d637780ed0b0603d407886b1051e)))) (q (q (q (ReplayFast.packedGroup 6 0x19946ae478394da14d403884c113e5180626c84dd1e82322a283c5d3003e00d40178c8b09b23d02274ccbb003e17e42e586131016403c3f58c8e88a311e463444258706109402585cb0bf2007c27482750c26202c80787eb08a217c424944e99a5619c433e8d271a02124c23c825b08b2317c67181291e21114620b8c8e884b347469f804b1a6a19f41388d04882f00ec22c906c8713011487e4383809632ea171c675197d0b86096808a824b098467c404b8c32012c092867b0cee18542ed801f0df21bdc1ba837d043617141c4886b25b201c4449835907be254417f8d18824b0e1c17081250cc20df408f83890c020b8c025838319450e262ed86f9070e1bdc1ba821b0b8a19b400a82b7046d0e0e6d68259193d012e336804b0822155c2a6845b222a19840358efd094d0b862a684110cc2141a035c38706ea0b82025c6eb1891007e035801f21de10a488090790705007e00f804b1966307c2178cac87070dd41c186b119e501ae0358cba845f3504619842d186101ae025801f196610d460f401f809610a41c383750076007c03592d7046643bc11c85e1045e3514698841701160b86094812d056d08be03590ef00764b5c00f805d009610a41708389084a04a40458cad085a34440ec822e8713012c03590ef00764b5c170801f00ba04b41c4842d19750e262148d3519ce41dc12f8d1c80d7007c02c854d0096155c035849e85c334c41c4406b809610a41c3837500d6022c094812d19660b842168cad197a114415b42e18096007c02c801d0a9a1be42ab86f704360b8465d406b803e01642a6801d00961be42ab86f7043601ac2748d4505c3176c17085c489d3007c025841780ba33a412f81d91a3d01ae00f805d00d610b4274834b04be0dd41c18ce703aa105a274c375070607640ea8d1d082f13a41a1406b80d6105c65d45078aae129a20bc01f00b2012c2ab854d19dd01ae00f80590a9a012c2ab806b19760b862fe84a6845f33c412b8d2480d70df41c3801f00b20174170807b003a1be437b821b0b8a176c1178d111f1a4c8a00fc03b0096007c2d78239085202241ba838300d61b9465d8417085a32ca20bc3f319590e2669a842b1a9d007e214803b01120dd41c1801f071243ba00fc4290076021c20b801f01120dd41c1821b21320764283916b06ce08ca283c03b085202240258557070e021c20b850703b2026409080db23521e0c656842b19651e0e6868d2104ae33b2283ccd30246026220bc03b08520e0c2a9821b082e00a2212c38706ea08cc11c85e1056d105e8369099029d012e025841719590e26274806a84871af430d8819104d012e1fa86f90dee086c02585c5084a086c37b86f907ea012c2e286030bd615342a28557071240542e88f49086e10ec2e583eb0852090c61b8c25188a31042478c170596141c10a8675187e186c31e88131fc61a2c621825f0dd230b22f8c67d1891141e12d8c288487086c1fa83870706154c01d92a1046e41b484c814f005245ac8b4406ba13207641a1404b9e9210dc21d8429009630dc01d805f011207647e28d2104be33b2025c5e50bc2172c1f5848f1e9a012c035805f184a30fc6218c170be21234620861b0596090c2838c448487085434585a90f06090a7a6c5e11e9a00ec0208c3f08f230527a6c5ab091e17842138c1f033f0fd41c3855706ea086c950854f011204b404c82b70052067c1194f498bfe32ea7a3c3870aae0e0c2a9812302520264014935320da053a2ffc21b0bb617fa283c6f70dea181c28345d18df21bdc1fa85d08003189c0008fe29e8301148814f3d885a00d279dc5cb087600ba2ffc6f90dee0fd42ff4f3780820a9c08e90328d9b05140e581ae8a0f141c3664d41886a10ec6964d319a6210c421b8d2c9a6335042168d309e37351469a842f187534ee2e585c91a753c4602e90269d871c941ab92c49d170e9c0fa433b86764132743cd8b04da09847434e3f874a0c3c1f145d5876a15ac7fd422b8af20f0427e4033806617541154e2b9d163a641298d909c371db463d484b8ad2212c8bc4dfb874e4c326fbd243094d309e2b48c269beb006491b4df3878248326e2c55f03f9370663d907d040536f67fb8590907b45cc354883c9b770e640f74dad80c63f9a37dc3bb0e09135637d843b086a3cea267c8250d790e160938ec286e70e9c948416982d2133a186c3a506190c7e18f84d4809f0e14027862506e60ada652c57123b50aee03082ba992b0e7465240f38dde03ca1c0c3930701304e0728136883b0ecc64a40f3883a199c32f80ed097603cc09b4b1d8ad23fc42c6441d883a19e492b80ed083a2c7418591a8963b03b420e830b097612847e48dac93fb0edc1d98b8c8ff716bc2de8634883b107433580ed097604e415790528f7b0e740f8460d872a412a0f3c1e70b1916b60bb822d067d107607684bb26510e0689081f0833f059c0cf4337866e3c6c12c8dca866f09bc94442879b763c4412e8f2e843f15a42b58567165d03b607680050cce19f425086ef0cf20cda002c0050cbe1bbc3279028841b033c99941b38ad215ac4da40058dc21bbc00283ab2296448c66a872503661b5437580ed0b0e083425090ab21c21a0c0b783f51a8647f4312816b163a14d420e917b0ff6128c2b2821e841b1b8437780050756452c8918cd50e4a06cc37580ed0e2e) (ReplayFast.packedGroup 6 0x12d40374425827e0b5616a8cb5196e105c77143838a5201ba05dc383017604fc2c84419896a0f921c1c06f09660e0a201c5390b1d0e0e09f83f31d9504fe03783a1027e0e0c28f852d0a6614a44be889912ea130c20144178b3216547d343e587ea0fdc2c183e488074a740ac876f0fb613821c1c24507050f96072849e87071fcc28f824886f70e8c1f142498492163219dc3b707a50cde1a983d2850f21cc11f8924849315a42b3856509520fd41fb82e312fd09161d082418eda3e549298748827f11d423981d681771fcc3b68f950e9211e4660406f874207a400a83f3004604fc037886b01760294373876d0eea1fcc4218c67198225ac120859b0b3216546328c511f4d09061f98e1d18e611cc1228e2080df04fc14381e903ba009c00a83f300de13041208967098614c44498185190e0564391876b1cba437472f42418a4a01be09f828703ba25ac2c687f30eda3e5463d874919fa42c46608031013611c404f88f50c4a11e431586270f320c4426184c9098e259c295885107d2009c00e801507e6008c4498d03123a1aac87a881f049202243ff806f0e5504fe1438851074207741f48027003a00541f9802312d2146c4b5858d0fe61db47ca8c7b0e921b9c67e90b1198200c404d8471013e21ac47a862508f218ac31387990622136c346813f0f2e259c3f2800b0a32224c681891d21ea0924044806f80de09046d7428787ea0fdc2b28287067625a428d896b0ad20cda19dc56507ea0fdc2b6833792de0b8e325849c850f0a1c4b582d58b363324122428789520e842c887f30eda1b9c25d886a848b166c2c9859719963e9a0ebd1491981074e19b8286839b01740e9406b874e463a025c3a71931007e22a87808003000400f85292215007e3c08001803e000402585ff1a5a01ac2398d4680d700042ff866b1a95012e0008cb30096075c10d81cd1a7217841c185d100d634120e6c01f08ea086c65f82af0bc20e0c2e881cc83af012c00f8d571a6a0abc23a8c6883530b544b6419f83b20222035c25b19cd012e6568473003d00d62259098803f000465b804b0c4a007c01a806b1a8a34d461d854f08a101ae2ff8c3308b64454330806b03ae352201ac01f196e000401a8d45033e1bb46a5419f8002347c33d826f1a1100d62ff8cbb003f007c01a8cb6824b016c8784035800232cc2468cc2803f32dc307819f0352007c2498cb7033e007c0d485f104ea329a00fc125035217b4025861b003e0914406880b0f72143465186e906f60cec6188c4308f200d460a82e318310dee8438fc886771ba43dc804b003e09846738cf908f200d462b8c8505c70a9c19d42458096171c28341a9800206a4684867d1a95075e01d86370aae15346fb41a980a2328a0cfccb70096189409281a90076017c22392a1024601ac0cf8da1046d06a6092827304b63f146124125800232ca025c0010096351c3388d4a8097086c1fa85ff0096355c2f086750ba234446788259187600ec02f844725423d1c11c404b85c6012a028c447025a4a82025c38706fa012c651825b193d012e3bf8fc88003049402880010df21bdc10d83e50096176c2fe837b0b8a005487982390cb20e1c1ba8663056e11cc33180150a8a345412282df19ea096461f811b24de3e7c816404b80a211cc23a804b1aae0abc634404b809606a41f2404b80a211cc23a801f0706355c6368fbf1e6e179463e804b03ad06a60d480010822155c2a6849f05be073420b8cdf04e609c4612840319c5105e130825b04be30a4680840380b2046c0ec9300839b316c12d8c56835311d4028c0010822073469a81a900a234e20d4c1a907cb1044000828e83530f9431281cd1a6a176c37c83870dee0dd410d85fd0b8a005411b81a90cc60ada0d4c1cd1a6a176c10d86f70df217f42e28015047208dc16f8ce706f60e1c2a28fbf1a0a0964618811b26023e7c0d443e58002091620885572079073600f85ef039a31e40eb87c1101e0914682838321ae34e21c1c6f90bc20aa431a4245803e09c41398d1d18620f9469d8612839b17bc00f83831a0a09c4139825b1a3a30c4673803b00b20f947ed8d3b1a7a184c405900f08261fac2798c93039e09140e64383800210441c18d1d04be100a1c1c00108220e0c61882610807339c16f828e870700ec0ec87ec83af015484741d185be127a092c001196d014632c828e80030e0c028800119961b54694827504be09c46228cfb08b23c440968ca280a3000436e8cc6809734ec2f78504805f4b040c44001805e10942fc804b07da007c3748459024a014461d8c430b96184c406880b0f72403c79e87eb1832306c1c481d71e8213640004051884a049402580510dde3572028c0510bf2007c2e5872d0a0d04963778d3e805f109465686e90bf2012c00f84e9082e074420c85cb005e13647a081251886141c405900f0805141e00f8612880717e466b41258b9617e426e86131016403c66b8c18805f10642e5804b09d2074420b86e90bf20fb400f85450aa600041c484f1005e310c60c8fbd006900be017878318c21eda000c01f0b5617848598001024a310a000c5cb0d16184c40687b91e76100c0008c3e8833012c27481d1082e1ba42fc83ed003e15142a98d5b1876174c34585070f6e403c20c84f30c021e0c27883890b5617848598d5719e208543ff861b1ab2)) (q (ReplayFast.packedGroup 6 0x74617857b035e163c3fa876709da0fe48df887c90af15841d3802321d520d61de8c4c903336a4129826d1e5517c62f88e9487f3245440c88571cde0cb47314263906a0fe41318267049e3c7a1fcc3f904a24aa23fdc6eb1df1102e205822f06b61c948a0867b0b5e005411b801d0966021c82947b98ad2159c4bf450d81ce0b92205c4bb045d0dd630c8686845f16f42d786350252250c205822f26b20b6c39288a4845f102c16d83f5003a00541f9822f0ff63dcc7b48725114a021c1ba842f1bd50dd647a8015004602f470f886a845f0dd4205801d002a22d41178313010e1ee21bac62505b60dd4392868486eb00542d782371d1a00742058313010e0dd2205c2db0b7a16bc31a872523d90dd618486791fce37bc1298f26845f0b6c2de85af23a5048e454840b0b7a16bc1fa801507e618d42868375024612cc921822e82470fd41f98123097e08be11788b58c5e23d21bac37506fa22d2286c37506fa143445ac6770cf61bc41ef450d8a1a19f46b048a98a9a0b6c625440b85b6102a452c3130d09224e218843d1bad2226391859c85b70b6c42ec1291285207e261815b10790996132824f04ce36ca32fd1a70e1615b446e43f99e1e095479a42db8c9e0b6c1fc8637094a0eec48145c18e4a01aa274c4e912a10b6e16d85c107ca0fe431b864f0cbe17fc463465f87f218dc1de8b1c8b830fe431b84af0c9e17fc42e4491a0f61b4a1fcc0f707f2258c39285c101ee0b6c24884af10ea193c1f2891311c60ee430c83e511c60fd41fb83f308be020444e8c631dfe03140c9849f0af625fa2e0c2db01ee25bc2558ee30cbe111a1fcc2db07f2197c33385c101ee193c17989128b8303dc75784af10ea0fd41f985c108be020444e835307ae1ec43e7851f04911706223896e87f303dc1f983f9092212bc255887512de193c48982f30b8219643318f4f08e63cfa2e0c81f010222742c684f186a6263a248c2db1dc50fe607b82db0ad6238c1f28875095e3b8a16dc0f70952199416d84b308b625ba16dc2db095218dc3b1889309490b6e16d86650cd212a407b86370746252425283b107c50b6e334866509520b6c1fc845b228214cc4a843f985b6199407b85af0b820fcc1fc89270a6614ac4b786b312ee0ff43548f6e87f312a431b876285b712a407b863705b60fe425480f70c6e0e543b18927069e36f41e983b30c9e244a1fcc76311390b6e444806f05b622a4278891885b7199407b8027002a0b6c1fc81830ac212442fe44f18cd2199425480f70c6e43642c887f1108a25248d388ce87f322bc25483f307f2158427885170d3e433c8f5839b227a1bfa16dc6690cca12a407b86370b5e009c00a85c10d66062445288bb12b2436416d48a582b61aa4730489f8c02340a44cc2fb044a384a228c0e308a1224e1dd864f120921ce04d813490af20640e04851810204da117c22f1e350b6e4bb82db11b1209e2b4856b11c50f761d383dc903f0fd41f984b508bd206e3698f931999111e22383f507e63b2c76a842d1db9206649d8193119d203e1c985d4901b0e542ea42498492164222dc3f308b63b4a3e0c3c30f81202e03788a48fff01bc42b47ed80de227a3dcc3f507e61ee47b3842d0fd710d46ec47c18e36464207bc71701ed1ee61fa83f31ebe0e0c7b840f78b0203da3dbd29d02b23c123cbc2f9244103de8dc83f5003a0fdc01180f685c73fdc1e940f78c96129c1718c1d01ed188e1e482e885c712ec1fa83f70b020b8a271d2c922b2138a06bc0d70c4637423c1c6a91ca91dfe18991388eaf0ff476540d781ae10d421d8f508e9f10bc6cc472d872a459a37cc39b0eae45ca37bcfa122e51a367d581ee8cd712ec77146618782466222dc3f51db6116c2168ee88c033f042c845ff87762c722fecccb19923e9a2f8cd9f04a63a9a2f7c06f117d179692c8e2a8bb71fcc7ca91728ba745cc48a45d1895e163a2cac56922f1154e23c84dd03d5153e7ff88fe8a1b000466c8d5704ce3452283c3c1221d0d561aa81808a0b0c4c8a140d590361d3c06a44e987fa2562264c53f07b1131e1d2917089274274270448d83263912228c3c51f2d04a6094806f22ea157c29688b4882f15d467242878ce219f4159412987ea0a1a037c3f500de04a4143c28708a2105c658842b05a911461fa8cb3085a10ac22d8cba882f105c21282d4850f0fcc6568ed31956105a094c06f085216dc1fa801d07e6114422d81291d923b3421a8d93050e076475c825f1fd23a6a143c01d002a0222094c06f08a2116c214801d091a10bc2168edd1b32124c75f84c7013604a43a490930eda1dd472887f310861644858832f050d131e037848d085a114422d8edd1dd2383423c86711dc9124e00e8015033d1236037842907ea114476a845b1dae3b6c21d8d9507ea007400a86ef1d76021c09682711d59116e1fa845b1daa19dc76d445b88b610a41f4801d002a10bc3758ee31b3e1b643728ef91dee174c34586610cda021c044906d1dea3bc409181b51ce638dc02984f7000d116e1f98ed30cee3b2a228c06f084a1bac223c3f507e6111c76484311d99111e21584371dad10961fa83f31da610ac76d43838876378209fc21704320daa05dc3a31d8501be1c180bb084a04fc03781e9088e11447278533252511464ba81590a662262223c0bb084a0e0c4ba8fb9050e) (ReplayFast.packedGroup 6 0x21f61c980a31f461ef2390c5690e7a45ca346c5770e420f0c38840d581aa18f22dbc3930d1a16da43ac1511c3521be7c88f8090db0edc433c38f25c521762bc8847000a13f2329c3b70e09138e0b084e28ca3064c1f342ad8ca6194422342a385460ab41c54859812600fc00248559f2e1d761b681fa83370bf486a91d8828305043ca875d0335058e63d81630e91214e261856709f50b5e30282d7048d00160028f9880970014025484f800a37ca413c0051b55202e002936a850b001414247ff800a31d23e5c005269d1ee60028fb28eb700148fa4733800a480a397c00526a51c4e00292168cbf001477d4643800a42ba31fc005250517f600291128baf00146a645d3800a1c4a2e4c0051bf91716002863e8b7b001489945af800a41022d1c0052409159600285a28ab3001464c454f800a175a289c00522f5143e002864289ef00148f944f1800a3f42274c00522d513560028d1a8577001415d42d3800a0b4a241c0052055111e00285c48053001401444258afa1d6a172c30b05c910662b481e687ef04740fd43e5807a10220d4c3f703520f941358ca6882f0c0c04343f799761bac66543f58072016c0a281af0a2606221f9cad1178a3ee460243e9950a2c041c3cfb9164106a61c383e91946332c33e83870352000464f825519350e1e1c38cba851f049c83b41a987e6332c0d48667194506a61f98ca3051e06a47e443f3870e32ec1f4c26707cb000464d43878dda332a16dc36d07b10b562ac850f09410a1e1da839303e21db424c8f9c83db05640f64249a04a3e4c488422f8842427a094c00501663e6a08fce671b2206dc72540f79b9a37442188dce8123004482f40239d9e1374776401d9d2e00746cc82591d3d0076139825b1b1900561a682f907ad001607b801d0a6624bc00e852b0122005400288d90252250c1f984ab07fa12ec76540158122008c09489431292047c3f88005076e3e444138014823f04a44a18005104e1632080c2fd2441024609489430046001416d83f5012212a425888590b5e1282048c005012221644a4812912861fb401140918252250c01189490b221fc47c8801d0a56148c1db8005104e077c1028f81012224440638101003a14ac49a410180a6252409489430046001400e8523076e16443f888450cbe16542f987f30fb21f2441383e90202214c1fe811f0f4611ec23e81430c36028431e88150e65047e2f9853b0c3a138426f863d02761a2c4098fe30e5e173c0188482820325240948943004616443f888450b2a1fdc3e283f507e613dc1fe8f651ebe1104375867d02021352048c1291286008c4a485910fe20edc7c88005104e08147c0805303be211432f85950be61fdc3e287f30fb20fa4427886d10de130c35b819509ee438c30e809107fa10fc22084e109be1724016917c802b153c1024005800a14ac00e400581ee217416d83f707ea160c24e84a9003a3f341f28523000a1ee401189fd0ffe202c45782f723f5001600e81291286148c12487f31f2a14cc49784250dde1b843758447000a174c49a40058cfa04a44a1801d002a3e7c8d18d070a7e0ddc7cb84fd023e43dc002406f8fb61f2a011c0231259007600e894305aa00744a182db082d007603785870832008c00e801507e613c444788b310ce03dc2b287f10fe63e447ca82870ac225648b98919045e147c042895109d201cc0768dde845f16f41178534850f008c27880f70aca1fc47c8806f1166078442a85bd247a008c27885650fe63e5403788b30a9a0e1c14385fc870f008c1c34855804615943f98f9500de22cc0f0857b1f4e332c14383879ffe23ca143c1e11f4e0e1c00082db07ea0fdc1d68287093913c642a841901ee21d444e82ff09e21592435c4af1b79215620c83b70fda21541ca885798de0cde3fe87b3066d1fb617f8f848acb0b6c1fa83f70ac917be6378ff70b6d15962c685910aca12a424e44ed871e13b22dec023111e258c469883512bd13b61a783d288b70d8482582c71639106620c84250dd612ec223441990ba008c22d89510832008c07b896311a60ef416d83f5096a12840628c6288b70f9422d88d509da16be062836088b70b6c1fa845b096a1e9222dc2db0b7a16bc1fa83f3096a128422d8cdb0c6a186422f81210d05116e1fa82db096a128406283610fd90f9625d83e4882f12a420b4425884a116a2dbc393067512fe06284be8a9f0314276c2db07ea048a25fd3511d6509961e08e3e804709948a2802287f302dc158426580461c9418782db003a0054132840b011212fc1fc8425125d0fe600e85b700461c9418783f91fb237bc7a282591e4d12fe25d8264881712fc1ba426580461c94187808d003a005404185b700461c9418783f91fb216bc1ab82391e321bc46d4826504e63c2a1fcc02305b616dc1df8281231108ee2b485d0845f0b6c1fa83f70b0612cc24e412389761282011c129128603dc011822f095217bc2b4806f237e2282013d1830fe5008e01188410f9e04a44a1822f09521642011c72505b616f42d7863500460c4c34086f10119008e392812901ee048c205822f002a008c05e80271186153c4a184a90ad6163c3f883f507ee12cc11d8ca4804f0e9c01380150cc20624745423b8af614d2091c1e1024615847d38857219e335400a85af0476054409489430aca102c11784a9004e))) (q (q (ReplayFast.packedGroup 6 0x1164031404d805a04b400f8ed1198a01544768041009904b63fd8ee71d8a24d449b40558ff63b9c00f8ed1198a331c006805d1b3a09d47628055054e013202ac2a5046608dc19a85ab05a2091a016c01f1da21fec7738cc5198e00b46ce827304ea09841368eb51d8a3a9474980551dc203ec77784791c1e0104153812b211223b207dc5e1055233dc11a800d0672407202ac01f1da211d4707892d0ff63b9c13682af1d2500b60168ea50ff63b9c00f8ed101f63a4c133826b1d6a3b141c28e0f03b20b8402a40fb805a3a9402e87fb1dce00ec07d819f1d6903ee788801f1da20e1409680639c1e015623a8ee08093099c0cf803b1d2500b600f8ed1005a3a4c3fd8ee704b63ad41258eef0092013623c8e0e80931fec773825f1d8a096c1478eb4805b1fec12a8ee6803f007c6ce802d08ae3b9a016c02d003e11546ce401f803e012483c8ee68093007c13684eb22163a4a016c01f005a3b140248e9304da09546ce81cd1d4901262f38388805b007c023827504d6097c6ce8e931d4a247c2f3910102f208e200fc7fb1dce015475a801f1d8a00b413a826b04be36747498ea5007a179c11b805d082e40c2016c01f1d8a1fec7738455126d007e02a8eb50ff63b9c72b8cc5003e3a943028d9d0f7e00b474980490bce3f144768fbf1db2018c0338e0f086a38d473882d701f606dc02647bf803e3a943028d9d0ff609b47734605807a11540ec90a0803f1fec7738faf0ff63b9c130801f1b3917d61368d9c80ab1fec77385f51d26012430280551c6a016422a819f84e2067a302c93b1b3917d63fd82671dcd01563fd8ee700aa099c74940558ff63b9c49d8d9d128601747e28fe91db2181402a8ef30f0210a48478c3d0f7e383c40a82af0bea3bba4a1c7fb1dce096c752493b8ff609cc773404d809a3bca0cfc19f1d8924de13a8d9c926b3b141358e9304963bbc498c45508b23b44497c4731dc124b62398eee924f0c147d8475d8416082429f875c924b004400681ae923f00ec850491da2e62a1a48dc1e509d2013a426c569076e0d4c42643418682340a48cc3931ff10dd63918374854700041514661874619821c1c437070524562b58d22824b00e40924033866200ca489d05d215917f62bd85fc920b32046af48278756209a142c5d70509240e000927891fb0e7c6a948f7814e4772476c00121f123a666a90c68b7b00046d34221844216f22b2c7170ac915f62be86c90e2104061da810085d30f0c38d82e8913b41cc44e882885c70b8c2c643f9875a0fe2465cc4f058e469a45cc21d1d4e086c74a82c505963adc71b812104a6367a453c21d1d4e086c74a824f1d6d226e10e8ea70cce3a8a44ac4270941221625f8eb31c660b14714487b9f5e3a9207fc393076a15ac40783d501fe484a40ec21d043645547014719876e48022dcc3990dcd068e85a85b90036009409884a1034606bc04084268347004c00d81a3083602221a0c76d0d95008e28d80230e320db429883408e33207438c91cc86830d0400980250442086c29286e9168d21d61a386e9067d20764428023103a0d2c2988341075222ac10d887506a60be443d48758bbe4afc34f87ab10ea0d12442c81d0a620d4c44d481d8a62008c455881d0752008c4a283b711292076012801b035e22ac1c98937114e2074442881b1195229e4a283b711da21f4430481d8af2008c455912709fa27f41b68895103a23f244ac3930442086c43b919f0b6d22462609096910315dc8dd479d8c4a4bda1b2c6b106ca1e7243bd2bb07a5217e627920b234d1ace16582c71e25170e2b4870a8b7f1b7461042c1908a1e84160870a8b6308941768f06889315ac6b1440d8dda087422441839f821d22011c5310b7e16c400980250b86086c0c1855f00461494359818907b20eb431a840d10be18bc43d815b11ed217e74883311dd910367298e550d5218bc47b402383061034298885f22ae149447485bf0b62004c01285c30d66062448f8fdf0c6a18bc0118e52830714c42d88013004a170c0c185250d6621dc44088a7123e05643918e58910322040ad81571171220672a86a912611e0e3178c7e89bb1c8c8cd440d8a5a16c400985310a4a103401281890b861acc07c801b010a1c8c10d878309ba01cc828888089bb086c6c98d7f209e366c26e891e8f07004c01281890b62170c3598891123625940ad878290ef14c443b889491ff087410d88f59d0e362c74f82531d1d23ce10e821b1d2a3a9c12a824f1dd219ec75b4375897a0dd2471c3b70d631ac48b9487791023ee443b481180e60712358c8430f6613b21a0c013004a088410d8341067e1ac40c241079af233ac4088d7b020e37fa46ec0a7014a2a7246cc06100d2429246ac8d51b0e39f40de8e4691ab23546c081bb1cb523560dc81b71b9d1d6608b87590b1d234e11f89f4914b0b9c88385a28a77005c00688a483db05640f683fd0ee21dbc3e687db08fa14ec27048cf87660bbc98c48c7876a0bdc90a8d62908f0f1442348c383263bfa45fc637094922ee07290b4916b0f140718208916718bc44748af895e175242ec3c510b922a61fe84ad1ed522962bc864301be082a3abc4ad0ead22863ac8116913b03640024859874e157c88c885907b115662c18f9724ea1562365c56720251b2636586c9088d2166115885919a1223e1ca916307a9) (ReplayFast.packedGroup 6 0x49d43ad489189e62274448406f909e0fac1f883ef19b623ec3178c7f12460eac6a181fb02a2026c270806f090122e626c84f3109e0fac1f8889d047e224449187d702b613820dbc1b709e6136442783eb07da3b246c9844b0a6906de0db888c8beb08fc49141b789b213cc44e856d07d60fc444885f50fae06da455c88d11561364279889c836f06dc27048b180be368480b489d909e0fac1f68caf113a32a2455c8910fe2319a453c7250cc1228e1e080fb219d22363898947111a233244ec4430a69226e1898fc6911b223461086b510ba226c1f883ed09f23f0c633488d8e3621741f583f1111a13843ec87f318ce226e427889d1245223642e884f07e20fb41f7889b122e248c1ca85670b1a438c3f887fd06d21f7c3d9888c913722742b3889b0b192276427823f262a21c244dc3f107da0fbc3f887fd0fbe1e8c3d984fb06d20d8c0dc83d3125522461f883ef0ada1e8a2fac3f107da17d2446c4fb03720f4a444c1a90ab521ee1e482d090c31cc48868dc489ab0eb47c580b107b202e426a485d87d60fc48b986a9203521668868f8a909f1494296851b0e460fac1f68edb1da6209e2048407001a368240ec165081920661c9834f2136340a0ebc0a5210a075c17592d08ff70bfc84245f58bea1f8427d47ef9ffe18bc3e5c83f0f9a12023dfc76d0e8d1cce3948e3e8e5f15e42af859c8e2715bc0ef83f107de1e643f087128e570bdc8424715a25a1f4a389c3f107da064c27d46c980e20d440e246678b021c5232fc2a10b79190e7ae8df904ba3caa020c041005118fe6078adb1f722f42305c91d14fd18167c888451195180611d85fd9f8216e22fac3ef07e21e6229bd173107a210429b85f18f9e16322f3c3ad016e249a2ebceb91d7e10b475d45d380ca201a2e4c165025117162b4856b165516be2af88908b471804643457d85ee3fea2b2c8d3178515661d681fa8a9f12a438c453b8a76153c506816114d9153e0ab815b159d14ee5588a4f02b22f0208dc11b24dd004e00985588a27004c48d450f802615f227bc013113913c6009853a855b004c15644e980261b2226ac01310b9132600988588253004c094400580260012025c01300951166009884e88af004c413428580260a1222ac0130f95111e00987328853004c397441780261c4a206c0130cbd0e260098642870b004c31f4339802617f219ac0130bad0b5e00985d285a7004c2e442d18026171215dc0130b5d0abe00985a2854b004c2b2428f8026153a139c0130a2509c6009850e84db004c27b4267802613c2125c01309d108de00984d4843b004c15d421b80260b4a0e6c013088d00a6009802880bb0f1c1234013802601742068013043a086c13186eb00b9068e0fa81f706da03ee29f84fc80bb004c4534035871e1c62011c64b0d0d008674a801b9dd2095475340138046087410d805d0026049c2f84013839a008c25d813100ba004c01081cd004612ec10d801b0cc608dc07d8255006903ee10e824a806b3de471184771ef5006e00d90ab006a1282010c023062230e2009c02100460c4400980c1034603ec45541a380ba384207dc02306220c2c07d80ab11c903ee02e8023043a086c7538e951172095477a86631dd1017602e81cd004612ec189831106160bac10e821b0cce19cc33c90ab0942068c093881d229a099c136827104e603ec98c88e484e70ecc1da88c484e3008c18588a301f711dc07d426d91de02ac4584267803600d601a81f6834719e447f405d8046073425d821b00ba049c0d186370cce198c44d8e9504aa3ba2125cf2d1e4e11dc70b4239873e3ffc3179134846f3a3470a84771e1908d640c8da91e02098478541cd8046048402ec21d043601720d5c4af1ff9067e31b915c830b12bc38c40258ad6231a011c0230e4a00920bcd13d22e5008e011802584363a5410e8ea7003617c447982551dc63ba4337903f1de211cc7694023804624fc33e8679043a086c8a684af10c1008e012918700450096298886102f22344446801300360094296851b010a25344ae81ab00e64a1a0bcc1790abe15e425b888882f314c443088b1111a004c00d80250a5a02144a6852500e6061492d8954825b06348da40fb843a086c7488ea11c6209541658ee50cc63baa031ce951dd209b46cf405d91ea19e42f84055803a1bb475b8d9f04b23a9a028d1610c121c32024c13b00a61caa016c053011e42fa00fc01f1da21fec773802d085a10dc21d8ed91dc236740248eb51f8a014443d40498ff63b9c00f8ed1005a10ec6ce842d1db2017c2148048809b132427e402d809a3bbc02a802d1b3901560968ea50ff63b9c6628cc704e609d41368eb51d8a03ec749402d809a3bbc0968ea5005a1fec773801f1da201740318e9304ce09ac75a80551d89018e0268eef025a3a9402e802d00c63bcc3fd8ee7198a092c15785e1007642e475a8e0f04723fa4138860b1d8a3b644818c3d20620b7471a412d8ff63b9c130825504b63674749824b1d69018e3fd8ee700c63ad40968ea504c209546ce824b1d2504b60318eb50ff63b9c6628cc7025a03ec80f85f51d25018e3fd8ee704e6096c6ce90a31d4901363fd8ee7009a3ad41398d9d126200b2026c02d003e3b443fd8ee7009a3a941308d9d08b224ba026c02d003e3b443fd8ee7025a0134749826d1b3a017402ac1d90fde)) (q (ReplayFast.packedGroup 6 0x1fcc4228f9519223374380868b0be6173c3148800850f2c6c5128b2f072a0edc143830505fe0d4c426888f0e323adc75486370c4a12a43768682850f43145744025850e1d7c4f284990f860e540128b888f8715ac5c984491f221fc42c7879b895214f224cc9e50ad61e6c1ca90c509311e6e5af891517251d7e4f28b1b15ee1cae43590248a7b1c5c29e428793ca087c3af82870e551dd61ca80248e572ffc1ca872a850f06645c9810b872a03fe17f88ae81fb0a1c07f80fd02164cfa3afcb1b15ee2cbc3adc395030b0bdc0c2472b9752231c5ff4499967a231c5af43ef97d21cac8c989e50e561d7c3ad8a7907de170450843ef877a0c249698a3523b212641f7475b8b822fac184875a8ebf27943af872a8ec33edc3f9475f8e4a44ac035875e8e9b0f0c38d919883330664488472b96221d344f2872b16211d7e5448ae926ba1f0a3adc3bd0e4a44e475b8499157e340c5d8474d8e9a48ec53c474d8e9a27942b584af0e651d3691d8ba88e67033c1dc807105ea314a395c71503333e440cc471592222e22388cf0721d23722382d1a91fc2019c86646c18e36450207dd2731f3e468c0b9854101620e2407d8377029e103235dc6bf05090b5e2c087110d7e0b5a2fac359248116ee1e087328b4b0e542d245a787420bcc7fd45a585e61c622d0c71d0b3f12dc29ed0570c961afc42d8273050a185c33f451585e60f5227dc2bd0c96415c77a82c7058a38dc3a68ea689f30bbc8c28fe489ef0bbc7f244cf9fc6133a275c3bf0e4a3f1a240c0030ae20ef41c783d50f52211438587090be61d2c44786a30d4e20ba1f8c72900d50fbe3928eb683030c041ab8180801304a498340038012000c4a341b78ed61fc441b83ee801342dc4668009036d0fbe0f892530b1d000e00183a1000606dc240877503e215a41f883ef23e21fcc2c781dd0f3621049294493a4a64cda240c003036e07741f883ef0ad214f222cc6c70d820732221c3b30e55103e1d680b703f908462bf826d04210fb62b58395076a163c1ea810504090fae1e484f686d320c427243638c5e345a0ccc7f1047501be2bf84cd0ac207841058f9710aa09b41be90628007000c4568199036e24e40378523110d024e1d6914680df24e42b483eb07e20fb41f7800900de438c2c683630fe63e5437f8ca9195e110c4748781192e43fc0498c8306622322037c36910ba13642b483f107de438c207815100de245c1d583eb07da32a465781f508864432037c56906a601ba1b4c45906d2255a22cc9390ad20fc41f790e306c610641b4862f11e2116498f886488b316343fb87c507d60fb49938515129d0da61f883ef0ad2438c1b1858d0fe63e5437f83690e0a169c2d0859f0eb6208c355440f87d60fc4249858c868f205c35e40938afe0fac1f6850707823a2c04984fd08b2010c2848ec884130f0c38f889a834749cc15d41998006251c4278199238625ea0ccc009238642dc46d41758e4a0c3c86c41699ffe0bbc97d404b89a606940b590ca801315ac1a34003915a012c0b48175034608244318567036a0fac1f78003095e16248df87f311e21f241d691b308f9000e2b385a70012000c1f885a10b4a0fb41a3858d0fe21ff43ef87b309f213ec81281990ebe1d8440a882d0d7612bc31e87628413068c427887112c2103c47d862f014e0822207c84f1faa25cc427885d0be908261f583ef0f964bda0d1c84f128205d4745809b07d60fbc2b38209034612ac29988688413159c745809b07d60fbc25781a388fa1f243f9858882eb05cc0ba884f034605d40b883eb07e20fb41f7856721c632a42dd8cae8347103c4b941698096068c7ea81f921160dbc1b680b3015a05a404d884f07d60fc41f7820911be23ec0ef856f0c5e1e8c3e384808413159c1a387ee82d305a406c83890411068e02584eb034605441f583f1126613843eb87df0fde05cc427840f02e605940b8815107da214c0c687150ebb03643ae41a3909e0fc41f687e112e6235c2b387ef03ea068c1d6818d11f213ec3f18ffe8fc3213c3f088df112202cc056888d107a2582448c84f07d60fc48d181f512460eb435488fb09be20c466e488d909e0fac1f7809b016602b405b838911f622d4317890f090235448de47e18ace0fc41f687ef234607d41d6888d0fc213ec0c681a310ba2322446c3eb07e21f647ca84df0d523ffc47547ef813602cc05680b70fde0e2445d47ef87d60fbc3f788c0907b0e2445144eb89d6012a2ddc443081113ae2b781df109e0fac1f883ef09d6468c635809b0f461f1c1a385bb11f513ae2b781df068e213c4b984eb1245036606f80d900511c561f888d7107a2322389c3c5055e0822275c3eb07e20fbc35487148097012c443434787e20fbc0ef90e28097012c456406f872a1c4a025c4f3036e159c1a3806f009624ac1f583f107de0e548718713113a32a40dc84eb19051d6e1c7834f0e270fc41f782e306d2438a025c3a70326063402583d90ac2228c46b404b832623340c690cd0e26012c499473f8ece1b22389c06512660fac1f684eb1d9116ee3178480868f06dc1f683f10ace13ec39f87f50b1906de427894080df213c389888d115622f446f81b700de22e4438406f909e01bc29f8545068e103e42e8922868f136488583eb07e20eac2dd840f11221f5c2708151068e07d41bb837f015a) (ReplayFast.packedGroup 6 0x12bc2b481788fc71f8c13641a38096068a3a1c56b0e861122410c019001a0622017c039005d205e273876510211a0617586808a9f0bac2a74815817200a22a5c393071e2aca0e1c07100930d440e14025804a01242a5880185d6450a3f4c39502ba33322a5c04913ca0bfc5eb404d878a0a041d687ef009a1c4c15783890a963e5a026c19d02ca01323e1c3c109ab1c948c84271873207c2024c0490a620092024c271057a012426a89790f862cb47e587d118211356024839513ca1f0c3f4821f09aa3ce23f4cfcb04e11f0e7e68270868f0d1c31e41f983f2192c38b836d246509c65f48049004a27941388395020e21ac1ea427193ca42dc3f482710f621f3c11d87c28fd342dc13887ab0eda20047f687e8900309c43d58f95246a0e547ea84af0e32303407d86a9179d1fbe1d693088fd31ec43e790b704762b623f3cb050d522c9a3f2c0b10a8210341c4814e809300940248bd70612450a3ebc3a50ebf0d6c923435586020d5225fc3750e2909ae3b68dc2822b09d46db4049804a045402441998a7e437a08ac9e506b604540cc84bf04d62e9c56b8b710eaf1d1c91184c484d748ec13544bf93ca0e9418792b104d62e9c56b8b2d18220b9e952874684d712bc135823b165e2b645d48297814a033c173426b8fe21fcc7c8876d0e8e2a9c2248a8883331c941ad8ccf074e46448a08377061e0a5c9878199174e2f345b88c0b0d52410a0cccec71d2a12bc771867b04d63ba208ac72506b627941328373017e1c9470880a7014a2a62024c9e517fa2e4c2578049163606642b583b9019e24545ff8c5316be14f4259807517e101265fe89e5172646c45af811500922b2208ac7470eda1fcc11d90b717fd01264f28fd517ee0eb42578b93216e2ffc1dd823b094a1fcc3fb86371f2a1d548b98bbb02e6468c1ac927304420cfc04d82a7022a4bf425f40258092279401280c90ebe289444b8757148a220453c87d585fe1f462b883b5072a223c3a583d50c56189c3d4884522f2469c2f9868b0e6d1f1e05282e68ebf431451a8757217629123abc443230e2842024c9e5019201243ab47378c7a205439b4757a18a2d52355c3b717d5181e35588210b3d0126064802500920c144f28723241113561db83b5165d09ee35e87e90b3d075e2af84d4809303244f2802503ae09ec3a387710eda1e343d580490e3a12dc325905720b642ac3d280650c0e14b421340498092431459e404985ee131495f8b728007000c024402d800600b20b1c00302c5055600181548017000c005473980061ce2003c003000d1cde00187d48e2b000c3f346ad80063f8a2d4c0030b51167e00187e486eb000c39b427b804a03240eb89e50e4609ec296852506ea2cf45cd8ba105fa18bc05384ad07fa1f4422b437585ee0e54862902515d22d943d587af019e01cc7ca875524a909ee25b872f0f8d075e13d89e50e46167c2928723096e0dd45d48ba1076e07b40eb861917350dd67f6876d0f560bdc95f8bea84f70dd439189e5096e14942cf852d0d5a09ec5538ba117360eb4430875684f74094860827a8d5b2a2442c86ac84f70bdc12480cf180e01cc13d46ad964e1d5c59143758e4612dc3978abe820f0ed41d98af6819329740648bd7004a2afc35683090e52279438180bf0aea12dc32783750d0e1a140458617020e18d42e98f7c8e070c241df872905021bf625b864f0d0e18548c446ad93ca1d1c052876b1f221ab491d86fd0e2a2faa37ec525164e07b42968b228d5b1ca41e086611c7e149405f81871c02055c0ac8bc6899f1aa438144c585e209f447e447f8d5a1abc19a41ed814a12b40f6445780e64bca201c1591b810b9e7c3874882334434398883a8193461c012cbe90ebe00944f280c914ce0b9c52290bb02310b9e81287b10f9e42dc11d8a788233431451a40c9804a279406484af023109c681292bf1751046685b89e505fe0e5438c8bea819327943af8025019242ec5af84af1ffe03be31780a7107e21043e687cf080611fa064c025216e1d7c5c987d713ca000c5ff83bb23d6256c11d84af0fe21fcc25288451f2a18e431d870901922eec1cd87010dfe18ac35184ce8193000c5ff83bb23d608ec3f888450e1212bc252863b0c721fdc3aa87f31f2a1f644ad82f500e2045c08c80c9019a026c050817f17ee03bc37e862b08f2137c34884c522f903be001868b0d4a133a074c30505020eb41e281e31a6640dc6f3827105ce229407780e908ae48b23f1c4692519115e2a284568faf1d7c4f28025216e1f5c7e687e305fe34bc2218ba88fc72ffc3f0c7470eda1fcc11d47d795922b643ad8fcd154d1f1e8628a988ebf2fa43af8fcd00491d7e91d802513ca1d7c5228a7907821f1c5088175236228d23e3c5690f8e180452947c7850e479451a475f8ebe27940ba8beb095e1f1a3e5c08b00e20bd46e447c78ad2163c3f9876d0e8e2afa3afc9e5114e1c943af83a721b24c3c74a84af1dc619ec038923f00351d7e4f288a70f8e12bc2b489e50b1e1fcc3b6875f23b2340c5a4475f93ca1d7c55347c797522b645b98bcf05e20e848ec80a304fa1dc43c6822505250a1e39282868ebf46c454c43ef8e4a4362088c119058e0442143c30f06f500965f483ef004a3f2c4f283ef004a0a1c085875e8f8743145b9475f87de2f5a24cc003073e0ef42c784a50fe2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9aa108d28f04210ace3c08c9d056516f61e08642856316f41584775a6024032108d24f0421190e2bd84fd034a0aea137d2db056d095e4608dbf04de095a2f5c5550bd5094694d825104be4932128ce8f04a23a7a08ac643022a37541308f228ed306ec6bf47498e4a01020a3c1e5028d1b565278a710e4229b202ac08b00a9095e12b8db08d6314248524613a5fe003c0c440998052068c04c45f98daa14422f5c4d10d3624340e645d197f62efc53585d10a3e2fd22e8c6a902b60ff427387dd0ed21b22202c647066a17a420288aa8b972b3484687488b0f16347e08c86865f2f541fe8bd280af1a1c342861504e50106020927f0a2e148c28f88ab0bd217ac30a8421051a3b4c7748edb0b9610b4309907100ad0a3604580f281db0edc58a4085818a313a020c517010a01042fc8085065e470c2c3828d0a4603b40754587810a0cbc02087ed238617441829208865f021402091c30d62161c1468523065e061c4168e5902b2056c55746b1808202142fcc523030e0cf472c4587a17602142c3852309e6213a2c3d1c30b0e148c35845d18ba203f42218afa8ba32aac3ba8a8c8b0f161c55b40418a2e01022c3c4431701104e209843513ae27ac4c6899f0956227a21ac9fd133a2754433898a8827104c25784350ad2163c3f9876d0e8e2ae221ac5f914d5104e2098569086a12c42c787fd0f660bfc95f4435872a12bc2b4858f0e321fcc17b876d14822a946818b7a882727f425788911b7a4d2a197c7e1158d0a365fd8bbf1f722b32020c523008109ee43789fa81d72bfc58c8871143d0106020851f03521bbc37086eb0daa02148e1857b0b0e158c07584a90cfa19c433285910fe21fcc7c8876d051a17442098511213e1544062827b194a10d213dc32f0ad60d8413d85f9977e227c566432f865e2caa209c18d0825174645e85368827104c80584358fda2132209c413065e15ac2e8827b190e2b32197cb0910e228a2075c5870ac606a40c385f9065e12c40758434865f061c19e84ab1c9d03ae27f850909e612c42c88e4f196a3b7c75e8e6b0fee23247f9832f03721f1442c8a1b1046295a020c6eb0daa147c0428587035215ec2b18863119a19f433888d109fa082c288836d06f203c407584d3056e010415948d183c615ec2808469091209b47cb836d06f2338415b48cd8bf212ac21aced51dba10d421684091d9510d676a8edd085a10d4765803d1b2d17e60c388cd0bf1218e0f1857b0a1213fc431820a919b14ec2578e4e919700f483748c9892a140a462c99f2592275a437c9a51f7227723a7c56b0b1e1fc443789de8bf326844f98fb913b1142e28585f9085a1d3a2fcced708763652285cec91d9a10d46c9441583ca48ba209cb2b1f022fea02bc4f3082610542fc80570a150cf619e89a31322055c4ed48c19b9e3c7412c8f328eef19f433b84d68bb31e042ec82688cb70adc15a8045090518c643581f48b0b0eb41ec450f8ad61dda042d1c30109142e00f850b1ce513a61e486310c6613a4287865b0b0922f64f1872113a9021604288bd13d11b1e0c680c50d8d22f604288c10a4631bc3fe87b3076e0e5445e48c1810a277a45ec3d306a6262a45cc9ed22e6275a29bc99313f627740ad89fb0a6e277244bc763112d045608a8642915b0bfc17a8b96914322842c848ab9a1e2412452c6e10dde0d0a3f5cf6707061fac7af489d876e225e1dd8b8290d702c44354891910e2982446c9fd14c213b48128b80910f0d3c5da487182b614da435c0b904d921962a18098909f213c3ad48639fe614421f6c8371082210c7c887cf0f660fb240ac4af267d15f61c7857c834702c440a4085834602140858bda8d8f49fc2f486c70c8e08ba2f4c273050a185c2f445d18ad609ec2e883b50ffa1ecc2768bb484f7295c41e8a76848717cc91a92f70d16090a042c1a30216145c29181a304761fc47c888450892313c8058c91234e031435a8637010a03b611d87f1108a469c31b8c910be61ad47c8900b031a313c06287f70f8a1fcc7ca84f304f62162042c18d0a4649cc93f851f10c6427c211808517a601cc0768d9e90c728fc1178d33050921665dc8a4d213e106c2088bb707fa4c9a13dc39b22e61bfc38089530b9e1a8c313827a907b12bc0bc482384761d8c99f87f10fe6032c7ca8007908a32447c88f81246a4bdc34585cf000d1cae5bc88231721068e395852303461fb458a43478be64bdc91a86270d420d1a3f1c23b0ffa1ecc9a392be8e57148c0d18b1f0a2e2c6441e8aff0a3e287c4748b1700e60ff40458d9283471f8c4318859034649cc5da41a3855e068c3958b8090b3145c1d686b1055e02e40fa804510b11ac64fe8a610d622f9a431c7e30a2e0eb42798863017249cc0fa804510ca3f343ad4865875a216442748638fc60abc43182af0a2e13cc0d1875b90ca1d6c5be4865876e15a42c68653163a1fcc3fe85f31f2a1ecc812886490d30e5438c4865872a1bfc38086a50d42189c480827a90c7145c427c823071e0edc257823b0e321ff417b87b309da290a3f1cbdb109e1f8c9398bac90b30a0418282b08fc7213c5d681a38afe012c0d1838510b21f8a42ec08521ee0164105485986f249d424142af8afe0f147cb84fd034a0aba427c51704761fcc7ca917317a9213657f883d90462c62417c4ab0b1120b65268a651047) (ReplayFast.packedGroup 6 0xffe33b8c6e831f470c12084ab173e13e45b4851723862c940c783611dfe22ac3634339a38612ac1208a41144229c41ca845a831f2c945e2856b031d0cde28f8007095e12ac03790b7066e0ce420083b707fd100602089cd09f226fa1ffd0b7067212ac28b856907fe2e141ca8ff905de2d421ffc569080a0ffc2f887b087ff13b45d7433989562f8a19bc4ab14b509061d983b7076a2bea118c39305c508be12287aa831f0d3c1c782e280df01bc003851f09562c5c5c78a630772050c7ca8fff16b6145c42788ab18c61b1c77f41438ad6404a037c0070a3e12ac53184ab095e27ac0728143158a012c037884e828712ac25789eb05aa2fd42b48245202505060ab8dc080570e8412087f2801f33f45b14007801e13cc8e1802b0282001c0a18afb076e15a41ca83370b1d001e5248a19076e15a43b1933f0b1e1fc43f98f911f2a080c0298006828715ac2c787fd0f661a6a0a0cb83005705040158dbd0939050600791c323ae00ac279858f0fe21fcc3fb8f910f8a0ffc1dd84a5184e18dc31d86b50802077c2878743201603140c6818f0286050428f909f0976104469b84610a2e1e6442786910d7a209426583fd00ee11020a0c00f2386475c200874302860ffc2c787f11f22402c0c683bb094a143c16580c5184e1ad431b802b24fe147c117909f084612ec0a08d3706721b8437784690a2e178c2f4841f0462202a200c3ff0776129431b800f0a3e100428b80ea8803003c8e191d7237e2b8c28b88ab10990ffe8e18bda8287010421a414189763f2479340d388020ffc25f402ba386003c01584f302821694514402ba386003c8eb888b14d6287c1dd84a5184e077c2c7850f0e8618dc31c863b0fe21fcc3fb80c501a603444c684bb0bae3e443e487c5094234dc5318203082211843cc81430d22145c53283fd08f611f4220843f0056171c25f469b86a64d7a33bc7fd0f6612720a0c3b50ad6163c3f88f9104061ff43d987f31f2a4cfc06981df101a0e5437f935f057e13bc34783270281199e25d80c509423f24359866685bf15ac16f46238fe63e542fccfff169d175e25a90c88b5706940d38128801f16ac00785d6871b43145a042d9936e481c4e9400f801e16ac020838d05b217443d587b11f2a1f3c97b858f0ad218bc4e245d189ee26ea007c5ab001e188a2d5c38d0ba24c544fe85ab166a315431791bf1542345c2b4804b112116ae1c685d1262a28f44fe85ab1542174451e85a30a2e2e1a2d5c0e50afe0eb405b804b049a07d42d58c35117609b402287ab06f20ae47ca879c8ba303941c685f9262a0e5425d85d10cee012c448835d1d7919de07283950976174456188cf16b10b561e480e505a917e61c683b301ca4c541ca84bb0ba2145c20288911b7a0f4a202c4bb01ca49fc20284a1219210842fc4405a4fe191c20285e90a3e1022333ce411e8612841618fc91e490e361c68b8285ab192c25d82d50ccd0e3633b8041071a05bc2b491bf0cee010416c89bc8cef039498a84bb186a22ec71783b1034e2f6c02a84a505963a7220fc517083d19965b18c551599107e33285690b1e1fcc3b6841f237e2a52332cacd0b462fea2fcc8ab0bd105be0b789f08baf0b644e445d18ec61c6431b82c5058e12847e48e388b6733f46818b448b5713b45bb45559456315450245378696129e175826a893b0bcc7d64489945633f45024435a37e26f220fc3a119fa4a745ae441b84da13f20b4c39502d1037606e80e1082d104e23084a2871b188c98a800e80df15842bf806f01662152025c57f00960e3405980ad01b209b4105438d8afe012c190875d04da03641264321875605ec0fa42d9a3860b64020816f0ad20b7e8df8b4e85b3010416c82fd05ee2cd216cc869218a470c0208b58851b32845cb42899326481c4c2423d847a401a126cf9706f2219442a423da4fe1abc0e6416f972e46c45b140559f923f6432384a0801f147c146851f0352106c2bd804102de470c02a921b25fe003c95a925d079617e437785410aa21554266869b100a0ebc1c5809705b21ddc24e405580aa106c0b791c3018a15ec02080f105be12a433b823d09fa145c2fc86ef06da15043ba90df049a16ac2c887f31f2a0a2420f843485130e6c82a423d82de0b7c24481e3238606a411e9035082508f60b781a5040e015420d82df0cee12a407881e3018a06a402086ef0b221dd43f9823d1fb23e542da85ab0b660c84144838b071a107c41188b9236e26ea20fc4070b221ff43d991c309e6107c2eb850b00da228425385d10e5620b2253d3250eb6223220fc6d5109e27f4446875b07a50b7e0b780f100aa0b7c02a80410dde1bac3418f090e910b7e16f86ef0e9105be20d80550af6010443191c302de12a433284a70a9211a42fc818d0d8a418405e841f0e9e4d044da8869135d05be20d91c310c601542bd84a1208a18dc2fc86c502de145c29b48638836015485a81a7129649443ba4435886a22e2395c72b05e22d744388b448eb70d3c3ad48598ad2225c385484f97de21c45db441b88363f2402a835d0e931bac04584d68bff0e541714537904617fc29b4055862a010602080550e9244aa02ac041228a1d24020830f24a2023428f805484d73e54135484da4fe49442f48615253108468d482108eeb1dd400e4823930e273c43889c68f03022c00e426ba2a2)) (q (ReplayFast.packedGroup 6 0x1c01285690b1a1fcc7ca82c3074e114494a83c10026229c4f1881f13a9114601282c302ea26b2186c063061a15a42c687f31f2a114425782451ffe265a228c0630ad20c342f487e10b0d0cc62c687f31f2a0e6c19844018b1a1efc3f943318dfe16243fa87670fee1e1403882f50d920d443ac8331059609da186c30f074a0c341e0913e86bf001c012430d800e0094161830d0fc226b20e3c3031f6d03be2c687f30eda230c3708ac3086a17c41af8b8d038e07c2071c20b089e04ba06ec6470d0d023607186551169018e00380ef00c602348f580dd0b1a1fcc7ca840108a214fc66d85f8880302342008eb1011a0b0c5854401811a179c312870106be230c58540dd97ae023618584ea80c703bc003806323d602342c687f31f2a17e466d853f0a862f6c44e8b1d0c6e039425d84a2811b47ac2008bd7058616343f98f95011a3ffc571408d89760c4405b83ad263e04d40fa80dd01d501f60be81fd02da01f4133848322d101f6070807d0265018e00383130e4a0e9c89c8fc721b20de41d88063261e3a5404688c315c2089457e408d8e4a0c4c7e383b1011a2fac58e86f10c6e1af2333cfff15c103be34880ee8b4b3ffc54a44cb98aa2d7a077c00701de132c6178ab88b0f46fc54944cb957e1c1c186ca8105870ef446140ef800e03bc16184cb18ce1fcc3b68bdb0e4a1984186866a89972ffc395872506190b0e00380ef0586319c3f9876d1f2a340c67e84cb113a2e0c2fc8bad163a0c441d08419048a0ea431b86250cce09ac07284bb0d061bb472144cb8e4a19841868b42858715a400380ef185e22745c9858718aa06dc5fb8b5f108a0c4438580e5097618dc2508fc9058612ac2948bf088032c7c5cb86e117fd03be10f80ef17d6319c3f98b8d0eda3e543708d030b4a2c7c5848311099503be0778c670fe21fcc7c8876d106a340c67e8afd15c22c2c1d4828706ae0ddc64440ef97ae0c4c2c687f30eda340c67e80ef08022ba2077c0ef171110061d28401160903be1dd8b1d0c6e0c4c99980ef0ccd1cae62a8b728e0f2aac54686e18772230a34dc899140d067e3b58569033d04b618483ee800f001c7e6812c89e70bf41c888ae85bf12bc8df4243867a061c700412d825a470400341b398561fca096c69b025a164425781b30b1904b6096869b00821fcc7ca8243095e16942b486c484871fcc7ca9294825b15ac2c6856b0d36010400382bd09e61fc43f988451f2a04b436a84af05be1b1c2ca82430ec504b63f887f31f2a010418486d5095e21147c8856b025a1b1a36acfff13751b1e8df8b588af70c2c2bd864f09764604233c6870d0a119c30b86348d23193c34846c5a37e2b82348c30b01ce1a4235ec4bb0d0d1ace5718c5515051a6e34d80068d5f0e4453d400f801e2b3234dc30b01ce193c25d8137026a1a6c8ea803701111a6e07385d6825b217c7e2812c8d2312ec8d2467781ce193c8d244358fe61db421a41b7874206da335cd0319fa2d322f8c7f30eda168e6818bb4838f026c0e34307860e0efc073864f097647bc276c135026e00dc06044bf86260fba1ffca011436467451143f991360de489c806285b333f40558b9c84230bb43834063874e02dc1fc91531d15001e1088063000e0b6491d851f07fd0846003821100c612ac16c923b185e147c59284618ad60b8639e8ffe85b308441cf824f8c5e1062108c063095e12ac10880410a3e26fa108c24f00c612ac00382112476147c5cf4211800e093c03184ab185e084428f8af28423001c031824f06261c9425584a9077a08441d3889b22720de492482d908c2186459c424f80c6001c12782e90956147c5f1424f8776001c0318725062612a410883a71f8e44e475b837905b24c3c9248e95049e3a9a16cc0b707f20adc96a81388423001c03180ef8ad21c9418984ab0b1a2c743f98637048a102c55d4063897e0104003806304220ba416c84ed01de2d0216cc007097e0104031821104760a263f98f951ffe2cd2108d23b05b103c681d81f480c7001c39282e9097e01042c887f30eda17c41e0857f00c60a2417083a72572436407888a71dc619ec10892710b450b868d88d0a85130f0439280410a3e0a241d390d9114e3b8c170867b0422168e9878234851346c402087e11525018e39282e900820a2428f85a3074e43641b988a71dc60b84378930f00c5168e02082e90b221fcc7ca89b10ad246fc28b89c10b46265a2f8c5910fe63e54003872505d212fc02085f10e86169428f91b115ca145c573872107fa2b7c1ab85e31da517c625f8041000e0ba40d985e9a37e26ea2e3c0a726c516967ff8aec89db3ffc5a044cb874610061ab826a858b18dc7a28687058a0b1c200443f887e28a225fc0070e4a19aa23ec63321051186987900c85870b0c222c6b31c7a0b1471c443f951a227c5844435958633f45ac441f94e20ff453b412d908a3e442bd8ca5201632442a8812c880b23744d280ab138910067938dad1c850b0e7a18f25058639021ffc4af13ed0266241809887eb079497a4009802200221b2c17110390d1e1a7836481db0ed407643398082009219bc44511610ac61d1874c8237016408d41c79f6a0a041df8301009e0e94158418f872621da037c1c707e9001e28b800700de147c19b8339031e12ac8e1824109e60ffc5798b9902863e5458e83470ca5) (ReplayFast.packedGroup 6 0x20dc16e83b7111e0bfc4c142dd908a3e44470885f05ba469220fc4b70e4614b429282d71326107c17f8eaa85cb193c25b80e722fe0b9220bc6170c661a221fbc3f714b10fe635484e287ef297c1438417147a0fdc1fc8435087e110c39184b70e5e282221fc723088628041d684b70a4a14b451188611152288221ac3b70e46260c1ca82f31fca1d2c44787ab0eda3e5425b85250e5e26444c091730aa609144c48f6b0a5a22aa1fcc4350492262a1fbc3f709061c8c60e8a6087ef114425b843f07ee0fe47f6851b0ed64b3c01243f7887e0eb429e83f68907168451444518b42292221fc5a1132510d643f87d5130d105e52f8287062228f439182f31d6d101619a805687f3168450a4347876e1dac3b686051f390a1e52f834707f20a1c4c68a310c5e029c292852d14ca298c7ee91d111ed0fe61438405130a0bfc4408a3910f20af43e883f8880b0a1c44082f9218a10121fbc4b70a4a14b44308a71083e022c1fb440593260edc45943f99f9a285a1fbc4ad00ea3762143d12711020a1c5188a6b143e1c8c26e8a0b19fa1dac7c88c4f018a15ec1fb4287850e28ba16bcc811fd61a22143c4dd050e0edc16b43f78982193c29684a110120b92143c881050d0d1e52f834707ee28fc51590c5130d0fde990918709f226142218a02868f297c3918347145631548cd8a04868f28bc1cf862f04fa13e426e8a0b06630bb416c43218efa1312186c0ab255e33f2181c3b505af18bc17c888e8143012c05042c5945a4b7c51942b98972039409a42b7a2160ae2143cc551429087610e80a7014a280a10ec981015626120b1c13b02c5071e3d9935e838b0d349af41c18f5614520d9c2f91f0905fe0bf876a83230eec37d84ef0d6e1ae40664183869e0e3c1e7417f8fbe3e920a9d1cd06da415c25d864b0b0212847be87a5051e185c1fb86868223039425d88bb2156128482e8d4300d2105a075c6a9239d02861d680b706220c840fa8cdb02d614fc06c80e280430c3c1fc4013800e004c01080eb216e1c5c8e68fcb076204443d587b11f2a1f3c63380a109f22d52088c11118ce230c3f98f950ccd04461ca83d516aa0bbc5c440f189f22ba2046c3ad016e0232075c0070026008407585670b1a1fc43fe8f910f661b4c7dd90b7093a2bba075c02500c712ec29e40218042004c257871701f23b8c8e684b301161fe40398d9e80670ec49224021804200cc0038bd70ace188c2c6402180c603c42b3858d0fe63e5401980eb004217e2078c03301d60084028c00717ad00860099193002616041d383c30e360b5c30b930f00a20082075c033000e03ac07885670b1a1fcc3b68f950b661692078c4cb159103ae91d8012811b41d44148925043a07d2019c03300c6277c00990b70026001c8b6808c81b70c0c37a83c7245a0a041d4865722be036c289824b11ce1ee2046c0f117ad018e15880128067004c0038063011a2f5c4ef80eb22da00ca078cb830dc22c2a019c033016e159c2c687f31f2a0eb4188839b0e021c5c31282b706f24732075c0b7075a41d498f892501e102365eb85670b1a1fcc3b68bad1a062ae2031c4c7002500ce57f86e116f1004e00980eb0066018c0098007011a2fac2b3858d0fe23e4436981111f9a2c52088c5670b1a1ff43d980ef96b213dc5c640ed87220e3c5a6408d81da02344f483ad016e2fac2b388c30b1a1fd43b38b1524e607d40a8816b0eba06341a981c081db023444380ee811b0ec44fe80ed13d20a04181808c81df03bc2b385fe81df27945e7931f068e3032019c013006603ae25780eb0b2100ce0318013000e00cc5f5843518cd00ce0778beb0ace2b0c1c9858d0fe60ea401989fd038e27a2077c0ef0ace16343f9876d0b462b0a077c6ab179e219c56c40eb8ffa1ecc1a98fd2819b1cd42cf40a19ffe2cf204ec4f91531018e009839500c501f62b080b7075a0c4403e4063876e215a019c35305c5004e0098bdb0026018c11d87f31f2a00cc2fc40638066001c031801323d616343f98f951af901264de8cfd133d00ce0038063002647ac0198007004a0b0c4ef84af04761fc43f987f70fea21143ec87550ece0124585892901d22e0c42c86fb0c7218ec35b80eb17aa130c257807105ea0444450809d0142033407781530e72034c2d486a509bd03be26184e1037e064406940eb82fe026c03881108093001c4ef823b0fea1d9c0248bad217608ec3f88845095e2e0c198885880930eb401282c315fe03ac2b083d902a21b22019c0630026277c3f08ab88027018c0098007004a012425780330ace1b1a024c033000e00942b381b30b1900ce003803313d200940ba8049050e0ec44618b148093159c2c687f50ece01c458a8bb503260122019c00713d212bc019840501de2b6454e8567237d03be012818318cd00ce4f48339095e159c2c587f30eda00cc1e08287158616e45da4033861e27a419c8567095e44e4077843e8027018c009830c803f1fcc7ca86d48027001c00982c508a2009425785690b1a1fd43b387f70eaa0e9c39288a721b20dcc771930f0de20d2c37486690cea1b7474a8ee91dee3bd4778801f042617342f6861b0d6e16a439d864900e200cc0e24451800e00941618569002612bc36282c582ea004c2578007004a0b0c187872522561c942b4858d0fe2211457783bb0e160b1425987ca8027))) (q (q (ReplayFast.packedGroup 6 0x18e431687a10eda04fc0c8813d03dd007e0e080e3003e054498a8b8082a3038c0e08151003e0e340048a9e871b0edc2b480e30382054400f8c5512322ccc175809e8253004c51d400981ca160c61a88bb06da06740d081290012093420641c182a2038c00f81c1071902660498cdb0fde05942a18098871b22ec25d819d03420bc40948aac8383007c0a88393076612ec178809b266e1db40e042f1986a0de445d8c4722d20bc2066c13d0199054607180131495038e071801f045a0c8406f8aa117120d64365815107520c4413541518d961db47c18151072607c404d8359186a12ec7608c468643004c51e422d8a46001a0cfccfd1469038e00f931501c504c61c882ef243d04464678a3881c7044400f813101c505de1d48c3501520ddc2d64131875230d4054837702ee08b41ac833e81c7044400f80e30262004c0508a148263038c1d98007002629e42b3811585e62462071c111003e04540cf804b012602dc9398cdb02d61d7429f80d92496038c1ca854f0261067e0098a08822b044400f80e507260ecc18884bb026a026c92481f1033e2212088c01f0222045406fcf9f234602cc05680de822b007c08880e5186a4c6c45d837706da068427c8115153a2dcc1ac85671912404a08ac395152615a41d984bb00aa045431b85c325d621241a58c88822b0ecc44282eb07aa08bc38c4111803e0454190863700960442190c013076613e458e8a38822b045400982c989f2280a08ac8cf002628ba079d08906b212a485587a520ce308c7e480f3022908866839123044106161db887c803f061400f82c90642271c1c682ff138d0e362578868864342dc5c042c993920c8407d82c913fa0f443fd8aaa8643272485b838d076e0c8417e8b3487a30bfc190c5690e96223c95f88690b9e1ea425888450e16165430d85f30d1618f42998813120e1ab200fc321003d0e5e3f984a71ff10c861d982f3072a0c8419c42c9854a17d40bb887a83570bdc1d981aa803f0b240c28523004a007c63343218ace3fe2164c185072a0bdc1d98523004a159c79c4185a16e0e540098a3d13160614530425d876a1242061c1e30dea0f240618c211052097483a4239874e4c3a0afc2c91e06183c874911b09ad01761888b5706160c4c188805d25860c8202ec2eb06220c4c185823900ba0d341cb918502bd021631780848663373c6e884371b9508e65b0822504722d8213ac22516ad097604b869880bb4c5402e4085810a097412f82751b690976794825d1be10176189805c810b3d6c6e982611e410176198867900ba185c0429056866312ec02e864b0e2e19fa11ccb9504fa08e2190cb4b16fe05a45de424795d60894583405d8622091c148865d061619cc02e8321036a0d7202ec05d0e1d0c8602b86730cea19741488425066219bc8cb88f4848f0c44148865d061619bc33991970642109490c8247035a47fc73b8e7504aa39fa190c52b06410cc6040807b02422252190c30b0522091c19085dd239218d2190d1970ce619bc33a865d0de609a4090906909410c1e22788ba856f2494823414f99020ada06fc3890a8214fc27e820b06ee037c06c8447029d0bc603f838885cb12ec15942cb8616193c28640dd89760372164cf35223a3c0a0afc3d110720edc5d5402d8276057c01642798ae24b3204fc0a900fe027a13bc4bb1825026605b80d90eba068404c422981c200a2097c4b510a102a661a88bb06f206740d08389049645a204fc8bb01ca06740d08079849604ba005c2f92631000e17983930ae20edc1ea83470f521eac3d793371f063e444228785013e02a48058205234e324409d8053000618ec31c82c905960dd4005874506d61a4c38a873504520d3413c82770c2201e2095c11d025642aa16ec07b0051059e0b3817700510a0e1419168842f085c10c87a085b31c8c39742c58b3a0ace45d80e511b242ac85390a4851f18bc7ff8fef107d0a1e39282648487193432286c3231108760d68e7a831715fc20d408583160a3a02bca5f00ae021438185bb143a48ec5308243043a0b9c51e421d843a262a121d1371411087618787290982105c71f8f7f0de21b7437483770d0e416498e8334810b015c52f828704860fc416280bf06121ca410e80851406261415982dd0e8d0216394824306120fc416280bf01760a1c1728cfd0ed63e447e6852505b202141ff42e5843a260425b864f0d0a465c34d4287848602ec1f888810a4a0a1a16ec76b1f22313c06282d98aea12dc327846709450b1612183f1060d090e16e9137017e087416c82e50566090c5028a190c5e229c87d852514761aa452142b39406285c4538525030e0b12121c2430a5a022c6b3862f056601d450642439306229c292824285cb08741728a2b0912261c31787710f9a14945218fdd0a5a2902172c57105ca280c173898485cb0b944c0862f05650b7639484c1062644e47bf86f10d0e1a248b0919720190ace1ce827d05660b72172c3211ac50b7613e8981073a0cc216cd23b147229244c9875714290ace17882d8850f28e452b8a15233a29da02bca5f050e0fdc18287230502015c1b686fc80af0b741728723060a0a0425b864f0a5a149402b8687234a298c15986f114ca022c2da90ed07fa074a02bc723060a12dc327805685bb0c141408881096e42ec32782e50e461a14312841f25ee) (ReplayFast.packedGroup 6 0x2d4c4678b8681c72af404ecfcd003e0274964876d0f561fcc0718c6f01dd02766178fcd2636048c564809d154d038e61780e326362f5a071c1dd0ace130c0718161169e44a43b5876f0eda1e8c3ed87f3238e1622091c0e30ace039461a88bb0762063456181230f121fc42c484a905e2026c5498aa1157208940984123908a1f7c2e188530c6e104409140f380262872071cfcd003d021e1918087003e04ac07181c701e2159c079858d0ffa1ecc27b8b0a81c7036c28282b101b6072c191808701e2159c2c687f30eda071c095801f01e60e8c0718a80838f04ac191808701e2007c07981c715c6319c3fe87b30441071e0e3850501b5071e0958323010e03c42b3801f01e6071c571934107663c520e3c12b0646021c00f89a7038e0ac457641c782560c8c06d8087003e072c3f08a7a82570c8c06d81ef02e60eac04380f30772077c1ac812b04fa468c04d8288825709840f78323010e03cc06d81c7234604ac7cf41ef85c207bc191808701e603c42b3858d0fe61ff47ca87b309ee17e2170c0db1aaa0c8c04380f101e607bc17085670b1a1ff43d984f717b6038c55c42e183de0c8c04380f301e2036c1068505133a038c4f441ef8646021c07980db01e20984295923b0772077c2b38c6303de03145a984c30b0212ec325841321c50986191808701e609845a783950772116c5ac42618646021c07980db0a0a071a0f7c567041a16343fe87b30ba236920e3c20d1375028e7c881df040a085c051408781b614ac04341b3952a1d1c4de40879f9a036c0d980871f3e148c29f8ae101ea087c17040f58e2e46e2043c0db0366021c8e58f9e810f03d40d980db0396021c0bb89de81eb0c0c043c0871f9626ec3f68b58810f06cc7e680db169e0d640b98e8b211203d495180370a66021a0d9cfcd036609845738fcb15da15a453d83a10b1a10643f9876d1f2a07bc0f881c709b611c48f8426183662a4c19180db036a0af413081b3005a036c1e3918b169d0f1e05d89bc805b0ed41d0856b03be16341b08eff0fe61db409f802d014506ce1308fcd01b6118462a899523162a0c7e581b31519058e2b483b702c5090e1e387170485098613083dd01760fdc0858a9487ef15ac20043dd82ee098607c8fcd04c229ec05d8a8305fa3e147e58a8c84c3036c13091e50ace0e36291802484c33f3457041e7933e0ed43cb41c7a162337453d4181838e1ff20a8cf171b8e09847a540db87ee004c1ee8323025205440c080db000e087c1c685e70c4a29641ca81e6871b004c1fb83dd064604a406d800702a228740c08a59071a087c0e48a0883030f74191818102510fde0a8832302520f740c0801314b2287430682ff13150fc60d68e7287bb0c8c0948fcb000e054410f801307a316341cbc7f31f2a0e5a1d1ca8d136a476457643979ffe28ba1c6c3b514b1067e003819f14210d9e1ce8b9d0f79025e04b87b8868b1bbc2df4317802646fc51c42dd8dca0d1214dc1b90ed108b61168a1082a30c8c7e68129802604a407880fb003e1dfc63387f11f222874224898a825303ec0a8812900260a4e00f8a1c851b282c62a8a30845b315451a40f181e208b43bf802485133ffc1cf862f051109ae7ca814283b701fc16e40f181f6007c116802517ae03c4094c2f30c1903c6094835901e22a2427c81db15d103c663580f083b70ea4188826b0f56076a144c837107e1e843c68317244e0a6a095c7170c9613ec0958eb6846313e453d4223874215ac6318eff0b1a3f0405141c984620d2c0e44221a65a3f920b1cff912321aba094c013144903ee5bb80f38642007c0798163228a072c07d82210a0a04a44db87e1168104a60e580fb0442141409442218ad6072c282899905be2a3a07dc50515ba03ec4d48a7d23c612c42998af283970e8c1ac817309aa4be47454163856203ca069c0d309bd03ce00f832102c62bbc5c181cb18d603cc55041cb872a412c17f89c883930e541d483970b19058e0b1832082ef15ac16f41638a462e241448c66805b0ed42b587f10fe63e443b68f81040a3e0c0169336825315ac8f289c881f715a491d8afa81e70ea41ca83b50ad6163482582310a6e1fca051c05302c607ba00fc01f014604a407d80f302ed03ee00f80a302522ddc45389cb216e2e5c0e480fb039507260e48b3683971f8455141c9a16e2e5c2b482df139505de6178b788253028c0bb88a7025105de051801f002628fa051c177185e028c00f8bac82ef07240bb80a3003e45145d641c98392028c4ea41c982ee07241e080a309aa1c9405f81cb23622a420e5c0a51c210726051801f23622d120bbc0a3003e05dc0e0c013247629320c8c3c107b905de00f80a302ee0a1c00f80a302ee07040c883c10b0649d427e8007039206bc07a8e8a8383007c05181770e4a0dcc0c8c0131312295c3f08a0682ef004c52640a3a16e064405180f386b230d425d88bb02ee0ddc1b682f103960d9a051c8a7003e064407981c101460ce40f48c670fe61db42e540a381e627c45b1828d073a09f48ec80a30ee21e34149822313e247643b687f306b2319c01292250d3e0d1480384552005070600f819101e6007c3f089de81e7229c55c852323d60d6407d852302e6350c3118221234611fc07985888323007c453815180262962071c3bb04fa0e740ee8c67163a10643f887f30ffa)) (q (ReplayFast.packedGroup 6 0x1ff2121c3b30391060600a8311030208c611b932e84530eec160421f871e0bcc8bb4181802a018c29981810a0a2ae20c0c505002a0c4404f8213043e12ec0c08aa5150a0e5400d41818ad212ac0c084ab05e63aba0c0c0fb14fa0d340c0421f959a2aac5688a8d072a0bcc25585d4842712ec1888676830306042c74205815e08a20fcc3b50ad6077c1c7933f0baa163c15f87f30ffa0dac7ca87b3246a0c9c666414fa21a053a0a9c71702a507be1ce830c80fb12d403e408d813202320f3c4b9182500863928020838b0ed40e2416f8ad609e2098c0fb16fd04a6145801482030c8c09440f1864603c2057c0af0505004e0da801280370ecc22d40158a56006c5a9801b02de04c4080856b002a021c4dc829d089203ec1df875f06120dc42c687f111c2090c5a64177895e47820b7c1770037079c00a808703de0e9c3e081f9040a1c943af930f1d2a084c10f816f095212c41128bc12492186400d421f844a2f2a102c1e7013a2c3a0fcc1e70262278a0f7c1e70262005404e808703de07e42b591e5040a48ec56a4205916e05bc2588533159d07e65818a8723b21db491d87f30a6617142c784b1006507be62a89a283cf0054098809d010e079c1d387250ebe4c3c0f7838d06b6130c0fc8c671d8e3a543f9832d0656456a0fcc0fb041a2bf20f7c9d502460e320f3c131071a04c4043856718ce1fcc3b681e723ca4b244ea41e7810e048c55641318a0a0052019c3871509005600a8b4f002a02740f3851900662c642b591bf095614cc5f7403383ce146400a809d010e3ffc317883f10821f343e780330a6604c458b41e7802a02740e591bf095614cc5e941cb8ace15ac58d416f8ad61d0c24c40158a4600545aa801502de14ac0918b5281df470c01240158a460052019c4ab07fa20bc29c847a804f15a407740158066009c0fc8303013a009c04381cb160a3ffc00a8842839702740e584f902463f2c57a41cb9f9613e407d4027a18a009c181809d136a0edc3179331111d009e2958303004d06ce1da839108b503561da81df18ce130c3f887a308b60d8458e86531dfe118c23280530be60352013c09d043e021c013858f0952319c59787e7105e13e42ef8b2315ee0bac040907e82632fbc5db810184d645ca077c3b705c5012635491731062139a019c1010262072c0198231036500ce07780c5020204c40e5809d03de01242b5876b1f2200cc102404983ce01243f0800e83cf15ac3b5876d03cd08c68ec804883cf3e443f98c4f0b1e12bc4f841cb846203bc0628131039615ac38b91cd0762079c102423181de0314080813101ce072c33281c5189e079e28782450ef1072e0808230838f15ac287858f07721fcc3b6819a838b0ef41dc8b96833703ec9648b90826302740808a8301de0314098856b0e2e169441b8f91239a0ec410241318202027454180ef018a4dbc5664101826204040cd856b01de03141da82051f221ea46d180fd038a021c1a689b8838b0404077819b0ad603141da82050ef23e443d4839301ce1fa41da8f910f52072c1ea419b826205de04e8ae082633154080c0ef018a027409881770ad60ed41028f910f52040440a899682ef02fc1448994826303bc06281310ad60ed41028f910f52039c0e281768263027407780e70261040608081e682ef021c0e38a9081ff45cc55e40ef813a021c07780ff02ee066c57189bd168a15ac076c4af01d9066e62a817781fe0274077899f152a05dc54140ff813a03bc07f826101fa2b8407e809d0b8e02fc70880870e2e03f40cd8185069a2c22130c0ef1376315407fc0ef013a098405f8289010e13cc548838f01fd0a2653d85c7095e0bf47088e070cfa382a130c0ef133908c604e86b283df315457140ef8a5603ba098c23114f904ae99f85d5058e1d8a077c0ef026215ac2c687f30eda063407781310ad616343f98f950eda021c09585a4826302740438130831b2b1c0b1ccfd16b904ae67e81ee81df04ac0778163031a05ba110c161069a16da0c6cfb916a505be0438b4282c73154077c163010e03bc54841638ad605bc0b1858c82df021c2b5816f0319071e27b80fa831b20bc6338ab10a422aca0b7c7f31f2a071a0b1c7fd002b1ecc00a412b813a04ac0c6816e82570274043812b02c6164463384ab15122a1432585d683df4b245a241cb85e603ea0e3c0871ffe2a420c6cfb918aa2b9a0b7c08715be315453f41638fe63e54305413195062bfc7dc8b188257027453d8a8d05f2058a077c3b50ad60e3c1a682e281db17f42c7409d8a560272071c15d0675027685b80e3013a3f34076856901de46c45a940ef85be2cea076cb6f23622e92071c09d01c6278a04ec09d1f9a1c8400f409d81c603b404e8cb90f6a05ba04ec0ed01c6027401285671f9a03bc41e801e81df1f0c4f840ed81c6021c076812b004a479c3da83b1003e27a436f80ee8257038c7e6856713fa27a404380ed0dbe3fe2071c009013b42dc071812b031a32e47e6801f013a18040988bfa831b04ac0718fcd003e02743008c0d16de159c8f2409d81c602744f1413196de3e245d2412b957a038e0718fcd1f72007a071c0e31f9a007c0958cb90e422b32095cfcd003e1c8456c81238bb6319a071cfcd003e038c1c783cd013a26747e780ef8dee0f52071c3b3076e2aaa04ed31501c63f3404e8c2f17aa) (ReplayFast.packedGroup 6 0x16a2080c0e3020205540e08181036603ec2b5802d1492064c2c687f50ece070a0e0c1550026261a0d9c3bd033603ea0d5c02d13a60b0c4c3415581f600b400a8ccf067207144e48155033708ec0bcc39b0ad6077c3f887f3108a085c7ca870b0e12106437f86b90d6e05ce30d86a70e6d05560168ccf01f62e5c1cd88ad115d0406106810101c6333c009898a820308340aa813281c704040098007004a083407d80e3002a451407d8173077a05e44848b91095e0fb497b9235094a309c31586270d4617cc39b4179824603ea0b9c02d041a03ec0918ba48203001c012813302e6040400a914502a904060038025002604044c88123131105ce07d8123139d0556003802518ce1fc4302860d13bd04ce01689e88223004c07d8601140903d6009802d149208344c940e38246290a020c76d073236ec09f8154805b01040998fcb01c60e5408880872476036c016817881c7010407d8111010e48ec06d802d0672159c38b80f50fe23e444ef844908022a0c0b980e282230104088813398ba007a088c01b1f96010407d8133008203ec0d9819b067206ac08889888267004c09941b3833601040e0419b802a3eec00a804101f6066c1ca817883370054020923b13ae2bfc3cd874282f31c5c82b86bf10b6192c29e8273050a05e425486170d021752020c01b00810606003802482fb3f5400a41798672159c7dd87172476473429e83b109524d1c7fd4041800e01041c78717004a159c7e591cd076205e400a85670026262c9928f3882f31c5c82b86bf239a0ec442d864b0a7a09cc14284a90c2e1a047fd4041803642dc020416d802e0052020c0410a563f2c91d8013143e26341068a3e8083010407ac00718ce0092020c5812476001c0e5802506461fcc7ca88b9095e03d40bc81230e862c62003c0070082005209dc8c513d904ce0438015145a286c48a898882570ce400a41118dc226aa078c2650029038e4d787f30f16131457185f520ae216c35d408f869e1ecc3cf83330305005e071816506ca023c00b81a281c71fbc1688377075a07d43f283d8811f160c0b8816506ca0aec126407d8ace15a453c40558e7e1dba029d04d223e07da028c4c307f100d629f81fa80630c2c25d82cb01ce193c250812f1011006e015923b003500ae348801b062600cc06d801300561c940108239006100ae009803314c2006c392803500360c4c01980130ad6282451e81b7097618142c6802b1e8900c65258a3d0b6228ba00dc0330026296400d8fcb0066004c0188053147900c6031801b8066004c01a856b07a2084c01980db006a001c009801b006229e45248a6b14ae13e409181f9147229dc255807d14e100c60198013003600d40e280db00aa01445268a3f02460e6c5328031049e28c2018c5610066004c003817d00fa103c531816d0956081401884a480ab006c01a81c50066036c003801300aa023c52984f9083a07e451a9173095629cc03e8a6e811f00d40e2801b00aa00cc00980db0ad603e40d9808f145a0e5409580d50956294403e8a4e811f00d40e2801b011e01560198013006a001c07d887f148a0e3c091848114860bac02a824f1455015625d8561006602dc207817d02da02bc03e82050266099c520805f095622fc250401b806a00cc0e2856b0026006c5248a6b022a285200dc035006615ac009801b147e282c1468311036e12ec302858d00563aba00dc033006a006c06d800700262914508854b04f1006e01980db006a004c02a80e3140e0e4c00d40e38066004c01a8055011f0e6c00d405581f6023c6334035806603cc617803301e63f34019801314b200d401980130642014e27c8a2e806b00d41888052806b00d40098033143900d6019801300aa0bac188830b0526038c85b803481c728c451f8a0b04fa08940f740358066001c009838f045a15542b380e3006a0c5a02ac055002600cc85d8a2f18aa282202ac0330026015414940e3800e004c1168567059204441d98919048a0a2c8844055a62a0152051c717082e0a9202ac39b0066036c00980e5117630d425d8277026a0ec402d809b00aa28f44428637014629ac50a88910701028e00985c310921db40f88a08811f1ff43d987f3073628fc50280e31491014e01980070976039445d8c3504ee0db422783d90566112c85240338a0a00b600a82130a6600b4019801500c62f6a019c523005a060401984ab048a1b2c5f8403380660ef4295802d0ad6060400a858f038e12943f980c50eda066c018c637062212ec6bb8444805b03c401985330a560054031802d030200c425583b50ad607a40e483f280630604016852b006203ec11084ab173100c60c0839304d500b61da8181072615ac0ee81b501f24cfc407858f0fe21fcc7c8876d1f2a3e0499b8f8300a604ec018808f005a0afc0fc90b10146085c3d086a106ea0c62016c3b504c200b2019c015062200ca078c213002900ce00a8213002a027c585852b0302005404f80630066159c2b485c501e23ee45844033802a027c03181810a6609040f4803301f6169c12184ab07d100ce0f4803309560a0a145c39303ba0a2c114876b106e4b2c7c1428b864a0c9c915417982f22e42144c89d17b50a0e120839303ba163c8fd87f10fe61ff43b687b31f064b241e98af516560c941144279825609ae1a3841d092509861cc87f32012)))) (q (q (q (ReplayFast.packedGroup 6 0x2d5a019c017004a47a401991e681e3001c5e89173181d03b60038b4b0df22db2071cdb91e66042470c40db800e2d841128bbc81a30344003911681ab001c12340d3800e17ea068c00713de270c17789d0818f005c1c6404d800e033c48587d11755005e2988017009a0efc26a404d804e005c00d804d018d032e0038b12818f001c8a7404d800e013458980071f760af449e87d517d9005e2988016813b001c11f4017802e01f6003807d010f001c5d9407d847e006a00bc531002d010685e84fd00670db486f4017800e2e2c00b801b000e46c45ab4017802e461c003803300822be44d98fd523622baa019c007008200cc9078b2915f226cc35482f7069a1cb2020c531003e010401985310ade0e6c46380071faa422c4e1809b051d0106298801f006601042b7839b118d01062988007006627e44e8917301e6210a019d187004e333c8a2914305d6006c00380330d522f92019c01f000e410c5ab402d800e09d2015c6a900561f4c3d187db106e139423984ce80571aa4236846b06d2133a013c00717b1007e0038b8a8037001c4f34015800e2fb2009c36d09f9001e00f8fcd000e036c0198087003e0d541d48013060a005400d8fb70f562c2c95f82ff1359006e00a804115010056003808701b6007c1aa804100660c1400983a902863edc4ce87ed1571004e0168013162a001c06d8033010e007c1aa802d13d203f45ed4013800e036c019801f010e0d54020802d134a2a340858acc800f006c003809d004d001e00a8007005a004c52b4027804e005600f80150fae00ac03e809d8fc2001c4ea407d8056007c00a8007005a27745df80fd21762c22015c01f002a1f5c0038041133600b455b87ed155d009e00380410026281a003c01b000e14ac03e8569005616343f9876d1a0602740138a2f23b2262a04ec5690b1a1fcc3b68d0302ba17bc52c402b80fa15a42c687f30eda00ac003807d0a56010450482c3018e2a0203ec0070a5601f41af802d06822982013c01f004e0ce203ec041005a2b0a013c301074a1d846334007800e009403e809d071e009a04ec01f0082001c01285670b1a1fcc3b6807d019600547ca809d074a0c047db80fe8197001c01280130082048c507860113210276003802500fa010409d812301e101f6020812301d900ae009804100560ce40cf4041802601f406d8a4b013a032c1c7807d008203e400f82bd000e009444184af04761d8c42587f30d721adc7ca86ff02e61c02065c0cb095e0102065c09d0ad201f402080f90b1e0d7c04e807d003e0af452c812d143a0ef40bc40c79f9a007a04ec02d14c201f6020807d013a1fb400f8015009a1f5c585409d80fa007c00a804d005a2c5203ec04103be00ac2b3801f02520af403e83bd013a12bc3b1884b267e163c06585f30d6e031c3f88f912016065427a87a30c3a18f4409879504fe0e543d040cb80560ef42b3801f057a05e42c7409d802a007c182802b00fa050c3ec83bd03be159c14082bd0fae24a4257823b0a1e309c25287f102f2032c06386b90d6e3e444708bad20160ddc1ac819509ea40e468387a317aa1a7c30e80d280fb042c00a801f0fae00b45ed4041803601044c54027869a009a020c01f002a01344d6852b005604cc00f80150fae277c2b389e3072a0352015c01500660ce200fc0130056010400f807d185e0ce4003809d1489007e2b380d101c6010400f860101ea00ac55040e381ea00ac0cb40d18036038a03ec0f500560104016807d01f20ce404e80d1149101f600d807c81eb004c020816d005628f2071c02b1391034604e8a2b140a061451f407d805604ac4c3402b802600ac020807d003e180406880e3141100ae0158041185e262c068c02b228a0052015c02b00fa15a4020801f01a2038c015807d0082007c3008ab881e31804563402b81c601f4020801f01e20e6c1dd8569005a00ac4c0898d036e24640ee828b045216dc194818e81e301f4020801f01e231bc3fe80f38f66087a078c03313bd038e071804101e201f40b6823b02ea0e5a078c04102da038c03e801f0ad2034452c40e3808205b400d898a80fb004c020801f01c600b4015800700fa00942b380f101e603d4068c4af01a103d6020801f01c600b40158007004a159c03e80f101e60ecc08a89a481e3010439280f081e700b401580f313e103b6016802b000e00942b3827b08022b5203ec02d0056001c50a899300fa03b2079c02d00562b34846817704e1038e02080e302fa007c016802b000e264c03e84af01a20c5c0ba8a6a81c7010400f802d0056001c0128567024629dc4fd84af01a21f0c5fd40d1876615f2020c01b0082034407180131431038e0688041135200b457d80fb01c6180453e40e38082034407d80150672048c57a89a9005a2bec66787e315e1034602080f301a2010400a8339002a319c3fe87b3204a451458540d1935a010608080d10082038c0c0811101f600b455583411491038e106804181a2038c02081ab0a2e0092020c10101a2038c07a818109b20b0c020898081a3040400a833901a2055407d81b3077a066a0d9c56b032f00b42008aaa82ab0834068c9c901c604040998015067206d426c899d00830e841dc856b03be06dc10b83a1077215ac0ef81b71f2221148058c4f0e161c2463384190446065c068863b0c721adc3f9862b0082) (ReplayFast.packedGroup 6 0xf140a5821f06da4bc485a826d007e07ec71d866324d505c629180310016145c28f80f910424244398850b0385059e23c8dea81af0d7410f80d6822304bc0d580af02e500e628f8167008e00e409e80050062148c2bf805709fa14240e180730a161bc410f8d908217042c0cd81c111c604420b3c5230016145c978818a827b04f428b81b2827b04f47dc80f4827b04f4005813b006231540cb90bb05ea04c209ec00b027600c42918195074203e437380a50ee21d5428f8457045904ce09882f7030901e60ac818e80bb02940538a928063002c043852300ae006c617802701ca002c16a822110ce0d3c02e84bb00623f3445d8135026606940d3824b02d200aa018c0e5117616ac09a400ba16e057403c803102ba30bc013822100961a44099800b03dd00c615e815d009630bc0138221064605dc00a818902e20af41ca8c2f02ce1ea43d588450f421db47ca85f70062085463d8cc1216204f42e7868f01e61e1c31485a8831309f407941718a46015c0ae8c2f004e012c15e817702e20e540b387ab1f2a48d438085cf00621a3c0b387ab0eda1ea43c8821904420c8c64381890c7618e4303418985e60b3a0bbcc2f03ba00c20b8c39504421e843d4816789ee03ca0aec09d003505567f680f48297085c0e282f303e102be053862f0f4e1312049c417080901e605780e5062230d445d8379034a069c136923900f101160228092828f0d340ca4145828a1fac1c18892828b1fac0a284390856378a0a2cddb08663d82093c54321a1040626684d30311039e4338130808b01141f540d980f601fc0e781d5024e048410d40c389e215e42af85c902e2036442a405589720402015c02b01e62a4c02a851b0a4a2ba40288ae680ab14945498323036a061c0ab81b50a3606b42468b5480572a4c07380c30a3614b4292814b028a30bc01284b7036a42dc0458147005601544e0414780aa26fa015c4c302ae07740f689c50ada01dc0158d80828b15e40a28723028e0b144de414b8a4a055c1a78e4b068a1ba472a86a910da2dba0a3c4c1137905165ad81ed16b9030e0618a9281cf0c8c0da8a93030e1494061c0c300aa30bc0bb405582ae015463d40c39526039c0b9832315260ebc43680c30229039e38b8725022a21b40b940e18e4e198205cc571077a49ec10140b58612007a054c39d0ee60a62042d2c1258d00d608f8d83037a3912002c4c9000a12fc00d4005800a141c01a809f0b7900d601a83c109920e9c05483ef016a0f8418486790ce607bc3828084816b0f6c8c7801e815300141e0857f09fa069493a83a710d607d405490d90a8e19c432d40a9806a1324180801e806b001428383c1057a190c01a80a9008a0c3c1e080050afe13f443585070c86027c86c82b50ce2151a04fc039006e3a2a01ac0350e4a0e9c00280f9057a32e42bf83c124ea0dcc9289271261e1bc411a40358cc200d41ab8190806b001428383c10c860f6c9b24005985e009400b90e520ba00d405a83a70b06244c00281f4806b30bc012801707820e9c04f8925017200d427e409f985e009400b8fcd0992439482e801b074e02a40a28005013e00d2054c0a91d1502d66178025002e0f041d38925219a066427e400587824ae400284fc815303e405883c10172062c0128017219e228c29f9275035e02a414f90d9032203e401280170dda3f84960801c81530f041d381e101524ae427e814b000a0e2c2a290ce81530f041d3853f0a9a051c867409f878249dc0d1403182ba04cc27c81548003141429183110462000c25d83a90622027c0188505048e02bc09b813901ce038405a81670a261ffc1a1833f00020a841c583cb0b02229436882450e1900c605781db03ca01fc054823700f602042918505048e0c4425d803100060ea421487ff067e48441a18063048611fc14286150d060f2c15142478a46091c1ac835b0462000a123c35900b909161d485f5055a090e18e835907f508fe25d916e847715bc0c98402800f001c972405d800e017202bc00700ad08b600385648453001c8ff4223800e4b0a110c00725c1087e0039218842f001c94b4213800e4aaa106c00717d107e60038a2683e3001c4e841ef800e2cfa0e5c00715f107260038a46838f001c48541c5800e27ba0e1c00717c107060038c02836f001c53a41b3800e2f920d5c00717f106860038ba2833f001c583419d800e29a20cdc00717e5065e0038b4a832b001c52a418f800e2f220c2c007177906060038bd082fb001c52f4179800e284a0bbc007138505d60038aea82e7001c5b0416d800e2db20aec007153505560038aca8287001c56d413b800e2ad2099c007155104be0038b94825b001c600412b800e2cc2094c00713fd048e0038baa822b001c5ba4111800e3022085c007178504263128c7e820315cc45d80e50d62167207fc35313bd03f61c9909b253d03ee2af8d428007009c0038531176614c400180f5800e2b02001c0030a56001c2988be5000e46740318b568007001c298852b0ac6017425d800303c6160c45d80e5186a027c178819d034204bc276837d012a156c99d849e8007001c29893170c7e001c2988a8b036a03e407a80fb18aa3ee45b68b2912e2084c0018ba281f7001c569834d0df20be41798a9b04262aa207ac007151606d407c8921156a2c1c0018c550262084c5a540f3800e)) (q (ReplayFast.packedGroup 6 0x49c7e481d0821f12f439483090626043c6b982551ad63f24014410fa4c2112c2504103814e0c3c017805d062602fc33d866f020611746b88d7508e6114c6b74103811605c46b840f18a62026a05ac08b02e203c2053c07100ea14bc02b409b861e00bc17580b5013a03541dc80cf0136094c0538a93032e16e43b5923b1f22244408a40a784fa0894166813b26aa1e4a04dc30f013a035401780b5019e0174175810f0ea23e44488923b02864ab408a402fa26e00bc02b8195061e03cc05a80cf05d6029a017c313226e057405a830905d606d408980cf033201c4002810f022e026c2548e8b1bf600bc3098102833302d418787530f1613140794113a26e0652053c0a7098a1e3c299874102e201d40894195800a032a0c8c53100ad063e03b87b68317037c03041898c5e03ca0c1c6030c8105fe0bf8183062613e401341838616007a0bfc31101e505e61d0839f152505de0ac80a882eb17948929052817710ec05d407580ea02ea0b8c4ad017505b621c80ba82cb10dc05d4161886202ea0a7c42f0175052e21680ba828f10f405d408f871e023a061c1650185015602a800a818f03e4063414593fa0a2209ec2490fa1022617c82f303dd01ce29285970b26441201cc0730175006602d80388023004400c8088826701ec3dd4131860e079a03bc077017504a607081470339048e22f8145017504461fe80ba821705fc94e4109830e3962080d2e725d903de1a980fc811b0d746c84045862202dc04684e9008a0ad2078c4b71ae100d608f829b006903b67998f311e5e038e21580ba81c30d4c1a8818480f3001c0bc819502c206da003c00700f204ea026c0d7009a0f340da809d069e0bfc07083052615038607c834f071e0bfc12e80250a2e0ed404e90c501d901361e6821701ae0d3c1c780f9076a060c12e87a9004a3e448e180e10246013462740e1876a060c3d48f911222005206bc09d010d034e8ab80c68177035c5e980d30176070c28d872305ca416206bc1c30a362f7c0e1872701760c4c26085311efe44e452d85250de22ebc5ee81090d1102ee06b8bd3038602ec89b8aba8177278405d8b8501c21d5c5a840e181762e1406b8bd313c2038c07082e7161903860e180e10a4a2ebc7dc8bdc81c7035c5e983a503d227840e18be305d21fe48d6808b14b601c4071822b01c2149415b853b1afd038e52d81c30d1a0ba41a490d31b0502ee06b8bd301762ebc0718b51038646742928bdc81c7070c06b870317a5035e4f081c30e4643145a880e301a7035c06940e3838612dc85d872f170a110c55d40d78a62070a069ca5b06a62c3452d81c3072a206c28d8bde81a30edc1b14097815609f4317836680c30eac0ae80a10096078c06886f520ea20a41e4806118b2249482e809681a3057405080d1004e03cc110862f043e4592068c395073e05ca030d07500c220a2016c02d010d031605f805d1c0d02c60ba8005152500ae0158196810b04a4067812280930e7c113862d0529010e6c780851c9100fe119904d007604e201cc091011100c60ad86c8805312dc3d2905a80173f3485b85230a3e04f40028031001615fc02b804300521584085803f0092126c10585230a3e00a40058031027a001402b90b70ac2042c01f83ad007218c2024c13d075a00c4291805700e6150428f8039000a15fc31881890a221b7430480f90116087c26b866901ed00a6021852300ae42dc28f8039027a001401880f9001615fc0f18517021600fc1d6810103fa102443580b10092031420a855b0052134421183350c2e035a062c551092a121c0c4808b0289012609e8039075a07f41be85570189010e02481a90085031601c813d0afe040443583f505a501260058031027a001485b852300ae158428f810b00e6150c2bf804901a2063c0c08133072a0ff425692bf01e21ebc08b87c5018a463422040d18a46015c09e8561001600c400290b70a3e042c024834f0366056c1fe86a9102d0126005813d000a148c02b90b70a3e042c0c281ab02b60ff402440af815e04bc1dd812c807f044401f80af876e0ecc0914043807204f4069814b008607da01fc03f0262063c0578196807f044407c80d103060d3c3d580e30f16056c01f404383c615fc2ad8469029e010c291851f006203e4931813d00720b6c85b800500163e5c7f980f901a2015c28b810b0a161bc410f8b66829f00e409e803101f202f413681fd06de0db48d782d2829700e42c2813c81af022c06b40d3807204f42a884d30296034c1d6810103fa0aec8e281a281a712a4018852300ae002c09e8005216e147c266810b00e603e4068811101a6045c06284ff0a91034e06980f18eaa1ebc3a98f9507aa0edc078414b8aa213fc9334101875a4bba01cc13d000a002c291835d0071038e08880d3079e1eb43b38810807f0684262816c8073038c01c83c5007e3f24291803101f2002c28b88210a3e42441bc836d027a001426b821f01f20c540a78057038601cc198867d1ba9038e01c8523027a001410f83c5006203e40a5800b06ba185c28b851f007e1424210882121220df41bb857f03c6082c24784970a061b9436c84ff03e61a740718285062900fe0b88523001600e41b6813d0afe05dc10381890a82040401f81fa83131b642884177806204f401c852301f2002c28b88210a3e42440b8800506ba) (ReplayFast.packedGroup 6 0x5d41538ea880db015c04c806d0112006a05bd3232066211a044c52d00ed01b604c806d05d6004405b81e71f9a022204cc011013202dc7e6806f01130224029406f816e41347e680050abe01bc1ae81748133015c002801b00b602360468353024d0046002801101b23e2c04c80d90022037c25482d881bf037c25b8eae81bf3e2c00290a881b714b401c40d98022015c06c85590ac2002c012807d103e06ca06cc005002242a40028011003603c402b80a181c24c2a008c057000a003c7e68011008a03840298089261501be08d820f217a01bc1ec40999f9a4c8a020c55f0af2010202dc09900b60494937883a813315e485e84fd00b20db493840619f9a0224007806101be0262030c00500c20266987802d1d11014e0028173001e3f3409782ed031605cc09782ed030a036c744911d00a64444874911b0ac2054435481aa808b026402b80a11f9a4c7c002804501c20514013801f05e61cb404386a90365025e08780f480cb019404b8f7501c63dda04bc16502963dca032cf6d1ec605847b440558072363a008c2b9001f05fc292817f09ba003c0328abf012e01541a9809700220194007830b020e0bac1888055192a036204bc00f00ca0c4c564800f062201941898b5f05d60c2c04b8b9281b32dac07e8a92819b364c0b28d988157393c72881471afd02a605580a902da05946e840ab9ea6373c05d8f588153372c0a38f5480cb146c0bf40499d0a05b4741400f801e0c2c02a8011062205fc175813b0a4a1c8c06c8b0f009203dc1d891cd0481012606c8a9314fa0d4c0b4400f809202a4032830b00aa0c4c188817f09ba064c2b780ab07724c4c3bc876d001e1c7482b86b507ce0632055caa3166e2e5c5c8839d02161c748fb404982760154032819320161dec3b387790f160ef4054856f03be0c2c189831102fe0bac2968179027e02ac5498aa3158e09f403b8049098619443cc878306d606fc35c86b708c60332055c05500ca064c80587790eda0ef40548313062208ec0b140a98a4a05fa032c01102fe01942928b0e80cb00441898065163e15b41888ae306162bc413e805505d6130c09d8a8303ba0e740ac80ab015204840f5413b89ba05fa090c76b0ede1e8c3ed846f09c10196008831306222b8c1858af104fa05fc260871d0b5e2a0c0bf857700220c4c1888ae300aa0bac2ce855d161e18bc032411d8de20b7206cc6d3072a3e443d492dc8183367c769814f1db5015602b853102fd0046008872302fd00460bf819102fe004408e90bd09821cbc18881b500aa417449280c0802300440bf84c1188d00460bf813b0242036485e80110a36492a09dc52d02fd003600681b50e4601e2006c13b07ca06d4006833d007205c46f7400d836a32041f2840702760b5c0148feb0cfe1024006830b10660d742ec413b836a12dc03c41159da63b8c0718eda818b031408a8ecd01c63b5a08ac16502c23b22089c089025e0bb40b9410f82ae035a086cc2f0035041634a86f2818b3b54765814b1db902fe1ca83ce80bb006c02e80bf018a19f470840c5818a006a058c2fb016103ae17a81ca81d303a438982af122500c6018876501d503c607884b3021d03c607882eb022a087c0898ebd020a043208ac52d021d044e07c80b5027504167048105023638b2087c171021e045408980570072365a0a1c6ef0e5d04ee0ae835c822712dc08780570072044c08a80f902ba0232086cebd021a3642089c10f022604ec1a585250bc6015c0b8803905fe045419784b71bb104ee17f8127a0922eb208ac0f9021e022a089c0b5043d044617a82fb03dd02d640080b4821f20040784017802e0092081ce3f074a0de413740f18a6202d617f8026814f39ac0828e2481373ee40d94065815605da014c313005e006c2968313005e006c25b9137061e02fc032866f0052029c02b80770116026c05a8dd908ee377205ac47502cd026e02b80770116026c6b884731add029e0328313005e006c2928fea8053198c189802f003612dc394905b005242ac28e85d28137022c02b80771ae90196189802f00361ca425b809b0cfe0c3c148905b005242ac032851b084d026e189802f003602d41878313005e006c89b80a70cba02fc25b809b0206006c0788de908ee35ca04dc30f062600bc00d9137152602fc25b85250a62026c4e080570222056403b810f08ee36043988dd8821f35bc87f8d64814f1974189802f0c5e029c087809b8cba18dc189802f003612dc292809b02c205940a38ddd1bca146c413410f8c5e006c081cdf101e301dc0c840a7862600bc05a801a81370c4c017801b0a62022c02b80771bda19746f5402f8136229c184830f005e0c4c05f80a701e6035c02e822501e1029e04d830f005e0c4c05f8103096e029c02e8d710a5a05c2081c3130456073c296808a8137040c187802f00ba0c4c05f80a71ace026c08181130a621ca4189808b260212f402f81148137040c053809b061e00bc02e8313017e35a4087811386120c4c930852f24bd043e04d830f005e0c4c05f81031c4e12dc746410381360c3c017805d062602fc184815d01e3380c88d911d21d2381205ac5310115026e187802f00ba0c4c05f809b014e03c405a831306120c3c01780bf00ba026c39480a701e2040c25e810f0226498422584bd0e5204560939020822715d46b982551ad6))) (q (q (ReplayFast.packedGroup 6 0x4401340098002001400d8691043e003c0048ea9004e0bcc00f400980060004002801b09761a4492483cb001e0d7400486f1201a31c432f400986ba001400d84bb0d224924007804f026a04e423e80090dda1b8c36b900d0076240c1028683063e0cd2004c0050036000c1ae800924fe0112008c01501a203ca005c2290439002600784bb012500060048005003612ec000800f0d22044c9249343000a006c34884bb249200040048533001632f408980050036003c0e9825709ae05b423a912f1ad9002e0078359007d0026002801b0976148c000800f0d22044c92480090016445485c86828017001400d807b0102076425d800f04c60754401880700150026002801b0002148c34884bb2492044c03d808100fe076400790a70012098c0ea8d130017047411180ec8013001400d8081222a32f485c818900c9000e002801b185e000c00486eb0de2002a001c0090022005c37780030a52001400d84bb1f9a003c10f8ea91d7a3afc12d81611d323f2475d4017800614a4002801b0976003c3448ee91dc6051c0b28d9f11963b4a005c21f1d8d002600280090035000e002801b000600260078277039e22ea001c003001614d2001c0050036003c0019139097614cc10f800901ea005c0728872802f42dc7e680af0702009a001c01700460a1c002801b1f9a12ec00780a3015e015c001800901ea009c17980e68007005c00480050036000c002801b002e002407a84bb1f9a003c02b828704460d7479980a3015e009440c8026804b0e840c2822f0049008e00b8009000a006c001d1450005005e00480050036004400b80038016000a00bc00500363f3400881130446003c1ae802d02bd00460868005808200141438011000a3f340884011808200bc8a18022800b01040179143013a0014020802f01f2015c04b802b074a1c948c7801101d6005a008c00501ea010402b802b01f20f3401783a50e4a0f8c1d880d71a061dac7c88c4d0192004428f8039009500ae002809d00ae008c17d802a8047001402b8097013a010401780f9002f01c40214005808200bc8a18005009a005c28f804a800b0104392806b01f200bc002804d24a202740f484b30062008c3c0404d808203e40178005002e08a40d68d831cca027c045808300b212cc053404b81f2022c0b88d968083009c04e804101e2088c1ca83cf0f561db4025804d00ae031c0aa404b81e20e54020809d04460f3c3d5876d019600240aa404184420ed41d9801f18ba032a00bc0f90082005c03880568083147c03a4031802212cc0fc80d5016200e438840238cda040a008c0410022008c8a14011897612dc020852b0021008e0188305097612dc00d802f008202d401184a9018e03d400d87c7019e02140e3813d025d00c625b8031008312ec25b801b0082012c028802f0629014625d84b70036010402581110966022c028404b808212dc00f84bb096e006c06781ff0046084c259808b00ae057401c84a9009606041a882f5022e1d543d78053017e0c3c09640538036014602a8056809712dc25d801b00ae12a42b88732808312ec25b801b00ae010404b815d01ea12cc01c808b1afe04040528d668083170425d84b70036015c026802680473f2c01140318976006c05a80c700b9008e25b80530976006c259802300620ed402580410a56015a025c031079a12ec00d80c70096033c028404b8976006c06384b30976006c254804b00ad00c625d801b096612a402d8031025e031c067819d009700e408b87511f22012a02dd23b097603d400d84a9052e04ba028c0510391014e25d801b2476085a028c04d025d012e10080ee808b08a41f8404181ea206406b402587aa0f5c1db834f0301004600d80d70022009401380150366238c0be402582ba021c00d80c7013603d2008d0b7000e470c0128011002e006c0ae80f51f96021c0d980cb003e4004964401180960bac02291c3000e009400d815d00820042025d0c3004501161e180290e3e0dec84a83a70d8201e40844023800e006c8e18023016a14d2011c007238600940118041002e03d4022805103650116003807c808342dc003815d2386009400d8057009a2c3c0cf86a9239e056c04787dc804748ec0134007800e018c007871720ae4734011823f06ee0db436d86cf146d001e00380412386003c38b85330976054c099885b084d01060038209025242dc8e181ad04520d747334007a38642dc0208057045206b40034041a38614140014023801e12ec0114007830e001c7224033831e06ca018c71f0052436a009c0291efd00460c2803103390026008800901a615e42af8033018620ec1ec80b3015a0e2400940098022031c004801a80230044020815d0756011403080528083004407d804b002203ec0bd816b0756446402b806d00de01040d1838500b60014033808901e203fc74c82591b21022602d8d8f01b60222020c06d002203ec0bd83ab2232157c00281e1016e010405e891319460254280406d80da01be25b814280db00441d5911901f605ac002817b01d20c54153805b02e9012e007804b026100c601881aa8023015c036801101b603e402d800501190046002806d01e203e4008805701c20d7475480711b22022c0d8803721ce0a9c30c825080db004402b800500da0264007806f014102668c3801a8113006c00281d701fe) (ReplayFast.packedGroup 5 0x446fa8013023e003446a401d802e1bac01340178046002402b8003000e00a40188035191a06a40088025002e007c0108485003a00bc0a48697020900a600380090076001c011801f005220240158e7d02ca39fa015c00700563a1412f8e78805705947364029800639a2011c003000e008c0148017018100a600480070075008e0018007018a1bac08a400d82e203fa001c007003e002401090ff0006003402b83e500690036048840880070024003800d0006009401490ff003e008c492803500ad00a601e885c801b001c010802b000e00847f58009000e0084011803d008e0032011c0070042102200cc1a9152e008a006c0570bc60034055400f803e003c0108009124a1022007c029001e006409185090c8200b437780dc805b003c18d40198052003c0e7906b006e00b40e780190a120312014cff5024614240c1880900d21904004801b0d0e19fc014829105520aac1348cff0d9a21d41ae40318066012405d81471d01008e0088069004600740da8030803b00742428888804700440129065090a222402b8023204500ee001808a80733af475f81651d7100ce6c38d8502ca3622018c14d091606ba009c00f089a174c09b400180260002017c073000100b615c8000805704640004027a0b60002012c5930001008e293800080431494000401f8a36000200ec5750001006e3918000802f166c00040158b320002008c5970001002e2af8000801314c400040078a5a0002002c4b70001000e25c800180060024002801b00c60002001c009000200240088113000a006c001800f000e1c5c8e1852b0015002691d80050036141402b80050036003c89c8011000a006c0078015003e1c94004840b010e005c07a802104720844079401787360d4428b8032802b0834002801b0a0a015c00e8193003a005c00a401d8006032a00bc725000a006c00780090816141402b807701721c94002801b001e4c42004c005003614140088003002e015c114801d06ae002401080f5003e084c011820d000615b40658141010d008e001812b030205bc0a0400980224584002801b0e4a12ec0078009003a0d5c011401d800a465400d4017803a187c39280050036003c00b882b06ae0dec31a82910bc208f200bc01d004a465c00b4025800a006c00e865900224584007802504c64b5426b4025800a006c2828057004203d41d0834b0a2e147c019401d8e4a001400d84bb001e1a2430b8615003a008c1d2826f06fe0de431085eb07be116463b81cc8047447400b401d800a1dfc00d4017802203cc04380050036003c108801e80230014348801a80131a2400e90b9201900060048001043e)) (q (ReplayFast.packedGroup 2 0x51c76983371b3d000e00280010dde1bc40038ee31dd2058476d40018006001c004805700460034005800f00220054000801300be426401c81b91c9a3ba40b28ee2802702a40dd80cd1b2d003e00d8026801b001c011800900324064007400b802e0074000c007003e008c403844d0012015c00080210016) (ReplayFast.packedGroup 0 0x280010dde1bc4003801f0042000c7718ee902ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28392 : (runProg 6 (evenMask 217) (s28392,get4 s28392 0) p28392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h38 h56 h62 h64 h80 h84 h91 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s28392 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3767,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z746 u16 16),Z4904,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u38 Z1730 38),Z5746,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2605 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z185,Z4070,Z185,Z185⟩,⟨(R u93 Z1070 93),(R (R Z5061 u27 27) u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u38 Z1949 38) u46 46),Z6156,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u120 Z2888 120),Z7354,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z359,(R (R Z4373 u27 27) u91 91),Z359,Z359⟩,⟨Z1229,Z5237,Z1229,Z1229⟩,⟨(R u108 Z2219 108),Z6452,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7500 u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z505,Z4733,Z505,Z505⟩,⟨(R u93 Z1494 93),Z5520,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6756,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4927,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1808 103),Z5974,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2720 113),(R Z7015 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u38 Z260 38),Z4132,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1127,(R (R Z5103 u27 27) u91 91),Z1127,Z1127⟩,⟨(R u103 Z2026 103),(R (R Z6302 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u62 Z2952 62),(R (R Z7418 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z385,Z4449,Z385,Z385⟩,⟨(R Z1304 u91 91),Z5270,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u108 Z2277 108),Z6504,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3300,Z7583,Z3300,Z3300⟩⟩,⟨⟨Z543,Z4758,Z543,Z543⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5566,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2497 49),Z6793,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z946 20),Z4969,(R u20 Z946 20),(R u20 Z946 20)⟩,⟨(R Z1840 u44 44),Z6016,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z7148,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4195,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1152,(R (R Z5133 u27 27) u91 91),Z1152,Z1152⟩,⟨(R u120 Z2076 120),(R (R Z6334 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 Z3028 124),(R (R Z7439 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4495 u27 27) u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1355,Z5430,Z1355,Z1355⟩,⟨(R u109 Z2314 109),Z6572,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,Z7654,Z3337,Z3337⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4806,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1582 93),Z5610,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),Z6823,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4002 u27 27) u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z999 20),(R (R Z5001 u27 27) u91 91),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨(R u120 Z2872 120),(R Z7291 u64 64),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u103 Z333 103),Z4236,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1195,(R (R Z5210 u27 27) u91 91),Z1195,Z1195⟩,⟨(R (R Z2158 u44 44) u46 46),Z6406,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z7466 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z478,Z4535,Z478,Z478⟩,⟨(R u29 Z1470 29),Z5459,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2362 109),(R Z6688 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3428,Z7735,Z3428,Z3428⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4839 u27 27) u91 91),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1655 u80 80),(R (R Z5667 u27 27) u91 91),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),Z6848,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3774,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z771 u80 80),(R (R Z4909 u27 27) u91 91),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1760 u102 102),Z5782,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2616 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4076 u27 27) u91 91),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1091,Z5067,Z1091,Z1091⟩,⟨(R u103 Z2007 103),Z6210,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 Z2892 120),(R (R Z7399 u16 16) u80 80),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z366,Z4393,Z366,Z366⟩,⟨(R u120 Z1236 120),Z5246,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u108 Z2224 108),Z6460,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7516,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z509,Z4738,Z509,Z509⟩,⟨(R u93 Z1498 93),(R (R Z5526 u27 27) u91 91),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z6773,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z898 20),Z4936,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1818,Z5984,Z1818,Z1818⟩,⟨(R u62 Z2743 62),(R (R Z7069 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u38 Z265 38),Z4140,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1134,Z5110,Z1134,Z1134⟩,⟨Z2030,(R (R Z6309 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u62 Z2965 62),(R (R Z7423 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z392,(R (R Z4469 u27 27) u91 91),Z392,Z392⟩,⟨Z1317,Z5293,Z1317,Z1317⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6528,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u120 Z3310 120),Z7618,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z559 u91 91),Z4770,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1531 93),Z5576,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R Z6805 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z985 u84 84),Z4978,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u108 Z1852 108),(R Z6028 u64 64),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u120 Z2820 120),(R (R Z7190 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z303,Z4203,Z303,Z303⟩,⟨Z1164,Z5142,Z1164,Z1164⟩,⟨(R u45 Z2096 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3037,(R (R Z7444 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4512 u27 27) u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1359,Z5437,Z1359,Z1359⟩,⟨(R u109 Z2318 109),Z6588,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,Z7674,Z3359,Z3359⟩⟩,⟨⟨Z594,(R (R Z4814 u27 27) u91 91),Z594,Z594⟩,⟨(R u93 Z1595 93),Z5633,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),(R Z6828 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4011,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1003 20),Z5007,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6080,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2876 120),(R (R Z7297 u16 16) u80 80),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z340,Z4318,Z340,Z340⟩,⟨Z1199,Z5216,Z1199,Z1199⟩,⟨(R u108 Z2176 108),Z6416,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z489,Z4568,Z489,Z489⟩,⟨(R u29 Z1475 29),Z5472,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2385 45),Z6717,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3439,Z7743,Z3439,Z3439⟩⟩,⟨⟨Z671,(R (R Z4848 u27 27) u91 91),Z671,Z671⟩,⟨Z1659,(R (R Z5693 u27 27) u91 91),Z1659,Z1659⟩,⟨Z2574,Z6857,Z2574,Z2574⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z776,Z4915,Z776,Z776⟩,⟨Z1765,Z5856,Z1765,Z1765⟩,⟨(R u20 Z2644 20),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R u1 Z207 1),Z4082,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1111,Z5089,Z1111,Z1111⟩,⟨(R u103 Z2011 103),Z6246,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u49 Z2907 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z375 u16 16),Z4404,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u120 Z1243 120),(R (R Z5252 u27 27) u91 91),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2241,Z6472,Z2241,Z2241⟩,⟨Z3260,Z7568,Z3260,Z3260⟩⟩,⟨⟨Z516,Z4744,Z516,Z516⟩,⟨(R u29 Z1502 29),Z5535,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z6782 u16 16) u80 80),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z929,Z4955,Z929,Z929⟩,⟨Z1824,Z5992,Z1824,Z1824⟩,⟨(R u120 Z2764 120),(R (R Z7077 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z281,Z4146,Z281,Z281⟩,⟨Z1142,Z5117,Z1142,Z1142⟩,⟨Z2048,(R (R Z6314 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u124 Z2988 124),(R (R Z7428 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4486 u27 27) u91 91),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1327,Z5306,Z1327,Z1327⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6540,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3320,Z7634,Z3320,Z3320⟩⟩,⟨⟨(R Z563 u91 91),Z4774,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1553,(R (R Z5592 u27 27) u91 91),Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z6810,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3934,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z991 20),Z4984,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1857,(R (R Z6044 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u103 Z2827 103),(R (R Z7196 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z314,Z4210,Z314,Z314⟩,⟨Z1175,Z5156,Z1175,Z1175⟩,⟨(R u109 Z2121 109),Z6358,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z7451 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z459,Z4516,Z459,Z459⟩,⟨(R u20 Z1427 20),(R (R Z5444 u27 27) u91 91),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2322 109),Z6610,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3392,Z7688,Z3392,Z3392⟩⟩,⟨⟨(R u108 Z601 108),Z4821,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1628 u64 64),Z5646,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2528 49),Z6833,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4031,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1007 20),Z5020,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u38 Z1934 38),Z6090,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u120 Z2880 120),(R (R Z7305 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u103 Z344 103),Z4327,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1204,Z5224,Z1204,Z1204⟩,⟨Z2187,Z6428,Z2187,Z2187⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z496,Z4653,Z496,Z496⟩,⟨(R u93 Z1486 93),Z5494,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),Z6723,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3455,Z7770,Z3455,Z3455⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4858,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5711,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z6869,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4923,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1789,Z5964,Z1789,Z1789⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6971,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z244,Z4104,Z244,Z244⟩,⟨Z1119,Z5096,Z1119,Z1119⟩,⟨(R u103 Z2021 103),(R (R Z6294 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2934 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4428,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1278 u27 27),Z5261,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u108 Z2272 108),(R Z6492 u64 64),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u124 Z3296 124),(R Z7577 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z533 u27 27),Z4754,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u29 Z1506 29),Z5544,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u108 Z2473 108),(R (R Z6787 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z933 u84 84),Z4965,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1831,Z6006,Z1831,Z1831⟩,⟨Z2802,Z7099,Z2802,Z2802⟩⟩,⟨⟨Z290,Z4162,Z290,Z290⟩,⟨Z1146,(R (R Z5127 u27 27) u91 91),Z1146,Z1146⟩,⟨(R u103 Z2065 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z3016,(R (R Z7434 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4491 u27 27) u91 91),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1344,Z5421,Z1344,Z1344⟩,⟨(R u45 Z2303 45),Z6552,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3327,Z7639,Z3327,Z3327⟩⟩,⟨⟨Z568,Z4800,Z568,Z568⟩,⟨(R u29 Z1567 29),Z5601,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),Z6818,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z995 20),(R (R Z4991 u27 27) u91 91),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u108 Z1862 108),Z6054,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 Z2867 120),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z328,Z4228,Z328,Z328⟩,⟨Z1186,Z5182,Z1186,Z1186⟩,⟨Z2136,Z6384,Z2136,Z2136⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z7459 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z472,Z4528,Z472,Z472⟩,⟨(R u124 Z1455 124),(R (R Z5453 u27 27) u91 91),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2326 109),Z6660,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3399,Z7706,Z3399,Z3399⟩⟩,⟨⟨(R u108 Z611 108),Z4828,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5658 u27 27) u91 91),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z6840,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3708⟩⟩,⟨⟨⟨Z163,Z4061,Z163,Z163⟩,⟨(R u20 Z1011 20),Z5046,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u38 Z1943 38),Z6132,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u120 Z2884 120),Z7324,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z353,Z4343,Z353,Z353⟩,⟨(R u20 Z1212 20),Z5230,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z2210 u44 44),Z6440,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z501,Z4673,Z501,Z501⟩,⟨(R u93 Z1490 93),Z5510,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z6736,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3462,(R Z7807 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R Z720 u80 80),Z4884,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5733,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),(R Z6873 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3769,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z747 u16 16),Z4906,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1736,Z5769,Z1736,Z1736⟩,⟨(R u113 Z2613 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4073 u27 27) u91 91),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1076 93),Z5062,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u38 Z1950 38) u46 46),(R (R Z6173 u16 16) u80 80),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u120 Z2889 120),Z7356,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z360,(R (R Z4376 u27 27) u91 91),Z360,Z360⟩,⟨Z1230,Z5240,Z1230,Z1230⟩,⟨(R u108 Z2220 108),Z6454,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7501,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z506,Z4734,Z506,Z506⟩,⟨(R u93 Z1495 93),(R (R Z5521 u27 27) u91 91),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6764 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3850,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,Z4930,Z883,Z883⟩,⟨(R u103 Z1809 103),Z5978,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2731,(R Z7026 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z261,Z4134,Z261,Z261⟩,⟨Z1128,Z5104,Z1128,Z1128⟩,⟨(R u103 Z2027 103),(R (R Z6304 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u62 Z2953 62),(R (R Z7419 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z386,Z4451,Z386,Z386⟩,⟨Z1307,Z5271,Z1307,Z1307⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6510,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z7587 u64 64),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z545,Z4761,Z545,Z545⟩,⟨(R u93 Z1527 93),Z5567,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2498 49),Z6794,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z962 u27 27),Z4972,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u108 Z1846 108),Z6020,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 Z2817 120),(R Z7151 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z299 u102 102),Z4196,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1154,(R (R Z5137 u27 27) u91 91),Z1154,Z1154⟩,⟨(R u45 Z2084 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3030 124),(R (R Z7440 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4496 u27 27) u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1356,(R (R Z5431 u27 27) u91 91),Z1356,Z1356⟩,⟨(R u109 Z2315 109),Z6578,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,Z7663,Z3339,Z3339⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4808,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1583 93),Z5612,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),Z6824,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4003 u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1000 20),Z5002,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u45 (R u38 Z1879 38) 45),Z6066,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R u120 Z2873 120),(R (R Z7293 u16 16) u80 80),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z334,Z4252,Z334,Z334⟩,⟨Z1196,Z5211,Z1196,Z1196⟩,⟨(R (R Z2159 u44 44) u46 46),Z6408,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u124 Z3091 124),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z483,Z4552,Z483,Z483⟩,⟨(R u29 Z1471 29),Z5463,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6713,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3430,Z7736,Z3430,Z3430⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4842 u27 27) u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1656 u80 80),(R (R Z5671 u27 27) u91 91),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2556 113),Z6850,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z772 u80 80),Z4910,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1761 u102 102),Z5838,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2617 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4077,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1095,Z5068,Z1095,Z1095⟩,⟨(R u103 Z2008 103),Z6212,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u49 Z2895 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z369,Z4401,Z369,Z369⟩,⟨(R u120 Z1237 120),(R (R Z5247 u27 27) u91 91),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u108 Z2225 108),Z6462,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7556 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z511,(R (R Z4739 u27 27) u91 91),Z511,Z511⟩,⟨(R u93 Z1499 93),(R (R Z5527 u27 27) u91 91),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R Z6779 u16 16) u80 80),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3855,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,Z4952,Z908,Z908⟩,⟨Z1819,Z5986,Z1819,Z1819⟩,⟨(R u62 (R u38 Z2751 38) 62),(R (R Z7070 u16 16) u80 80),(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4142 u27 27) u91 91),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1136,Z5114,Z1136,Z1136⟩,⟨(R u38 Z2041 38),(R (R Z6310 u16 16) u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z2970 u60 60),(R (R Z7424 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z395,(R (R Z4471 u27 27) u91 91),Z395,Z395⟩,⟨Z1321,Z5297,Z1321,Z1321⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6532 u64 64),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3317,(R Z7622 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z560,Z4771,Z560,Z560⟩,⟨(R u93 Z1532 93),Z5580,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),Z6806,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨(R (R Z986 u84 84) u91 91),(R (R Z4979 u27 27) u91 91),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u108 Z1853 108),Z6030,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u120 (R u103 Z2821 103) 120),(R (R Z7191 u16 16) u80 80),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z305,(R (R Z4206 u27 27) u91 91),Z305,Z305⟩,⟨Z1167,Z5143,Z1167,Z1167⟩,⟨Z2107,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2107,Z2107⟩,⟨Z3042,(R (R Z7445 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z446 65),Z4513,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,Z5438,Z1413,Z1413⟩,⟨(R u109 Z2319 109),(R Z6600 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3384,Z7675,Z3384,Z3384⟩⟩,⟨⟨(R u108 Z595 108),Z4815,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1604 u91 91),Z5637,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u49 Z2525 49),Z6829,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1004 20),Z5011,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u38 Z1925 38),Z6082,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u120 Z2877 120),(R (R Z7299 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4319,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1201,Z5217,Z1201,Z1201⟩,⟨(R u108 Z2177 108),Z6418,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z7479 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z491,Z4572,Z491,Z491⟩,⟨(R (R u29 Z1483 29) u61 61),Z5488,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2386 45),Z6718,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3451,(R Z7747 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R Z692 u16 16),Z4849,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5697 u27 27) u91 91),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,Z6858,Z2575,Z2575⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4916,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1786 u39 39),Z5954,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6947,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4084,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1116,(R (R Z5090 u27 27) u91 91),Z1116,Z1116⟩,⟨(R u103 Z2012 103),Z6256,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u49 Z2908 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z376,Z4420,Z376,Z376⟩,⟨(R u120 Z1247 120),(R (R Z5253 u27 27) u91 91),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u108 Z2269 108),Z6474,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3261,Z7570,Z3261,Z3261⟩⟩,⟨⟨Z519,Z4750,Z519,Z519⟩,⟨(R u29 Z1503 29),Z5536,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u108 Z2466 108),(R (R Z6783 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z930 u84 84),Z4959,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1825,Z5996,Z1825,Z1825⟩,⟨(R u120 Z2773 120),(R (R Z7078 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z284,Z4148,Z284,Z284⟩,⟨Z1143,Z5121,Z1143,Z1143⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z6316 u16 16) u80 80),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R Z2997 u126 126),(R (R Z7430 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z402,(R (R Z4487 u27 27) u91 91),Z402,Z402⟩,⟨Z1330,Z5418,Z1330,Z1330⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6546,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3321,Z7635,Z3321,Z3321⟩⟩,⟨⟨(R Z564 u91 91),Z4779,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1555 29),(R (R Z5593 u27 27) u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),Z6812,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3950,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z992 20),Z4985,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u108 Z1858 108),Z6046,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u103 Z2830 103),(R (R Z7197 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z317,Z4212,Z317,Z317⟩,⟨Z1179,Z5173,Z1179,Z1179⟩,⟨(R u109 Z2122 109),Z6362,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3083 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z463,Z4525,Z463,Z463⟩,⟨(R u20 Z1430 20),(R (R Z5447 u27 27) u91 91),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2323 109),Z6614,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3393,Z7689,Z3393,Z3393⟩⟩,⟨⟨Z605,Z4825,Z605,Z605⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5653 u27 27) u91 91),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),Z6834,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3699⟩⟩,⟨⟨⟨Z159,Z4032,Z159,Z159⟩,⟨(R u20 Z1008 20),Z5036,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u38 Z1936 38),(R Z6098 u64 64),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 Z2881 120),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u103 Z345 103),Z4328,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u20 Z1206 20),Z5225,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2189,Z6430,Z2189,Z2189⟩,⟨(R u124 Z3100 124),(R (R Z7484 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z497,Z4655,Z497,Z497⟩,⟨(R u93 Z1487 93),Z5498,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),Z6725,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3456,Z7771,Z3456,Z3456⟩⟩,⟨⟨Z715,Z4861,Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5712,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),Z6870,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4924,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1796 103),Z5968,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2682 49),Z6974,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z247,Z4118,Z247,Z247⟩,⟨Z1120,Z5097,Z1120,Z1120⟩,⟨(R u103 Z2022 103),(R (R Z6296 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2939 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z380,Z4430,Z380,Z380⟩,⟨(R u93 Z1286 93),Z5262,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6494,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3297 124),Z7578,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z536 u27 27),Z4755,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5545,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u108 Z2478 108),(R (R Z6790 u16 16) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,Z4966,Z934,Z934⟩,⟨Z1834,Z6008,Z1834,Z1834⟩,⟨Z2805,Z7107,Z2805,Z2805⟩⟩,⟨⟨(R Z295 u102 102),Z4164,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1147,(R (R Z5128 u27 27) u91 91),Z1147,Z1147⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z6328 u16 16) u80 80),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R (R Z3021 u27 27) u60 60),(R (R Z7435 u16 16) u80 80),(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4492 u27 27) u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,Z5424,Z1347,Z1347⟩,⟨(R u45 Z2306 45),Z6560,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3328,Z7643,Z3328,Z3328⟩⟩,⟨⟨Z573,(R (R Z4801 u27 27) u91 91),Z573,Z573⟩,⟨(R u29 Z1568 29),Z5602,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2515 113),Z6819,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3992,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z996 20),(R (R Z4992 u27 27) u91 91),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1863,Z6056,Z1863,Z1863⟩,⟨(R u120 Z2868 120),Z7240,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z329,Z4231,Z329,Z329⟩,⟨Z1190,Z5186,Z1190,Z1190⟩,⟨Z2146,(R Z6398 u64 64),Z2146,Z2146⟩,⟨(R u124 Z3087 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z475,Z4529,Z475,Z475⟩,⟨(R u124 Z1458 124),Z5454,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2328 109),Z6664,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3417,Z7718,Z3417,Z3417⟩⟩,⟨⟨(R Z612 u80 80),Z4831,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1650,(R (R Z5662 u27 27) u91 91),Z1650,Z1650⟩,⟨(R u113 Z2552 113),Z6842,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3710⟩⟩,⟨⟨⟨Z172,Z4062,Z172,Z172⟩,⟨(R u20 Z1014 20),Z5058,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R (R u38 Z1945 38) u46 46),Z6146,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u120 Z2885 120),(R Z7342 u64 64),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z354,Z4351,Z354,Z354⟩,⟨(R u20 Z1213 20),Z5234,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z2211 u44 44),Z6444,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u62 Z3176 62),Z7489,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z502,Z4675,Z502,Z502⟩,⟨(R u93 Z1491 93),Z5511,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6740,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3463,(R Z7836 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R Z721 u80 80),Z4888,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1712,Z5737,Z1712,Z1712⟩,⟨(R u49 Z2590 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3771,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z748 u16 16),Z4907,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1754,Z5773,Z1754,Z1754⟩,⟨(R u113 Z2614 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z189,(R (R Z4074 u27 27) u91 91),Z189,Z189⟩,⟨(R u93 Z1077 93),Z5063,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2004 103),Z6184,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2890 120),Z7371,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z363,Z4380,Z363,Z363⟩,⟨(R u120 Z1231 120),Z5241,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u108 Z2222 108),Z6456,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3211,Z7506,Z3211,Z3211⟩⟩,⟨⟨Z507,Z4736,Z507,Z507⟩,⟨(R u93 Z1496 93),(R (R Z5522 u27 27) u91 91),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2424 109),Z6769,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3852,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z894 20),Z4931,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u103 Z1810 103),Z5980,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2734,(R (R Z7053 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u38 Z262 38),Z4136,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1132,Z5105,Z1132,Z1132⟩,⟨(R u103 Z2028 103),(R (R Z6306 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u62 Z2963 62),(R (R Z7421 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z389,Z4452,Z389,Z389⟩,⟨Z1310,Z5276,Z1310,Z1310⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6512,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 (R u120 Z3308 120) 124),Z7608,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z551,Z4767,Z551,Z551⟩,⟨(R u93 Z1528 93),Z5571,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2500 49),Z6795,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z983 u84 84) u91 91),Z4973,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1848,Z6024,Z1848,Z1848⟩,⟨(R u120 Z2818 120),(R (R Z7173 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z300,Z4198,Z300,Z300⟩,⟨Z1155,Z5138,Z1155,Z1155⟩,⟨(R u45 Z2090 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z3031 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4510 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,Z5432,Z1357,Z1357⟩,⟨(R u109 Z2316 109),Z6580,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3351,(R Z7666 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4812,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1593 93),Z5616,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),Z6825,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4007,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1001 20),Z5005,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u45 (R u38 Z1880 38) 45),Z6070,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R u120 Z2874 120),(R (R Z7295 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u103 Z335 103),Z4314,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1197,Z5212,Z1197,Z1197⟩,⟨(R Z2161 u46 46),Z6410,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7474 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z486,Z4562,Z486,Z486⟩,⟨(R u29 Z1473 29),Z5467,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,Z6714,Z2382,Z2382⟩,⟨Z3433,(R Z7740 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4843 u27 27) u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1657 u80 80),(R (R Z5688 u27 27) u91 91),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2557 113),Z6851,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),Z4911,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1762,Z5842,Z1762,Z1762⟩,⟨Z2626,(R (R Z6940 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z193 u84 84),Z4078,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1107,Z5072,Z1107,Z1107⟩,⟨(R u103 Z2009 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u49 Z2901 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z372,Z4402,Z372,Z372⟩,⟨Z1241,(R (R Z5248 u27 27) u91 91),Z1241,Z1241⟩,⟨Z2230,Z6464,Z2230,Z2230⟩,⟨Z3258,(R Z7560 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z512,Z4740,Z512,Z512⟩,⟨Z1500,(R (R Z5531 u27 27) u91 91),Z1500,Z1500⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R Z6780 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3856,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,Z4953,Z926,Z926⟩,⟨Z1821,Z5988,Z1821,Z1821⟩,⟨(R u62 Z2752 62),(R (R Z7071 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z275,(R (R Z4143 u27 27) u91 91),Z275,Z275⟩,⟨Z1139,(R (R Z5115 u27 27) u91 91),Z1139,Z1139⟩,⟨(R u38 Z2043 38),(R (R Z6312 u16 16) u80 80),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u124 Z2976 124),(R (R Z7425 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z398,(R (R Z4472 u27 27) u91 91),Z398,Z398⟩,⟨Z1322,Z5298,Z1322,Z1322⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6536,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3318,(R Z7626 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4772 u27 27) u91 91),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1534 93),(R (R Z5587 u27 27) u91 91),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),Z6807,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z988 u91 91),Z4980,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1854,Z6034,Z1854,Z1854⟩,⟨(R u120 Z2822 120),(R (R Z7192 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z306,(R (R Z4207 u27 27) u91 91),Z306,Z306⟩,⟨Z1169,Z5147,Z1169,Z1169⟩,⟨(R u109 Z2110 109),Z6350,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3051 u91 91),(R (R Z7447 u16 16) u80 80),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R u65 Z447 65),Z4514,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1424 20),Z5442,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2320 109),Z6606,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,Z7676,Z3385,Z3385⟩⟩,⟨⟨Z599,Z4816,Z599,Z599⟩,⟨Z1606,Z5638,Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z6830,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3675⟩⟩,⟨⟨⟨Z141,Z4024,Z141,Z141⟩,⟨(R u20 Z1005 20),Z5014,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u38 Z1927 38),Z6084,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u120 Z2878 120),(R (R Z7301 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4322 u27 27) u91 91),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u20 Z1202 20),Z5221,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u108 Z2178 108),Z6420,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3096 124),(R (R Z7480 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z492,Z4585,Z492,Z492⟩,⟨(R u93 Z1484 93),Z5489,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),Z6719,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3452,Z7754,Z3452,Z3452⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4852,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5701 u27 27) u91 91),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),Z6859,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4920,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1787 u39 39),Z5956,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6958 u64 64),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4094,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1117,Z5091,Z1117,Z1117⟩,⟨(R u103 Z2015 103),Z6270,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2927 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4424 u27 27) u91 91),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1248 u84 84),(R (R Z5257 u27 27) u91 91),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u108 Z2270 108),Z6476,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3263,Z7572,Z3263,Z3263⟩⟩,⟨⟨Z525,Z4751,Z525,Z525⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5537,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u108 Z2467 108),(R (R Z6784 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z931 u84 84),Z4960,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1828,Z5998,Z1828,Z1828⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7080 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z285,Z4152,Z285,Z285⟩,⟨Z1144,Z5122,Z1144,Z1144⟩,⟨(R u103 Z2063 103),(R (R Z6318 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2999,(R (R Z7432 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4488 u27 27) u91 91),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1335,(R (R Z5419 u27 27) u91 91),Z1335,Z1335⟩,⟨(R u108 Z2290 108),Z6548,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3323,Z7637,Z3323,Z3323⟩⟩,⟨⟨Z565,Z4783,Z565,Z565⟩,⟨(R u29 Z1556 29),(R (R Z5597 u27 27) u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),Z6813,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3976,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z993 20),Z4986,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u108 Z1859 108),Z6050,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u103 Z2832 103),(R (R Z7199 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4216,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1180,Z5177,Z1180,Z1180⟩,⟨(R u109 Z2128 109),Z6378,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z7453 u16 16) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z465,Z4526,Z465,Z465⟩,⟨Z1451,(R (R Z5448 u27 27) u91 91),Z1451,Z1451⟩,⟨(R u109 Z2324 109),Z6654,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,Z7691,Z3395,Z3395⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4826 u27 27) u91 91),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5656 u27 27) u91 91),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R Z6838 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4048,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1009 20),Z5037,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u38 Z1937 38),(R (R Z6110 u16 16) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 Z2882 120),Z7309,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u103 Z346 103),Z4332,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u20 Z1207 20),Z5228,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2205,Z6432,Z2205,Z2205⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z498,Z4656,Z498,Z498⟩,⟨(R u93 Z1488 93),Z5502,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6726,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3458,Z7782,Z3458,Z3458⟩⟩,⟨⟨(R Z718 u80 80),Z4863,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5716,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),Z6871,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4925 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1797 103),(R (R Z5970 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2693 49),(R Z7000 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u38 Z251 38),Z4120,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1121,Z5101,Z1121,Z1121⟩,⟨(R u103 Z2024 103),(R (R Z6298 u16 16) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2942,(R (R Z7415 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z382,Z4432,Z382,Z382⟩,⟨(R u93 Z1287 93),Z5263,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2275 108),Z6496,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u120 Z3298 120),Z7580,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z539,(R (R Z4756 u27 27) u91 91),Z539,Z539⟩,⟨(R u29 Z1508 29),Z5546,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2485 u80 80),(R (R Z6791 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,(R (R Z4967 u27 27) u91 91),Z936,Z936⟩,⟨Z1837,Z6010,Z1837,Z1837⟩,⟨(R (R Z2810 u39 39) u56 56),Z7110,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z296 u102 102),Z4171,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1148,(R (R Z5131 u27 27) u91 91),Z1148,Z1148⟩,⟨(R u120 Z2073 120),(R (R Z6330 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R Z7436 u16 16) u80 80),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4493 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1348,Z5425,Z1348,Z1348⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6564,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3331,Z7646,Z3331,Z3331⟩⟩,⟨⟨Z579,Z4802,Z579,Z579⟩,⟨(R u29 Z1569 29),Z5603,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2516 113),Z6820,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3996,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z997 20),(R (R Z4996 u27 27) u91 91),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u108 Z1864 108),Z6058,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u120 Z2870 120),(R Z7256 u64 64),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u103 Z330 103),Z4232,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1191,Z5208,Z1191,Z1191⟩,⟨Z2156,Z6402,Z2156,Z2156⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z7462 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z476,Z4530,Z476,Z476⟩,⟨(R (R Z1460 u84 84) u91 91),Z5457,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u109 Z2356 109),(R Z6672 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3424,(R Z7722 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4837,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1653 u80 80),(R (R Z5665 u27 27) u91 91),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2553 113),Z6843,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3715⟩⟩,⟨⟨⟨Z174,Z4064,Z174,Z174⟩,⟨(R u29 Z1044 29),Z5059,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u38 Z1946 38) u46 46),Z6152,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u120 Z2886 120),Z7345,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z356,Z4366,Z356,Z356⟩,⟨Z1215,(R (R Z5235 u27 27) u91 91),Z1215,Z1215⟩,⟨(R Z2212 u44 44),(R Z6446 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7490,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z503,Z4676,Z503,Z503⟩,⟨(R u93 Z1492 93),Z5514,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2420 109),Z6742,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3464⟩,⟨⟨Z722,Z4893,Z722,Z722⟩,⟨(R u38 Z1723 38),Z5738,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2602 113),Z6889,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3773,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z767,Z4908,Z767,Z767⟩,⟨(R Z1759 u102 102),Z5778,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2615 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4075 u27 27) u91 91),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1082 93),Z5066,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2006 103),Z6186,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u120 Z2891 120),(R (R Z7398 u16 16) u80 80),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z365,Z4381,Z365,Z365⟩,⟨Z1235,Z5242,Z1235,Z1235⟩,⟨(R u108 Z2223 108),Z6458,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7511 u64 64),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z508,Z4737,Z508,Z508⟩,⟨(R u93 Z1497 93),(R (R Z5525 u27 27) u91 91),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,Z6771,Z2435,Z2435⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3853,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z896 20),Z4932,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1815,Z5982,Z1815,Z1815⟩,⟨(R u62 (R u38 Z2742 38) 62),(R (R Z7068 u16 16) u80 80),(R u62 (R u38 Z2742 38) 62),(R u62 (R u38 Z2742 38) 62)⟩⟩,⟨⟨(R u38 Z263 38),Z4138,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1133,Z5109,Z1133,Z1133⟩,⟨(R u103 Z2029 103),(R (R Z6308 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u62 Z2964 62),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z391,Z4468,Z391,Z391⟩,⟨Z1311,Z5292,Z1311,Z1311⟩,⟨(R u108 Z2281 108),Z6516,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 Z3309 124),(R Z7611 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z556,Z4769,Z556,Z556⟩,⟨(R u93 Z1529 93),Z5572,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2502 49),Z6800,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z984 u84 84) u91 91),Z4974,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1851,(R Z6026 u64 64),Z1851,Z1851⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7180,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z302,Z4200,Z302,Z302⟩,⟨Z1158,Z5141,Z1158,Z1158⟩,⟨(R u45 Z2095 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3033 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4511 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,Z5436,Z1358,Z1358⟩,⟨(R u109 Z2317 109),Z6584,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3353,Z7673,Z3353,Z3353⟩⟩,⟨⟨Z593,Z4813,Z593,Z593⟩,⟨(R u93 Z1594 93),Z5632,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6826,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1002 20),Z5006,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6078,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2875 120),(R (R Z7296 u16 16) u80 80),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u103 Z336 103),Z4316,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1198,Z5215,Z1198,Z1198⟩,⟨(R (R Z2162 u44 44) u46 46),Z6412,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u124 Z3093 124),(R (R Z7477 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z488,Z4564,Z488,Z488⟩,⟨(R u29 Z1474 29),Z5468,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3434,Z7742,Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4844 u27 27) u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1658 u80 80),(R (R Z5692 u27 27) u91 91),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2558 113),(R Z6855 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z774 u80 80),Z4914,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1763 u102 102),Z5846,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2628,(R (R Z6944 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z4080,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,Z5088,Z1108,Z1108⟩,⟨(R u103 Z2010 103),(R (R Z6236 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u49 Z2902 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z374 u16 16),Z4403,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u120 Z1242 120),(R (R Z5251 u27 27) u91 91),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2235,Z6470,Z2235,Z2235⟩,⟨Z3259,Z7567,Z3259,Z3259⟩⟩,⟨⟨Z513,Z4741,Z513,Z513⟩,⟨(R u29 Z1501 29),Z5532,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6781 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3857,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,(R (R Z4954 u27 27) u91 91),Z927,Z927⟩,⟨Z1822,Z5990,Z1822,Z1822⟩,⟨(R u62 (R u38 Z2754 38) 62),(R (R Z7074 u16 16) u80 80),(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩⟩,⟨⟨Z276,(R (R Z4144 u27 27) u91 91),Z276,Z276⟩,⟨Z1140,Z5116,Z1140,Z1140⟩,⟨(R u38 Z2045 38),(R (R Z6313 u16 16) u80 80),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u124 Z2987 124),(R (R Z7426 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4476 u27 27) u91 91),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1323,Z5302,Z1323,Z1323⟩,⟨(R u108 Z2286 108),Z6538,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3319,Z7633,Z3319,Z3319⟩⟩,⟨⟨(R Z562 u91 91),Z4773,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R Z1552 u126 126),(R (R Z5588 u27 27) u91 91),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2509 113),Z6808,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3894,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z990 20),Z4981,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u108 Z1855 108),(R (R Z6042 u16 16) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z7194 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z308,(R (R Z4208 u27 27) u91 91),Z308,Z308⟩,⟨Z1170,Z5150,Z1170,Z1170⟩,⟨(R u109 Z2116 109),Z6354,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3080 124),(R (R Z7448 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z455,Z4515,Z455,Z455⟩,⟨Z1425,(R (R Z5443 u27 27) u91 91),Z1425,Z1425⟩,⟨(R u109 Z2321 109),Z6608,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3390,(R Z7681 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u108 Z600 108),Z4819,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1627 u16 16),Z5642,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2527 49),Z6831,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4028,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u20 Z1006 20),Z5015,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u38 Z1930 38),Z6086,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u120 Z2879 120),(R (R Z7304 u16 16) u80 80),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z343,Z4326,Z343,Z343⟩,⟨Z1203,(R (R Z5223 u27 27) u91 91),Z1203,Z1203⟩,⟨Z2182,Z6426,Z2182,Z2182⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R Z7481 u16 16) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z495,Z4588,Z495,Z495⟩,⟨(R u93 Z1485 93),Z5493,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),Z6721,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3454,(R Z7767 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4854,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5710,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6862 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3822,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4922,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1788 u39 39),Z5960,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6970 u64 64),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4097,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1118,Z5092,Z1118,Z1118⟩,⟨(R u103 Z2016 103),(R (R Z6293 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2933 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4427,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1254,Z5258,Z1254,Z1254⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6490 u64 64),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z7575,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z530,Z4753,Z530,Z530⟩,⟨(R u29 Z1505 29),Z5541,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 Z2472 108),(R (R Z6785 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z932 u84 84),Z4961,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1830,Z6000,Z1830,Z1830⟩,⟨Z2787,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z287,Z4161,Z287,Z287⟩,⟨Z1145,Z5126,Z1145,Z1145⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R Z6320 u16 16) u80 80),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z3011,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4490 u27 27) u91 91),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1341,Z5420,Z1341,Z1341⟩,⟨(R u45 Z2302 45),Z6550,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3325,Z7638,Z3325,Z3325⟩⟩,⟨⟨Z567,Z4799,Z567,Z567⟩,⟨(R u29 Z1557 29),Z5598,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),(R Z6817 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3980,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z994 20),Z4990,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1860,Z6052,Z1860,Z1860⟩,⟨(R u103 Z2833 103),(R (R Z7200 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z326 u39 39),Z4227,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1181,Z5178,Z1181,Z1181⟩,⟨Z2133,Z6382,Z2133,Z2133⟩,⟨(R u124 Z3085 124),(R (R Z7455 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z471,Z4527,Z471,Z471⟩,⟨(R u124 Z1452 124),(R (R Z5449 u27 27) u91 91),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2325 109),Z6656,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3397,Z7699,Z3397,Z3397⟩⟩,⟨⟨(R u108 Z607 108),Z4827,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5657 u27 27) u91 91),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),Z6839,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4050,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1010 20),Z5041,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u38 Z1940 38),Z6118,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 Z2883 120),Z7321,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z347,Z4342,Z347,Z347⟩,⟨Z1209,Z5229,Z1209,Z1209⟩,⟨Z2209,Z6434,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z499,Z4672,Z499,Z499⟩,⟨(R u93 Z1489 93),(R (R Z5509 u27 27) u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3460,Z7803,Z3460,Z3460⟩⟩,⟨⟨(R Z719 u80 80),Z4867,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5732,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),Z6872,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3842,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4926,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1798 103),(R (R Z5972 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2708 113),Z7011,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u38 Z256 38),Z4124,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1124,Z5102,Z1124,Z1124⟩,⟨(R u103 Z2025 103),(R (R Z6300 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2946,(R (R Z7417 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z383,Z4442,Z383,Z383⟩,⟨(R u93 Z1299 93),Z5267,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6500,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u120 Z3299 120),Z7582,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z542,Z4757,Z542,Z542⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5550,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2493 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z943 20),Z4968,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R Z1839 u44 44),Z6012,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2815 120),Z7112,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z297 u102 102),Z4188,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1151,(R (R Z5132 u27 27) u91 91),Z1151,Z1151⟩,⟨(R u120 Z2075 120),(R (R Z6332 u16 16) u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u124 Z3026 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4494 u27 27) u91 91),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1354,Z5426,Z1354,Z1354⟩,⟨(R u109 Z2313 109),(R Z6568 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3333,(R Z7651 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4803,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1581 93),Z5607,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),Z6821,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z998 20),(R (R Z4997 u27 27) u91 91),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1867,Z6060,Z1867,Z1867⟩,⟨(R u120 Z2871 120),(R Z7271 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z331,Z4235,Z331,Z331⟩,⟨Z1193,Z5209,Z1193,Z1193⟩,⟨(R (R Z2157 u44 44) u46 46),Z6404,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u124 Z3089 124),(R (R Z7465 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z477,Z4532,Z477,Z477⟩,⟨(R u29 Z1468 29),Z5458,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),Z6674,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3425,Z7733,Z3425,Z3425⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4838 u27 27) u91 91),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1654,(R (R Z5666 u27 27) u91 91),Z1654,Z1654⟩,⟨(R u113 Z2554 113),(R Z6847 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3716⟩⟩,⟨⟨⟨Z178,Z4065,Z178,Z178⟩,⟨Z1065,Z5060,Z1065,Z1065⟩,⟨(R (R u38 Z1948 38) u46 46),Z6154,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u120 Z2887 120),Z7347,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z357,Z4368,Z357,Z357⟩,⟨(R u20 Z1218 20),Z5236,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u108 Z2217 108),Z6450,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7495,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z504,Z4692,Z504,Z504⟩,⟨(R u93 Z1493 93),Z5516,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3467⟩,⟨⟨Z724,Z4897,Z724,Z724⟩,⟨(R u38 Z1729 38),Z5742,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2604 113),Z6893,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28392 ok28392)
