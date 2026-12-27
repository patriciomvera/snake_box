import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s34881 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 1153049059096592422) (lf 57349)) (node (lf 1417261) (lf 1135023662652096579) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 7896107283534492270646) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 9002749773083725561864) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268778631) (lf 819744752580083736) (lf 1153055658985029712) (lf 10268778631)) (node (lf 103916265447589) (lf 900803493592891416) (lf 103916265447589) (lf 103916265447589)) (node (lf 101553901350691461298487368) (lf 882780298318929928) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856946281) (lf 1153035863212032012) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516071190675) (lf 864785690951942188) (lf 99516071190675) (lf 99516071190675)) (node (lf 516157) (lf 112163608428616) (lf 516157) (lf 516157)) (node (lf 14430052505) (lf 138001997414432) (lf 14430052505) (lf 14430052505)) (node (lf 135805928259766) (lf 140747420729364) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14765490324) (lf 963870381587324982) (lf 14765490324) (lf 14765490324)) (node (lf 1630403) (lf 8855392013067104190508) (lf 1630403) (lf 1630403)) (node (lf 141302345490641) (lf 1130534363923857512) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162391) (lf 1098969576328445984) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1153035866164822072) (lf 1597587)) (node (lf 3154468903) (lf 98966247473176) (lf 3154468903) (lf 3154468903)) (node (lf 100344827939109294114897932) (lf 8855337980866691924032) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 1153029265873731592) (lf 15772246187) (lf 15772246187))) (node (node (lf 11610988683) (lf 1135014318682636312) (lf 11610988683) (lf 11610988683)) (node (lf 30239992635415) (lf 100067101294636) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309182611) (lf 1130512367516958732) (lf 16309182611) (lf 16309182611)) (node (lf 132507057856721) (lf 1044913185855111182) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10256777027746147745798) (lf 1135001672419401772) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 2056371) (lf 16107044942) (lf 2056371) (lf 2056371)) (node (lf 778267) (lf 1130534359360454692) (lf 778267) (lf 778267)) (node (lf 2072701) (lf 1153051256911921172) (lf 2072701) (lf 2072701))) (node (node (lf 10773348923200854310916) (lf 1008911880586788928) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 9297978763947629002798) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 7674476113383164837896) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 140750642249760) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 8707908145663846449220) (lf 10000375941)) (node (lf 385069) (lf 774702704026288152) (lf 385069) (lf 385069)) (node (lf 8117504253868195217548) (lf 954873077803106376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823949) (lf 8781713103371979554824) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2214715405) (lf 13087801408) (lf 2214715405) (lf 2214715405)) (node (lf 135801968418983) (lf 116559910174766) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295802005) (lf 1130531059349127182) (lf 14295802005) (lf 14295802005)) (node (lf 2007157) (lf 8707745986390446866446) (lf 2007157) (lf 2007157))) (node (node (lf 963870386017198214) (lf 1080971124630487086) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16980091061) (lf 8264925065921484406828) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 1130517868027969592) (lf 8389402717) (lf 8389402717)) (node (lf 210014103650366) (lf 8707745990788493377558) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 88859811120685952352403462) (lf 1080973872671359048) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 1080959575597367342) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 6789068426640514777096) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 1108013059601661984) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 1153049061244076102) (lf 10134560903)) (node (lf 16308936883) (lf 7084360455804573614104) (lf 16308936883) (lf 16308936883)) (node (lf 5436465229) (lf 9298167931624653324364) (lf 5436465229) (lf 5436465229)) (node (lf 7584211023) (lf 828739301008474124) (lf 7584211023) (lf 7584211023))) (node (node (lf 663561) (lf 15033172035) (lf 663561) (lf 663561)) (node (lf 35737953542169) (lf 109963377180726) (lf 35737953542169) (lf 35737953542169)) (node (lf 16577650899) (lf 1130494776001740822) (lf 16577650899) (lf 16577650899)) (node (lf 1135041812513980628) (lf 9076861011850404134926) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10330428900450345598984) (lf 107214463942708) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362575905) (lf 8265006130714777223212) (lf 4362575905) (lf 4362575905)) (node (lf 6510338127) (lf 140750642249755) (lf 6510338127) (lf 6510338127)) (node (lf 3350935) (lf 9076870023447705403414) (lf 3350935) (lf 3350935))) (node (node (lf 12416491657) (lf 1135019269370642508) (lf 12416491657) (lf 12416491657)) (node (lf 13490512009) (lf 900818886755680308) (lf 13490512009) (lf 13490512009)) (node (lf 7986815079) (lf 738665108095631368) (lf 7986815079) (lf 7986815079)) (node (lf 3457353) (lf 1153055656032239652) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1153055656166457382) (lf 1138821)) (node (lf 7315234853) (lf 1135024764781297750) (lf 7315234853) (lf 7315234853)) (node (lf 59928551710789) (lf 8265060179407863906358) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584161865) (lf 8707610875103090622472) (lf 7584161865) (lf 7584161865))) (node (node (lf 13490135177) (lf 878307490654584856) (lf 1153052362060709992) (lf 13490135177)) (node (lf 134702591025301) (lf 8265060162915189489688) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353737) (lf 1130517864806744072) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211025) (lf 9076897039547911536652) (lf 7584211025) (lf 7584211025))) (node (node (lf 12147957909) (lf 918828892922937388) (lf 12147957909) (lf 12147957909)) (node (lf 516123) (lf 123158724870216) (lf 516123) (lf 516123)) (node (lf 15101141145) (lf 138004682096672) (lf 15101141145) (lf 15101141145)) (node (lf 1112522164304265398) (lf 9002893894868871446548) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6509830169) (lf 1135007172595253302) (lf 6509830169) (lf 6509830169)) (node (lf 46734412161093) (lf 9298167914032467279916) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821457) (lf 1130534364192292972) (lf 17248821457) (lf 17248821457)) (node (lf 3490073) (lf 891813885987192864) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 7674737355146901635140) (lf 1409359877)) (node (lf 61026049810471) (lf 112160387203096) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 7896125303430559924288) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 9002902895471056437256) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835717) (lf 11678277678) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855638) (lf 11543363628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672045637) (lf 1130534357749841932) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153054011731837160) (lf 1107963581577822222) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10256777044238822162438) (lf 819750800632234030) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575925) (lf 131955623329876) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 1130504672680280102) (lf 1810643) (lf 1810643)) (node (lf 1711436585126035516) (lf 1062931982679539734) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 11611185285) (lf 1080969471201927232) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821735768159698950) (lf 7896071250339426730030) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925315) (lf 6051171642093026263048) (lf 1925315) (lf 1925315)) (node (lf 3375413) (lf 1098987168514752544) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 1153051260133146692) (lf 13221666949)) (node (lf 925743) (lf 8855211858086892765208) (lf 925743) (lf 925743)) (node (lf 8707854109071898083468) (lf 9298239987019668127816) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057627309) (lf 9003083039456151584776) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 122889) (lf 13691543628) (lf 122889) (lf 122889)) (node (lf 9076653869361651925158) (lf 138550143057966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 1130493676355878932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566565) (lf 8560181040999756775438) (lf 8389566565) (lf 8389566565))) (node (node (lf 13745439023113) (lf 819754099167117364) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 7527082324569524437036) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1130537659237564472) (lf 15101305045) (lf 15101305045)) (node (lf 141304224555201) (lf 8707754997987748134934) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 12282290311) (lf 1135017070347386952) (lf 12282290311) (lf 12282290311)) (node (lf 44535120437257) (lf 8855446057362144362542) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 8781316786604770230280) (lf 16443580645) (lf 16443580645)) (node (lf 3522881) (lf 1108016358136594464) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 1153055658313941062) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 9297969744653746339864) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192783) (lf 9298167936022699835476) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927759) (lf 1098955282677235724) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 16107724912) (lf 1543675923) (lf 1543675923)) (node (lf 11511056563710617616408) (lf 117659958689846) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14967038103) (lf 1130517865746268182) (lf 14967038103) (lf 14967038103)) (node (lf 9298262528114529304756) (lf 9076897040647423164430) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 101715094462601) (lf 963869287243235380) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115624304824) (lf 900814488709169196) (lf 106115624304824) (lf 106115624304824)) (node (lf 778319) (lf 1130533262130511942) (lf 778319) (lf 778319)) (node (lf 3547567) (lf 882795691481792544) (lf 3547567) (lf 3547567))) (node (node (lf 101166211170440) (lf 117660831105102) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912455598217) (lf 918833285265195060) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 891787497707929608) (lf 7449927719) (lf 7449927719)) (node (lf 3457357) (lf 7674728331454972461094) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 8560172056890246201400) (lf 1138823)) (node (lf 130303739076749) (lf 1135030262339436640) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1135007169977630774) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145189) (lf 9002839845076273135624) (lf 16175145189) (lf 16175145189))) (node (node (lf 9597722763) (lf 918841536568459288) (lf 9076897092324469669996) (lf 9597722763)) (node (lf 9002857885867424759956) (lf 963853888912998424) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131956429430988) (lf 1130537656016338952) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584161873) (lf 9076473702282449567758) (lf 7584161873) (lf 7584161873))) (node (node (lf 14295408773) (lf 954857684640227372) (lf 14295408773) (lf 14295408773)) (node (lf 1564861) (lf 116561923440716) (lf 1564861) (lf 1564861)) (node (lf 117661972889752) (lf 17180131355) (lf 117661972889752) (lf 117661972889752)) (node (lf 7852597305) (lf 1153030366190682132) (lf 7852597305) (lf 7852597305))) (node (node (lf 319523) (lf 918839888039215168) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 7896017207143898185774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 1130538762373087342) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 1107986671322202144) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 9076689904751377694788) (lf 4630618117)) (node (lf 131403384938639) (lf 123155503644696) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 1080969471202017344) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 8707800026287440527368) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5301985295) (lf 12080930868) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957911) (lf 131952938975276) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308438262509879316) (lf 1130485979371716622) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153054011597586640) (lf 7674593210272011567118) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 118207768879239) (lf 900815593925050414) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389107765) (lf 138552827412566) (lf 8389107765) (lf 8389107765)) (node (lf 2056415) (lf 1130531060959739942) (lf 2056415) (lf 2056415)) (node (lf 141304224653501) (lf 1153011674626949142) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 99517413499013) (lf 918844280247222339) (lf 99517413499013) (lf 99517413499013)) (node (lf 963880284776317062) (lf 900815588220796974) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8929278100447367282850) (lf 8707502788712033533960) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522869) (lf 1062963868517138464) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2617319431) (lf 3539321) (lf 8560226107782356140102) (lf 2617319431)) (node (lf 925761) (lf 7527055291976643887128) (lf 925761) (lf 925761)) (node (lf 61028197523471) (lf 7896161338824648720460) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368016167116) (lf 1153056753664835592) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 663567) (lf 639043) (lf 663567) (lf 663567)) (node (lf 9076653868811560468630) (lf 112162266251316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641372183) (lf 1130512368053829652) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727329169461) (lf 8707800029585975410702) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759301641) (lf 878307492533633076) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228309039) (lf 9297969755648862617644) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 1130512371275055172) (lf 14832804045) (lf 14832804045)) (node (lf 141304157438144) (lf 8781587010278994346006) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 127005338427527) (lf 954875284275494988) (lf 127005338427527) (lf 127005338427527)) (node (lf 12101532530700077006856) (lf 7527091336166825705524) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15906676933) (lf 6124994647185017716744) (lf 15906676933) (lf 15906676933)) (node (lf 3227973) (lf 140753998102560) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 9076843033735778336848) (lf 13356032135)) (node (lf 64325255864341) (lf 7896026202248525037592) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436448841) (lf 1130480481410842632) (lf 5436448841) (lf 5436448841)) (node (lf 132507192058031) (lf 7674593209172499939340) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 783720904101576748) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 109964048269376) (lf 12953526455) (lf 12953526455)) (node (lf 122609976533143) (lf 1130538756467507222) (lf 122609976533143) (lf 122609976533143)) (node (lf 974951) (lf 6789077440436839301140) (lf 974951) (lf 974951))) (node (node (lf 10268876937) (lf 1008905279020490804) (lf 10268876937) (lf 10268876937)) (node (lf 140750441922744) (lf 918828887218683948) (lf 140750441922744) (lf 140750441922744)) (node (lf 1585320401457348688) (lf 140754334302278) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293449) (lf 1062939679260966944) (lf 3293449) (lf 3293449))) (node (node (lf 127555698213000) (lf 138546787237955) (lf 127555698213000) (lf 127555698213000)) (node (lf 15638077641) (lf 7896161325630509187124) (lf 15638077641) (lf 15638077641)) (node (lf 16040927463) (lf 1098953083653980168) (lf 16040927463) (lf 16040927463)) (node (lf 3457359) (lf 7674737338654227218470) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1153030368606601272) (lf 1204363)) (node (lf 1062944631225090188) (lf 1135039055815114819) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 9298122883533751631926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 8560172030501967134728) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 1008889885857701912) (lf 1153055660998295662) (lf 13624270987)) (node (lf 1499191) (lf 9298167903037351002136) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 1130493675819008012) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363561) (lf 828740400520101902) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 30238247673875) (lf 1080958479508570156) (lf 30238247673875) (lf 30238247673875)) (node (lf 1564851) (lf 138552156323916) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 1130511269615927332) (lf 761939) (lf 761939)) (node (lf 206715971502136) (lf 8707908119275567382548) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1466531) (lf 105558351306816) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 819750794927980590) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 140754334695542) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 1044942872669356064) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3244397) (lf 8781587035567761784900) (lf 9463472261)) (node (lf 1071961176664260750) (lf 6641602569237720039448) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121509793800333) (lf 9298239982621621616704) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873069) (lf 1153035862943596552) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11678113930) (lf 12214362166) (lf 11678113930) (lf 11678113930)) (node (lf 135802505339063) (lf 105564793733166) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916693) (lf 1130504671069667342) (lf 14295916693) (lf 14295916693)) (node (lf 16443662515) (lf 9002839848374808018958) (lf 16443662515) (lf 16443662515))) (node (node (lf 819738705199775878) (lf 954858784151855150) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1581245) (lf 7084333445201925619756) (lf 1581245) (lf 1581245)) (node (lf 1126021967398977738) (lf 1130538757541249062) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9335178535360133824700) (lf 1153022669743390742) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10846928735012479320070) (lf 109964249645128) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 7896125293534955274286) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 5534689829625983565832) (lf 7047258181) (lf 7047258181)) (node (lf 3277113) (lf 140751447654432) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617434119) (lf 3391869) (lf 9076734941847163109446) (lf 2617434119)) (node (lf 7717953587) (lf 8264925054926368129048) (lf 7717953587) (lf 7717953587)) (node (lf 1712209) (lf 8265105227498765598796) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 1153002877862707212) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 270349) (lf 14228676692) (lf 270349) (lf 270349)) (node (lf 3825655861) (lf 123157382692916) (lf 3825655861) (lf 3825655861)) (node (lf 12618104422856248672278) (lf 1130538756333289492) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664461525) (lf 1153035863346249742) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31338296188937) (lf 918833290969448500) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953575599) (lf 8264961094718503436332) (lf 12953575599) (lf 12953575599)) (node (lf 1810637) (lf 1130533261996294212) (lf 1810637) (lf 1810637)) (node (lf 3162371) (lf 9076843001849941131286) (lf 3162371) (lf 3162371))) (node (node (lf 15637733541) (lf 1080976068271767619) (lf 15637733541) (lf 15637733541)) (node (lf 14027399367) (lf 7379562419573154644020) (lf 14027399367) (lf 14027399367)) (node (lf 15369543845) (lf 8707538817509052563464) (lf 15369543845) (lf 15369543845)) (node (lf 3211591) (lf 8707908128071660404772) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40133852209159) (lf 878296495538143256) (lf 9076861048134287851600) (lf 40133852209159)) (node (lf 93091568025198314593222676) (lf 864774696573861912) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192777) (lf 137997836353544) (lf 62128917192777) (lf 62128917192777)) (node (lf 131957436268718) (lf 7674737324360576057356) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10182836929063844724740) (lf 878300894926897196) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115288703129) (lf 117660629778496) (lf 106115288703129) (lf 106115288703129)) (node (lf 14430150857) (lf 138001057775648) (lf 14430150857) (lf 14430150857)) (node (lf 7986667575) (lf 936830091722489876) (lf 7986667575) (lf 7986667575))) (node (node (lf 221195) (lf 1135014320561684532) (lf 221195) (lf 221195)) (node (lf 581699) (lf 9298077842039919706156) (lf 581699) (lf 581699)) (node (lf 1585320401457250336) (lf 1130537660848177232) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457297) (lf 828753594659684384) (lf 3457297) (lf 3457297))) (node (node (lf 11611234443) (lf 1008922871206674499) (lf 11611234443) (lf 11611234443)) (node (lf 8560226109437932765320) (lf 864791189248278582) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 7305649318299359805448) (lf 16577847527) (lf 16577847527)) (node (lf 3391829) (lf 8781587019075087368230) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155655) (lf 3408215) (lf 9076861025044543668262) (lf 155655)) (node (lf 3020251173) (lf 1135023667417153620) (lf 3020251173) (lf 3020251173)) (node (lf 13758980235) (lf 8855337975369133785142) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 1153011673687425032) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187370119) (lf 878301993096364056) (lf 1153056758496673872) (lf 110511187370119)) (node (lf 103916265447573) (lf 8855337958876459368472) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556937) (lf 1130511267736879112) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211053) (lf 8707908114877520871436) (lf 7584211053) (lf 7584211053))) (node (node (lf 12147925139) (lf 900814494413422636) (lf 12147925139) (lf 12147925139)) (node (lf 499763) (lf 13422411848) (lf 499763) (lf 499763)) (node (lf 15101239497) (lf 138002668584992) (lf 15101239497) (lf 15101239497)) (node (lf 135805928128694) (lf 1153022669609173012) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 14765490316) (lf 963877534855512118) (lf 14765490316) (lf 14765490316)) (node (lf 1663171) (lf 9298113870836938735660) (lf 1663171) (lf 1663171)) (node (lf 15101305041) (lf 1130537662458789992) (lf 15101305041) (lf 15101305041)) (node (lf 3211543) (lf 1107976775717404704) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 1153049060304551992) (lf 7158066364012550996100)) (node (lf 3154436111) (lf 100065759117336) (lf 3154436111) (lf 3154436111)) (node (lf 114912724082885) (lf 9298059838636526469184) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 7674737322161552801800) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758472331) (lf 11544059948) (lf 13758472331) (lf 13758472331)) (node (lf 34638307581975) (lf 105564659515436) (lf 34638307581975) (lf 34638307581975)) (node (lf 8929188018558074372242) (lf 1130517865075179532) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347153) (lf 1062927584633028622) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10256777044238889312274) (lf 1135014320024813612) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 2056363) (lf 16912449614) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 1130537657895387172) (lf 680011) (lf 680011)) (node (lf 1711436585663037532) (lf 1153056754470141972) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10773348927598900822020) (lf 1008911876090257472) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834058006599) (lf 7379562416274619760686) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892547) (lf 8707493781512778776584) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 936857579513495584) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 9076843027138708570180) (lf 11074117765)) (node (lf 7583686701) (lf 7822194189957278826520) (lf 7583686701) (lf 7583686701)) (node (lf 8707800064226900869260) (lf 1080973869248528456) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823917) (lf 9003074032256896827400) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 122893) (lf 13423108168) (lf 122893) (lf 122893)) (node (lf 135802505322663) (lf 117659421818926) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443416725) (lf 1130533258372415502) (lf 16443416725) (lf 16443416725)) (node (lf 8389566579) (lf 9002893891570336563214) (lf 8389566579) (lf 8389566579))) (node (node (lf 963870385950048390) (lf 1135002774548742190) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548461) (lf 8855220876281263800364) (lf 1548461) (lf 1548461)) (node (lf 6241820749) (lf 1130531062167699512) (lf 6241820749) (lf 6241820749)) (node (lf 1720439936224313406) (lf 1153029266813255702) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 12282355879) (lf 1080973869248479299) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 8265096203806836424750) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 7305577260705321746440) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 140753058463776) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 9076861042636729712710) (lf 11208302727)) (node (lf 12282388627) (lf 7527082313574408159256) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 1080981565829988430) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584210991) (lf 882782497342226444) (lf 7584210991) (lf 7584210991))) (node (node (lf 663585) (lf 15033983072) (lf 663585) (lf 663585)) (node (lf 4362543157) (lf 112162400469046) (lf 4362543157) (lf 4362543157)) (node (lf 14430134423) (lf 1130504671606538262) (lf 14430134423) (lf 14430134423)) (node (lf 1135041812513980596) (lf 1153051256509267982) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10330428900450345582600) (lf 954862087988478004) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4362543137) (lf 8855301941074556616748) (lf 4362543137) (lf 4362543137)) (node (lf 794719) (lf 140754334285892) (lf 794719) (lf 794719)) (node (lf 3416479) (lf 1153052356557783062) (lf 3416479) (lf 3416479))) (node (node (lf 15637880997) (lf 116553870327875) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147913) (lf 7822320306140008218676) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274567) (lf 747672307484590088) (lf 7047274567) (lf 7047274567)) (node (lf 3375437) (lf 1153056755543883812) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1153056755678101542) (lf 1204357)) (node (lf 7315234829) (lf 1135024762163740739) (lf 7315234829) (lf 7315234829)) (node (lf 42336231399437) (lf 9298077847537477845046) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960349040712) (lf 9002758780282980319240) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 900803497552822404) (lf 900803493190197272) (lf 1153055660595642472) (lf 900803497552822404)) (node (lf 134702322458773) (lf 8855355973274968883224) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080987069898653896) (lf 1130531058946473992) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695761) (lf 1153055654421626892) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295441557) (lf 918841537910636588) (lf 14295441557) (lf 14295441557)) (node (lf 417835) (lf 131954818023496) (lf 417835) (lf 417835)) (node (lf 123159665344712) (lf 138005084799008) (lf 123159665344712) (lf 123159665344712)) (node (lf 7986913385) (lf 1153029266679037972) (lf 7986913385) (lf 7986913385))) (node (node (lf 53330676293657) (lf 1135014320695902262) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681115943860034904130) (lf 9298239971626505338924) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214564942032) (lf 1130537662727225452) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522841) (lf 936849882931986464) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 8560181070686570725444) (lf 2483101701)) (node (lf 61026049777679) (lf 10201186328) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 8265060184905422045248) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930605) (lf 9076689871766028861448) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13758734477) (lf 11677491246) (lf 13758734477) (lf 13758734477)) (node (lf 93696104703966975552176150) (lf 116559775957036) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 1130537656284774412) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 140747018076174) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 100615582834835) (lf 819750794189783086) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362575917) (lf 138552693194836) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 1130511269750145062) (lf 1810635) (lf 1810635)) (node (lf 14020088509751603462204) (lf 1098960780235374614) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15369347237) (lf 1135012670153392192) (lf 15369347237) (lf 15369347237)) (node (lf 118210990497927) (lf 8265006131814288850990) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 6789041405042750504968) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 1107994367903711264) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 1153052359644790852) (lf 13221798021)) (node (lf 532525) (lf 9297933715856727310360) (lf 532525) (lf 532525)) (node (lf 61028331806791) (lf 963882476215320652) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127590605) (lf 1153052355618258952) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5435940873) (lf 13690830915) (lf 5435940873) (lf 5435940873)) (node (lf 9076653869361651925142) (lf 100067638165556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1130494775867523092) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 9002902898769591320590) (lf 8389566549) (lf 8389566549))) (node (node (lf 31337759301653) (lf 878301994975412276) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592311) (lf 7822230229749414133804) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 1130538758749208632) (lf 15101305037) (lf 15101305037)) (node (lf 141303419248833) (lf 1153030366324899862) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 15503515783) (lf 112155421147203) (lf 15503515783) (lf 15503515783)) (node (lf 57729259970569) (lf 9298167915131978907694) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 9002677715489687502856) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 140753461166112) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 1153056757825585222) (lf 13355835527)) (node (lf 1482805) (lf 7084369463003828371480) (lf 1482805) (lf 1482805)) (node (lf 6510223439) (lf 8855446079352376918102) (lf 6510223439) (lf 6510223439)) (node (lf 7449731119) (lf 1107962482066194444) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 16912769148) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719541) (lf 123157516910646) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577650887) (lf 1130531059885998102) (lf 16577650887) (lf 16577650887)) (node (lf 1135041811574325428) (lf 1153055654555844622) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10268893321) (lf 963869282075697204) (lf 10268893321) (lf 10268893321)) (node (lf 1153027620231151800) (lf 7822320301741961707564) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321431) (lf 1130534361642156102) (lf 15101321431) (lf 15101321431)) (node (lf 3383707) (lf 891802890870751264) (lf 3383707) (lf 3383707))) (node (node (lf 127555698213028) (lf 123151745400899) (lf 127555698213028) (lf 127555698213028)) (node (lf 15638012101) (lf 7896125296833490157620) (lf 15638012101) (lf 15638012101)) (node (lf 7986798663) (lf 936823494652723208) (lf 7986798663) (lf 7986798663)) (node (lf 3490125) (lf 8707745999584586399782) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1153029269094957112) (lf 1204359)) (node (lf 130304812884109) (lf 1135030259721961539) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132458639373) (lf 9298113876334496874550) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638241481) (lf 1153022668803866632) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476770955) (lf 83568118751256) (lf 1153055660864077932) (lf 11476770955)) (node (lf 9002839869819446395028) (lf 1080947480969461784) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131956429430984) (lf 1130538755527983112) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192107241) (lf 1153003977508569102) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295670933) (lf 954870334929666092) (lf 14295670933) (lf 14295670933)) (node (lf 1548467) (lf 117661435084876) (lf 1548467) (lf 1548467)) (node (lf 123159665246360) (lf 17181925408) (lf 123159665246360) (lf 123159665246360)) (node (lf 206716105818216) (lf 8707800032884510294036) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1351843) (lf 918839882200670272) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 8264952088618760306734) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 140754334629998) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 140749836845088) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3228009) (lf 1153030369411907652) (lf 2483200005)) (node (lf 855780147877691534) (lf 131951596797976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724033677) (lf 9298113881832055013440) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016382146554406048989228) (lf 8781587002582412951560) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95667109314694) (lf 12080144436) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669491) (lf 138550008840236) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308434414017740820) (lf 137998239006734) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986913395) (lf 9076545759876487626766) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782161559) (lf 900827139535339566) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107757) (lf 131956428636256) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 1130533259983028262) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131228) (lf 7305658333195195957270) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125906229502117) (lf 918844288233209928) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035937878814244998) (lf 8265042160611307880494) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876069) (lf 9002650693891923230728) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 1071971067906097184) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 8707800060372300988486) (lf 4764803079)) (node (lf 1369155863667130412) (lf 783709903281045528) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 100949364644900102929465414) (lf 8265096220299510841420) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007368016167084) (lf 639588115048153100) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2214699017) (lf 1597518) (lf 2214699017) (lf 2214699017)) (node (lf 1515577) (lf 12080234548) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 1130531059751780372) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 8781587005880947834894) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 18143619751945) (lf 900818892459933748) (lf 18143619751945) (lf 18143619751945)) (node (lf 516151) (lf 7379517379178834346028) (lf 516151) (lf 516151)) (node (lf 16980353237) (lf 936856480001851419) (lf 16980353237) (lf 16980353237)) (node (lf 1157563658807279808) (lf 9076734915458884042774) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 8486322024707295297670) (lf 963882476215304259) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 7822239241346715402292) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 6789077433839769534472) (lf 15906676901) (lf 15906676901)) (node (lf 3293509) (lf 1153029267752779812) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 10939990040) (lf 1153049061915164752) (lf 7305658333200028598407)) (node (lf 64324987297813) (lf 8264961083723387158552) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192781) (lf 1130481580922486792) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957436268774) (lf 7674674273965792755724) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 945853788350218387) (lf 783720897659125804) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 106115288719513) (lf 112163071557696) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116066455) (lf 140754333909014) (lf 135804116066455) (lf 135804116066455)) (node (lf 974935) (lf 8707538824106122330132) (lf 974935) (lf 974935))) (node (node (lf 12416393365) (lf 1080962877555081268) (lf 12416393365) (lf 12416393365)) (node (lf 140750441906360) (lf 7822338316140471222316) (lf 140750441906360) (lf 140750441906360)) (node (lf 12986944728738600452128) (lf 1130531063778312272) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326217) (lf 1098968476816801824) (lf 3326217) (lf 3326217))) (node (node (lf 127555698196616) (lf 138551552344142) (lf 127555698196616) (lf 127555698196616)) (node (lf 14027399305) (lf 8265096207105371308084) (lf 14027399305) (lf 14027399305)) (node (lf 16577798375) (lf 1107960283042938888) (lf 16577798375) (lf 16577798375)) (node (lf 3178833) (lf 1153030367398641702) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 8560226100085774745656) (lf 1335435)) (node (lf 1062952877763674252) (lf 1135039060579942512) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827885064449117683724) (lf 9298167919530025418806) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 8707745983091911983112) (lf 16040960235) (lf 16040960235))) (node (node (lf 909820592747806859) (lf 1080947480969371672) (lf 1153056760509939822) (lf 909820592747806859)) (node (lf 31339772698647) (lf 9298239960631389061144) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309199059) (lf 1130494775330652172) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074449) (lf 882783596853854222) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47832447000599) (lf 1080958476085649452) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564843) (lf 14227767374) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 1130512369127571492) (lf 761931) (lf 761931)) (node (lf 2072827) (lf 9076843000750429503508) (lf 2072827) (lf 2072827))) (node (node (lf 1351717) (lf 954868679756480547) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 7896026214343152943150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 5239505895649074839560) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 1062957271447273504) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3309933) (lf 9002947964452679057476) (lf 10000343173)) (node (lf 1071961176664227982) (lf 6715389545532692463640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886822541) (lf 918844280381472840) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 8707908112678497615880) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11678113926) (lf 13087719478) (lf 11678113926) (lf 11678113926)) (node (lf 101717107859607) (lf 109962840309806) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 1130511268139532302) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880275) (lf 1153022669206519822) (lf 16577880275) (lf 16577880275))) (node (node (lf 963853893275631750) (lf 1008901980485607470) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16980123837) (lf 7379481350381815316524) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 140754334040102) (lf 1810525) (lf 1810525)) (node (lf 210014640652382) (lf 7305793441184017317910) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10847144912193109418018) (lf 954873077803057219) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120453701) (lf 8265060175009817395246) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 666607513789169672) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 1062977062656868384) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 1153035867104346182) (lf 4764917767)) (node (lf 3691405331) (lf 8855220865286147522584) (lf 3691405331) (lf 3691405331)) (node (lf 44535523156041) (lf 8855401037858544992332) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007367613317292) (lf 9076473701182937939980) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 663565) (lf 14362001475) (lf 663565) (lf 663565)) (node (lf 35737953558553) (lf 131953475846196) (lf 35737953558553) (lf 35737953558553)) (node (lf 12618104419007622332438) (lf 140754333892628) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104664461493) (lf 8707908115977032499214) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330320810210796666888) (lf 918833285130903604) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12819292335) (lf 9297978762848117375020) (lf 12819292335) (lf 12819292335)) (node (lf 2072797) (lf 1130534361507938372) (lf 2072797) (lf 2072797)) (node (lf 3187075) (lf 1153049058022850582) (lf 3187075) (lf 3187075))) (node (node (lf 12416508041) (lf 1080976073842098252) (lf 12416508041) (lf 12416508041)) (node (lf 128107132035271) (lf 7822284277342989189172) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 9002686722688942260232) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293511) (lf 1153049058962374692) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1677795333) (lf 810737553325326360) (lf 1153051260938453072) (lf 1677795333)) (node (lf 101716973740197) (lf 8265006119719660945432) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 1130493675550572552) (lf 6510223433) (lf 6510223433)) (node (lf 131957436235950) (lf 8560226075896518934540) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 83418980840614172431630340) (lf 819749701120606252) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622745) (lf 123158187999296) (lf 12416622745) (lf 12416622745)) (node (lf 14430150809) (lf 107756703186971) (lf 14430150809) (lf 14430150809)) (node (lf 135805995245751) (lf 1062930883167911956) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12684796045) (lf 864791194952532022) (lf 12684796045) (lf 12684796045)) (node (lf 614467) (lf 1008900880974069804) (lf 614467) (lf 614467)) (node (lf 1585320401323032608) (lf 1130538760359821392) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522833) (lf 936839987327189024) (lf 3522833) (lf 3522833))) (node (node (lf 15772000427) (lf 1080980466318344259) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 8265006136212335362102) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 7674584199774221926408) (lf 16040911047) (lf 16040911047)) (node (lf 3424597) (lf 9002947947960004640806) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 1153052357631524902) (lf 77978150488493595035746308)) (node (lf 4094009381) (lf 1080981565829988419) (lf 4094009381) (lf 4094009381)) (node (lf 1053954476615417994) (lf 918834384776822838) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9076870068535266164902) (lf 7305658325498614562824) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13490004103) (lf 864780748853870616) (lf 9076861061328427384936) (lf 13490004103)) (node (lf 101716973625493) (lf 918817892102406168) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579145) (lf 891787497707888648) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 1153049057351761932) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295408787) (lf 900814488306475052) (lf 14295408787) (lf 14295408787)) (node (lf 499739) (lf 116561655005256) (lf 499739) (lf 499739)) (node (lf 15101239449) (lf 138004279394336) (lf 15101239449) (lf 15101239449)) (node (lf 1112522164304265398) (lf 7674728321559367811092) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 120958896734348) (lf 1008906383028650038) (lf 120958896734348) (lf 120958896734348)) (node (lf 1728707) (lf 8855401020266358947884) (lf 1728707) (lf 1728707)) (node (lf 17248821469) (lf 1130538761970434152) (lf 17248821469) (lf 17248821469)) (node (lf 3277079) (lf 140748628738080) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3539297) (lf 9076861034940148318264) (lf 1089541)) (node (lf 7449468967) (lf 105563317338136) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323595) (lf 918839882334961728) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 8560181037701221892104) (lf 1941613) (lf 1941613))) (node (node (lf 11610988677) (lf 11543273516) (lf 11610988677) (lf 11610988677)) (node (lf 65424633159703) (lf 109962706092076) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 1130531059214909452) (lf 1744981) (lf 1744981)) (node (lf 141303419314385) (lf 1071934784021987342) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 84023517546404981246148614) (lf 810743601377476654) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004373065187498) (lf 117661971955796) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 12765570287955020955674) (lf 1130538757407031332) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1711436585663037500) (lf 828744798566613014) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 88255274414894044026257412) (lf 1008913531800387648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 7527136368864564609070) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 1152998479547695112) (lf 1892515) (lf 1892515)) (node (lf 3178801) (lf 1044943972181000224) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 1153049061109858372) (lf 13221601413)) (node (lf 532527) (lf 7895981166252251250712) (lf 532527) (lf 532527)) (node (lf 8707854109071898132620) (lf 1135017065582280776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091597) (lf 9076861008551869251592) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5435940877) (lf 13422362691) (lf 5435940877) (lf 5435940877)) (node (lf 135801968320663) (lf 123156980039726) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 140754333843470) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679253) (lf 1153029266276384782) (lf 7852679253) (lf 7852679253))) (node (node (lf 1253401) (lf 1135002771931029550) (lf 1253401) (lf 1253401)) (node (lf 16980091053) (lf 7084360466799689891884) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 1130533261190987832) (lf 8389369941) (lf 8389369941)) (node (lf 141304224686305) (lf 7674737329858134196246) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11745419399) (lf 1080973874818842696) (lf 11745419399) (lf 11745419399)) (node (lf 57729259986953) (lf 9298113871936450363438) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 7674512142180183867400) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 1108015258624950304) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 1153051260267364422) (lf 13355786375)) (node (lf 16308953267) (lf 7822230218754297856024) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434569) (lf 1135030259721961550) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449960527) (lf 936825693675978764) (lf 7449960527) (lf 7449960527))) (node (node (lf 10035389081661311385608) (lf 16107462768) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 3825639449) (lf 12214452278) (lf 3825639449) (lf 3825639449)) (node (lf 14967038151) (lf 1130511268676403222) (lf 14967038151) (lf 14967038151)) (node (lf 1135041812513849524) (lf 9076870019049658892302) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 84122774184073) (lf 954862082686738484) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806208975238779568160) (lf 9298023798844391161900) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6376054863) (lf 1130517868967493702) (lf 6376054863) (lf 6376054863)) (node (lf 3449251) (lf 1153055655092715542) (lf 3449251) (lf 3449251))) (node (node (lf 15637717129) (lf 116561319460942) (lf 15637717129) (lf 15637717129)) (node (lf 14027399365) (lf 8265042163909842763828) (lf 14027399365) (lf 14027399365)) (node (lf 7047274535) (lf 828737101985218568) (lf 7047274535) (lf 7047274535)) (node (lf 3391821) (lf 7674674288259443916838) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 7305793459875714990136) (lf 1335429)) (node (lf 59926403915789) (lf 1135024766928781398) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 963870381587415094) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145191) (lf 1153012773199069192) (lf 16175145191) (lf 16175145191))) (node (node (lf 1138699) (lf 900827138058944536) (lf 1153056760107286632) (lf 1138699)) (node (lf 6936804533563976614036) (lf 9298077831044803428376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 1130533257969762312) (lf 123159329734856) (lf 123159329734856)) (node (lf 7584194665) (lf 7674512145478718750734) (lf 7584194665) (lf 7584194665))) (node (node (lf 117110136316053) (lf 94563235029036) (lf 117110136316053) (lf 117110136316053)) (node (lf 417819) (lf 138551887888456) (lf 417819) (lf 417819)) (node (lf 1008923978503880856) (lf 135247849324571) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 7986913337) (lf 7674737328758622568468) (lf 7986913337) (lf 7986913337))) (node (node (lf 6510092321) (lf 900825489529700416) (lf 6510092321) (lf 6510092321)) (node (lf 97926090784102505085681668) (lf 7379508373079091216430) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 140754334613612) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 1062950674377408544) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 8707755023276515573828) (lf 4630585349)) (node (lf 96218744414351) (lf 116558433779736) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 954868679756595264) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722466349) (lf 1153030365385375752) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891447050372) (lf 13087653934) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407757334) (lf 117659287601196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262509879364) (lf 1130538755796418572) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153054011731837136) (lf 7674584203072756809742) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 118207768879251) (lf 878301994572759086) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389140541) (lf 123159664394326) (lf 8389140541) (lf 8389140541)) (node (lf 2056413) (lf 1130512369261789222) (lf 2056413) (lf 2056413)) (node (lf 141304224719085) (lf 1107967979624333334) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12148056197) (lf 1135014321366990912) (lf 12148056197) (lf 12148056197)) (node (lf 127008023044231) (lf 8855301942174068244526) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990851) (lf 7231763262812585050120) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 140750776483872) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3424633) (lf 1153055658179723332) (lf 1105927)) (node (lf 7583834157) (lf 7084333434206809341976) (lf 7583834157) (lf 7583834157)) (node (lf 44535523106831) (lf 1080976068271784012) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127590573) (lf 9076897037348888281096) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 270351) (lf 13691805772) (lf 270351) (lf 270351)) (node (lf 9076626847213796245654) (lf 105565196386356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003847) (lf 1130504671472320532) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389566517) (lf 1153030365788028942) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143619768329) (lf 864790095440904244) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362592303) (lf 7896017206044386557996) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 140754334187576) (lf 16980386013) (lf 16980386013)) (node (lf 141304157569248) (lf 8560226081394077073430) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 100617059360903) (lf 112163272900684) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 7084369478396991160372) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 1153002877594271752) (lf 15638241445) (lf 15638241445)) (node (lf 3178821) (lf 1108019656671526944) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 8707908152260916215888) (lf 11208417415)) (node (lf 31339638464533) (lf 7379517368183718068248) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965263) (lf 9298240000213807661152) (lf 7583965263) (lf 7583965263)) (node (lf 110620845065368920025317422) (lf 140746883858444) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013707411) (lf 16912449603) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 131953610063926) (lf 12416639157) (lf 12416639157)) (node (lf 14430036119) (lf 1130534358420930582) (lf 14430036119) (lf 14430036119)) (node (lf 2023543) (lf 1153056754067488782) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 963877534721294388) (lf 12416393367) (lf 12416393367)) (node (lf 1153027620231151800) (lf 8855337969871575646252) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15034212566) (lf 1130537660177088582) (lf 15034212566) (lf 15034212566)) (node (lf 3178761) (lf 936838887815544864) (lf 3178761) (lf 3178761))) (node (node (lf 127554490237064) (lf 131948912164931) (lf 127554490237064) (lf 127554490237064)) (node (lf 13490495625) (lf 8265060178308352278580) (lf 13490495625) (lf 13490495625)) (node (lf 7986798631) (lf 1044909887320227848) (lf 7986798631) (lf 7986798631)) (node (lf 3359055) (lf 8781532975879558823974) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 7674737348549831868472) (lf 1335431)) (node (lf 846771849111306380) (lf 1135030264486920288) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 8265105215404137693238) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145161) (lf 7305793433487435923464) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624254603) (lf 954846689523949592) (lf 1153056760375722092) (lf 13624254603)) (node (lf 9002857884217955877012) (lf 1134990677303214104) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1080987069898653896) (lf 140754333794312) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363565) (lf 738668406630514702) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7822230218758660702340) (lf 1008900885470511148) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548459) (lf 123158993305676) (lf 1548459) (lf 1548459)) (node (lf 123159531028632) (lf 1130494776941264932) (lf 123159531028632) (lf 123159531028632)) (node (lf 206716105818168) (lf 9002947938064399990804) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1368227) (lf 918841539252813888) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 7084369475098456277038) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 1130538762775740532) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 891820483057057824) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 8560226106682844512324) (lf 4630683653)) (node (lf 1071961176664260774) (lf 138548666662936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306155323533) (lf 8855446067257749012544) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091627) (lf 9002947931467330224136) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9597698182) (lf 13087703092) (lf 9597698182) (lf 9597698182)) (node (lf 105015777091751) (lf 98967723868206) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509764628) (lf 1130493675953225742) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577896691) (lf 1153012773601722382) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 918829992434565166) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 138553498501216) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 1130534359494672422) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345000124) (lf 1153012774138593302) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8412526040113556504708) (lf 109962102161480) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 8855337970971087274030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 9076437670186895654920) (lf 7315726437) (lf 7315726437)) (node (lf 3424567) (lf 1098992666072973344) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 8781587036667273412678) (lf 2617368583)) (node (lf 1466419) (lf 7822203197156533583896) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 8855392030659290234956) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855504637150434525356) (lf 7674485122781442850828) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 106505) (lf 14228414548) (lf 106505) (lf 106505)) (node (lf 35737953558581) (lf 116560312827956) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248672326) (lf 1130534358286712852) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664576181) (lf 9002947934765865107470) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31338296188949) (lf 900818886352986164) (lf 31338296188949) (lf 31338296188949)) (node (lf 516143) (lf 7527091331768779194412) (lf 516143) (lf 516143)) (node (lf 1810645) (lf 1130517868833275972) (lf 1810645) (lf 1810645)) (node (lf 141303352131776) (lf 1153035863883120662) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 12416508069) (lf 1008918473160097859) (lf 12416508069) (lf 12416508069)) (node (lf 13490512069) (lf 8264961099116549947444) (lf 13490512069) (lf 13490512069)) (node (lf 16443547845) (lf 7305586267904576503816) (lf 16443547845) (lf 16443547845)) (node (lf 3342661) (lf 9002902910864219226148) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 10201096216) (lf 8781713142954398154832) (lf 1122313)) (node (lf 93091568025198314593337380) (lf 7379562404179991855128) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 1130484879457419272) (lf 6510223437) (lf 6510223437)) (node (lf 1080995317913796782) (lf 9002839847275296391180) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1220629) (lf 878297596391964716) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 12885540928) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 137999715434528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974903) (lf 1153003977911222292) (lf 974903) (lf 974903))) (node (node (lf 12416393353) (lf 1135006073083625524) (lf 12416393353) (lf 12416393353)) (node (lf 1597507) (lf 8265060173910305767468) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348640) (lf 1130533262801600592) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3457291) (lf 1107975676205760544) (lf 3457291) (lf 3457291))) (node (node (lf 1400875) (lf 963886874261880899) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 9298167918430513791028) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 140746615422984) (lf 15638257863) (lf 15638257863)) (node (lf 3211601) (lf 8560226090190170095654) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 8707800052675719594040) (lf 1597579)) (node (lf 1062952877763625100) (lf 94568200896536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114947084) (lf 7527172407557188288576) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 9002893888271801679880) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 1134996726496591896) (lf 1153056760912593012) (lf 1155085)) (node (lf 65424767508519) (lf 95669054717996) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309215443) (lf 1130504670935449612) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363537) (lf 891790796242812942) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 47832446984211) (lf 1080971124496269356) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056383) (lf 14362001486) (lf 2056383) (lf 2056383)) (node (lf 778323) (lf 1130531060825522212) (lf 778323) (lf 778323)) (node (lf 2056435) (lf 1153049057888632852) (lf 2056435) (lf 2056435))) (node (node (lf 10773132750418740527108) (lf 954868679756505152) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670170696942895236) (lf 8264961095818015064110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 630578716770140168) (lf 1876131) (lf 1876131)) (node (lf 3227943) (lf 1071964470836232224) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3162479) (lf 9076734940747651481668) (lf 11074084997)) (node (lf 8781505959233624260750) (lf 7084324427007554584600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629901) (lf 8855355999663247949896) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639725) (lf 9076842994153359736840) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95667109314694) (lf 12886237248) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669479) (lf 112161863598126) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803989) (lf 1130512367651176462) (lf 14832803989) (lf 14832803989)) (node (lf 16577880243) (lf 7305793436785970806798) (lf 16577880243) (lf 16577880243))) (node (node (lf 963870386017198226) (lf 1008913530592428078) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685058221) (lf 783720898397323308) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 1130511270958104632) (lf 6510321749) (lf 6510321749)) (node (lf 210014640652350) (lf 7674728322658879438870) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10847144907794593103878) (lf 954873085252239432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 963865983540903982) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 6051198663690790535176) (lf 7315693637) (lf 7315693637)) (node (lf 3473723) (lf 1071984262045827104) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4765048839) (lf 3441021) (lf 8707908146763358076998) (lf 4765048839)) (node (lf 12282405043) (lf 9297942723055982067736) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 9298122895628379537484) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 1153003977374351372) (lf 1957999) (lf 1957999))) (node (node (lf 270345) (lf 14362894422) (lf 270345) (lf 270345)) (node (lf 4362543159) (lf 138550545711156) (lf 4362543159) (lf 4362543159)) (node (lf 12618104422856248573974) (lf 137998775877654) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664330421) (lf 9076842997451894620174) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10330428900450345598996) (lf 918841538447507508) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 105565935550638) (lf 7379562415175108132908) (lf 105565935550638) (lf 105565935550638)) (node (lf 1826911) (lf 1130537660042870852) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 9076861016248450646038) (lf 3195139) (lf 3195139))) (node (node (lf 15637880999) (lf 1135019267223158860) (lf 15637880999) (lf 15637880999)) (node (lf 114912455614601) (lf 8265006135112823734324) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 9076473698983914684424) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 9076861023945032040484) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4899151881) (lf 810731500307120152) (lf 9076870055333542608976) (lf 4899151881)) (node (lf 101716973740181) (lf 8855301930079440338968) (lf 101716973740181) (lf 101716973740181)) (node (lf 7583965257) (lf 1130494775062216712) (lf 7583965257) (lf 7583965257)) (node (lf 131407344877742) (lf 8707800028486463782924) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10182981059645083369476) (lf 878301994438541356) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526425) (lf 131954281152576) (lf 12953526425) (lf 12953526425)) (node (lf 15101255881) (lf 138001863180320) (lf 15101255881) (lf 15101255881)) (node (lf 135805189939383) (lf 1098959680723746836) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12617678988) (lf 900827140072210486) (lf 12617678988) (lf 12617678988)) (node (lf 680003) (lf 1080958476085739564) (lf 680003) (lf 680003)) (node (lf 15101321425) (lf 140754334384208) (lf 15101321425) (lf 15101321425)) (node (lf 3195157) (lf 1062940778772611104) (lf 3195157) (lf 3195157))) (node (node (lf 11745452171) (lf 1080980471888609364) (lf 11745452171) (lf 11745452171)) (node (lf 7181279307) (lf 8855301946572114755638) (lf 7181279307) (lf 7181279307)) (node (lf 16040911015) (lf 8707601867903835865096) (lf 16040911015) (lf 16040911015)) (node (lf 3473749) (lf 1153035864956862502) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 1106053) (lf 3473751) (lf 9076897053841562697766) (lf 1106053)) (node (lf 3020201997) (lf 1080981571400237142) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 7896125297933001785398) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 7674593206973476683784) (lf 1908841) (lf 1908841))) (node (node (lf 13490004101) (lf 864774695835664408) (lf 1153051262549065832) (lf 13490004101)) (node (lf 134702591025317) (lf 7822338305145354944536) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353741) (lf 1130512367248523272) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211049) (lf 9076861010750892507148) (lf 7584211049) (lf 7584211049))) (node (node (lf 10268876933) (lf 900827139401121836) (lf 10268876933) (lf 10268876933)) (node (lf 516147) (lf 117661166649416) (lf 516147) (lf 516147)) (node (lf 14295834777) (lf 138004547862560) (lf 14295834777) (lf 14295834777)) (node (lf 135805122822326) (lf 8707745989688981749780) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 4362346521) (lf 1080971125167358006) (lf 4362346521) (lf 4362346521)) (node (lf 1613893) (lf 8855446056262632734764) (lf 1613893) (lf 1613893)) (node (lf 141302345474257) (lf 140754334580840) (lf 141302345474257) (lf 141302345474257)) (node (lf 3424537) (lf 882806686598234144) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3162467) (lf 1153055657374416952) (lf 872488965)) (node (lf 7449468943) (lf 109961363914776) (lf 7449468943) (lf 7449468943)) (node (lf 114912724082829) (lf 7822338327135587500096) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792478765) (lf 8707754990291166740488) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13758472325) (lf 13087637548) (lf 13758472325) (lf 13758472325)) (node (lf 93696104730989123407855654) (lf 112161729380396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135158341) (lf 1130533258238197772) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445818464107210014928) (lf 1098956382188863502) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10256777044238889312262) (lf 878300895061114926) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1548349) (lf 123159530176596) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 140754334023716) (lf 1827037) (lf 1827037)) (node (lf 1711436585662906428) (lf 936831191234117654) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 12148121765) (lf 1080969474624847936) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821732469624815622) (lf 864786791201767470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 639585916024897544) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 1062958370958917664) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 9076861041537218084932) (lf 11074183301)) (node (lf 7583834159) (lf 8264916047727113371672) (lf 7583834159) (lf 7583834159)) (node (lf 8707854107422429315212) (lf 9298113886230101524552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 1153051256106614792) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2214715401) (lf 13423370312) (lf 2214715401) (lf 2214715401)) (node (lf 7010591510958326464662) (lf 131953073193006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 1130485979774369812) (lf 134704470204565) (lf 134704470204565)) (node (lf 64329148440629) (lf 7674737325460087685134) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 18143619768341) (lf 1135014320159031342) (lf 18143619768341) (lf 18143619768341)) (node (lf 2072765) (lf 7379508371979579588652) (lf 2072765) (lf 2072765)) (node (lf 8389369933) (lf 1130534360702631992) (lf 8389369933) (lf 8389369933)) (node (lf 141304224686273) (lf 8560181045397803286550) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15503581351) (lf 1135017065582231619) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 8855401021365870575662) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 8707529810309797806088) (lf 15906709733) (lf 15906709733)) (node (lf 3506497) (lf 140753326932000) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 1153052359779008582) (lf 10134610055)) (node (lf 16308920467) (lf 8264952076524132401176) (lf 16308920467) (lf 16308920467)) (node (lf 5436465225) (lf 8855446078252865290324) (lf 5436465225) (lf 5436465225)) (node (lf 61030076637231) (lf 1062926485121400844) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1204243) (lf 16107044931) (lf 1204243) (lf 1204243)) (node (lf 4362543129) (lf 116560447045686) (lf 4362543129) (lf 4362543129)) (node (lf 16577716439) (lf 1130512368188047382) (lf 16577716439) (lf 16577716439)) (node (lf 1103514964915290292) (lf 1153052356020912142) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268893333) (lf 954870335466537012) (lf 10268893333) (lf 10268893333)) (node (lf 141300197744825) (lf 7527172396562072010796) (lf 141300197744825) (lf 141300197744825)) (node (lf 778327) (lf 1130531063107223622) (lf 778327) (lf 778327)) (node (lf 3482023) (lf 1153056754604359702) (lf 3482023) (lf 3482023))) (node (node (lf 15637880969) (lf 117653516173379) (lf 15637880969) (lf 15637880969)) (node (lf 128107132035269) (lf 8855337974269622157364) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927751) (lf 882780298318970888) (lf 7449927751) (lf 7449927751)) (node (lf 3440973) (lf 1153022670817132582) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 7674728341350577111096) (lf 1597573)) (node (lf 130303739125901) (lf 1080987063388209219) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 1008906378532208694) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 7674674271766769500168) (lf 15638257865) (lf 15638257865))) (node (node (lf 80396297311661228071944203) (lf 918817891968114712) (lf 9076870070726705397868) (lf 80396297311661228071944203)) (node (lf 9002857885867424759972) (lf 954846689524039704) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131955422757064) (lf 1130534357481406472) (lf 131955422757064) (lf 131955422757064)) (node (lf 7584194641) (lf 1153002877996924942) (lf 7584194641) (lf 7584194641))) (node (node (lf 12147925125) (lf 107213927071788) (lf 12147925125) (lf 12147925125)) (node (lf 11584834534455200006170) (lf 13690847308) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123159665344664) (lf 138005219033120) (lf 123159665344664) (lf 123159665344664)) (node (lf 7986815033) (lf 8707754996888236507156) (lf 7986815033) (lf 7986815033))) (node (node (lf 303139) (lf 900827140743299136) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 810743595673223214) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827427) (lf 1130537662861443182) (lf 827427) (lf 827427)) (node (lf 3195173) (lf 1098979471933243424) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 9002902928456405270596) (lf 2483134469)) (node (lf 105015105872015) (lf 117657945423896) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510062301381) (lf 1008911876090347584) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792429613) (lf 8560226073697495678984) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1171471) (lf 12080021539) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 123156845821996) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544200348022960848916) (lf 140754333827084) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153054011731804368) (lf 1153011674090078222) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 100615582834823) (lf 864786796906020910) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094074925) (lf 131955757547606) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 1130517866820010022) (lf 1827019) (lf 1827019)) (node (lf 141304224719069) (lf 140747554947094) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15369412773) (lf 918844286085726280) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575462789314) (lf 9298023799943902789678) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990819) (lf 7674485120582419595272) (lf 1990819) (lf 1990819)) (node (lf 3473717) (lf 1044949469739221024) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1153056757691367492) (lf 1543577607)) (node (lf 925741) (lf 7379481339386699038744) (lf 925741) (lf 925741)) (node (lf 61028331806735) (lf 1135019264605536332) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127393965) (lf 1153055654153191432) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5436088335) (lf 1335374) (lf 5436088335) (lf 5436088335)) (node (lf 9076653869361651826838) (lf 109963242962996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 1130511268542185492) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852433461) (lf 8560226076996030562318) (lf 7852433461) (lf 7852433461))) (node (node (lf 31338296188951) (lf 864790088998453300) (lf 31338296188951) (lf 31338296188951)) (node (lf 532543) (lf 8264952087519248678956) (lf 532543) (lf 532543)) (node (lf 1843421) (lf 891820483057057819) (lf 1843421) (lf 1843421)) (node (lf 141304157569216) (lf 8707800033984021921814) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 127005875364007) (lf 954875276826345539) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101424440460528091144) (lf 7379517383576880857140) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16443613413) (lf 675614713043927048) (lf 16443613413) (lf 16443613413)) (node (lf 3195205) (lf 140753863868448) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 8781695128555888640080) (lf 13355901063)) (node (lf 64325255864357) (lf 819738700300075032) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395977) (lf 138001057775643) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090799) (lf 7674584201973245181964) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (node (lf 101717107974297) (lf 138550679928886) (lf 101717107974297) (lf 101717107974297)) (node (lf 16577650839) (lf 1130537656955863062) (lf 16577650839) (lf 16577650839)) (node (lf 974963) (lf 675621310113693716) (lf 974963) (lf 974963))) (node (node (lf 101715094446217) (lf 1008905283517022260) (lf 101715094446217) (lf 101715094446217)) (node (lf 140750441922748) (lf 9298059827641410191404) (lf 140750441922748) (lf 140750441922748)) (node (lf 1843297) (lf 1130538759688732742) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 1044925280483049504) (lf 3211529) (lf 3211529))) (node (node (lf 1044936279761125512) (lf 131954482479182) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128106595131529) (lf 1008905279020580916) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 1062924286098145288) (lf 6912794663) (lf 6912794663)) (node (lf 3408207) (lf 1153029267886997542) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 8560181064089500958776) (lf 1597575)) (node (lf 1062952877763674276) (lf 1135039058432458864) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947140) (lf 8855401025763917086774) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461640) (lf 7674728314962298044424) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476787339) (lf 963853888912908312) (lf 9076897093423981297774) (lf 11476787339)) (node (lf 9002857885867424645268) (lf 8855446045267516456984) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 137998104789004) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107217) (lf 747675606019473422) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 1008900880973979692) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 131955086458956) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 1130504672546062372) (lf 778333) (lf 778333)) (node (lf 206716105719864) (lf 1153035863748902932) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1400995) (lf 105564055650368) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 7379517380278345973806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 140754334679156) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 936856480001851424) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3195245) (lf 8707800059272789360708) (lf 4630814725)) (node (lf 1071952929991475342) (lf 6420241640352802766872) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629957) (lf 9298167925027583557696) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 9076734907762302648328) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95667109314694) (lf 12215148598) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015777091735) (lf 100067235512366) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916741) (lf 1130494775464869902) (lf 14295916741) (lf 14295916741)) (node (lf 16443662547) (lf 7674674275065304383502) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145159) (lf 107214061289518) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559213) (lf 138554572243056) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 1130537658029604902) (lf 2056395) (lf 2056395)) (node (lf 9445872513899808129212) (lf 9076626829067826954262) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368103) (lf 109956397858883) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 7822338317239982850094) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 1152999579059339272) (lf 7852597349) (lf 7852597349)) (node (lf 3178809) (lf 1107999865461932064) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4764852231) (lf 3375485) (lf 9002947965552190685254) (lf 4764852231)) (node (lf 3691421747) (lf 7895990173451506008088) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 9298113888429124780108) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368015970476) (lf 8707502790911056789516) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5435924489) (lf 14227767363) (lf 5435924489) (lf 5435924489)) (node (lf 31339772813337) (lf 117659824472116) (lf 31339772813337) (lf 31339772813337)) (node (lf 12617996332616565440534) (lf 1130537656821645332) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 134706483601589) (lf 9076734911060837531662) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 31337759285257) (lf 900827139937992756) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575607) (lf 7896026213243641315372) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 1130531062973005892) (lf 16980353229) (lf 16980353229)) (node (lf 1157563658807279808) (lf 8707908120375079010326) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 11208532105) (lf 1080976071694614604) (lf 11208532105) (lf 11208532105)) (node (lf 110514274869385) (lf 9297978767246163886132) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 7674521149379438624776) (lf 16443547813) (lf 16443547813)) (node (lf 3162439) (lf 1153030367264423972) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1677795335) (lf 13087473688) (lf 9003074071839315427408) (lf 1677795335)) (node (lf 93091568025198314593337364) (lf 7527136356769936703512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965261) (lf 1130485978969063432) (lf 7583965261) (lf 7583965261)) (node (lf 1080995317913796782) (lf 7674728317161321299980) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46732801155093) (lf 810742501865848876) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526453) (lf 116561118134336) (lf 12953526453) (lf 12953526453)) (node (lf 15101255893) (lf 137999849668640) (lf 15101255893) (lf 15101255893)) (node (lf 7986667575) (lf 828743699054985236) (lf 7986667575) (lf 7986667575))) (node (node (lf 828746454143238280) (lf 1135006070465912884) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 565315) (lf 8855355984270085161004) (lf 565315) (lf 565315)) (node (lf 12986944728738600452128) (lf 1130534362313244752) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490059) (lf 140748494503968) (lf 3490059) (lf 3490059))) (node (node (lf 11745468587) (lf 963886881576763476) (lf 11745468587) (lf 11745468587)) (node (lf 15638012041) (lf 7379562420672666271798) (lf 15638012041) (lf 15638012041)) (node (lf 15638257831) (lf 6125057697579801018376) (lf 15638257831) (lf 15638257831)) (node (lf 3375445) (lf 8707800042780114944038) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335443) (lf 3473761) (lf 8781587028970692018232) (lf 1335443)) (node (lf 1433647) (lf 95667712540696) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 900825483825446976) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943819) (lf 9076680864566774104072) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167751181) (lf 1134990677303123992) (lf 5167751181) (lf 5167751181)) (node (lf 65424767508503) (lf 98967589650476) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134419) (lf 1130511268005314572) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 936826793187606542) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10256632912558071889926) (lf 1135001675037114412) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1466539) (lf 15033172046) (lf 1466539) (lf 1466539)) (node (lf 778315) (lf 1130533259848810532) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 9076861015148939018260) (lf 2056427) (lf 2056427))) (node (node (lf 10773348927599370608674) (lf 963875879145463872) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670172895966150788) (lf 8855256906177794457646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 6789032397843495747592) (lf 1925351) (lf 1925351)) (node (lf 3260711) (lf 1107993268392067104) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3244399) (lf 1153035866970128452) (lf 13221568645)) (node (lf 4362461229) (lf 7527046284777389129752) (lf 4362461229) (lf 4362461229)) (node (lf 8707854109071898132676) (lf 9298077857433082495048) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091621) (lf 1153049057083326472) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1006739465) (lf 12885450816) (lf 1006739465) (lf 1006739465)) (node (lf 135802102669463) (lf 11677581358) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443416773) (lf 1130517865209397262) (lf 16443416773) (lf 16443416773)) (node (lf 9224480056519836713138) (lf 7674728318260832927758) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026202252887867526) (lf 1080959579020197934) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548469) (lf 7895990184446622285868) (lf 1548469) (lf 1548469)) (node (lf 6510321741) (lf 1130512370469748792) (lf 6510321741) (lf 6510321741)) (node (lf 210014640521278) (lf 8560172038198548529174) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10847144912192639614982) (lf 963880284506996808) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 1008901980485697582) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 6124985639985762959368) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 1099005860212703264) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3473789) (lf 9076843028238220197958) (lf 9597689991)) (node (lf 12148170899) (lf 6715425574329711493144) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 8855446073854818779212) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211051) (lf 738667307118886924) (lf 7584211051) (lf 7584211051))) (node (node (lf 5436088329) (lf 15033720928) (lf 5436088329) (lf 5436088329)) (node (lf 3825655833) (lf 105565330604086) (lf 3825655833) (lf 3825655833)) (node (lf 14430134471) (lf 1130493676490096662) (lf 14430134471) (lf 14430134471)) (node (lf 134705544077493) (lf 1153049057485979662) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330428896601853558792) (lf 98966985883700) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581121) (lf 7896071249239915102252) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 1130538759554515012) (lf 6510338135) (lf 6510338135)) (node (lf 3219847) (lf 1153051257046138902) (lf 3219847) (lf 3219847))) (node (node (lf 15637733513) (lf 1135019264605519939) (lf 15637733513) (lf 15637733513)) (node (lf 15638012103) (lf 9298023803242437673012) (lf 15638012103) (lf 15638012103)) (node (lf 7449944167) (lf 1153003977105915912) (lf 7449944167) (lf 7449944167)) (node (lf 3408201) (lf 1153052357497307172) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9740205143286557491204) (lf 878300893584719896) (lf 1153052360450097232) (lf 9740205143286557491204)) (node (lf 134702322573461) (lf 9298023787849274884120) (lf 134702322573461) (lf 134702322573461)) (node (lf 7584096337) (lf 1130504670667014152) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 8781587004781436207116) (lf 1974385) (lf 1974385))) (node (node (lf 10268876947) (lf 864785697394393132) (lf 10268876947) (lf 10268876947)) (node (lf 864792845495992472) (lf 138551351017536) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101255833) (lf 108856349032475) (lf 15101255833) (lf 15101255833)) (node (lf 135805928259798) (lf 1107966880112705556) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 14765162636) (lf 918841538581725238) (lf 14765162636) (lf 14765162636)) (node (lf 1614019) (lf 1135001672419491884) (lf 1614019) (lf 1614019)) (node (lf 17248821471) (lf 1130533264412213352) (lf 17248821471) (lf 17248821471)) (node (lf 3277077) (lf 1071947978161569824) (lf 3277077) (lf 3277077))) (node (node (lf 15772016811) (lf 1135023665269669972) (lf 15772016811) (lf 15772016811)) (node (lf 5302214667) (lf 9298023804341949300790) (lf 5302214667) (lf 5302214667)) (node (lf 16577781959) (lf 8781388844198808289288) (lf 16577781959) (lf 16577781959)) (node (lf 3490133) (lf 8707908129171172032550) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p34881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb3e2ff806507690b361668319059d47ce01c91bea2cf063c8b351f180ca17ec27283b4a3d306448f451ef89da0ed28f6c00b000e04e28f5c0070275463e0c881bd231e01fa8f4c5e500b206fa1d7c381075d21060c880e902960a6c0df8785824a1e7c375c8410f090a5e03583b285270a5c1898292828313ac1d7413d8282004c09e46e58dd61664372465b8032028c85f46578cb6165c32b51e78a9a12243a2858aa3cb1b343678c32a3c705fc07590bea3c3478454984611515478623b846d1509477e2ec81b4a3bb03cc01144bb897614e28edc6b50dc547662ea86e2857319f435542b385720acc19251d5a3aa28ca8ebc873030e22f28eac18715f9474e1ad82c6a3a303ac09d51cf8b2a165c33a51cd8fca216c3f751cb943e062456251c98bc617947f841a1831e00bc10681a0a38f03ac08a51c581c6033406c8e54a387044c14851c1812202ca8dfc09101591c1e38d87508e071c0c2d08706a37b193c3a64105820a46ba8ddca3303122cca0e9c1950c02074a88dc359223546e618d8216a36f2eac1248c34a36b0c5418d836ea3670aa443587b5909e1ed28d8c37f0baa0e7c2aa84c7030146be2aa8180a35b165433a51aba35246ac0c68a24a35728c48d4c189030e2bea24dc49b0d7d469e04880b4a34b065c0fc8022a34717c433951a1853a06fa8cfc35906d1467600a85b0a33717bc1d2c379074946662fd8672a32f0de402e83a6a32b014402e8e28a32709741925191832a17f42d8518f8cf21db28bdc5fd22f51e9e42387a6a31b182c0de918b8cf220ba3d2c8530f491fce3eb87f290cb219443387f6a3131c2c6bd5187879a0f04643518583ee08ca8c1cd4904da335a8c0c4ad22ff21743fdc84f0ff545f61bf83ed007e0e728bdc6950ce545e62d8871d0d7614e28bbc3eb0c2d2ff617382df17f9216616f82e717ed06960c790ff03491d8e42c8763103615d2426c85d0e2a1d963b2884ca2eb1504391438f86ee0e3a3ebc8530fad45ce0c781a0a2e301840454ef182a605340ac8ef0a2df08cc33b516d86621c928b5c5f10c2d45a61bb85b9078e0e3a8b3c26d0b7600cc0d147b78f32214c3db409783ee025c0595165a2ca036c0618e9ea2cb394c0688e64a2c71b7439a51618aa20e5422046d38db21b4c2d8515f8de61cea39bc3330c621ca2210c82110461f1a20dc41b0a3610821b9c5570e6d0dc61b9831106e1457602483988ebf006400980b48ebb00143af875ca2b7187c2025159812a109c05643b780de0eda8abc57722ab1d048a9d0ad10311e1e4278786876f0e0427985ff076d45462e58396a29f16ec0d0514d8986143a8a5c4eb076944f6162913ca2930994192514784ba0b228a2c04902291ee642087b887630e041d85143893214e28a0c1f704291df642a877c907b214c41e513f8bb2012c1cd47d3902e1f4a3c7c8550f1d44f635a8704876313b41ec83b0a2770f6c89cc5f5225944de0768324a26b03ac899c047051604523cbc4eb0e091d863b08796a263026405a512f87020ec2896c381076544ae2fd86030469449e1c09126a17706a401147f1a1761fc2894c61b0ce5449e30183b2a24b06540e940f181e204e2891c0eb027144862a790a0a23f0d0c2bd511d82220414011511b83ee08e22bdc5550af544661c083b6a22f441c2bb51158702180c1db5113832a180c0e9511186720dba887c4990991443619d836e8fdb219c3f6477f90821dfa41cc84710711ec635a86e08ed31da43d8510b8a9a0d04884c71b0e6d1f3e42a87ce8fa320e442387d09003219c40047678ece1fc2883d0af10354416400886710ad20264118808a2071d9440251018672060a87fc7d3102e1e5287ec33721c1428e2ac90a296bb156c5ae50f18f9e21544184b5d868e060a5a9c6cd06621c9a413c827090e120c2a58b5d0e922d4a624c33906d12f9e30d865296a70ce41b482d317ce42ac178824f214606048788b4716d22d4c07a86cd066215a41a986f504ae43f25f3c33906d20b4c85582f117cd1ade38e86b70a712f9e6218c4917ce300c2b481810d9a0cc41a986f504ae03d487ec73f04ee1ea643288670f5143ee0fb8234a1f317cc30b50f78b2a1c0287ac5a10b4e19ca879c5950b2e19ca878c24f16dd42d62b490b4a1df17e438050eda15a215a875c5690cc21cea874c33706d1436e17e8368a1530be48544b5d890e120c2a590db16b9439e168831f0479436e85190daa1cb029c0c150e3832e066419250dfa1be0d92870c1f70435437e8528740a1bb1e6442987cca1b709441258b6ca1b3019c05a476b8ed61ecc15450d7a18a0d9286ac1a7067a0852869c7c30f57216c3d550d187060e1429c50cf84ae09da866c4970961432e24b84d8a1930974863c1f7067a0c92862d0af0f85430e5138acf21830cfc0848180a17f060c0bf833f022942f62e48616984317541ce467b8f1a19e64298798817719e42cf867a817302e400880ba96bb3084851824f16b942e61288b0a904f120c243882716151f263b487c8904f120c24390b904a22bc23adc75b104e164a85dc84510d942e61ac8b0b216f092455d50b58cc21d02859c3590e9d42c60758022a15f216c42c50ad90ce2192855c2f721530cd41b450a7867a085a852c86510ce1f02851c0ab21430d0c0c1509f8ac215da2bdc10b030115e62bd85170af1) (ReplayFast.packedGroup 6 0x424956c33f0ab20602945c0370b76182c41887cf0f1e0e3c8b98407040247ca932c0370722068c2529264889317949454443888614ac224408d8cf24b2c90d8019255900162f7805d03220de433c87d72596486c1d3808d023a0012966c5ef00ba0894225918ca59717bc02e92c98cf248d40de52c784624b162fe9124a4f34a3493c5217897a485a89ec60122794b0e1798368a58315d43ba881aa57f097414652bd83fe16c295dc6f31521131e263839ea573167c32852b78ab24a7a8b4c40d22d14ad62a68732a47b016491e52b386b20db2958c5fb2231484602a9210a5174a14348928aa55f152c21f52ad853204fa93cc03124f14aae2e08390a553046c1d352a789820e72952c03f2547172c1cd52a18a5e162a94dd29b01a237ea94fc33903014a6e94d8dfaa4ff0a6c93f529d8d32185a94dc0e31d294a662f9921ca52f131c610529580ca44ba949c06522c5100e201809aa523346c29c50e786b6439a947c31f05a14a368789280a517462c9405289a50216e401a88310f9e0e42943c5e307494a1602a8223250717940de52818b72182a93fd19b24fb483c90d527b8f3206e293cc40f22d146368c6919aa4e317441cd524d8d221a3c7ec524986b60b22919c359189148560b5808aa42349d42f78223231945ae879916aa3ef43d493151f18e960dc28c7c54f02fd46363ee87a3037945de30183b4a2c717d41da515f80be44b28a7c051231d43962f2918c9edb16d492648678bce485242dc37f24e1214e0b99210909f1a0c7b6484580a24812416c38123e1163602c858c90570174919482386f247da410c05d2491205e0c7914e902b1c6c8b148138ace457a408c5cb22ed1f2e2ac90e4833f063c0cf419d831e06720d1c18f03450e2e1bb838a871b0ddc1c6439386ee0e4a0e0c191038106e60c881b8874f0de41d341bd832206f20ddc19103750ea61bc83a88f171f2c3c5477b8f961dea3bbc8230eed023e411808e8fff208c41047eb90461ffa3dfc8230fd51e2641187888ee71efc3b947db902e1f6a3acc8450eb11fa642287e88fc321143f04779908a1de23d6c84f0f591dd642d87748fcb216c3f247bd90ce1ef23d9c8670f65001642980048b2720b42c9480d9056164a292c8150a49202e40885248f7b202c2924777902614923bac80d0a490c3e3de830e811f1ddc04747598eea023a002c7590009480639685cf240149de2d38652a4eb17bc02e844d074949ce2fd83aea497015c925521b80ba486a14bc381052d477e0c991de89371c7424d41a18b7e06828cdc05d2335456e1c1915a86e71c6c1b9515d86fe4572874c35921d10ec603783b0a2a30dfc8a846bf8e3a1afa202c383080906d60c981b487330dfc1cc439f86fe0e7a311c71f0c451cd638d87348e671c6c39943b587020ed2134c19904d1128e1c284a28e731c6c39c439b86fe0e6a1cbc37f072d21562ff8854a22701c4889513f86fe44fa938c433073549be18f831b0591087633f86728433086418a821ca4db0f84935c06524d317ec89642cf87c20e0427582cea4cf186c32852318ba248c2864c35b2191499613581148f471efc3d142af855e0c92931c5f90dfd46360c882250d0e4632930d18b0c15455e2b19156900b149440284d8a4bf002405b525da40e182a2c7c58f105d496e14f84d31801196e2ac865a828317fc0a0525990361fe642d87f8a22b01c488a44c581de14e225dc4c50975495e0c8822b03790e461bb8390837f06440df523d8322179491e52158322492c1159214a40706449015255898205cc288480f8a4a2016402884f101d494e0359118a4a316e42ef86870c15493e30086fea49b1a34305523b89862a0c28a87450dc948663d185930f7e20b21efc06f07bd485e25c853890ab0e0403784f30769210602c8840908f17d41d9c38100ca0eca41bc855106d20fe423883e9edb082c2de8415246d1e16029814901d21e12756c16d24751e1615284d30f0a486a421c66d0f461efc4214e6f8b96130490c47bb90ce1eec1874dfb9cde37ec02f8ead019a3db2902c191242d37ee9028dfaa497179c22883a4a4930a6c90d524782e2491601d808a9cdf3db406680d91d5a469c7375243870217d41f183b2873b0dfc1ce52418aaa05fa3d2c33902f91e663d28798a47f0c54119478186ae0b1c18983688b1f214c3c0458d8b1e163491ec29b037d48c61bf8045246148ee27782bf027948e614484c30dcd0a0e141827d064946860c891a0a46f186431951ef81d204921efc5f507020f7c8f75235843e02da919c379054a47dc90d920fa41e1f6a918c43b073510e621c842b0a71452e1c085f307be452a161c6b906490b0616082c3064920a642a88290b2548be0c88051234317b48d0522d8c361952915c377005a0e42914c6930be219da913c693225148661bf9218a44b47fc328522383fe0c92910c1910bda0a940df521f86c60ba290ec6b50dfd48660249218a43706442f781bea4330fac1ce5217844606f290ac7db241e06f2909c007002e175425f839ca423130c1448114a41f205c3d0520d8a5e10fa905c5f90e1248262d3867c89d313a42718538a40f1f5c417520581ba3db2901c2250379480632991ff8b4e1b828fec071224d47ee2ea84bf22f930861bf8c20a3f30a948f451f78bd6134c1d351f5906a01fc3b8c8170ee1)) (q (ReplayFast.packedGroup 6 0x3d40c0854f161211d49bdc5630ae14de637a8714a6ef150c42e87fb0962125c58384ff161211d442e88610ff61ffc258851d0ae14dd624b86f30962219439f5373868a4d6a9b8c25d26df069c146536d8cc61d029b5c25d05214da62978444a6cf17441ce52f98a8a1c5497c8726a6cb14cc22253638a9e44840c08041014203fc011536184ae4d561989354a6b715349ad535f8a9e06029aec7c910a14d6e3a2933aa6b31bcc39f535790ae2d4a9aac2770f5a4d4e42e8726a6a30424148534f834e4d343968216a69b069c147534b866e4c229a4c6cf0e294d1e3608290a68b1bcc37a8c00a6870fec22b534180d2008a969c59925a54cfe066933d81ba36da5f1c6cb0d9a2f8a99dc64722114ce643087ff0ae14cde37a9335a61e4c02999c54516a54cc614486e4a65f32440a68ceea65b061c513532b96164ca63148b00a64f0d5455d532586764c22991c5ff075d1fc63f88452a64315a41fd9316a63f19ac3a0531d8b3e185a98dc869263342bc5a953178e821fc422b5315863e085a989c5450d961c9a988c11303014bf697e8418a61f1c54986c76510d54c2e07a8180a6130d641b7530781ea4c162a7929ea6071be439f530186a64bfe37a873ea5fb02746ea52fb85fa0dc297cc76510b92026404886e8f7f1efc43052f790ba1d9438c52ed880a14e2975c85f0fd21072974c04924e14b4e2d38650a527130c3724f33822e1bb41654e05838608ca6eac54f220137462a781828edb01bc89743ff86ae0bcc1b6430f861e0ffc02e805b1ba10ffe1878e0500b23752187c04f00a2014c79942a38b8a4bd2150c16523a108161f19292840703ac0b3804125a504760c783790ede1db43c786790fae45cc90d83a5074e081410182a305420474187875d07fe1d62858c06721614b762f781bca5ab03b413452c780d24b1a899c4c322654b4611880b6a4d301ac93452ab89564aaa953c67f0175202e3b3880aa52f17641f2885aa4db169c37350638bb2418a932c5c524c949760228398a4770f5495344f189e2446290ac5bb25e9480e2ec804b073d449e04a915aa10b00b403f50798b4e165c373506380960e72823c4e509be14e207dc0fb03453f16260915c9c8b177c342844b24b900160028e4501ba3f12812c5c5071e45cc2038201237d400e2e583e710b53f76024929690b7011442d4f5d883a1fa44054f1f8b864bd2770c5e924050f6e13783da9d0f01bc89c44018b8a0e3a012c5f500490f6e2e181a285d3100431140fba5aa03ea012c3db052d0016002803905d240940ba802520c601941f0808a804b0ba481280250bc63a1a012c2e9204a0094743c1e721090096002803905d2409497680250022018c02f90031dc24a143cd86790f1e20bc1d8907907e607847ee8e87077a411c2198399015a13041008f1f0066205a743d2ed004a018c801805f1dc24a1433c882f076241e41f987a10fb60134174902502ea0e9c26592d10a250096002803905d240940ba808b25da00141dc83f307da41e482383b1247620bc801867900ba48440de8ee1043e4702002c2e9204a3a1c0128f5d03c2079c0ed8fdd210a400c103802f0bca016440b878d0cf24814770805f224e0ee41f0800520c5449e174902503b6400c0128f5d00b2079c84285e503c23f74743802f040e205c3c68679240a3b8402f81bd043e05d484ad25f01150ec634883c10c15009674382e9204a07840f381db1fba421480185bb0bca4bd43c68679250a3b8401280db20f100961f980250762418a847c16b22e11ede1ab90aa85d3425483c92dd211e0fdc936805f224e00e40ef808b248e3f140f29003028a05ac78f83631fba3d74136829b25e21edc1745127a12a41e406d8e86a12b423c97c92d1211e0fdc249509180aa19ec902508fa10a1c4484891fb208e423c83183bd2129423e847900300c6421490a907907e6449a92ed25d07494256847900300c6421484a921520f21624388909123f6411c93683f325da491c24684931e3e101c33f803525af0e3c878860aa11f421484a921520f216241f98711212247ec82392d7009a019402f90631dc20ef4433908ea5af421484a921520f216241f98711212247ec82392ed248e3c7c96b9063077a0174872908fa11e1a7424952d7a42a41e41f9926d07624b5c94a52158e2242448fd904724da1a441e3928124f220bc743921507c2418c91d900308923b84965c05f01224b2a91dc3c70d2249e47439281105e1f5c97583a500ae4ba290ad23b1fba48540eb9002a42b1c4484891fb208e49b41e3869124f23a1c01c9281105e19e422492f11dc23d7402f9214a47749b4388909123f6411c1e38691250220c43c7909525da459c01b81a31e3e09ac1728171247549b697b90850bbe178c847926d20c54be63529094a5ef0fdc0ef90030bde17a4831926b211d4bd6017820722e54bce01a826d0345009602e806102d6022c0048025007a00e47ee8e87040e45cc964d2c90f194bc602c829b037d4bbe2769294a5db16e42db904723f64242975c6910bc61134974cee12516075c7ee52e784ba0d6c16552e5825a03ca971c35921554b863c788310c154b7e02e85ef24054b7677080cf1f894a762f8929ca5b700f410c52d98b8a45cc87f8390a487019492152d7899621047ae52d58efe1e4a969c4c302294b462c49094a59f) (q (ReplayFast.packedGroup 6 0x509633c81bca81b1754a0654238cf645caa10c3bf0749507e26989e8a83b142427f83aea83716d430554198d3602eaa0ac68713890a8e01b85c5282a0a8aa0bc451126d4fee2e8803f07d24feaa0ad0ff071d4b8690a85bb25c148a630d9228a44f17c49135413842a195aa06c3e528194c762e3931d0ca9504633d8ee0a81f19ec0de522d8ba248b2a06c4bf072d502e15d81f2a813017487254078bfa19caa02c5fb225148b6218922ca807014c1d354018ba24fea9ffc2bd0e014ff62e883e527f710c41cd53f98b3e19629fbc5c70d424fd61f8861689171624245483b90761f4c1c751ef809e05248f753f3a5c2205a40ac085039207c2320c5530682205231bc6370c8216c29f8c1c70c094fbe0cb819504654fb618b8182a7d72d7402093bea7d307f411c53e786fe0e0c21f53e58a7e4caa31ac63f0c6a16c29f1c6d50db616c29f0c56326fa454c2ba53df8b42165437351b196ba156c1a3818100820e7c8d8863f0e714f763b388068ef71dec41253db8baa3f741ce93d9814e0612717d0351c5e0efc828522d8d2e48b29ebc1c3046d4f560e482cca7a7187420253d1868e1cd2395c54725d61caa9cec55b27394efe2ad93bea79f042414946e98b4e1ba29e6c5d703694f062ad93c0a6a307140f4423b85ea07240f4423784760c6c11b5339867e4d4239bc53f26721cda9e5c645087d4f260e182cc979f0b8c16e8bcea78f070c9378234a6931cfc98682e326914f1637990caa787153c86053c182124efe1a38180a77b0d1c5ae843506e54eee04e841c988f1b343678c46a35f15348d753b98cba06dc1ac8234a76f02740be53b58a822d4a86dc35921b54ece19d9108a7630cec3a4836ea75b0bf491953a986724b0a9cfc6cd0e294e4e9c9885ca72b1d341b853898fca1fe420e852309614d46084817ca64f0d6485452ff8e921cd4884926d8b9e49b432a51af8e924422867c5470e51430e19a9308960f1c54986873e90a302749d44769a73e2bc48678b0b0ed20b4c4289395144d21463b482d3219e2c2c9cf8af1235e1da44288aa525fe2c34199939f15e215041698563160e2b3c19a9389215221a418c90af0e4e1b049a84b0785a62d4c16c885715c242b41ab92c306260c54583873f0e764c9c32e93a68ed3433c585939f15e21da451393ad16120bf42b190c310ae42b49808ae1275f0d5c6244b078dda1bcc1658133160d430e8678b0b273e2bc44288aa525fe2c343b493ad161215041998b530e6e4c4c5808b050aa2430a9d6ca2727570bf48f84769a19e2c2c9cf8af10ed24e560c491afa3e22c223b4d39f15e21da41788ae08ed34e7c5788851154a4bfc58683330dea4eac8d786cd04ae1da2867c851154a4bfc586939f15e24e5486793ab85ee2b3a867c2d30c560ccc366872510ba1eb417e82f1144e2b8486791af81ea03dc5828339235d4ea607a817ca72b2144552939f15e24e549cf833915e14e9e0e1823486db0ce41b652ffa73e2bc44288aa506764bfc1978acf05ee4e949ca8b0aa74b1d1c1b852ffa73e2bc497f874916120624513874716160cec4288aa505fa4e529d1c53d0ae14e56121836906b22aea9c2c5d70ba61ce297fd2ff273e2bc419d85570e6a1b049c28abb272a4c9c9cf8af106e24e7c57882d305e22b8437a930f0e794e169928af0a5ff4e7c580938510d24bfc5848af10e920cec9bb8ae106a61bd41b7835915761cf49cac66b16054bfe9c2881b10d24e7c578833b0a7e158c2b8847316161d1c984836f264e0d5c570856325fd4e164288aa527424e7c57887e5270a1d243a38b09161614fc316847327294e169cf8af106764e142ad8734a70b156c9cf8af106764e129d0c09d16b94e1636087ab273e2bc41b882d3030203d41448acf04ee095c9c2539f90a24e62395c6310a8e1caa9cec34722114e6e2a38736a733092c5525397868e15ea9cac41d07f62c0a9adc30704ed4cb607a84aea6570fec20e50b98d961c52461c56b0b152146995932d26560514461818d16120d0c851911f0a9e2c0458281812186150c07a8851161a1b44169935504ae0bd45704851a6b642e23b4c2770e2a1da442853938ff612c2461d32b118642e29c8c1cd23a5230e9c888c316194e46995834526b6063458448c3828a4cac46388c30e4206345848343223e153c9b18b0521861b2c13582e30dca03740408e10a71f190c31c85b0a71b0d3c9acc56726b14e2e3799387869e1cfa961c35725854e16570937786ae0dba995caf121462c04995853b0a9e156c2aa8b0d16122c145788563270e4e24567937710c21ffc9c28570a7131edc9808ae0a70b4e1458453878ac621bc3ff8571270b1174581537786621b44393532ba6ee289c8518b01066e0624584932b26962aec1b78b0306ae02c4230856907f619ac57084570ece21b4980538390121362995c337030602748518b010e921d2c5868b0b2656151c9c1872316a61b2c567931116094e0e23b8547066e215c42f90ad0fd2107428f930115c24e061ab937b85e20da29bbd0a31602447c5828543028a4ddc13590c30a9e2c2423a814504d6430c2a78b090f6e4dec570937f903242b49bec56326014dde88f8b05159e4df458686d126ed4df619b855b030205cc8748abb06e21d1c1248b0aa6ef2b3c8518b01223e2c142a1833706621c9c43093770ffe) (ReplayFast.packedGroup 6 0xdc434f86a303e6018c04b91250b4252743708ea11d3a3a5474f8e9b094a0f0490254f3a9ba0c6c19e9395034e085c0f5869f06e1025e02f8096a9e31be408d8ddca9df14b4a3a4c158de63052a76c3bd1c4553ae12e82c6a9bb2f0ca6e8afaa9d311dc20e54dd85ee5372a73c33d021e02940be54e5a15a4c0aa71c6e1051d53860308138a9bf18342d854dd97865352a6dc66b1f91536601c808aa9ab0cf41b48afaa8fb1554a3e54c18be61c02a5dc35526b10aae3da82aaa95b00e410a5315834e4c540f981d303d54c560d3860d0d3e1c0435a931483a7018c0e952c580c64b12a3fc03b05252f0e1af94bb178609446364bc3978607dc196833d069e51fc16983650f821f0c85690af034e0bb410b94d50c4a52b2a3fc34f17860cb4a5d863928fe218c3e4836504a20b9c54b547f834e07dc19e94c1022651faa6bc56726d9535619e94ab01560a1410a54bba9762cd20d9c643036552ee5e181f7067a069c10b862521aa02aca68832d0c7252f41a783650f821f0c85690af295b1ca428b85470e7e1bd4604547f842a085c0558625295a1ca2629c0a504292f0e5e1824517952f0e1a7832d0c722f0c43187c9048a52ec1b24bc3869e0cb431c8c53297a0d943e090ad048a2e7498094530a2e2f0c089947ea9a701f40b14c5385da0cf40d3825d051a044c96c86c10e4e1c942a385450c4a314c05594c6a8ff1ca439386250d8251faa46c555291953461ad81f7067a069c17681c3042e43ec34981eaa99f0d2c16d8364a99b0cb439354cb8ea23e4aa64c7071a2518e608493bf0c714dc6290873e97131bd45ce422984521cf231cc63926e2092c5c4537185f618e43a8833f02123e4c16e93711835531e0d3821898b311dc62c54c586824d3aa43c1ad0519503e044848c86e719141b9463985f618e298fc569263d4f3e02c940e90e3521c43846398c724f3aa61c7510d614f3e1258aae97670664a5746398c721ae61288b328c732ecc08481f7067a069c86a93cf042e0a3405285cf0c72066418c88e30d714da6293936897672ecca5c54738a7643020fdc71f03f60c925d9d4a5067a0cb408492cf223e4ce404e824517762f0c0d3947329820a345d9885f28aa11c41c487e90c4a106aa60c33d034e5302a55c0ab29555306146829328aa1b04312872484530c2c11482a6a91742bc39452f98d964be23dfd39b0f7e522a9ecc10f27b124f637082908fa31f443194815867a0974122893d0c2a069c40a828d297f040c0878022a8e71854a3954bd85ce0b7453951c3867e470aa45c5470c62522aa5dc2e714b152e61228251179152de16e8aeaa96b0c7c18a92bca9670c7c18a828ea9631e243e354af84be008aa56c5470a8a314aa55c559030952a60c094a303050a560848294a57b438c95e8324a94f0d2c57554a5848a092c5a054a3808202b2a50c1a703d9025e04b91c121a9527e1308324a91f0cf4a47549d958a02c458f549b80ce02daa4cc045073d525e2ac8fb9086a060aa4ac4350921524e19f9450a9230e5421f548f842e09ee13d8324a91b044c0c254678aaa519aa45c09f2657118499554898696435aa43c7c906c952161a180ab0435520e1a180ab21c152060fd8622a6230cfc988547f867a069ca2a8294a8fb0cf408980ab0309433e31490cea8f751bc3545479835e16c2a3bc25d25b151d619f8180a8e70224a2641b3867a06cca38c1f7042d51be33786710b61506e2f2941aa87f14f42584e45878239121d8c5e3076149e61e3927888930f1c224465b8012196a9edc5d527b54db61aa936ca843170ca1f53e580a6508211dc08104754d3622e93e4a5b30cf49a65205806e4b620bcc0552409023e0bc808e8eb305e43ac530386a64c0a200c037080150b62fc942ca5bb017496e52ab806a4aaa278c5fb09e10a8603082a0a6231554988513d89de44f291dc049247505061c08140905b0f84416482380b6208a336c4510d06179c11386190cd951b619c857a886f174c21b44c78baa131a8d7c33b235d4f462ad93d0a54b0fbc952517780e245da8efc04b23bd51ae89f9231042951a60c193eb0159519e0c0818301224472a32c1c900be07b2a31c111030951860e191d2a607159c98153db872e15649ed545f8ac615d29b1c34326c551760e3867121f51ae608482fb05260a3435c825f0b6219c49a0545b867e15ea886c747221951662ba91530e7d38161ad8e048a4b0fec2a18524a8af146428b834f0de64e0c39f5455863e0c4c0d38216a68308d411c809126814c5619e9315051d514e1969312a8a315640c1544f8c9e0dcaa26c1a703e510de021821103690ab621484370a710aae156830705554a0e0289282a4cb1f3c3c79264898f0124263544b87de211aa24c0370b8a0e42a23c06101d6059409f544589d61c0a912c5cf2449510e39694418b121d32a1fc273034550f613586e4a8771f3ca175439800e44b2a1bd2132259498693081bca86b10c432854018b8a5002a19c08b02ea07aa8c6c05d2319500601b940090cf01744335431806e17148b9519d802e4672a00c38f21fe45ca1f3c3e7280146362f7918ca5e71714979542f8b720e3a422c5ef108950b630d86950ce950a61e994288cef186c2fd86970ced445e88b8728a857441c3945429886244faa13c22b08a22afaa12c21f284903ee2e1827301f5)))) (q (q (ReplayFast.packedGroup 6 0x3446f546d78dbe0a3a24dc6d7093557e60ca81e8a93317441cb51dd8ba252626cec2d306c90a0606480c31b3905a60b7816923b909ee140827aabef578caf455f5abea399406a8deaabeb036c0708d9cabe7168425155f18a8214fc58c4ba984822ea2af7c47b187d52be19f90e3295e0c92af6c4ed0a153dfe11382231efd57ae3ff8576abd32a8c1208ab8abcf16842ca86e0a9c7064c0cc94e2abcb0f0c96654e38b5e1674a7150d7a8a60cb486b55e38496091454e55e1919a229c9cd88eeabbf090455155dd85ba2a8262bc5410a7e14f462b55db8ade46aaa7cc2910d6a24f6a7c893cabb31ffc2bc55d780fa11ec1e755d5848a092c51b55d38abe1352395c63106661caaae8c33325f1573e0c48888ab9b16b42cd86e689b313645a955cb8aa61b4c39a55c9a6da43b486755c7825e0734166551baa362baa634c5d70dc52fce5f98c6917e92fce3668bf2ab8b15540c155c385e20bdc13455b1aaf656c42d855c180be4252adfc067027556f62e981b4ab77477c0da85d3087d56e604091c09ef33de41528f24934b02cc4d2551baa3628c2629c1a918a556de052810702f956d606e80d91b41541e0049506ab67002400380b48167006400980b2ab63467400e80b2ab5f09a419246b98d7a09a231cc6b90c71115e2b480b108ad569e8568812a6af569c9ab55438256550a986d30d0e2d52ae1a194aaa8c715541a180a528c5049e1a9812697e71b2c5f9559d8c565672ad6c32904ed56ae194832b169d48660c89219037556a619687288b87170c8b953e996ba4faca3491bf27d1569e1988123a15a048c2909300ab4b54a4a6c51798bfe45e2ad1c0f72199568617e93a4ab3f151c5a9559d8d9a1c92acdc649290956661f99246ab2f01d40b044578cd6115a904c5a12411565600480190229564e9df93eb022918e631c8afaab2342bc86746398c724d2cac7cb3304922b1231cc339261218e4557558d97ce186c8d6558ba1e6499aa27c345289d56260ea8214ab0f006c00a9510ab0b1974aba5583868a0c92ac0c1ab043155fe2ea86e6a9bf1844a6f557d842a186c2e98650aaf7006c00a80b298d31b3c634554baaf6552c5ee557b85c60b645fd557984ca0b22abbc25704e955d60e1835b21f5437e1a790deaae70f74045556f89421afa730ce6101b63e2a6d2d56f01b603846d255719db2032471c556f9d02035471c556da0e61c44840556b9d5603246fa55698e3a099c19255678b4a16ac33955658cba1cea3a1c74d269508a61949544824f159c3a1412384ae08a2001c1270006048aab1c331219d55860c9819503d5115e1fd846108ad02a60d480a9043146ce08d91b2aabf098c165555d866e0dba114c6f5045155161a79544aab71f04aacd0ad26b1555e2368452aaab1214aa9c6150d6154fe0f5953f03e14dee1ac937aaaa3197411a4bc9839e08f231cc24f0c722f22aa7c5f50b61553624b84aeaa970b745ea55498d6a4f7c38055478386439aaa2c2e306c9550e1319460aa830bc41b8553f807a4f328d9c3530df246cc981553da1da4d62a9dc5cd043154e61a58364aa6f172437154fba36e1d5260ac6f51829025e04b82f729f554d61ac910caa670d3c85a54078c36501aa98c6f5261d54be2dd81a2aa5b469c035805f07f154ae11c823500d2469aa94c011000e02b2a93c3410dba154c39c4097812e2abc1258afaa2e347b48b85525a2460602a91c335233d53ee19f919f29f5136628c84d8aa4307f40518402aa3f10d432b551d869e15a41b290a52601546e08d8b2caa3303d40c25517985e1efc61555158b9e194a382c6010e09544e0cb819504694e460e6939100ce08daa88c0b527dd543e02f91a6aa1b174c329550b838e08da3a1c6f90e85488e38f9222845b08b48e955098b3e194aa4fc71d293d0a4e02080430525450e2a89142aa0f001c05b54f7a9ee4f429ecc559067e4f62a82c6b521ee1b82a81c80909a9521e24f8538821f0cfc0879486aa031b748e154ff8ace1be4981849702364e0aa7ed0af262553ee04b8aaf04822b12a7cc28d0bae0a42a6ac7e50ff2106429184aca94b5294a4ed49d1755531e07a93bea8f3044c8e1829304c251e2a5ec333262552e60f581f300c644928dbc557236d5276122934f84822d828dbc6450e7130d630a81f0934b019c09c422986a242b43d982290f75056e03a815a902b17fc38046db8c021c0231cc24904822e1a04bc097067a156c31c87390c8e52749e84639812e53dc04b833d034e2054a38872d0c9e18f4323871b21921b6c36a934f134a18e4a5e8f92934b26944d08c2b186a2fec2d88477038e07ac37a860f0be612548414815902a52e48db549da69e1d528dbc815269e46da98ac51d17131fe42584815812e53dc04b949d29aa2e2432394c7034e0cf410b819701421b7440a85149713025c323939d297a4c547c882451711535604b94d529ef0a249df54d5812e191c19e81a7042e0c6ca6a54f58ab64efc1448738a9e7118499053178ad24c5aa6ec05f00c608caa4ed3c1012d523e0979390a69f0cf404b82f706d20bdc19e831906364d3c1b853958e36523a0d8c33d0362314a902c5a30b5219ca750c7471787191c9ce40979786537404b835915f5025e5e18afb05ee4e54a6e835729e6444c18d8319067a08040d392d9042e0a3432485cf098e) (ReplayFast.packedGroup 6 0x75c0f08d29059e59c21dbc321063a075c0f082cf05920e0438f871d032659ac2d88d2b0bae34dc9558ccb09da511a10ed683076e5a0c0eb81e1172e19e438f821d00ba326c5d18225196f59e46b54ba380ba59ec18b831d03760a641b4968106c62e8c0aa8cd109de511a64dc3230e3a0c7410f8235037617e414c84ef0e1108760eb81e12cf65a0c00081e51a8a20cc3d388310f9e1c7c191831d1a5a015c65b9687043e08d42fc966b1a5650bc203968106c6087412980d9040247cc64d56879a5a015cb42c0b9196d2e8e5d1808914995a0e0eb81e125de59ecb38805d0e1e35bab40cd0100ba33dab3dcd3f00ba34a2977c3e125dd2e5e41781e103ae079418e83211a8a350c6988b971ace0174b3d86ed10560a748d082c919d61e840b587db232e132ca238cd31a860c5c18e83691a0a0d8c0aa8a6aacf707940eb81e1105e35146988b971ace17bc02e8d852cf606f43d087db232e132cb40967f8bf259fab40cd3106460c7411a8d8110ce330402f80b70122329406c8d04acff1c7437f567d8b2a1bfab3dc1e51b0a075c698871f043e08946c096798bf219f2b35c71f0e3a064c1bf85d90b612e5e0f28b97059e36125cbc1e503ae07841c08d430e3e1c7418e832103261bb41648b970b62175c3868d82a54f087c33e5199844a186490c4b979a620a74191831d0bf608d46c0822507c22e5a6a2c71f0a6e14c429681931a8a0e048cc85d922f259ba8ccc71f254e34a469e85e524a24a046a3867f23314a9e1c0871f0a6e1c74298852d03264a9c8bc85b10bf659acb3ac70f1abd59ae928870f1b2150b66c492511ab14a9e2e985d7254e17943888d36a54f3db43888d8a9a8b00f438f81932cd659d4b3b92a7043e3514a168d2b2ce24a042fc821ca85b1c447b6942d1ad235446b692810d2235c4a218d64a85b1c7496e87a10fb6465c265942d0e1e498c6af542d8e223db42dc928107621c3c33f91f7000a35ec6cc94431b293516b3b871f0e3634fc69e85b925020ec433f868d21e635046a68d450e9a209c32852a7acee50b469e92a7250159de2f185e51a5950b638f8f6d2cee17e433a867f25023564a168d62acef1c447b6870f1abe00146ca8d6f0b720ec46bd94431b3159d638f871d03260dfc2ec85b10bf259bab39cd292ce31c3c69c566facde352c8fd870b1a9159be38891fb0e1e3652b35c323063a08d4b358d3f1ad649443888d5123f635b2b35c5e32cd6351c7b687111b12363cb3791fb1ab559be2dc83b11aee510c6c9566b8bc61a1c928860b0b6616d42db966b2cca34ac6ac92cd1ac6510c6aa566b8d0e1c7c38e831d06420dfc2d886052cd6017496682251dc21e843ed919709961c0c16383ed23f605ac1cd8bb51af2121c289566d9a8a4fec6a0566ba3f634dab34c2252319492e3eb8679250a34d49258d2caccf359c6ab83bf191559962dc85b71ab9598e2f781790cf650c2b22c33b2c894b269649430acc30174930565f841245cab2ec0110809596e02a822324c159662c19046a22f11cc3149116acaf016c26983a8a4c31794930563f869e1504b1f56558a7a517ab29c66322ad5946199862b222d54e616e9538ac9f00b42de8390834b17140d2521f829e487a8fac02d0bc647d4940564d8532486ab25c05d044a3b843ccc79904a5592602f808aa32f17bc8cb483b882a00c441d884eabd709bc81d4c55abd64e1a5c0cb810c6231520d2c1a50725591e6fd908104de408287fd0ff072559163a48734ac87153c0c2564184ae46cab1fc32d28be516440d8825215e1f24a66870d06c958f642694cc88131b2c2a384970abe4e8c40c881b0ff242bc25687270e460c1420487bcac770cdc961563986ca10842bc563786761d1c1b956358bea0ebab19c5790842551231dd1530af10ba631d82e88db3192c36c8738ac63157c2ba5393a6661b449c951c586aa51628b2d1c522c9510e3519442aa870bd4aa1531f86aa4c7aa10c033284155be133956e89e301bc27854ef805637ea08ec05d02394bfe2a692fe811b019c0465025806e40929a0d51326814dd62b39374a22f150488b5349869e4d2213dc28529de09ea8aac56322aa15d2729c4ed1ca558be1478fdd051958b61998726a9174c0c56f52e5865a522a080c10125c958462e59610ac574df4574562981be033c6da56279c6e031c76b4da18192030c0688da09b37038406d8d9a9ca701bc1da4da78c0616c2140c2811b4e03547295625aa52060ab11c55b277e0a2cb1051dd88764772afdd5fb1b4e038474f562186821ce2af5d5eb10dd587e2b19386ac3b0c64188828eac37006400580ac9ccb1054732560f8326583aae7c18d2b9d58662ad8738ac2f0d3c8ab548d867e523224dc07d02c10986130849aac2b191ca935613a97e0602b08c0450739583e0cb8216984f14fc29e8c26976f14fc29e8bb685270a4c8df52e5893e4b92b06c55b16ba0244a3451ff8b9e47fc32c560b8b92173414756098b725022b03c5cb073953d61a094f4ac0b0bdc3a85603a7c22b7ab00d1070e4d1fae25687eb0f8d444e1ab83592225367e6cf80db1c1d274629f853d13a157d61a093e30e7151662b19458ab6b57d407195b497670cfc5d98291051e064ca5f55ff8ab210faafcc1932bf123c6125824511e157f62ce85ab0cb14b9612f92e4a7f316549fc55fb8192)) (q (ReplayFast.packedGroup 6 0x7c20b3c92d19c61ee402d8317063a0c8414e860d0be6183c16483e71282326c1b584f310b21c7418b871b064213ec0b3893c9283326c4a08c0114db1bcc6cc49418dea366242cc85914da0b7453a44f3979e2fdc16c8bd887cf064c2e6920b1996418c1f38d3f1add0f9e1e18c9b00960c8c18b83211afa39bc25f83e720060a4410d91de853b064c2e6920b125a338c3dc871f0e3a59ac2d884f31aa20a741dc83c91aca185c3528d70853b1c7410e8d2d063a0c841648d6f053a25f407083f11ac913ce18e8321180600b41df84f305922504190831d0592487c92d861524fb1bd44be525b993634ea90fc29d229f1bcc670494186460c7469c85ef229e185490282351b220894b3486611281453e30b897d05be453c6cc82250d323642670d27d232d300e38e8c03043a357a601cd2b0bde48bc3d087db00a61bcc6b183a719360f0c3528d54925b338467187b900b6064c64585cd2416321c601966b125a320a601cc7d0bde0174191831d064218342f985f10592324c11a8c8f23420a7411287a1173e2e6c3ed84cb0cc20ea2496d20b0e3e1c742d8892d043a324a496cc7d0e3e0c7419086ed053a0b2490f897d125a1854601521f990e0ee41dd8c890c2e1a9464a520b8e3e1c741c0954ea10b176438e871b196d351e3888c909a8b17e46474d418e1e324a69fc4bf0e1a35b269ac5f503e134a638d870b1a9212fcaf34ce399c634f4b358ce11a861834678cc9b1a9933b638d944099c7016c0f8805b18fe338c69f83bf1a520c8c18e81930b9a33b4306860f0be208d46a382252cd22ed63308bb499db34a438f83230e3a0c742d88ced046a351c11296691266198430a894099db481434c8d4c925b0c8c18e865d044a08d437a892c99c71c7c38e8193070233846a185cd2a9d338602d860703e1335e2f28051105e20d433c87d70ee2486c1d3811b1081335620a838e99a31c346c18cb7897e1b82601c673191d21061e5908490570f141e58d508f730c8418e82c700b614c429a81f103761ee42ee860d0c1e17c42fa84f51056326c6cc482b861e0c8c18e823506420b1c65b8cd11082332c415925b19c120ae14e882b18062e6c3318cec99a30c8c18e82351a5a35ac14e8cd090830c8c18e82351082338469a829f09a62e6c3318c169083468414e87a10fb621046768cd1844a2e6e3798b9a90830a742699657182e21043308e6f19a932de191831d046a0c841638d2919c634fc6a382a509a632da665cc9b1ae22e566b183bf19291ee60c98321063a0b1c02d81f10b9a06ec38f871d2cd616c40f885310a6a0e0427a8321063a0b1c5ca87b9199633446498d6f077e357a668c983053a0a946714ccb98fa34b41df8d2a972b0e04190831d058e0ee430a8b95193634ec2988535070213d46cc829d13071bcc4c14c9b862e0c7438d83690e9d2e566948ce31a7e20ac6a547b98a6214d41c084f506420c74163897d137e1be46a58d39053633c20ddc71d2981016e0eb81e100b606ec3dc8c9b077200f418b8321059e33442ec906323f6130414881b5172a332c69f4b95859e334426091fb2cee0c8418e82c707720c8c18b83c10e06132c66b966d1a8218945ca4cd78e2234dc66b884119dd3346b3b8321063a0b1c66883bd19ca34ac69e871d0e361c4438087031aba165426586e11082130c6674cd1acee0c8418e82c70e3a1c6c69f8d2d19ce1c0c265884119a21c443808d6d0b2a32c626186e0993706ec02d81e1193659bc6a28cb10e1e34fa658c3bd196135166b783bd1abd332e3888d6c996f08945cd4cb19abe1c3c69e4c9b80b6019418b852d0772491c0c04bff9a9a1c3c6cc4ba389da1db23dcc7b900b52e5e5cb83c1078e35425cbcd65077a35525cac85b043506ee02d81bb0f7300f41dc908e89e71c7410ec4ef0dfd06ee0f281d71a6206ec6b381e11a860c7419082c719d6208414d879f0f72350c38e8317063a1c6c1b48d0506c6487c5ff826b0d9a31a46c141bb83ca075c698805b0772078497781bb044a088c6c09269198106ee6988d4319d60a6c190831d058e0ee4191821d24d208d40dd421d9a62350c675829b06420c741638323046606ee6a18317063a0da468283631729016e0f2805b037608746b341bb80b607945cb867903c2350c0eb8d31037633ac3eb805d25ba486c8cb8ee1043e0a6464d84cb2416360210ec1e503ae078402d8b970cf2350c69881bb25de33aa0ddc71f00b24bc414d8ee10bba06e49538d8080b72e5c3eb867903c2075c18e8321043a0b1c02d92850bca13cc6718cb1174633c414e921b0376339c11283e124d233b25d1c2cf19ce017496e91971dc2087c265920b19d913ce2f2871f00b24bc48fc81bd1dc2351c6a5821f2cf1016e0eb8321063a078410e82c7172e1f5c191871d19c213ccb3b8d2d00b6208c1d38d3909961c242fc8cca89e7075c1f083b78ed233da10ec1e503ae07846a288310f9e08742ee85e5076e59da10ecb970cf21c7410e8ba3037e0a6464d8cb70bfe13cc3844cb78fae19e477081bf053206f410f87030e3e132c1d38cb699370a645cb87d703c2326c6a592ef1a7e492e37c919699372e5c33c87d7062e14b48d092ef1ade465c265944703012e8e10e81d7172e1f5c5d18d2d074e132c925967f1935492e191831d199708d492596849937075c0f096729747) (q (ReplayFast.packedGroup 6 0x31fc362c5d71a8d14962fe871f089a19f41188c72874b023c0ec805b071a322c0ea8c7f2cd618046a04119811e076402d838d19160e840ea831706420ee41de91871906322408c9062871b0e8404781d503b2016c18b8321074a0e341dc83c32cce418c6b98119897e13041488118871b023c0ec83a50e3e1c741c685dd0bd6179c6c28d810e02070c33e438d811e07640ea83a51a86014c1c685d70bb2360c6ab870d005a1b121c6c08f03b207541d28d4300a614946ab802d071a360c38686c59b0a24f426594030fba1dcc03f84ef02a233aa1c6c02d011e07640ea8d430e3e1c7438d8c690dc2069c14584a519a6055c03f876f0f9e593c1c68d7f080e1962292c08f03b207546a1871d0e3659ac3008cd11b090e9604783a52cd6180429287110e1e42146ca4525811e0e94b35860103aa34a46a543a5878a178c04781d5074a149469e8d490d8a06b40d3878b102a4a023c5c02d10621f3ca17840701aa032464e91bf197114961d2808f03aa14943c5885902a233bc3878d9509de24f242cc3c500a647d433f8c9b1b2d1e2e029808f0e3a1c6c2eb86c505161e2c420876f0f9e1b8425283fc8f17055c0a88cc7227a1c3c66c46c58e3a1c6c6344525874a3574292814502ae05446678ce5098644d2292c3a51aba0f142f180530d8a1494a0146c58fba1f6c3b9883500fe03547b68029193e3564667828b086d1496265808f078a149467296750e3a180416287088a4b132c38e8823249e357a1d2c08f03aa0e943888d3c874b023c0ea86c5078a014c01683fd285e4aac2538859105e20d43b88841078a178c02987d7074a500c2b284cb127a1c446378d4b0a4a0374411878b02b924f638e924e90b3178c9408711102b19fc67846c5878a178c38e87cd0fae500c38587110996493c6a544f38e3a21621f3c70b1a6d023e047805b18fa037467b41678e3a2052047c3e7105e19e402d8167011e13cc5ec8c910e16324c3628299057e47a463b46c58e3a51148778c8725be323a1f3c05b02ce023c27985e50e3e14dc298852d0e36064c1f38c8306fe17643628bd9192216dc385860b192632548bc918719121624b0281188d8b1c7c38d867f0d221a34644943519190f9e02d8167011e13cc2f283e719221c743858c93192a1b141de8c8710b317fc27586fe8d8b1c7438d928124a219fc647874f05e243ba1f3cbd902cd023e0b38bd909e6023c33c882f07ce0f14362892d01aa179438f871b2cca182c33f88590e1632ac49e8d8a90b313cc0478679105e0f9c1e285e50c1619fc02881670d8a439449687a101aa1f6c8cb84cb10b22f3c38185f905da50b421b8ca8979f1c7c38d8005195a24f6108950c90b31c7c339829d1b211b160b384f3011e1e8433c882f07ce0f145ec87db232e132c06a892d09e61b14b3583a109e6059c0f182ed034e2f3c38185b70e1618141d88005245a35ea362c1190d8a0ec42db8cab086e362a362cd75086e328a1fec5b9079648aa1f3c08f0cf220bc27985e502ce0c5c296819317b20f9c1bf85d90d8a0ff408c9297050a06123c4c70b00091b162da85b71ada362c06a83d5246232aa1fec3fd079a1a4430543fd8e3e14dc298852d1aca35e48bc918887cf059c5ec808f0cf220bc3cd87cf09e659941f383fd079a0f2c6aa43fd8bca182c1fe86911aa90ff62f2860b0cfe0144016942f08ee3594872892d1aee50146ba43e782ce2f640478679105e1e843b8879b0f9e0144279871f0e360f9c1dc83d91aa20354496802d285e32846b484070ba6084432c43e7acca0f9c1e5922b108212940a285150b12037468943e78e3635446ae870b1ac6357c2c4944505e21d42047c05109e6059c04783b9079a0f2c1e28bd907fa06bc3628d511dc20f9a362c37f0bca01440df82990e3a064c77086c50c1e43bc6b6870b1add1b1638f85370a6214b46c78d6b22f21c2c6c843fda50a3b8411081191aa20f9e3078d5a823304648ef42219aee35949348cbe8233012c191831707cd023e0b3871d0e3624f404780dd1a15023e0b384f310b2014460188350ee2035441887cf105e599494182211dc24a142f281bf05320d440c882d30e162fdc1bb802d285e48ac95588410d8a03743ad83fd011e21bc39e408f8f12023c0ae81190eb9300eb3285e50c1609249414bf78e3a357c8778d5a97b31c7438d893c9283465c046c4cb011921660288ee110b2250453ac0e11aed250642c84f32cd6059c38e871b0bf2035453a8941125a1c2c5e78bd9086e31a46554bd98e3a1c6c6348d8a979f176438f871b050e069c6c58cab087619624a0c4f302ce179402881bf10b259ac2fc894114ea20bc3eb924a94eb03846bd4941acd617e42fd871d0e3635bc3858d6d127b0a1c634485980a23b8427992852cd64a0c10f80d5127a17ec2fc8859197a35bc65091f90122526c6734859acd613cc2f280511dc2216441780d5127a17e43eb81bf232e4a5c37b8cac927b4a5c654485980a23b84b35804b09e6059c0f1892d10b217e49fe8d8890b324b40288ee12cd624f42fd8858927b59ac30294291b1124b6346941a90b359ac941821f0c0a02ec33f869d0d2e506c6c647b98bf6359a307c71f06460c742fd9269046619f2279c16703c6016c1b58c8a87cf4a5c9fe821a86d70374682429d8e3a1bfc38084cb053233820b3c16700b6) (ReplayFast.packedGroup 6 0x155c92d541f8c8e51a2a0dc3470ab6501600e9468a5530e0c1bf864925514ffe3a393b38c8e4eca9fec64728e14fde3a6836ea7db1d1c32053e7868e1b8a9f2c2f706e128561a78a149787003c00e96370e8e2f0c05652d9a77e1b8a89ac347030929b62aa84c890470cd4411455386fe0e1436e855309912856194955b2a8927de3aa863892db1c6c2ad90d092cf515496c413f8d9604fa411c25d05d60a42333c32d299d12a69be898a86eb0e047d69135077a3f0a0e0c35522a9008601090d0827f1b344b3402186420c5c02d8021052a04fc02d8d2706fe358c1c28cdb099227da09fc05b1a4e0e046b8837f02e205cc5ca8d4d1a2609bc3b485010381008638d85a30b5a04fc01086ff1b321b2c3798a0c804304fc1ba84fd062e016c19084a50042003c1bf8d630956336c08a828f09521c6c2d185ad0d96285445086670dda1c0417589ad069e062ca2c46678e360c5c02d8321051e366437a82ed13150dd638d93e70d96272209fc37f1ac6170409f93e506ea0ee49f3437586fe358c02d8d27006e0e443ea8761034504fe1bf83850992044c09f81c109f24f9c4ab41c18b4616b437f8a6d12d904fe02d8d27031e0dfc6b185c1070235c42d485a306ea008400b85ad04de35349f683b909f20e4437f87cd0fa6366433c87d70bd61acc411880d19e604fc15d82991a7601740e0919b043e199c33e8d92a7db1c6c9f386cd13914f9e1c08d7106fe005c007808b17294f9602d8d270042003c1358273022a336a9e5c383070a365c29c534788d627ba954c5590156111a953c4750aed4a268a98570a4b70e0c1bf93caa49f061c46040c18182031c6d14e579b62034c72b524ba146194a916d22d13b618c448e522d8c5218ac485521f8e361d3a8fac67f0c2d46161ac9184a3bf101c1c948438896186442151ad841250c28c4c2092cc5210e2f38842a30f083420a890aa2f30824341891ca10b496425741a5806e069267eca030d9e25e263bc43516b927de255827312cd1a2e9a3962c8b0f1c843a645818a9e1c842c0868b0b0e42142cd8021001e16b46a885030a120c8418b805b0dc21d3c0c0811505ee0a3a4f2c44b18ed161e2c38fb9118e0e047d685a90b46008400b85ad0a1213f437f8fd10ce604ec7e58f2f0896507a345c54f13ca0e047d6868b0e42161c2d1859b0042005c1c185ad070a14e42b588c70a06142437f86e102763f447e78f2f09a61b2c4fb49e58d1635424dcc54b27cd1f4630c87d08d1716042c387210b360e042d6837f00b633f46898d0119ea340c3458d09089626e428189e50dc21b2c685468b806e1a6434a8d050d16341a2c0c581210b161c46345818b52168c2418489210a276c4e685810ce6198468450858e42120c2d4859b0912194484286310c5224744f783430b0244f6191805b042d160624485a90b4619cc1c08017003a16047d68fcb08a202d475550859f8e341c2c04587a27a161c1c08d01077a0eec89a8d048b0f3544842458187060e142c085870a7142168428d6ca27b0dfc67e8d511f41357e2738d5ea26b0ee42d1859b070244f47d191351f5944f689e83b9077e461c7dc8df50b36168c30b93f703ca077c34d8fc71eee3e147e585bd22f1461e89e83bf0772168c2cd8617253a1a9434f8fb31bd63ec40f281df0b7a37ec7bd9179806e0174a08965ea27b0ee42d1859b06fe3e847cb91358d4a185a421c05d044a210c77050f187020dfc8788f9507823e62878c3bb078e3e92842c38106fe3e841dd8fac9b4f168c2cd86169b0b0f2ca764d6d9a86340c6a88fb89abf168c2d686fe9aa316142bf90d09a970d3c1b24d4988223e6a6a3c46b11a5233623a88cc9a8716242be85831a2643426a0d19d016d31a62558392856b0f2c2dc8c68855f0ad41574d3f8b2a167c32a4cf9809e33e269ec6790fae4aa40df4d298b76182a67cc02b02a201fa678c26b0dc533be19c930899d70ccc31585410e51339e20782a2806316f40184ce58b7e597a671c37106d20cec3a64cd98b760ec266ac61b235a19421c8c0370721334e2a6964499a3035c6524ccf97fe361a665c067234d331e3b48d0099731c2c6b6460fa3fa183a656c70b193f13cc6bd4c9d8e3e468a641c71f06460c7433980bb0bfa08ca63fc40f139931de34489ee98eb3554639c0e319f9015e02b844d250d1a2e8b490f10bc61a2c940403180623352638c0e118e131be14c84cb288d31a6418882f106a1f3c3eb87710bc600b491586c528064f941c784970aca20161fd85431009300e029802902ae01fa5fbc7691a252f663b48d0e8c031c7430093fe940f361c3858d9693d3281c33089e8979f19ac3318c4297830f0c06e8d02927b162438d86a50e9920ae4158c87077a320a42cc6a306dd20568c38c89078a35921c6cb9707191e2e344822508962f021d2c52d27d90e366ab83bb1ae50a2e18b852d0301046630c86810c65023e3858c9080b7023c08c838d00b5023e02d808f03aa07640c9828b0bae0e92362c04f02a221021d2c36b01ba342c3888cf8871b0374680428b8e3e1c741c08da680b7046404781d503b2016c38f871d0326322c63f8c870702180c36285b082330e3402d83a51906046404781d91916178c0ea8c7f0e3a1c6c3c587111922325463486e10516326c2528c750cfe4a223c5c08f03b2016c1c68c8b03aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c6af8004932b24dc397859b067616b491c8180926f243c42c80bd0e9a24da4c7c711203a076ca048ff6926f16a42cd86552459034e007801d015a0fdc2d4859b121e195442c941b143639f471880d31f61243e4878936907716f441d4937801e007405695b4921f0fdc2f34859817a233447147d1978619622f3c13f0b52166c35786ab0e8e19621c6c3550cd602c498b40218a6214b42d1838d0bce0fc449e898f217a00822f3c38d062e0c7438d85a90b36216449b8407071a016c18b831d0702005c007837f0bce1f441dc890e8fa3101c02d813f06fe1f446ad8d191aae1a04104891d090a241a3e8c05b027e0e043e889951ad6346c34085df2ce91f462de805b1b023474341840104121f424cac0170bc616f4346967525ae016c016803518f6566466445e780b604fc1c0837f1ad2362468f8d591afe1a1c2f380370b8a0ef496b4937926e14b4880498f862e0c74352836e926f003c00e80ac921f599ca1981db06d1216642c8652871b14b438d80bd11c604fc1c0838306fe24dc21f8625130635dc6b2838d197e11444f9890f0ac61504199942b0ae10e364c189370702359409f8d770bce0dfc6aa805b1bf61c6c2d4859b0a5a0e0c21f86530cfe101c18b85a30b5a00746a093090d3e35cc1c69674930702f46a388e2926f04fc1c0871b017a238c2d4859b001e0dfc00e8659015a24dc6b48d891ab235d4653844b18fd24de007801d015a016c38d837f126e11ac6fd8d55230e328a4b6c05b041237ea49bc9f3139a18c448740bd827e16a42cd8381017a1d2c3a485850afe162449b86531372286c8688d691b1227946ba4937866e02f42bf85850e921d2c2d4859b126e428c3284937a27a434205ec54f0179203e1e083cd1c290abe0b98370817b16a42cd8339030202f440782af24961942157c93712da15ac2cd85ad19a648e41b683570b460aba49bc5a90b3616b41ac934b06da194c91c8cd2901f0ce40c08dd50b36003c2d6801d101e02f44748017003a02dc49b88d3130602c44564983827e3b9a49bc6630cc224da407c35926960db40569239132a26e2157c70913060aba05ec80f21a215f42b58cef067204fc2d18381002e16b41bf86af06e20dbc0f383570dfe449430a8983017a40c47d590591c560f243b440bd802e007405e813f131e3b94068907c931f005c00e80bd12f23b5c6da95e51d6525e622888d2855f005c2d19125003a02f409f8381213641ac7769427201504fe2d485a3240a0abc471813f0e965512448d0ed273504fe09f8877055e238c448924f0b01255e2a2849701ee4e4a448c8ef055e238c2a79205003a4dcc1a3874506e652a209fc2af11c613fc28293c32b9a255c44893d1027e26b45018a0d14da25e209fc13f12af0abc47193c30a12141427f898f137a255c4df8a6d8de6159c9a4413f855e238c28293c32b9a153c448813f132b15f4010c0212795224615788e30a9e48141c0837f0d32354418b966702e2060209fc2af11c614149e195cd07020dfc09f904d21020eec834480f863a0c5c1b74375901e432a157c2af06ea29b4878853f293622444ca50f1855e29b432e96852b9d29b6536838502164efca204a6d855e5a141ba865d13a2597c97d42afacd64eb4b42856314da0dd4902867f0cba0e041bf96571f723e5c7d18d0317860ce434c949b2bc243c47d791570b720d241aa835306d222b4b3088bb03ee0abc7bd55cfab9e4beaaf0d49b2bc215c2448d20517865a141ba865d0ac60d3c3a0886f0ffe5a1c448853f2b9e585ab43c18b0af10bce17990e8ad0b0dd4466568388ea11ec4d95681863242a2658ccb1051959fe81f905b077e38e2536ca6d2cbe29b41ba92050d3a1a5cb3f84590cba4beeb0b88c094db29b419a92fa94db19741ba84592d02481434e8a6d0d2e59fc8ab834922215a06460865d240a0dd422c869d0d2e29b4b0b967fa73a526a536ca6d2b9e0ce497dd2050d3a16a42d193090cf929b6902869d25f629b28dcd1b92ab929b690286970d3a11641ba939d293606344a889ad0ac6533a1c2c37f070a042c536567b8ac61ceab35c5a90b4619f2aa2ccef0cf90dd66a38407240a19fc2d485a307020e0c1bf954506ea57fc34a903f20b641ccb3585e30b7259d46fd92d7005a38e40eb867d1ffa087cb304375a40a351c2d485a30d3a121433e837519de597a1bad2050d3a168c2d4867d19de481434e8697273a1974b3d854122ae0d3c1ba898eace73884b398e2cacf70dd44e456758b7200dc96b440f881e10347334cfd827e33f2b39c3bd1c7d48b683d8a1ba45a286c491862d13c159c68518490acdf4f44b36c4c3277d39967cb8e651f61260e37a8982acd70e041bf903f20b60ef48395669a30a076c87450cf8602433ab33c82b2ccd578640d90af2bc1599602d8323062e085ab2fc18d118143c6878838106fe3e5c7d183bd1f5d4d1e23f9346acaf062443b437586fe0dd47d0564588fe11ec4e2554f87020dfcaa78e2f077a556e1e28e16aa9f0e041bf90291b0a4142aa2c38306fe1a6c34995feaa1b1fa440f54eda29a4efa210c42106c9533e2b89319a632206aa60c6452739526e2a0853f13c151a62b088d2a8ab11ac4f954478ab243425e1cbc316b951062cd85ad286b1b8c98886e0a85b1b3c86654298ab60d1c9ce8373283d4cee1a2933aa4b7) (ReplayFast.packedGroup 6 0x493c444413f830e21da069c6cb0a8a4dd200ec87f2cae58fc00e80d32caa517c2bc8a0313a2116423f925b13f9034eb2b813f068e21dc38d8563103242b49c386ed05ce233412582510ada12a40698681070512a612e835b064a070c176926e827f2064856813f0952092c12289232aea251a00ed6572c7e007445082e728aa15e498888cc803b595c2a9801d119a15e422c846b118123361a7813f1032209485687c926fa0d941258245065223e44939575129523064b083292c664d1c92d88cc8fa33ecc3e88fa290ff003c4604681834e4ff22d4c6412c2a1d522c0c47f0af1154e089855288f30ca41708364870311e4944936c817b04fc1c085811ada3404684844b13e500862c08d6d0d0227ca00ec01d001e0b9c1728950803b003c44482e310fd005e7dc868111a5003e00b946d001e428c05e88e3275216a200bc0bd11c6595c09f800f003a005c05a80bd11c600849a383812146124474f8fb312f23e8a477c56326d9223623f888386aa594a2f3c35921f5168e84b8225200d00862d180bd11c6008400792a928da16a646688bb26fa454c44645a3804258ec007456d91a64c7c456437f8ac64a9a010c021001e0cdc9c04021978602f447189830ac6003c954949b004206244418281a5124df2010c0bd11c62f0c00792a92936158c4c18577103242b405e88f511c5003e19c800f0ab6501405e85e711c6595c19c800f0ab60a0439c837f2b9a02f45e1802106ae0bac6714021804202f447e4281804231dc007c0bd0ada0dfc2f380210a2a0fcc24280bd11c6179c007801d015a005cb2b80b5050115b605e837f0e9a4f942cd85ad0dc216a4329813f001e06d467e90991fc245e4849437f86fe155419c801d29510dfe19c85e7017a238c1bf9657261215b21bfc3390aaa06040109101086a02f41bf84850e9a130c39c437f8aaa4c440109101086a168c19c818109861ce42f3800f002e022c2cd81b50042116405e88e307020dfcb2b81f30af20bc440c881b118e42b485788ef07061504199872904123dac7b483bd1edd168e01085a30b361a949fa48fd91c611642bc8819215a23d69be88ba91d34df4453d1532745223646c8563274521e605a82368bcf4eb401080bd0b46166c007801d0bce02b499c81b510f212422f3d3ad0042168c2cd800f259e06d42f3887985fa4ea41b886a52971179e9d688e9114e090c456456d8b4616a42d6859b2b6204fc1c08fcb1f5a25e47554383a6fa23f2069d37d130d00861c185e701a6008405e94470a0215b2387c38106fe185404483f88707034c01080bd11c61c3c43c888d07062474a23847f0aba15e440c90ad067202f4471936d26fa23d49bd88fc8707034c3878879111a02f4471838306fe58dc49185410ac657fc312857527c2206c47e90af16a645d447c86c10d96097417591c312251c3e38780bd2cae238a446c0bd0312238a41dc55908811c3e12788e9017a238c069963707060dfcaff86250042511c2ae883b0e1e27ca41dc46b0af2206c85788ef0a820ccc39447d188a23a7a340c13f07023eb42258fca8bcf179c34089c5049e241a340c5e70fa2369c340954e8fa3034c00b9247256d1a0605e88e308c611e44f745e781a61a042f3470f86661504353c7630e511a061c1837f2bfe0ce42ac80bd11c6005c0c0924708f60e041bf954f0d3e59fa2f3c0bd11c6034cb1b838306fe241c4e48541066657fc312872910ae218485687ff017a238c2a08563260225f49d4888d031215d2069c0bd11c6034cb41837f0d021a9c81b838120a6179c06985a30b5a1c3c0f382f11c621c041df927d00091c3e1bf86810d4e40dc1c090530bce034c38781df0e5f38c41df87691f611c3e34086a706fe40dc3878dfb0b8a04fc83a838120a63fdc02e872f044a3b843cd878f25ea39f48f98ed1046e505a397c1e90e1f04fc34086a720ea0e04829837f206e179c069859b001e06d40f181d903ca0cd47fb8e31044a0efc8cf89328d4f16a42cd87d10ca9179e2d4859b0d4e179c32a46a78d02034c09f838106fe414c83a903720da0ef42f394148d0320ec340868d1076034c09f862512161a9c38786810b36003c1bf801d13b62474397820b1bf606d4a9389fd071202b473b46a78e8e1a9a485c83b0bce286a41dc625017a238c09f883b0d5a1d1ca4d890b1246158c2b88819103642b4857930116a623f43db88f8921702f4471883b0c4a04fc35687472936242c4f085630ae2206440d90ad215e4c045a9897f0f6e2572485c83b0c4a04fc35686310e8e02f4471949b0ac615c440c90ad26fa262c42cc2f1275d20ee0698da68d03034c2f3813f20de0dfc34090348e1f241c4d9862d13891a0650d86250b36003c34189db138a24741c4820913fa37eca9381b481a716a42cd8381001e0dfc00e83b910b2243c32a80d307f21c3c6fd81d7015a24dc4858681206a20ec73d490b827e39fc105890a8d0316d4007801d015a0e0434089db123a027c73c94091ce124de09f838106fe414c83a903720da58247fb470f8b52166c4878655126e4e74069890f10b204fc387898f22f241ba4c7c70f121e1cba485c13f06fe40e4007801d121610540568e7e8e5f0824346891c8e1f0dfc2d4859b121e195442c90370b8a034c836813f20ea0e04829893707f20ee4010898f20ee1cbc8688995203a)) (q (ReplayFast.packedGroup 6 0x8d4190831d07be0b44340819d1a5e038c67b419d8c1e164c0ce460f87be33740718ce88b27063c30785ed00b20a940df87a3044a24ac494920b0dde16cc30885930cbe2e7a340c321063a0b4402d8d211bf634546928cdf044a1a241528929173e1844905419d9a1e038c6bd416780da003c49e816700b61c7c191871d062e0c740f386810cfe1a6434f860d0c2208d410b85b10e122f044da8903126219ac0ce4709991231f4647884319191a060f3893d02ce0c8c18e8c9d046a1a045e08c8918fa1e2c647468186460c7411a81bb0c1f29d464742cb859619ac3308bc685972ef43318c6283772f3c5da8bb0833b016c69082091b11059e49e8d011aca079c06f8c8680db059c6b8806d0376180469d85ef033906ee0dd8d8702ce35c40368d990bd6077469d819d82ce35c402e8bf70376361c036805b1a4e079c64a8b9500560f0c2e58e6f1afa216c66d8caf040e06743c68679037a3b8410f94191b25067602d8d270e3a1c6ca10819d19e2365a162c5f30dfd087601b87cf0f1e0e4436881a28377059c6b8805b1a4e16ec303806d06461c7418b871b0376180469d82c5192a0b2c1de83c11ac635f48fd93fb1b2e363410b868d0412183c877829924361e6c3c7821d033e336c36686cf09822e0a307c05b1a4e36341048323062e085c69d831d1b2608d4354822516850b2e03681bb0c0234ec02d8d270b76059c6b8829d0bf250246c942c582ce0b146b841bb82ce35c40dd8c95058b0f145fb41bb9b322fdc0b38d710c0e0ef41628d6282cf003c2798d9900da1c7c38e831d064206ec0b38d870bea0f7c2e58e6f19e607748ce85b119b6079c69d82d122c6003464a82a5073a052427d888082cf06ec2798d990c0e2fdc0b38d7d079a3254162d1fb140d059e0dd805b1a4e16ec0b38cdb043a1e4441c84f31b32183c6c982cb08660b1465742cb8c0e503450342c580b6349c2dd840708623634106811882cf06ec91d859502ce32bc14b80c31989059e0dd84c122ba48ec2ca8bf7086635f41e68166843b016c69380330e3a1c6c0d1942104d647646cb41bb97ee358c03681bb1b0e0f2c64a806502ea536465780d91a2506ee6b181bb192a0f246be802510fd06ee0f3806c82cf0ecc64a406d80da35340b381bb1b321c344448d9682cf353402d871d062e1c6c1908d870e222ffc6cb87012a0a165443b406d82ce08746b8917700da361c2758bfe80db059c10e8d710c0601b418e83212296394c165421d801e059c0ca821d1a9a016c693871f06461c7418b8321058a361c2fb85b10b92172c2e3960b1b2e2e546c6821704de08245a342c59a9a016c693821d192a00ac1e285bb058a33cc67c876f0f1e1c3c0d142c582ce0b145ff41678532353402d8d27043a3254015831d064234ec16482c710aa35c490d879b0f1e0f6c6cb870f09de068c94c85bb1b0d01b66a6805b1a4e087464a802b063a0c840b3829900da1a0469d82c7026e01bc6b8921b0f361e3c1ed8d9725321c3ca978d868d0307240b3406d863a0c84164806d0595059e6a6821d192a1c7c38e85310a6a059c038806d1ae233cc3408d9909ea0a7c2698c0103962e541e2919d0b96361a340c71d0db5059e3408d990e12059c6b847098d02366469d8d4d0e3e17bc38487a125ba4bc410f8cf300ce331411596791b251c2669d85ef0d0236646a6805b1a4e087464a802b0e3a1f4c4338d9707b61e3433c92dd25e233cc03384ef198a1c2411585f91b25219e38d9505242606ec2528d6307fa361a340cd3b009a353402d8d27043a3254015871f23421e6c3d0878f0fb60f6c6cb88a100ce01bc6628d710d02219c93a8d931afa07bc34d91a29143353402d8d27043a32540158d3b009a46843cd878f07b6365c3d0877119e633e43408d7100d621fe0648cc48d03484c5ca421d8d0221fc0ef871d063a0c8416482c70be60872444c05b0e3a0c5c38d8321111121fe340805b062e1c7438d832110fe22262e48cb12a6d21fe0dd8d991a9a1c346cb46819a9a1c3c3404877a3b6130c146470f80b6349c38d826b04de09b46cb929319b51a066c38ccf059e35c42f1805b1a4e16ec38d868123f6358c01b83bd03461e543c787d310620e441c7860b1eda1294203867f244a3632340cd871a9a1c446cb45ad807601840b2808a8adb0c440c044a988d6427a10dc00f0436085c04890ba870b0e147928de502923bda1c2cef11b82051c6e94383801647aa05ec25d002f04249b7400f870a0e0c43f834f002e238c05e800f118e13ec46c853d2caa516440c86ed095242b409988d308c64c7c456856d116a166e19496328adb0bbc9734385870a005c471887f28d24e1c43787ff07060d3c05e94590af2150422c96832c8a496ca2a455388f615e21c1c383001e1c3c1c1801711c651a405e800f08b212142a98577103242b4280887f002e238c1c2961e87070e0c00b88e30a7a003c28388d88aa7005c471800f0a0e2742254c6f511750e0e43f834f002e238c05e800f0a02517c8aa8819215a0e0a1c2c6f311b90e0e00b88e310fe51a49c589e8817b02f400bc00f278613fc00b887f11b2237453688b4827f1bcc9a440bd91c6063443f4021a65a4efa00ec7fb0fcd005e988800f0b3616b42bd93e70709003e00e88e3001e350c010871b1aa2005a010c0bd1aa20082007c00f027e) (q (ReplayFast.packedGroup 6 0x2a72047c06d01ae0a7422284112cee016c191831d011e0edc0b48d1b0b760f9c676869d0d4608d46b58d690c32089447986f50dde48621f3c05b1a361c6c10482071ad23284351951e82d31bb406b806d0a6214d40b48ced0b1205d41f34445862e44f43518cec888314c429a8ced0b120f9e3518513033a13d403094d882d30ef403680d708220edc304870b19da162434e870706be592c6c781691ab50ede69683bd1a5605a41f3429d8822035c14e8cc7076e1bd48a7429d80b6110463e8c7b1926321c2dd829d28123512220c05b17b20edc22085bb0b7216d468c93fb1a3d1106663829d281217e43b48d08882318040ed91fd0822324c047876918f110468fe81db0c02104406e806d01ae180422084cb1a1e3404269858919ba05b4289444180da035c300805b19da33d46878d010cfe17846949207280510461e2882b1ade05a465c408f905605a404743a5a9b2060a0b4c71d0e36175465b40d782d2035c91883a481af035c0ed84f302ce05a406b84410b260c8c18e8411043e08d41199269154a1b1c1048d7f1ad234cc2dd86912cc110460b3816901ae11042ee84f30b26104429285fc88231da429b852d238211140ce8b671a0e340c2088c968bfb330c1048aa48bbb13cc0b3816901ae1104031805f0ed232cc292c0d11ae635d469785bb0d1a596a279c16702d2035c2c98323063a1774031806500be13cc119852504462a7406886c68a4b149466045dd82ce05a406b803f00b6076ca194525997e0f0465e44f39a6234b41e08d2e8883016c29b85310a5a14d468e8441252213cc8fd8d250e16348a220c05b1bf60f0432f40d782d2164c0b3806d00b61a0438780d7088237ec9268d1d1a3e31ec68d83cd16da16d41d886ab105e07b43eb80570bfa32d2220c05b088220542dd81ed0bba20c4417878f0fae205c000802b1912321c72292870a4a323a2eec5dd1aea359434686f18bc634a22eec69119b234a437886011add035e38785930e3e1c6c2e892310ca6196434a80d71ae6334464540d7801e035c33f805b0e3a20544818b690c6e07b42ee81c71a522cec418866b0f1e485465440d780b6035a387c05b0e1e48c43c580d79bf631ec06b8c988f17081c6388ca28e1f1b1c07087088bfb1c7c2fe82310cf91c2602d8c7b04123232340c1670d011b1e4b68d748d0347f420a419d80b61a040ce8d1e8d0308241038ca6888311046b9459380b60c8c18b8215246244f2220c0e119150e4601c822180ca022a10ec323063a49a411a860322bd05a60b381691ae6038c6824169844201b402d871f0e3608746fd8d55006e17140b48d770bbe1a1c220859324a259d441884070f9e1e3c32c83910346173c2528c471af1164e02d8dfb02d235dc2208d55172e0f2c644806502ea164c90a94d91945164e02d8dfb0b8a00dc38f871d0e361e543e98cad1af2173c3708659094a477a220c05b1bf6355401b8323062e080410a88170f1e20c49288b970796322401c806502ea022a0b4cd5500b637ec38f871b0d2a05a464483cb0b26080432b958d2a2a101c10f8d7908021f3433c92830881164e1e5869500b637ec01b871f0e36500440b84070f1a33543288679043e173c9418d7908831c2c340416988821c7c18e871b017605a42ce93ef17ce19449348201080e2e5ca00444180b60c8c29b83170a5a1c6c220421d844201b402d83230a6e0c5c296871b0d2231cc1e38593043a1a544e0816908831104a0941698d8e320c0078039064214d4048816901151b1e02f8c82843b08740718d08843b08741e3805b0cbf1da467a421d8bbe0f1c2dc86910e3e1c6cb3a8d29080e20c4417878f2862080432c85cf0ed2342c01b878f03461f3c1c8818f06ee1c6c10e86c7188a19943ad459380da059c1108c73078e1a4438f841501c2164c8bd8c8e8b27016c63d80370b721c7c38d85df24a259d441884070f9e1e3c1c894310346080432c85cf0d9e324220ac05b03d9088663a852d0a6e10fc0b3805b0b2608842ed84150cbe1c246fd8d790c1e32b45cb4709801e197c346805b0e3e1c7420683c7187a183c4d786ab1a4616c42fc870b1a49197e007805b06460c5c10b871f0e3a34746b98209081a1a3c5b38b7712120eec35587b90b611056007852d0a6e10fc02d8323062e085c38f871d0bba16c420a8d1d1ae608242068908882b06542f085e50cbe34bc20689ae8443059c2c9852d0a6e10fc02d8323062e085c20a82210bc2179432f8681081a2d9c1048d250c023452340cd7b0c0234ba32fc3c7193e2e5a20ac05b06460c5c10b81671a3a35cc104840d154d08862de852d0a6e10fc02d8323062e085c346865f077a0f1c1e58dfb12da322401b88170f1a1e4433c88390442105465191f3197e05e40ed8d2e844325b491b81db044205e4697465f8d1a16f402d860f1bf6103402d871b0c164b5c41880350f9e33241c58289094a1b92307c68d0b7a00dc10493f28b27016c38d8d751a3e35fc34880370b8a0f1c2c9860f250220c43e7878f0722068c252943c8c1f17842f280050c0234ca2c9c00f1afe016c38f871d0bb6362c2c985dd0bca16c40ca8d328b27016c68f85c5006e4a0441887cf0f1e0e4436781a282cf07740b3419d841632620b3c06d0e3e0c8c18e81670b2624f40ce45938bea49a434c916e833b0c8c18e84f303ce) (ReplayFast.packedGroup 6 0x169449882f10e02261437a8d948ca7242c18b836f11ee42ac2ce890b0e3616ac3a5806d0ca60ee4484894711f6209c50b868f0d8d24262ce85af0e361b8c6c5824f126523ee2ce85af0e361b8c0c9862b1266082469148f7a15616742d7890b0e361b8c2d5891f127e01b46cb83b911ee1d2c32989191b1618a43478909104e35e247bd0ab0b3a16bc485871b0dc624fc48f8d9700da23dc48a874d0a82158c30a8b532ac2215c17890ad260223ea4a5c6f51311251e4a38a170c5a27724a3c6310c56275a48ec2091fc1244e48e86cd122524f61e392d6926f065c0cc8337064924ce4b986cd142d24c64b786cd142124a60aa8db8924f16ac2ce90a306861944b07490f8496094448c48f1832a066492440c18182395a43dc34f2666431423c477f8a860fec7ae426d84da0b5c16a888484db21ec16d894c82f7003400a801b0efe05ec36087b904da23c447b958704822492478c26d02f61b043bf819306ae587449947938e36249a136c015003602d43bf819502f609b41ad8197046509b60c9957b04da24c4454426d9d3209bc74a417b8efe05ec136835706b655ec1888793121e57e4ab083b90b5616940ca88f0921f06540c981e9001a00542bd808a8f270c443c9859d001a00542d786e7121e57e4084808a921f06540c981e9077255ec2d585a5032a5584478c61507c60fd433a879d11e23a7c75292cd1d391e7674b80d11ef51e4e2ce85af0332064c14692d884db05ec0ca877f03320b242ce85af04da1c6ca1a426d8b3a00340cb80150332006c3ce8325068e476a0bdc77f125200340cb80150332064c00d8e691f1e342c7b9890f0f721e4c192817b1dfa09b4499c93311ed1e4e0ca8f8106b624da3bfc59d0b5e0bb43c986e30efe006c1788015127a0d6ca88493d832a3e0449bd57b1d4e23c64788223125d1e4e3bf800d003624a417682f1127a02b438d834721c60d6cabd93bf001a007c42983470b5616940ca91b71d4e19d47bf83b68eff003400d892905da0bc417a893d015a156400a801f0d821dfc38d83470e72564c9e891b721c610d41ad87552af657ec281808a8eff0bb4178893f126e24ca07ec0e90f261dfc07e493785e224da49ec59d0b5e2d743718e69127a24fe47b86cd123d24f62ce85af0dc639a449989378d9a092c4d5493384962532498c0b1119d24a649488a3013e027449883110482514449a49319252228c49989310a5a242a499c09d220224c61258241125d24ae12088a892530d6cac34927868e438a491c6152ac124764ba86cf13fd244e3658962921f0d5c485c33921c5117e22f9342920f070c8a349039b42366c6d780d51ca923f623f846b152523e623f846b164123d602d8323227a085434a868085230974177829091e7106429184ae91c707fc17448dd83a208da46cc6cf26e9234e9999107274523362af8876918f193ca4147638ac614f43b193328ae7125c2b99259096123060b194b106c922ee1a79458916b00ac0289423037d1fce1e084810fe64a1a456c06925a1003e0488041001d228602f924681af052406b488980d644ba43fd6292c4d21de29e857490cf0cb498990c50ccd210e24b855f09ad20fe02291dd073e175439c482b8c3a0254202400f801e42c240ac00f2c251ee60078bb28f47003cafa479d801e52ba3c5c00f2b951c3e00794be8e0f003ca3c46ef801e4af2369c00f29691a9e00794668d03003c9a0465f801e4d8a31bc00f271d18d6007946e8c03003ca3d45fd801e18d22eec00f0c6d16c600793e28b27003c88e4531801e4692279c00f2321116e00786d2888b003c2d84023801e008a220d12d0b3e101220ac5e51a5110463a6863887cf130428843b7927e0944497436b8982451218ec60703d50a762a0856328b215d41809600851715042b186a684e3125c10ec5452725059601f839881af00ac027807e811f03ac0b2803b24c901b606b808f00da1c7c38e821d1936003cafc94de843b035c047805b062e0c8410e8889051d087606b800f063a1c74036808f043a0c5c1b4871f243e09c42e5860d116216c2138c06d063a023c18b8369243e0874007869f127a14b429b843f0e3a1c7ca6f805b06460c5c10b895312b223dc4af845b0d8d087618e831706d2016c19185370e3a14b438d826b2a6e0874737893d243e1a7c10b843f2c4a491c10ec05b043a345c6918271199108768c1826f04e633320b3c5c702cd05a658c8333154d059e34f865281af023c14580d700b607ac0b8803b00c6022a06bc05b03e5023e0b3808f01ae359c1b58c8b02d205d402f805b1a3a536404581db194a002401f8d31040e355c2f7805d2591035e047816706d6322c06b81699982033468240d782ea087406b408f82ce016c208808f00ea07b2047c08f02ce104420a817500ca0c5c29683a481af019484a408f80da035c222841106460c740478169076e08d414e8c931a72343c6c88175088208942c4868716820634b25429d80da035c14e8411088a05a41db83bd0e3a13cc380859506460c7411a8ced0b1219fc351870706be0f9c0ba85150a62164c02e964b1dc206743ce885b107e57046ac866d1975164e18b852d0a4a34aa298c3170a5a356c292c4c1030113ce03680d70b120bc438343e798fa323c384964a82d305a41dbc69d19d905a61f38d2d06460c7411a8d6b044a)))) (q (q (ReplayFast.packedGroup 6 0xec40df882f259639aa3bfd2111d521dfc735803925961e343e690251f3e0fbc918800503ce16fc67282091f2200cc0cf8eff04de3f747e6477fa59a3f242f7805d0336027467382071f3e0fbc3bf88470f1a19e40de821f245208645b686991fa1211e01785f119ca3c7c0028fcd0d2642f23bfc5ef037e3f042f88ce71f3e172c8fa41bf8d224b82047c08f1dfe4bcc3c687950fae1f4c8cb9449099612940b58510811f17bc02e808f0f361f640df8c6f232d1346423908f099f3eac0f38f2d0b8a34347c8882124fe0a6c3cd8ce10f9e1e3c26784d1289210048d692f508c21dfa493c6a1237e4fac32b49258e223e42491c0e11be5242e003912e92130254213915a91d70d1cb0c48c987360e74451c42f084612dc29c488589824772419d4fd103520ae2a88908902b158c9c545b5806a31a208cc5b502311e9e1e38d848f3b0b5cb20472980a23b8202bc3c100ad1b662ab86d886470c6c1914725885a20aa377c3dd24d51b4e16c930e8ca70cec97f4651867e2052210c32f2b390c8e19186d2876f0d1ca4b939c86cf042ca55436183ee566a109c4210ae9065e3c98213032e228c1b38343001a007c1b083b711510d8645491d711be583c312911f0b3a16bc2a793c303021b8c48980f511d619441ad88b7116222f41b0872510ba1eb44a84651801a007c87188f51b2d0ede984835911ea24da1b3c9271145084e0cb88a30426091445e4213866e583c0ce821f032a038c06682132af60edc34f83672ac10ede14a86971db1084e0ca890b06de1a543518d77044a34ba0cec793124d065e451819d04261e4c0cb42958ca63b9c1119004832f0cdcb0781970326085405585ab0b3a194445481952af60a5434a8946852b3e141118eaa8427228c419819d1146084c14a831106920edc0c98625032a003400a86470c9209144a18935065a151c39488630f920d9416981e92ac21854171808b021a249214ac625076e192414a83430f390a560cc8197082a24d414a834306490ede12283b6882b1c6cac1429580da0d3c1228943065a151c39488630c2a1f246ce95608427067445185ab0b3a24bc20a8213052a1e4c4d580ab13221944377879da1c6065467b8d13044a1a5449546ef801a0054442892f1192022c2a3801b069202dc0ca86ef134212243ce8223044a3aac34a8ea48ddf11d48ab8225044e194c3518eb0852b1e4c109809d0c4a26ac05589910a8e0a5220ac8a3032e064c10a834311450676451819d082a1bbc3d388338686583a3d3c7931356065c0c986250f4e19244c885470686085404e8295852a217c3f4932b132d0a560cc81930e521c8c19886c1052a25323d3c7930b5616740cb81930ca202ac1a182148ddf228c0ca85e72ace24dcb3281950bce1a5467744158f26228c0ca8197002a064c20a8337230a469c10a4415833a087c45185ab0b3a06540068197002a064c00d88850686583c10a80ab1322194433f86ef04a61e9c41988c903ce022c1dc8923082a1a5443c4923832a00548d3893e882b19fc0ca8193132e11848398ffd082a37ea464c195032607b430a86a10d3e263403e84711c711bbe00680152bf2248c045419d914606742d585a50b3a06540cb85af0332064c3c983432c1e08540558651119208d437786951a2523263c983432c1e065c0c98215015618941ad887311d6232445b86670a8e233e97287c2833b228c0cb81930686583c10a80ab033a0cb419488cf129225d4478c2fb0219233e2d5859d119d06760cb819306860854055960f0b5616740ce88cf8f2619420cec19703260d0c10a80ab2c1e2524312819d069e0d943e190af11d623242a395a8833b189416988cf11e221a4857819d11d5233e2b488ce91e30b4c9c386ed11e20b7445b419d8332064c39295a90d82151c147819c928f3dfc4a3495980b23b847e491f91f79254e331909a91cb1d549ce479391ca1e4c45e495185aa095cad648e584a2239412583471146191cb074949868a4ff23c9c01b0f261d1cb1b833b0ab64ecca5447938f260d64454824911c924de1ac8936928f3a5c1128ea48b471b3c2d1493f8d2e08da499c47f2ca5237e45e818d11bd24c61a790d69257065c0cc8d090649241e1768906821b06640c9810c923f1514365963c821b0a3408694e29233441cb1849158416082472f490f8a82533247fd0af276923ee43388d491ef15042ba489d8ab644d2440c36526ba1c5a413c90f134e093c47f426d84da25244bd82e11101168e37a85a28d8f1504b16416782ce0d6449588a28ca7089c1128eb48a6f1b3437a8948833b1b344ac41678b3a00342d7801b12161c6c29683170a6e42ac37188f70ca60dbc3a6806d0cfe059c48986c7033a242405646c7a156242c38d86c712ea16742d786e311ee0c5c1b786530e9a19fc0b3891300da0da416985370a5a14d4afe86a322c210ec264817309f20bc444e8a092c822622363c90b215616742d7871b0dc623dc18b836f0ca61d3433f81670d9a0da436385410666244c0368563104e1b34199871b122601b429b852d11f618c44ac8909890a524247dc6cd0e52215c856930105e22522413c195032e189434a8729046a215c49290ad09f252ec4b4416780da0ee438d85ab032a064c6918d37040e08246558d8b2bfa059c203843b1b0635742f296748d8f16742d7871b0dc6) (ReplayFast.packedGroup 6 0xec4348882f24f21dfc73541bf854606fc75442a381ae3e7c0288fc10b72112402a8fb721ca0fd20dfc0511f82035c7cf85b924d23f2487280590a4901fe0478f75007a01447e085e501ae3e7c2dc807f0c1620bc33c81e11f2248f48478f2c80ff01443468fc080a301446f981bf05463e0a028c1bf1f06164402881e31f2101460df8f8300a2035c7cf802d1a1a0fa47ba843b07a61e6c3d087cf0ee21f6c03f814502ae054477f8f2d01d60f7c8998fab1f9a465c8cd85c10aca0e3c91583fb0a86129c1ba443b81ae10ec7cf43d3837e3e0c02880d71f3e00b41e987cd0faa1f5c3b9807f028a05442058f2d07be25047d543d3899e3eac1e983df1e590f4e2678fab037e3e0c02880d71f3e00b414d92f10b1a06e42f4838f043e3f249148005081a0f4a267c1bf1f06014406b8f9f005a208496e921b1e5a087c14c84cf0fba1dcc03f8145134a102a267c1bf1f064b7410f8821232e466c26780052452536a267c56501ae3e7c0168d0d0b7a593c1c7849710090fa61f481bf81ae3e7c0ef8df3037e10ee1df83c907a63eaa0dfc1bf1dfe07647ba81df1be607747c8819501aa39ac267876f0f1e10ec11844cf819233e4267443b81ae3e7c0ec8f7503be37cc06a8e6b005a3394a188005040210d4493840a837f035c7cf81df1be607747c881d91eea4bcc3ca877101923aa40df8fab004a08c20dfc3bf1805035e06b81bf1cde3f02151c1e50b2106fe21d81bf07da37ca0dfc1bf05463f020dfc43b07ca06fa2c8c08f1ee9133e796800f1d5110ee06b8fdd1f9a1c4406b843b1eea1304831443b9f22035c7ee8fcd0b6e012421d808f1f06076c6f9802b098245749b38407000a339434682090f221e3c41c88310c661644305443b87d2076c6f983c50d110fa60478f8287c716541cd411da3fa3e0a06bc4cf1f8204748fd8fcd01ae3dd40f08924846306fc6f9411d9be6035c7ba80e101aa3edc94b8e6a81af047475484cf1f823bfc01983e301ae001411888310f1e485440b8e6b0402011421d91be846337cc0478f831f8208c47d583e901aa1a1c7358fc909a302444564231811e3e0c7e086030cee134430182310c3619f206bcdf3011e3e0c7e0803303361a3467287950f1e1dc441883e91f56180c33b8d2901ae177c7968fc928164b1a33bc3b9052d0fa61e286f087c7023c7c18fc107c6076c7c8411d899e3f0433b8f750b7604740648df307ae0fa47d58fb700ae481c1d844d19f92177c3438d28823b19dc7ba84cf1f823bfc01984d1011e3e0c0618e6b023a1a268fe8faa823b023c7c19231000a33943c687d700ae3edc42d81db0baa047233bc0c91be607847c884cf07c63f02268c0c91be5133e2678f7503ca37cc151c2a3037d133e0478f83099e3edc8018e6b01aa077c6f944cf811e3e0c0ef8922882703a407d411d823a3e421f1d1fb023b1c447e6408f823a37cc0478fab07c63e7ca25803f07ae01940cd81b728650f8e1f184cf1f6d0f8e2098ea9023a37cc0478fab09a23f2493483b907c6339c7e08e6b0bca1a4494544d188263aa408e8df3011e3eac2f486890cee339c735803925163f041f184d08cef023c7d5811d1be601941dc83c722723f02267c4131d5200dc08e8df3011e3eac01286ef1f82133c40b878d0cf22564292d2ef1e59133e1008209040e0014735843523e5104e0478fab023a37cc032819b036e030c735803901a23edc1ee913b28650fd63778fc887a73edc012840a823b04741fa8fc0823b0f4c7cf85c500a2023c7d585e50796183c08e90e501c2001410f8fc90cee3eda1e9c051011e3eac1fa8fc10bca104c77092851f923aa493483d3037d104e015879b0cf21e3c495921519ca0ee473592310009102e0648ea887eb023c7d580c91d5200940dfc0e11f6d04762f283cb250619e4495408f823a023c0df8df307860efc7db8f9f0547400c20541bf811e0ee408e85ef00ba06fc7cf80370b8a0eec7db81e71f220a8c3cd878f25ea3394a1883db1cd600141008fcd0d4210d469f90bc854706f40bc92f1043e3aa4796805f24be423a0dfc11d0b96023c1dc803f073a129484781e723f639bc7968f911f9a3bfc01980e9029603ea047c11d0bde01740cd82a31be606fc7db83f5011e3e7c9fd9003000a0864735891503421e3433c8ee1037a3f24124869b16d9023e08e82a31be606fc7db83f50742133c04781e71f210a8e0708fb70546102e06a8e6a854700ac08e90031f3e1714151878d0f9a0324672917308023aa40028201080e249a151c5ef00ba19e477081bd1f92087ca0c411d9f8221141518df301c2035408e8fb685473f042dd8845281217bc68681bf1f6e149490a92e10f1a1e5434686790fae1f4c00292852336465c9fd85651f3e0a8ca2484130816117c24b880a908b3f042f7819b036e0ee41e283c1077a37cc7db8f9f0a4a00fca19921500be1e34754867902f114967e0819b036e39ac08e83b9078a0ef46f98f9f007210cca19952924ba15541a18524823b39ac2dd85ef00ba34344238df3005624ac33c884525063aa410f8091016e019c7968d3d023a01fa495c02b0b761e344179173049e182a423c5bb0bde1dfc3c687cd105e182c33f868d000a3f449fd8f9f006e50c4a2481a30402129436792011f991dfe33c92cb250a3aa20dfc5ef24223aa43bf8fc10b76)) (q (ReplayFast.packedGroup 6 0x146425a459385ce057479987148b232b1c0588b208b1b0a9445a456d8d821c6229bc2ed26d514960fb831304c6085c87080430045146e28d9045077e418228dc3cb078a40ca267d5ef18c1131621184c5228912a61fa851b0719129e2a3837e8917146428b845b8de61352224d333043a218428e87ff10ed11161a3855b27d110f616e82df05b2298221dc32d29125332151c54d0e710a1e14382a28827150498d937c881f1c8413586cd0dca3e3a206c35b05e24f1a205c35728c24f240e1831f0dda559411a44018ac615da1fac35508d619ac8ab43e98a7e0dfa1eec3472c190f4e0118115014257120ddc1bb1f95003e111805503710036006800e8437003410d43a7801a482a1c7c00d0ca10d7600687a2859300343c542c3801a1c3a150c00d0e0d09b600686a6840f003431b419d801a18d20ccc00d0c01065e00685fc832b00342ee4193801a16c20bdc00d0b25059e006865e8273003422d411d801a1112011c00d0045016602c9220811b0b0c39a407f8066104a00fc5410ac2118ca67401ba42e144200ac18711810036006816711be003400a811d0b3a1e4c2d7808d0dc616ac0c9850512263f840cb8201123a081c8498e8b0cb210d40719080802b007c006816702f6475c0ca819303d61854036869903d2059c2d285af03321e4c03f87510a9e13fc37f8015059a0b24150856c802b059c28280150622544c09c4015832a005400d819c82f7059c006811d0f261d442a7850502f605cc0c0419da1c621e41ae417b862204743c982f505f616ac2d295870cfa04e62d7859d0dc616942d78701032a22dc45888d50b4622a208ec16723ad007e0ce8167104d00363c98167003e0234988800d05da047445e887311f622da00fc167003e065c100817a803f22dc2d285af0e0200c408e859d0dc6065400a801f027214dc7e7826d0ea213fc0a1426d9f020a947954139832a005400f826d02720bfc7bc43758dee00c20b3c1670402065a15ac3410dcd0a8e2078e62850f39942078d4884630d542a08932801b167400680150b5e006c37087b8837f1504254416d88fe594208fc6f5006104762d285af0e02252c018410d8de600c206bd453011f215c856938c811b0cfc478407f867e043202bc1ab28e1014e2ab873880a31bcc9869358806301447e080d71f3e00c41e58df3078e3edc1de8fab0dde3f241dc806500ae3e440298f75007a01fc3cd879f106e1bac3888fd11f9a510c002884f1cd653640eb9247211e05147c18eff1e5a0a6c02c80e9023d01fe0288fc101ae3e7c01883cb1be60f1c7db83bd1f56014c7ba86ef00fe13b4796895903ae3e0a03fc0511f82035c7cf8031079637cc1de8fab07724a52029c0571f2200c41dc80d71f3e01447e083bd1f560e9c1e58df300a605ac0b88f2d1dfe459c3c6867925e20472029c0310772035c7cf80511f820ef47d583cb1be60194a6c8e6b00a23f0406b8f9f00620ef47d583b900a5015e0288fc101ae3e7c01883cb1be60ef47d58065077205d4a6c8e6b03c23dd4029c08f1f06180c06182971d5100c60298f83006237cc0648ea900d203548d38e6a80a700c46f980e11f6e014c02b83d91f55015e0188df300a23f042f280d71f3e343402b882f19ae0ad433c87d71e5a3e44942940302da02347544057811e3dd40188df300a23f040708fb7125a001406a80c91cd63aa40218211086a46fa018c05300fe00c400280571f06023c7ba819300a23f042f280d71f3e1a4493c82a3089239ac7d58ea9012210dc108806523e610f4328403180a23f0402b8f830bca014c06b8f9f0b721a34305965b106220bc75487cf00be00c473592cb01223eac1ee8fb722d2000491a926080af014c0288fc100ae178c0df405780a601447e080570d2201fa02bc23100a6035c7cf80511f8216e430592d7105e101c3eb82871f6e103493c80051cd60f847d580571d524a2c8f982111ee90a1e1f980528463035c7cf803703ae3dd20dfc3e11f5501fe1f98fb680a701fc6f980d71f3e01447e085b9037e1f3c1fe84a500a63eac1c78231074e182c41a8771050e3e443628fd11e5a1624af6428780a63eac1d380d71f3e01447e08375000a0a1c3078f74850f014c7d580d71f3e01447e0807f1be60fa47e681bf0f9e0ff4252828727be0f4a1bac3e91f9a08c40288fc101ae3e7c03f8df3005a06fc3e7942f080e0ff42528fd10d460dd21f4c23100a23f0403f8df301ae3e7c0df87cf07fa129438892ab1f223f4477f858902e614521e9c29708150e9e0288fc10bca0472118c07f04610e3e0288fc1071e1a447db438f80fe37cc0df80511f82035c7cf802d0f9e50bc203838e80a701447e085e301ae3e7c03f8df3005a06fc3e7942f080e0ff425285b900a60ec49408fb7071f19fc2458fd080a7178c029882f106a1f5c3b894031082132c0a2851086eb1cb491241bf90621f643b780d71f3e01fc6f980511f8216e492880c91f923aa49348fab00a6178c1d883a710823edc265814506ea144a03fc07f1f0606fc7d580511f82178c06b8f9f03ae3dd4307800503b63e443888fcd1fa21cb41c7883119b2510c7db438f8f9e1e3c20094492862101c252820123fd06fe08e807f80fe00140288fc101ae3e7c2dc81bf1f5650247e482a31f6e1a5c24983758b123f42151c0511f82179406b8f9f0b72) (q (ReplayFast.packedGroup 6 0x27c22d8c45b0abe0de41be84d722062074a2b857488b7106c00a845b13f116be0bd92408a1b1d4c31c445b802a159c1be83790a1a284c4f585af10d6440c22d45af8ace1bcc00a873f069e0d544d1893b2a6a43ac50745a38d12268a286c015262225c428688490de61e8a286c56706fa0de4286441b802a106c470450d9002116a1cfc3470ab620fc44e8049098e0e7c2e888ea88371294265801506ee0de42d185af1a9e14341f0841b190116be25284cb002a16bc286441b8b62106a2d7c5a30a7a159c1bc85af0b6215d41bb837d06f2206440d88010ff2135c0a484ae8b6314f41bb837d06f205340a98637108516be1ea83ed1909168e29e85a2883700541bb837919fe33ec1ea850c87ff00542d889a2879f03dc3eb437386ee0df41bd841a802b197c2a585af0e1e159c1e78373002a16dc300837706fa4a7c07a88c507fe12bc43a87930ff9197e46585af002a16dc1bb837d0cbe1f9c3fd87728cbf0dcc00a837706f64bf22d7c5b70a86232c00a85b70a8a16bc1e79637214633bc4908241128916be2db85450a860f3c1b98015094a18041bb85af13e2272c19d8cd3277a4f6c81f45af8e1e159c1b9837906f616bc3fb87ed08a6198447345af8e1e16dc2a2856706e600541bc837b0cbe201c3b384530cc216bc50c465f8e1e0de424543cf8e1e16dc1e7854509a90f3e1e7801486e700542db865f0a8a0dcc1e7c74911d90dce2db865f0a8a18041b989c708ce27c21b9c01519a61b0419d865f0a7616dc2a183cf0c020ddc1bc929f01ea12cc3fb880106e6122c4e9437386e61e844e1846713d9197e1e788db09ab168c184865e87ff00542db837706fa0de494f833901ea0ffc25787f71002135437c88b88e1f0f3c46d456586fa0de41bd856508a64f7426a45b7879e00542db870f13ea51b4988889712d60b943718a0b0d9a4cdc42c89808e1f00542db88d728da4c44387837d06f21bcc26a880110ea22cc42487a385ca4e7a387c8ed0dc71d24b3745dd85ca1c522dbc3cf0ace236a2d5c6090e25168e1be837906f6159c2d1441b8a86007620c801d095d0f3e00a84ff09ee0ddc38785dd0dc6106c4e7888f079e1f7c3fc85a50b56277a20dc6e30bba005427f84f706ee0dec2db8895079e1f7c3f28dd5013a106420d85470c4a46bc50045b7802a0ddc1be85430b6e1ff43b9d307095d16de2ee801506ee0dec2db46e38bba1c3c00a84f70c020ddc1bd89b11376150c37189c70b4a1ff42dbc5b71ba91b8e2a1801506ee0df41bd91af19a6189436086e28bbb180438787730bba26c23b9c70f08e2119c4e5470f89ee1c3c3b989fb2146093c48847738a9600542b5874b090e162a2d2c37706fa1692387c54b002a15ac300870f0ee611642c587490e96271c23e8a188ee71c3c00a854b253e03d41bb877309661b0466988ec8ee7005427f86010ffa1f843b98749138e0f3c44f47738a9615ac2c593bd11d91c3e00a854b253e03d485184ff06ee0df42a284af0ffa1fec3f0885d0ee61c3c3d14773802a15ac30084590b161d2ca5e891b08fa2412387c3cf10e9177623089b6802b005445f45b78fd2027420c4465849e240200ac70f08ca00542ee87a288cb00543d190a308ca09344864015802a16c438787730b6d00563dc90a3002a092c48d47d78d9e12ca00ad0a30a9e1e8c3eb874512420d3c195865f141613dc27f8a01113e0b9c3ec80f500291f668518921065651d44bb80f7002b01f400a47d7890e153c2c5856b29821a2450547b98a9e1c3c300837706f227644ef834f0cbe1d1438d8b5d277e4e744e9872525d215ac29c84df20651e8e30088c48bbb272c232c4650ad20de41bd85dc8f4311f423689b68f271f841e7478b875e44bc2ca800707351dde203848e8ee30ddc1be93330da246021e7c37706f201f41e7476f8302060c89392168e1f1dc438784ff09ee1dbc0c388948edf0944203860106ee0df41bd85430eee061c44585b108e2227c3a28b5d2362224c9ce8d61013a15a43b74777830e226a387c251080e1a24502870f094a16c450587450c0214441bb93c3277e46c44b5817305c6404a387c7710e1e061c38847718eee1dc43b9c4f70ee51dfe14c83748eef13fc3b9c68911b51dc63b8834f04a20ddc1be88e710ea235c9b9874505ce150c452832b27a20d9436087ea8ee323b42d888d68edf18947ae47118d12225a387c50509fe1a244fa4707807e0882378c6250d8223aa371c417003a12b2362c0f711811a9e48583988d130d3c32f43758e060dd2300c601069e13f446d865f86fa0de437993590ace540a328c85f0fd2107a31bc8030ff212ba300c60111da18dc2a2850311ad18de468837d06f615a432f87bd0eee215c43786370602194233bc74b2ab9197e18483050c6e215c856865189fa4d6446d463796a64c4c459931111ad18d62b4837906f61984aab4601917e18049b988a5048254d4455460191a2239c23686008c6720043fb460191ce46bc31287490a9a1804465944f049e2292300c56906ee0de41bd910111ce027433086010835183e9d084188c03473422945fd8cc211b498b45ddaa6619843f845bd910e4e5c4ce45b7939e428c12589108b630ddc1be86cb0a8a4604a2945a38eea168a2d7c3770b57334c36093070965169636585450959168e401845a8b3b0cd48c944b38966) (ReplayFast.packedGroup 6 0x18d61ca85128c671edc9f08c068c1f11fc23a8c5a8b7b0cc488b452588d612a21bec37d1831129e5968525235616f45988af9145e18042a090a31626129c23a88252c2e1f2432e86672aea2ba2300c24b155916f657c85b7848a2b0a2d8c24b175114962928b2c8b4b0d649fb45258ac62cc42a085250b47062451745258a4a1edc9f08ae88acb1bd4574452596622b5c2a0802089af2ab41208ac2801b4efc0068b5c898f081c29244afa62643b49be448babb22182210d0af08411196173821288b74c4c883887688ab11743359616887720943e4822888370674a954417865a4c04852953887ff1d2c677437d8e06047a1bdc30d0dcd0de62b390de86ef233c23c437382622d74051c0a3014e008a186c5c90b8e23aa182c6cd0875042e16a843a802b0dcc245801511b6042c43a85630a820ddc1bd8305031a22fca3688d709ae22cc9679339119602742db43058a8215d440d84fb0ff2106a085c8db0ac606242a085751036207c3f087f906ee0de4aeb88c509f2106a010d3190ae900561b9810b002a225c505848b0312158c01089f5298e1692010c02113a60c1450296370c8a267ca93818b12d60ca42d89632860b158c18288190fda279c33083fe860b19fc30081890af100862b18565277e008407a89f50226168c4b540158216122c2b1801506be23b4186887506fa235c20f88b305ca1c3c40c90ad0fda4df445c8357082e232c1828473221a239a182d3bf01ea0c1220bd63711ce18d4468437d8a7a158c1bb837d10ee4f842d2881b117203d407b87f9116612b43608822861b062443a401591da042c2458563277e03d41868015031a105c2d285bd08d611ec27c89b6882f06341bb8379082e107c2bc881f104a1f843e4822910fa575c27c8954882f105c0c68578882f03d440d87f908b622540c5834f104a1f2423c89650ac6206485687410cba1fb42ad837906f6278c20b953308aa4c7c4fd80af1272191447188dd06b9116e1bb837d0a7a12ba20bc8250f9220643f690ad069e158c1bc837b112a278c0c5847908aa4c7c4b280af127254841614015869e03d42b1801506ee0df41bc837b08b6119429f85711032206c3de87e5082e189447584c71a9e354c26183d90a291196447818b0b4a15e44e78825083e1f2423c895a88b7232c29f845d1126158c0c582e708b50c3608593bf01ea122c2b1888708ca264c1868021133a107c4a785a385ca0c12186c45d13310c1629f837706fa0dec2b8881910361ef43d587e5060a0c3420b86f104ed11965ae810b110e4efc07a83470916158c0c48465135246dc26185a51339119605584648217168c085848a8b6311ac4f3410b8ac616c407a810b06ee0df447688d70a7a12bc3fc881b0ae211d431b45b1a77e23b22d1c48b06be158c1b9801506fa0dec2d185b10c1e4efc27d8a010a7a4b043a88d108c1f158c07a810b0b4a235a2dec46b13c516961bb837d0b4916c61bb837d14164efc9cb80f513ea169629e908510ed168e0c6848a8acb11744f344d58ece21b498f448b802a238220fc4990aaa13e436e95270226523491884c88837169446b40218a7e0ddc1bd860f06ee0df43f387fb00410ffe1bc837b08d2114a1b9c41b09160ffc2d88373272e13521b9c01513aa168c2ad801506ee0deca36929f220227e407a85bd013a1ff41b987e908ee107c50786250ac916f600a837706fa03d408584af13f116c620d848b07fe16c49df855f06ee0df407a810b09aa273c25787f910361dcc2b843ff91da18cc2de83ff0abe1a241bb837b0ca2264c23a85710e6e206c48087e506864edc20c46518abe0df41bc818d11ee116c40c881b100242bcae9870d121d0ffe2de863311da1a2400a89d5002a268c1ff89f90aaa1d4c3288631223e245a328c37706f61944ad44753802a027404f81850686245a2dec63311da1a2400a837706f61e9404e877113aa16f43a984188b7b0054a3685bd13f11dc631988ed0d121dc4465477388d6272a3b8c55f0f4a02741bb837b0b6f11d42db475388c227aa388c7f9103611d42b846338212042c4768633139e135c4ad46338212042c00a87110c6627e2388c10b08ea102446b4689802a15042a389d489ab005426a89f90a862752319c4d712e116f63f387fb0b4915963a3939c89ab14f429f89ce8917106c24588ed0aca150426a4565802a284c00a92cf12e2135c4fc946d0b45135e2a287708917106c26b946d0ab243049df80f50916135429e88d6891700541bb837913f225c436784d5091618cc25944d7802a168c20d81450d1216f429e84d48837106c00a889909aa14fc4478541113e132c38888872c6e226c44988fd0de619842b2445b86fa0dec2ba877310320c143de441b89ae116c20d87530d1222fa3c9c54112322d4a3b9c37d06f6084c18492c08ea70ce43a981810aaa235a3a9c7730ea516de2db85708ee7044446b4753822e0ce41af811b0abe235c45c8555020a0624880809d0ea6232c05180230ee615d42bc85410c6e23b23b9c37d06f2206440095d30dda0bc49ea475386ee0dec29f84750aea16dea86841889af116c0c484d68b6314fc26a44d788b60de41be855f09ae440c40e85750af215042d885b706f20df42af84d722062074387c5790aea14fc31b465f8d82177637985dc8c6f232c45f96370c0311fc47345b788d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x206cb1f87f915ba4efc32380f511d61b0425a83890a022b3a410c255083a428c2b78af3159a11d49e08751104110761a1857b2146107411487c70ffe59541f48b10883b158c1a1857b21462bdc579841d15fe14f43678877277e206c07a87f9096a0e242808af090433ee4280848c900711ac23a8b0e883b150457b8af32666441c1bf425590061074aed90e926960d640fb818904aa161c51a93bf16ba4fac20a80ed0d031a0487a95c28b0f15bc2c34255a1460624514853f21d20b4c9a5835903ee0d0c7508a35104228b42aa9311020a518c94f8a2111ea03d4366832504aa4d52410c1891d4228d48518a2908ea20d44108a20883b0d0c40190db031a20fc1a1857b21462bf457b8af308fe107457f93bf16ba4f0407a809d159a1b3c420c53d0ade158c3aa93a3273a206c3129388907f0d0c401857b214620fc874932705e63a8416988410fc72c645958aef08ea1f8a420c3430af6210456a841315cd21062b190a30d964cdc5658ae308ea234a41fc18d0686200c2bd81f721462bdc579853d08ea158c2b8883f10322bfc85693c11292191c9be88eb15be175c1ad87a10dcd20fe1a1857b031a2bdc8518af308ea14f42b188d30ae22b3440c90c1215a14b49be90c915bd20de0968022883b11cc29f86cb0c5245d442e885f10c21fec3f487ff0ae2147c28e841d10a250fa417c6cf10174df437a86d29007200c851818910164c444178a29145a062423a88358f6e1f8c511482fa9ce4c441a190c12782042417c8101267214a429380a1004604c40bb806509ea5a04a7c480b8312428c4058807943e201c51448218a7e2d4c43087ff03122014515480b9006428ca36880b1d42208455e8b11162e158c2b2c56511dd2086a368821165220a61248ac0904311d44108829156a158c45388ee905314fc23a93bf01ea1b3c2b193a310361fe425a8389104f14043b44821958e115c590480ba146200ca368c571016203658c84750ac615c440c90ad26fa4ea4577480b9006428c4058ad108264ea4571480b900651b423a856310162b044698ab49017200ca3684750ac6115c58d88d315a5201e22b8a2a900b158422e93a29007428c0c687fd95e61fc655c87ef88ae2bd210ec51d04391ee654684571529183e050809b0a5642822d1ca4d08ae29e200bc343002d0abe0d390d504321cb4a594167802a168c05e8167055e4efa2d1c167017a4ea42d142c584ca0b122d1c015017a059c3a3946d0e922cb42b18b2f2c562c942b2c47f114d09660fb83250d0243d496a4167802a059c05e96370ab64ffc8808747277e4f449f5961b10a64e920b3c015017a059c19d9377261202ec3818b2f0aca254c5614167817a00543a4825910b21c0c59685a302ce00c2165c57922a623ba12cc015017a428c42c87030c1e4d2c05d87db01720b2c12c8ee48c1f1d243078b2d0b461ee23eec013000e04523dec1491e051ee62bc8819215a58aa382c1fd02f5183e3de860f18d5059e0b3824f0fb918de0fb828321d118063a294c0817b005405e870526e6200a0b7c6cf0e3102f659687b915f218048518af90c022be40b78015017a18dc3f784012c2e206432e90ad2c3e55d42b247ef8a7e2c4a05ec345048a2ee41f48819104a42b43e4961f04521f645c882ef017905be3f78af90c6e15e41a78819104a42b43e4961f0dda05bc1258a450fba11e41ad890716991fbe00a87050c8e53b447547eb814a008a3dcc18d15f11c16597825115f119363aa83b68b6f12442d8c7551f71135e326863d0239005659885b709ae005440193ad2756201a26ac35b274d05be2d887fc802b135c2db80150e0a0d6433b90e9264e07dc19b92c328da375498287b90fd61b9407f816f0d02135406e8c910fe1135668587f084b31f6412481678dea305a00ac70509ae16dc2a793c30686428c88f8167224206043f586e50fde027407a8af9065a0d3ca66885710ba217c43190ad0fda1eb43f487c9100a0374071836315ae2c74589935504f225442b483fb26561d0426a81c5010209642df80151c1520161148ad68e0b135c2db93c3223e059c3f586e501021c1406680dd017236ca382cdf1019202e475344d78b6e1c1440293ad09ad201e4038bc7049e2cfa403c24904822e12402cb2d0b6e1c14851863727522ba4851946d0fde0a062b182809007180457c4705965a2be40c6963e85830b0435e87048ffb2cfc1228b5e85570aac43547f78b3249da3f8d0f52b5d1fbe2a2854718a11fae36686cb17e11f9e1a195b680071bac00147e38ac623a23f0c5410aee441c9cd47dd8dea2d5a3edcac301622c723ecc6f517351f5e199856308b51ef623f8c588f73041c05287a48b6f2cc451785b70c02129a3d1c56921bd1e8638e91488ee7069c85345b7894e16dc0c3832d163a15a4173841721be561457445b78b6e129a00ac01523311dc600a880c8ecf0054414475b802a1d6a3aec0150eb91d4e37a8c0c8e1f182438b45fd8c5253a2143c2871cc9117e22f85fd0fde0c04ac844a7894e2be438783ff0ea6428c26b475396262b0c22b8b1c8e1f1c3c8518b2f049e2ab2387c4a71baa02745978b13163a1bc6314854726561f8c3f490ad10be433c85a46898c9202ac9b44667a4ba45748c745eb8b123e8226ac6690e7617ac229445789aa115a328c561152118de23584751895) (ReplayFast.packedGroup 6 0x94e01481a906b207dc19b82550ade43a44018283043609eca4f81b30836450210dc67f21d20d640fb821f066e0d7c10087eb2b661d7c47a832500ce1ae401888df03aa179c34a869d04363c9c7bd804d04a60a9493d48df83ee4504a3886952a551fae0fb83372236461434a81d5042d0a0e874835903ee1d34248871b082a1fac3af826905064efa134c35903ee0cdc13490f5118b179ca95958881e32b4c591841315c9019e03380f08fd759a4afd460f8c9246f2263c265039e131a10ac27b042912a63308a528893171ca9d44018a4e48321bfc0c91da90da624e82ac851b166487b41d39d6e032470741a980520cdc1bf8369063606a430793a503a61a8c242877305190416082858e851b140422c825509f2315c200881b215e12a422441d38cfe00a419b836901720d5c18d831904aa0804afd8089010a1fac0d390a7051a1924891880303a51fae12a8029066e02e4afd8089274a19fc10090a306d202e4afd83570692200c74f81d329c2041462b9157044e1122307c2550ade59c405c90a30176200c74f8fb30b22198c14dc661157d06a60d4802906fe095419b836906320c6c1ab88df0cfe02e4100856f11ce0a6c47081d28537428c3f541d386ae0d7c7c58e9f1e4e0a6c7bd9113258a074c4628fb30062089c14fc29f17310a6e111829b0f32003a0d4c02906fe0cdc1b4831b06ae02e447381a922e2183c09848e784aa00a41bf833706d20c6418d835711be02e42b795fb11c31a8ca42848c91bf02e42b7874d0926224c05d94c51f163a7c7d98591044e19845c782d9173106a60d494ac8ef715e43bd80e491bb1bf416644a989524ed4468c525164522568fe889491970eac03948959a6a0fd60f8889503d10dfe2b7837f09f20fd4851848c8edf032474d43f587ea0dfc05c802909f20bdc17e8255040257ec0ed81e10ede149c85191652bf600e4045801300ca1fac94f836b11951dbe01482552bf613e417e81db0cfe01b419b835f0402428c8b295fb0072022c03287eb0aaa1dbc7d18f7b2c963eca1fac37f09f215bc249837f09f200a417e82550402224c05c8e9f22ca57ec2c881e703b6078401c8faf01161a340328fb12462232a1bfc02905ee0bc417e82550ade145446884590af2206440d90ad215e23743a3848518ae112425493b507ea0dfa46ec8d10ade59c246dc6f517a1235e75380c91be123565a98b2a91a300a412a80b905fa15bc28a82012bf6076c0f083e107da232c8518802919f11ac58748cb9d3e3dec6fd8fa32cc63e5a462c46b0fa122fe2358475180a313c2098be8916b3aac45a8fb8917b05446dd48b980d2017c0f848b791522b1a45ac47f0b2122ce2ca92b89163150429f8a8c915b02c4515444988922b02455c0b32a0e0452094c4990251026e011858f013522a62928b2083f307e4307444995922ad42248a1e9137226c7e148a788d611fc61848a595ea02c455c45b78ade12343f58fb88aaf15bc2db435d8aae0d72109c2e3069e084a44fc66b157112a656984a91569226e1de8fac91331d447dc48978ac6315210cd063043122562e68616912711ac23d847f1885223e01f92709117019c89148878686060243ed15d24ba05f243ac63d20f223aa428c24504a2296a422c61f0132101221ec8450879210e428854115fd10f621e884290e709441228ac690a32b345a98afe908b10f44224847826e04d4011484585ce0b8c52f484394d60b945e64841a3ca2f7c3658bda83f70d0c19281fb03ee19f241fc58f214120de1a7847889631b2c258483588fe11ac23a8c4c904338bc3d3955b2051112607b84488a37146cb3947eb88f611ac23a8c3a8e3307dc38c4605807622720e5c3ad039618123c1c019093e4bb238cc34318a517869be8bf886ff4df460841b183ee43542f081b106fd178617d81a701024d42098c131106d163e05087ea8877191c87043cf84c610521bfc0a1004504a61a18529093e42840c080a5022901de0329572805300a4851825500ee04a498894e70106517c40e87872c7e4f841e782e704a209141bf843b277e2d7407a81030142058c01181a705da072403a81e888772cdca688ac886ff2bbc55b837f15d90f3e51a8a230e36432450f852514550dfe0d38948825301dc851856f079e0dfc173843b05fe163c56884750a7e585c122865d0251163e19488032c6510ee1a1855503023e4c3aa87510986191c475437f9452288429f843b06fd0f3e1a7808328be4554412865d0f9208a49f08acb048a04a6aba8ab480ef428c579853f27c22b7c03b94e702521c6c9df8b5d2192040c0508ab90046471409b81c90dda0bb41664129a1462bcc29f93e115be15bc3a88d1321922ae42928af480ef428c579853f06fe20743b28787103642bc3fc8a2527c211d42658acd05ca2d4c57f93bf01ea05740b194d300ee2bc427c8b5d013a4efc07a8a25159a0b9457b95930d9e0f3c07388410e321c54094867f0bc2163c940477d88d611d4542441da7a223ac3238754824314fc1fa410188d63ee207cc46b08ea3092014d0a304aa15bc014867f08fe16da041c53d0a7e2c42014c2550fce0514851856f0996107441088352782042408093390ea23c040508023009a04c479780e902421e0c3be80f9005200cc01a8df51eee3e84041913e906b0d0c2bd90a315a22b6c56a853f06fe)) (q (ReplayFast.packedGroup 6 0x5a698181688a634fac8e393be899f52ec55c44658e0604320b4d4bb156d058637991c4824305840b4812114ee00a41258a3e824311940b0892502420b9c014818b0a620cac2678b55083e249c9f04531869e062c6a588f10f8242b49be846b180904862b78169124a062c090846516ba2394a4a88350b611196492816108c90486090835b0ade05a4492818b299200a40b084650ab60d1c5ae94a92c3607f43d089212b261114338866f032e242a267c32b06522d22232c029031615bc298834f2c7e23c423284cf09f2315a493c53d16e524960b4816115e5233e1278a3e82d300a40b48161162e093c553416982c2233c0b448ff91fe206a491d3e115c505a60b48cef0241246e19984ae82d3058447a80290e8e15e440d90af2be22a9c47a8b1902d258b4411c6c11045246619584648e87211448c840488170bc420544658ac60d3c232416182c21d0c512802911d3092c50e4743824205840148a1d013e23a4519862d0e8523a64749535146923a63df8a2a8e8728ac23985630a7e4d343f2881b0ae119ce2b78742888b0d6c22245578ce2542a253cab10c622cda0b0c18907d2129c23a81610aad129e474824f094d183e0e181ee894f23a4090802902c211d440c87ed0a7e183c1788aa90ce6198425348e982c214fc9f0885915d919ce0e18e05046e07fc339926e89372dfc3148b7c82c306241f480290242058424d83dd0ab60d1c5ae87e1a952024c23a853f1c0a23a4125860e8937158c23a890f0496246a0b0c475024220743c3881b215e20648569535005214fc2b187e10ac60d640b082eb04ba102c0e185c1021e04d409b86ed004659ec0fe955082c3158c29f89230e6e2b7417282f10386102c08b8161093601d461a8b0c92472acc5a98a9e92430d6c8c947e1a7c21f8248ecb232a662cda3f0caa10fc22bba48dd63f15650f4e89b83d2923307fc11a456d8ada23aa48bc1c3251e38122dec7e116c616f45a241a980b606a229bc71b068e0d6c12e832503fa488c0e781cd03260b0c29b490f95fe1cdc55146738dfa19ca2c3c3590b0e4442253c0af094d09de97b8b528243048413b890f0312294247ac189145109de47a8277024200a40c48a5b049e28da48ac189143d23d613b88f500520924489c2411491239e2b791ba8f5f4efc38d833906ae167489b959284ef239c487891316ba02749df80f50e8e4f44360939d0c4a3a8454e911106e20d5c16994f7156e2ad4197825704ee1ebc3f4934d157d244e48781210052062452e8a370f7e294a487c8f50052243a488d53126f9243e1208a1c91eb0624090445d88ba0a0239dc56325121cea090c12111ea2af2165c47f0595122e23f848b19d5208e2b193e108b64ed45718b1115a2044c41148f582421494587412188ea0482441c53f11e9048644180290242158c473853f0aee206454e90ad26fa1cdc42c8ba08c1f0a045504121805204841208aa8844f4c4452a42258c1e089c1128eb0921b29249cd8a9a915318a43168ab2910711d4473833b0a7e00a4441939d0c4a158c2bb8819103642b43f288a926fa2a7404f934d26ee2e62454c53f0ac615dc40c90ad263e4df49bb8ae4910700a429f88e70ade1d1c05d849111062b1c7d98661049e2cf2441c8831151237e1aa8a1e8c1f3fe41118ed28a630cac1968b78813714c404d45fd8a8e17f22b9c55f0ae506d60da88de894f117430741058686041200bc2fb002d0dce39084a6825b04b41b9459d86ae16723bfc4cb0efd20de0c5883688770d1421d47078052059a1ebc3d70e0d241e0fb8e048b830d6c48345b58b8216d2482c2f70dc9085687481f706b20cdc10a47398b7224f22b9c53d0ae503ee01980fa8c8f0d14323873892034c4451648e7920a00a448088e704962dc2473c46b11cd242e09c88ea920b11d4473490181f2239a47ec6292b51239e47d8ab911ce23ee01495e291cf239c29f8af285930b2409c869511d5239e47385630aee2064856931f15e923de2b08abe91eb1f849cd86310a3e4baa478c2e72c71115629f845491cf063447348ed8d9a1b2c5324805a8a6441c402474186aa19ac944874091d30a0456f48e7805206245268241147923869bf857891bf23745d6824f16712376124824116c522d63318c30836b0944122824b1685010e0da804700862272302c0390c0907c60f581f1007a022a0d4c1f703511bee37d95788b6f44fca3582168b1b0c3430b40f18bda1632014c02901e24d2c2db41d5a8ba07dc0ea81c5228251c42c79569040d1fae71c8f5502923c5a3dec68d20f51e663de8f388b6f03c42db80290fd622d41af8255040202e41b880bb1d561e647e548b58c9255523f5c5b70fd6192405c8029066e03c412a8371236a085c0f0956a8fd702e407882550ade124c45a45b781e2095405c85b710063aac7dc80c907e637d23ccc227019237d40f381db1f863e1434385df0f3205e235cd2150bbe08949e7460f8ac24d0a1d4c5ef0751131e3859080882b0d5c3d0427baae203840688db684d30cdc8dc42538cf633920d4c1cd098e0c92078c029035203c410dc33721b503c601481a90d72094c01481a90ade183c0fb8337042e0d6412a90e904d209eca9a80f108d6086a134c60f03ee0d6419b82170e9a4e540ea91850ebe09a420a4253805206a412986b985e243a2141c1cf11b9) (q (ReplayFast.packedGroup 6 0x121444c48b588d62afa456c1b500521daa44eca4d046a2e923bdc20b0ef520261aa80d29003428c0c547998a82199236bc0192b2518d63cc815702a23bd22a8cddf1c26052c6e644c98a6613220d7c1af0dad13262a8863509911f8633588b48fb3028ca8c47afa63e11ac94447a985be4de23b5d3110b7915ce365857288c7158423185708ecf4c0c53546f78e061f6401846e985ba2442328c55f0ca11b8e37b891e8da70d0436e94fb0c811996b1895591031136636687151092212c40090af09b1196633286690ecd04ae095955e8ca7173c3748658824f194c40481268cef0c6c18f82f5058d19d619486f52aee1ea49c346538ace1f82325c6d30e7d12b63818c1500610c0e181876a89531f949dd889c86bb192c1ae441586b6245a021c3470ab64e14021439f8c7e1b9a1b9c75506e50e362ad90c1272e0dce9ce926d27a1083e20a8a31073e083c2b583730e9613dc2568a870a9e375498283ff150a162c07a84a914a21164546931f0d960e342a288690a462e22256c20f06e61d2c27b83ff09fa02e43b486670c7a3b141c484ac895301049b98cd32c36214c8f8437386e628a220cc2d926ad0dce6ea809d041e0dcc3a48a2b146a1bc451943738a9e15ac2c584fd091d083e514820f0e960dcc1ff8167262202e425484190cee0d5c31e87030de63bb220cc8df083118f64568a1e8953083c485820f07fe0dcc254890f149512a63a5966e86e728a41078373095116762b386f321964414989437386be0dcc98283ff01ea237c06984ac895328d41078dd50e964dccb0d959329ee47c2107ca291466083c51a8dd5013a1bc4515420f8dc637543a48cd3235e16749a5863d041e0dc43d794f727be19d42548a328b3b375466991af0b9e1d242a6833b0e3652a432a86530126186c2ce9309095222ea495c6f3210522462a687490b1512a638184a9213612c6379892c883354f420c4497892e12c21cfc39f1449146e4489358873f24ac5188415073e28a2256ca5508ae2a3a1cfc39f26220d3c2568a350a8e28845a98857215a4d6427b80bc895b1d14b3744198a8e4e6c5a98a38873f28b42a1834f073e106451a439f8a9e1c6c3a29373073e2d749df939d27a254a407a87250d824dd405e856b0b16479c82394d90d42146c3b444198a8e1b2ca2980d710ba217c05e87fb0fd213f43b48389095a12cc29180f5231e02742388418925b1bd4538492b882a2894492c25123a921969ac88652a99201e1278a3c882f150c46c4415882a28c420b8925100e1d2c9a5492794de1be45484925882e28c420a892387fe244e50e8241143d243e1208a5c91e30bc48f845a38de6295a20bca31082a23c42d18a251452242c48784171445243e1a781f72aea381432e80af29e628aa485d3731469105e1a7841705ba159c86b890f0179168e2d18a51048a29da2d1c90b0b45243e27b8a2c9217091450f48f5862a07f4a5448f191d22892467c4892aa521c6ad996488bf717ec1d74793abaa2932319c871270d10563198a30839b07dc19d83cf082a073c0e6858f09ae43f2319c6330bc61e4c51948bb9226296a3c9c8bb0e921e4a45dc7492649208e10882a28bf722242fd43cf83ee0d6c1e74793817612a47e545fb8bf647f411b465f8492214452646338cbe18cc3a6465f8c662a2454c8a970c52178c6778a590cc6197a319c5e30c661e4c4678a8a8f27178c5198a350c663754127809d0de22902319ca29146618cc1248a1e8cbf3f1c66a8fca8953198c2544633946a151c87482d3260a03d49718a210d9a4d8442c8a228bc728941288a328b03586ca94813a8a33158c1a986f90b621464a2c418b83161a1c11a88f5046a2c5c2c08235103242b437990eb161d0a76379873a8317062414e818b024208d40b3853b0ade020c3198af30cbe178ca2b811b15c5197e50a8ad08c670d1c3a394ed0e6915b6303869f0ad916c6981811b0b610a760c58541046a2c620c5c18903160a741608686853b0d1c11a8121053a18ccb188819215a2bcc491874705d652ec9598abc853b08d409083470ab62c4cb188af315a220743a387650cbe1cd20c5c29d046a04840c582c12c7e317214ec1890f2608d409086332c62206440d90ad215e2bcc58c93590de60c04411829c8c6718cc6144793831208d45688235024222ec3c98b189177158c62e802117d5225e08d8ade8fc3046c37c90ca8eeb0bb4a7546878242059a2f1c25d05da54022dec56f0a1d0ff60fe89208593070c1a38e05046e155c0ff82c8846b08d40c5835f0a7e048423a83fd0179133e38d90c887fb1bcc44b42c18de622ea11ac1210eea15bc1fe8235099e1d54320850e846b0ff411a81210eea02f42b1856f0eaa1a1c0c4847507d216f41608819103a30e4856876508a5133e23a8775046a158c48743fd82421dd411a83fd068e156c0c483e9103242b409080bd099e2d741ee87e087fb062423a867f0ade1d441fe42c1968a1cdc5ef423583120fa440c90ad068604843ba80bd260615bc56f84cf29920d6c0fb86f310260c94018865d058208d21fecfb90a26143c1ec83e507e60fc41dc84a51f5a3e846fa8fc30bc64a341fe47758242059c0c4885908c91a1ea7693d08b631be49c142af855e4f92266cadf29ca2062229c6f310260b94343871686130fec33090eb216a114c26683090ee9) (ReplayFast.packedGroup 6 0x15cc2ba8819215a52ec1134289a8b603920d7c0e528b606ba13fc33f05f609fc02d92be84c3206440d90ad215e09849cd8ae326062c4a130caef26062cc20d7c24d035e0394084833f05f60984144963f15dd0a261a5824b15662aacaee90d684ff0bec19f825d2a860ff4a47810f004506be072824d264e06bc57f426184ba53e42e0424da782039211fd5230ea1050e99c92cf2c3654a40a1419380623c9c2698fa281cb0394135823f0ade18d4a6490c901ca1b4c38341018316039419e826b047e07dc08086490e0e59940c941018202062a0c9c9210da5039698880e50316064c512834f02421a2c123c0830cc9064e072826b047e091c0c595350915039698880e50916091c135823f068246dc1ae86d5033a064c956827f0512059c16193910da5064e1a08247236e09ac11f86d506ba0674471819301ca4ab41448261068246dc360824d0dd2288a130c35b0a6e1542126d637144906be55187d715ed03960d780e50a82158c2ba881b215e58fc551833326264c4457b41af81ca4ab407a9311067e091c135823f035e14f42b98af7155646dc173832b0d820a2413f8d4b0dd21f1457387870eca0d6c2c941af81ca091c135823f27c206bc57f8919156506be1ae833f236e1b540ce92ad04fe0a2498882c327222b7c1258aa081cb1edc12685410ac615d440f8779103642bc40c90ad048e0d34089856f26fa2a84199962d05161b0431280e5099220ac28940e5a91a027408985592c6e09ac11f83590ade126427c910f15ca01b4570843908d601f427380e504c202bc8619605035d0d3612685410ac615d440c881b215a42bc9be8ae7297a2a82126c2472c6e1edc1268aef27c24df42b9886f0ffe13e42a98b0c849b0d3459842478202091c0c588b10d0e157cb18881b215e190422a8351049a292c47e8a3e848f040409082470c831edc080818b024216f63698703023e29c22a8c6fd228d1466881886b10250eae9f08aec86bb16542cb835c82030eac08085510c8209ac11f85bd03860d6c3ba85190cb71d7cadf45bd8da600522a8c4f90aa10eae080856f0c6a19aa161c5590cb60e3a080c56f0c6a1d5428a82c30b7a3e141d583b904d608fc10f833f0ab24ab40c18285234e017c03581ed1f5a0fc4080918c8b7b09ac11f81c5234e524a1d5c56f0c6a1d5416185152b661d7c32d802300be22e46fa83f101c23ee2161c56f0a2a0ee431a87550b7a344c135823f1d560cfc2ac92ad0306196c16181c5010a0eac7c288cb1f5a13a490884271f7119be36981668c6b09ac971823e8a5314a49b245518ade124c4498fb889e718d42a842a1829622f20d6c1ad28fd06be2ab833f035e08cc11c866f09e61b7c15046d3899611920ffc1ff047119ae3698750835f0c7c0d783228c773d54810814b1e2d14662e081c323ee08da22dc45b0381143e161817c895f157c23f928929ad116e265876a85d7289451680d7146908fe11f87b705d50d464868a8a85d70bac11f81c104aa116c5118a3506a21e6222dc45b099615bc9f6850e88b728cc23f863b29ad0bae0e0823f05d609521a6c51915dd0bae988818b05d658dc2b9816085d712bc1754169a15a05a211fc255038208fc22d834d0cca14f4480445b944a08fe11f81c104aa19ac122818b15fe428c55193110666157c22d8af68cd7062c1a091b70dba132c2de44af8a7a058211fc255047e20041228a24847f08fc12a445594fa28f40b68a7e848f15bc3aa8246838307040b342478c8216f20e0c1c10052095412384571551091e120825484632a842578aaa8383095411881c084872aa4572891b163508c601492cf04822a9a0e0c1c104aa08c4090963704aa090c12384550acb158c2a087ae8487090c12a448b943a28d43eb8a2c848700a41208525155108c6014856f046246ec12181891439091e0c48a348463091c014848b156208c4559448b8ade1d3405d848b09f2224c249907f0ac319ac3318b20891715942b0848b1641158619985610486116c594456584862cda123c41f048e158c2b78189237615945164455831228aa123c41f05d614f412342eb85962ca2123c5630aea2064856931f111a2c820e0c0bd05d606340e0825505d658fc0c682471632115459142eb84aa00a4aef4247a78204820e0c2eb04aa02f447d824703822bfc9888af700521f5c55141c191f61914a938af70a7a1bdc12381c08def19ac57a468b831628ba2b9c5410a7a2caa123d2cf2bb508fe46e8247047e2ac2175c68b0179095655a8227844e0bac37b8573259e51b455e8ac108ea102456188f704aa1cdc54e4573844e0bac37b857311ee0ccc22d946d15811bde17582271572516c9678ac1157a201455f42eb85d6089a345c02903690bae9e08ac8855f58dc0c54227956a089c1578915143e0bac0c545738dee2a72175d63715920bac54e870728fa52ac56088b501ea15ca175c541066a0ccc2b193e10aea116c55b881b1582097417590af02261a2a157c915055e062c50f42af855e22b4383947d2956157c45d80f50aea206c3fc8ac9092e2b0245dc5410a7a2f12456cac9158e122c54e46f780521edc37b42af915a0bdc05582ae915b2b1c44ec24f15390b0629f8664844f22b4afb8707058222ec0c58a5d14a211d420482268583576cafb87072c2a22ec44e8bb7058122ee85195f69133)))) (q (q (ReplayFast.packedGroup 6 0x522c1a6d15307d10b2e2a893a915fe200c23741cf88c6058400e83090596073ca9a8acd099e580a0e7c2cb02c20c242a8855f106a073c2bb8819215a4c0ca45932715950b2e0b0801d0612156c1a1834d2a6a2524323843b15e6175c050847503520b2a1a6c309106a073c16543098a7e020ca368af2859715442af85771032206c85687f92606522ca36834d15cd073e2a8855f27522bf45798af507d214fc40c881b215a1fb418441a983ee0d6c3d0819d03ee0d6c3d090fb039e06a41038216858319cc00e4255975a19845d34247803a2854383416182c2091c564802104a9091e0b082cb048e007454e8a1f055e092c55c424782c209541658707142a3a8455c421d87d2233458841618a4a058410e824715a600862a085630041091e1658161048e0b04b1b88d0858314941228af4848f0d540c58687058228a20b0c2cb003a1c1c123836728da164caf881608b271c1c1aa96150b260b04568459382c214fc50a8af2848f0074851801d06aa091c38342cb916e164c38382cb1139164e23f8579103242b40f7881286cf0d9c00e44d789ae51c22c6c55f11a515ce1258251156115960c48a7e88070c54201456181de0452097c25104962922095c2f50256163c09793d482430484014801c8aa7007450e45518e0e0072237c54108dd14de56480b11645141e2fb82cc8993018409d44c5831a2ae2144c4cb051112d62af88770a7a1b3c92c95a2892f285457f448b83164784245428994a6168c144448b86aa04840c586510ae22064856874125761cfa239c21d144107be2b081ef158d11be2af94ce88d3441c23442b98b2a165c15c4463a146007222dc545091508fe37c823e82df0b940b7437b8a8a125a1b9c5670b610b0e33f865e84ff042413f42af828a0aba14dd31105850a060c4855284c3159c9e242358efa083a118c255172504060a28100843b09ac22d4213880e08d20c5c1450315075621784c4825b0d0c0ea408d8e3a023200fc3e51191007600f946d003a2aac00e801f01f22a7c367812d15660cc49d48230825b007407c8a9f003e0cec961880b1541007607c812d003e007456a857311aa215c85693a905d104b609695a1003d04b600e824f1651007600e8501025a007c07c80150abe084c10e827111a603d42358475253e1564587421d8666157c29e823b0d96217443087fb0ffe43342b880f508ea4a7c2ac8ad08427084c56e41ef8ac20a6a096c01f2b42007c07c812d049e1b3c40593a915d904b656d847f0a7a0a049d48aca803b03e400e812d0ed22b3c3b18b0c825b007400f95a1067214f486d8372803b03e400e847b003e07bc367812d01ea4a7c3d28559013a158c29e857111a6206c1bd8b18825b04b4109d3a9042507be29e8add06664c4c43087ff08c62b4a096c21d11a5007600f95a1003e4efc07a80f9008611ec29e83810ac615c440d801d0ff250b40b3401d8a7a0ce49df80f516ba027400e81ef0d9e20743b2812c83df2c5c13090db157904b69df80ff16ba11ec19c80a3025a0a0417e90db010211bc57681c903de0b342f9858c88df09842d58ab70dda4f521c0c24f15b50dce3b48abb111a2c2a174d37d15cd09862b1888d07021da2109cb2b105e2bba00fc2131546084c174801f06e6027c23a888302734e5c57f401f84260ba41b9801f013e11d44418afe803f0dcc07c821305d2007c61380430272158c23780890c2a57dc273826088df15d440d8af708ea027c5668af10d9e0dee1c494d486e7007c1098af285d3084c1b98aff003e0ba45794373803e084c5ae9397277e03d457980f905062bdc07a809d003a209a141caf715e602f4141853f159a1c44a16433d8a7e0a0c5668af915fa2bdc239833c85d31efc57a42838abe2be2109c24b003e2a9c0c6853f01f2084c54f401d8a7e11bc1c481bf103615c428f851d003906fe3f287f911e504e600f80f90ade0dca00fc4c9154603e400f84c902720a0c57f81bf15e90a0e40d90af108504e625a801f0992158c09c887715ee141c2a98af0827313241a391b70a6e02f40968819215a4df456f80f904822ae41ad82f503860dec14186fb0cee1b6409c819d05d10dee1ad82f503861bec1bd953e8a6f2064856937d15be20743b280f90d821bcca5d87150e262ae41698607038654fa273c2f50c1d12d625a84c98496007c2648aa908d615e2264c24b003e20943e480f904522a7a11dd31315b9007e0c6856301f22b3457a846b04762bfc4698af70a0e007c3b4423b831a11ac07c9397277e2d740218af701fe14f4051828104762b7a25ac24f15f9122e368933322fe12d2234cb5315dd117656d88ef04a9115647f857684270ca42b1821286bb082480e43518ac614f419ec33d0ae10d369df80f528590cf692c942c85570d5446c428988d2198439d41afab4e215a07cc1af01f214f41449311031228b2144d47301f1070617c919e81f3070407c95db035d098656f845d15e9090e191862281f307040d793c1259e4c442b18243031a03e2121c18d15fe2a8c1448af6847f0aac98142278312288a0e0c1c104d64b8c22d41c1a59e4c4419e872104d608fc11381c10996157c9d4834d04c215c42358242869b1594554423f8e4215bc11f433da7824b3c4064289866620cc2b8424d909a58b211fc2f9047e0dc20d7c28904d606bc0e0855f049a) (ReplayFast.packedGroup 6 0x7409b802102c200a40c48121214603e451080210826216411341218b0e048451080f906720d640fb82150366527c20d4161803a04dc010818902c2428c489416188e604862a081210ca208d4a67402982da007600e90a302c20cdc09b872102d2467c99393a905a622fc00e911f0052428c39080150abe15042b888191036207485690af0eca0ba4999840911b642e20b4c02102c204dc071801d0e4200a400a855f0a8215c440c93a902d1058609b8721003a00a400a855f0a82447c851816f15ee2bcc23a816082df007401090a315e61fbc26241618b1a15c410e84cc826f04dc010818902c228d40b0801d223e428c57f93a90fc505862b793bf02c205bcb1b8747024245349e8416f82c205b6aed802082c34efc07a801d223e4f048518ea100520a0a09bc137004206240b08565067205b452e856f0b4905b6010818902da428c1208a4a82db00840c487b882c3007488f90a30052315c0b38aff05822cdc2578ac8826f04dc0b0802111ce062412393eb277e2d7419d871b02da0d640fb90e9064a44dc340416d8052059c01090a3031205b452d8a510a7e0a220b6c02103120924545853f091505869f593bf16ba0cec38d801d278203fc0b0835905e609620b0d3bf08c651b49e080f5003a00a40b38563106a0c242b88819215a1174a5d8351158104de01095db277e03d400e911f2782428c09b415b8fc2095209bc01d00520cf457941018bba212442590ad0f564d6c39f408384962d42010c021010604040c58161026e0d8454f815b04962b320adc1610106062c09b83610202008454f82af15ba0ccc2a0815b051605b40b384f915a62b3c0e780af2a42008404181010ac615d440c90ad0672062c2ac816127c22b2c1098185022205ba109c0a702df211c205416d82c2020c0c5813706c204040108a9f055e2b742b185410aea206c85786c7103242b4199828b0c4e18bc457815b028a084c2b784cb10261b0c569846b0cd21dc43e98513094a0ee4242839507163e5a0adc1610106062c09b8361004204040ad815d84962a7a0adc1610106062c09b8361004204045668ad5153e0abc2b1887715ba206c19990af047504de0418101004204dc2b1818b15b605b48518a9e826f0084041810115ba020c0c58161118e020c0808021026b0e0454f40218042020c0c58137026a20dc3e387ff050215bc1af815b16462c34235889882b704d404188370f8e1ffc2bc8459026e062c2b187c50eca0b8419490df0cba1914a60856d0d5504de09a8083106e1f043e390ad0ffe04dc2b188f90aee150448e4137826a020c0c5835f0ade23e43264135804205bc0b0815b01060abc0c583390ac615641148b2308d60b942bc8819103a42b43c3937d15de102c08b8137026a1f640ae422982ce119442c816e82b700840ad822915da23e4470422982c2020c0b7815b0ac604041148029166e23e417280430af2206440e90ad0f0e102c17881c3022e565c0f442298106062c0ad816721462cdc379808302de040402188f901060b940b08579103a1d9417881c3063a1c5a0adc15b08fe15e440c90ad0cde00a49be824f1541056e0ad8229005209e41278ab284f30584041818b02de0ce423f8579103200a4856810100861b641278aa921d61bb427c840d05e2070caa0929d03d508a6041847f0af220743b28819215a114c0b3415b82c205bc2b18083020208a40148279166e2ca4021853d01ee21dc0ad83aa84f308a4014847f0af2206c3d58819215a020c127827882b720743c38819215a0bc420581c3022e056c0f4427995522aac85a80f705ca1b3c180935a8453020c0b382790316428c127822884f3059c04184b5165108a604184b51555073e03e846b0ef505be0108aff02de020c0c581cf068e59b48db416f839e05bc2b1829d103242b404181450316040421e82ff0ade14542f0848508d63e2a0b7c1610106062c0e783610cfe158c0808145042615bc1148c3316ca03dc43b832f103620743d587f90f0e1d940e1875110821b9480484b305ca05bca6985e52cea09e2114c1cf0ac608a414ec8770af211ac6164229810604040a2959302c2062c1a391b70ebe14c4360881d0eca0b9438a86ed0829073e57f8083031615bc3aa88a7076d039686e83928107020c0728a210106073c114846b145508a62a0856308a9073e0418a3502c20a7446381cf0106039411487c1059642b4235847b069a0d9c40a816686cf13e4540434d810603940e78161053a231c11482cb08d61f1c3ff856310ee2a3a114c24b045228e2165c161053a231c0e7808301ca0b2c177c24b14710b2e2cd81ce853b073c041812102ce0d3c0728a150cca14fc53141cf839e0a74b1b808314490a760e7829d2a6a058214ec08314ee11d429f812102ce0b2c0b0829d0cba55d42228160839f073c0418a32839f073c0b088c7048d0b2e3b3834d14ed073e04182cb039e28ca165c121010616f20e7c08323c2073c123c24f0aa5073e0b0835b0242059c04181f7144a28a40e6853f2aa20a72041c463039e0d3c2a880832be21992041c247039e0d3c1af801d0ade0b2c29f80830b522b42165c6650aa1091e12381cf803a428c0b0801d0aa2073c10e8367264e1dfc565421d83ee0d0c9d48acd02120bbc95f805b1241073e0e783090aa20b2c1b3946d043a1dfc234436795e6)) (q (ReplayFast.packedGroup 6 0x2444238775068606c4aba812926f61d3c098805b2b1651c202dc01d0e32241c0488847068607dc02d91a700d622e415984f50ad61432098c01d06864dec1ad81c30e32241c04888470eea06c410781f72aea04c4b328217064a07940f1826309e6045427b850c8503190c0d4427f83ee55f487042798a9e4304126425f833a0c8c11c41318b8e499a054c71d0e3e0472040c6490151005e0c6808305f6005c084816704be4ce43f380a10b1e04c404081768363063400b825f036109c62a7947484b301ac958412b82562b543658adc827304e446b4255810613fc0b3424d8106059c27f821c8147156405180230806060a123c095015908d600e8b612a2e30da10ec18d0451086e219925c842b007458441d3803a52920e7c01d2b5507060e980d101c236aa0c6c10702bb086c041816709fe03fa0a1c01d082104fe07180cd1da904e606e80cd1b6504d6a40811c820f020c0b384ff020d04ae36786cd1655041e00e808302ce03fc0838751043a0d8409584fb17e63f3c07180dd2102503c727412b89f61b92083c01d01fe231c1a1812113ee10744a4843b0336175c05081a92a964e5c360855b10ea1b9c20286b70aba007456c867515d503fe8518088811f151c182408d803a0852044c01d158a050c58a408381060cfc04481c1011a020c9e1808902c24c4413f801d15f6073c593408da782020e044808f011a020c1ff80ff214604d207fc089011e020c07f808d025602240478083260a05cc8744083811a020c851815d027d020e0468107027e04e41a78083153e146c5684139811e02349cb93bf01ea142409c413f811a2b32083c107011a023c2a78343223e060407a8acd02732b4456a8acf069e0e242a1886482572b7454f8ad30f7e2b42083c509011d023604693ad011103fe98280ff020e0d643a48cd310a60db2046c08d02560b8c09c86cd048d04e60478567027e092c09c9397223e08d209ccb2b26e62aaa046c139011a1b342b38adf05b24cda046caff0112023c0959397277e18040468af701ea2bcc1a48416827304e4095818d0d9a0b8c123c567069e08ee3798b06831b0224047835b011a08d42b3813f223e2caa09cc089011e153c0c685050de61b34198813915ee2a8c13885450b3a03d4126811703020b4c1899460831b0224047812b06b62bfc046c54f068e4e5c9b986010e8a23d404693d1073e4e72095c6f3011e132c0958703031a1c843a786cd213a1414372418d831a08ec1288b3684774e5c1288246831b04ac3798aff272e2bdc11d8ade8257063404785050256094406b8b28831b023c282812b0a9e04e41098afc82730d0c0c6412b825604e4123ca6d165108d61258ab282730944095c1390256023c57f8b5d00860224265954305ea08d40518081291e571c16284e6846b0224aa183470e360d6c2a784cb11ea52a41c687a1012a128c2bf85388257023c044912109960d6caba91f70255023e00e8ad9046a023ca36801d099606245758b2704770b643678567266908d69d4808e844f00745578b150f7e2c7a047c089044e023c1b08229824205a612580f9803a2aba047c1690d9a04840b480f9049600741988b750a8e023c39340f982420d0c07c422782d20074390850c843b1d5c0144215a67618e20b4c161068e048407cc01d0ace04fc113408981f202249e18ab5011203e410a8169260a03d4a3693c306aa034c56a416981f202249e18add011205a410ac08901f209149e18acc8287115c58f4089803a2b1407c8215043a51b40c582f90212132c114814302ee02242854229a1520c6400b421d846a08a40e78120842b4ea400e80f9046a087419f810904ba0a4411386c101f208741aa8545042a54f4a664215802e085211ac235031508a600e8228846b00749e08b348453087419f82278af62c9a10ec01d048a2f7210ac01d269d073e00e8aeb296e1b8a04bc01d012d062e00e8ad8830b2e04315862916e5048e16c8122826f428c24740f981f204dc88f95e2826f09140c240f981f2062c9d5813681f32ae4aef80f9039e062e090826b01f20074a36872109962fcc37293a90e0612b40c480cd01b203747748e89031639320c4c01d182904de07c8137042a2ae4a36930503122b0210ac13701f20854a36930501ea089c10e930501ea51b407c856726da09c443484211555087698280f528da03e410e822790122ca210ed0a301f24c1407a946d0662159c1aa95c901a62c4210ac13701f22bf40e78213849e2a8a0e7c54f0686447c0c6c18103122bda0c5c05f2381062607a8270826f007407c8721082103e609b8ac901f204dc9cb81858ace04fc5604137848a03e607c81372b424eac0b0c01d166904de07c813702da058456480f9026e05b40b090a3049209045c541618ab2058494f416f8de621fc018416d803a563a09bc0f9026e05a456480f9026e05a498280f528da0d5458c8417165505a6982816181fe041c3a48cd310a60dc209bc01d01f204dc6368249179504de00e946d158a007409b824918bd04de1aa93bf01ea105c00e824918cd03e607c90a3026e05a43008161175d05a600e80f92146527209bd0a3036903e607c813715fd05861208b64826f04849b995e88243007457d40f981f22ebc1248c3881f34e5c9df80f515e62bdc55c8543055500a600e8638804330bc00ec021031a) (q (ReplayFast.packedGroup 6 0x41a1fed3df22590a8e93882a307350fe62a6827c8747041c44d8fa0871317448be4369a22a494c11942ab8746041a000c2ab081a1fd4000943a83eb1bcc0fa42fb8ce218349f8419586d206520fac1f50061035607080d51ce50ba639081ce85ab0ba416a82fa85430fe4232810684fb1c841c481cf0cfe4f0404b871b23564efc1fe835919c609f486382a087fb025c8e587210492073a1c4d3c1012e1edc8d542cb8712041a153c4dd0a3a136a11dc56704750a8613292e3073d099612080f8842b145c0ddc3530c95040617286f30ace040208fc3530541041e1658859020e0b2c10a90a30ed22b84153856b09fe13dc08f8aa5144e2c3458286f505be574208fc749277a2242083c10715e2047c58084571605047e10a811f06720abc55d411f96160854165811f037642dc5808b0d06b24c14036854704ca4e6c39195630d960ff45f1863716d50ff69888ace84cb375404e833910ae217c3f485fd0a3e42b4980937b15c1085e1fe9594837706ec08fc11f0e920b2a0ddd3291619047e083811f08060c446e8809d0376307461186f1183d06ee20183110636047c1ac876906e206ec7e38265042e078c3468fc2837719fc66a81ba88074444165c10715e1047e3b4867f020e047c60e8477091e3ee208fd66f27a20d1c1b7837106ae53dc5709549023d099624b86290c562d9a083d399020e10445864107a14601b4132810715c2432423c410784ca08541af8107003a0b6c19687692622219c1654265842a0d7c083801d065a100c3b4826515c20b6ca8e8be084cb100c1008251048a0992201c21506be09e42088b0d080611e61228aba88071da4201825116160d3c23c87c3215e0d84acf8b0088070944541801d06c2100a208c251161608549b99398880709145274385830e0072150c2df0dea1ea4583884b0a2e4c52132c26515b62e345a3937300b5055e1c28157029e0a821dbd0632c5d0c0e16f8302872b159c37982e708a9041e9e18106867b1a4484341ff880a187c0ff430989ee0e62165d51d18810a6e00c833f0536586c28742a78e064d140184119834208343c888390231097e2ab825e83eb03740718e3682471bd41a982d904ae42b43d981230f761cf4153839f03ea4ee20e7c349039e0584165801d2c6e0cf412590a3076d0b2e0b083492b4211ea14ec29d04820b2c16c8308853b0e5416c8230839f0a74285834908060de4208851305ae04840c3824b039e5474162451385ea092c18444038ab6191c36084028a1b115c010440382420d348d48403277e025c07a818b12a2434c23c40b1804202c414143798702092c165429d8a160de418e82db030e025c1798329053a15a418e86f508a9142e1a4850b0e8e0582285c1610a160d2204fc09f06a1142e750833b261203e4279c241073d0c7e04c9216845b0c7c11644e789ce005c2ac823489cf155419e91a9012e05da26cc11b15c9133e0a68dc6899b1664b3e44c58cba1e8c14e44b58c364fe433e44b38bd2495a257c5c5034512b60a38f02894f054c0a68ef4893337340a38dde892f30fc3168b6e8917536496d44818b0613a223fc2db05c20e321aac34f06aa0a0a145c313048a0a2a23dd3c1049911d67ad8e3f02923c72239ce39089a36da237c3e1252911ae27b84fd0739119623288210f4e203a234cf291bde052477d426384c644fa151c5d505451196410846507920eec71244659c320f0c81544638a564a8222ec3fd219252a222ac34f0c6510ee172843a88a7126424f8114888b1bcc3a94219a9320862210c2df084110ee2b386f309b1108637a835306071b2c3d492f90606212220ec2f923e1061636686cb169503060c28b82817f03046f78e67017e3a8a20dc5952a11105e78e8f5b0296408a0abc38502ae24a46e7415782ae3bc4777441391522a9c3158b1885c7129c58b42d382362bb2157c74b261108761248241055d075e719814d1ea105de3a886e508123f3a041c12101060b741a640838242104c04182e305f604ce8d5809681070874169825d0106042419f93112782059c95f94f902660b340eb817688270b9c17282f5082346a404b43ef87de00fc1ce420fa20621ac981401d803a083a206c01d0fe5102e00e951a881300745f94403803a529a1f4c01d14610ede00e8a46875700745a0439f803a2b121cac01d17390e3600e8bd4871700746044381803a2fea1bcc01d18350db600e8b2686cf00745964351803a2c521a6c01d15d50d2600e8b32867b007453d431d803a30da189c01d18550c2600e8b4e860b00745f642fb803a299a17ac01d17b90bce00e8bf485d3007453942cb803a2d62162c01d16f50b0600e8b74856700745b042af803a2e1a155c01d09010a7600e8c6485230074607428b803a2eea144c01d177d0a0e00e8baa8503007458f427f803a2fba132c01d17c907ee04181668263579c85e40a984c60fe202dc05b2aea02a41a1827e8153016caba835b28ba04c40ce80a904ca07ea131c503240506c66fa81af82923c02098c6432b01016e48380910686016c14080570351016e4838ccb10b2016c00a81b12aea19740e1835b0eea04c400e820f030e475457f81af159904c600e885900b600540d8820f2aea1974098826306520b841bc4263aaea197424b8afd035f2bcc0d7956282632b341288ada80b70d6c0e18719120e) (ReplayFast.packedGroup 6 0x29e0b4809705660c7428987510d9a3f3c7e3820b0c62082473682c11eee029c9e640a5a73a029410e87470451087605281cd84ae0d220d4c0a5273a08741d5874704960a0a052c8eb068e1c84052867f039e2d74050839f031725242eb81a8814b23941cf834921fa23ac05280a104fa0634463801d031607341728280839b1bb437986f506ce0d3417881cd108e0b32140c6c105024c3c875428ba252066a091c33906b20d3498483530dea048c1f4846503164c440df86cb0606047c0a38096824742a409142899f463e5c1de8fae84ff38e41df905a84eb0c041f442358d6a55fa118c5e306020d220fec68f0679066e1ac81f7066e231209ac423097504b6161885114f9042e98882fe81f30c4491f40b18042123204fc50d0625022610381348043022442c8489090a0224099802104f2023caba84d527ae0c540fe83f92b6602d48df85550fba05f2047c39f048a0482044c4850912023c01082790cfe073c04491ab025a089a047c489013e09141cf8489013e0d7c33f81cf090a023c08582c0811f122404b818b0912025c13c809f056a02c433f808f039d02c6244809f06be025c13c82b50cfe073c242801d07160de41c68547068602c4a38819b0d9a0cb4393885d10c61eb43e48275060e0d92058c35f071a19fc0e78625069e0dda04fc231091219fc0e7848508b208d4058835101f20fec04f872a816302c42448021025a1214044412d86720d642f381f72a5604b487e86a3256508d62448280846308c42448097031508c6244867f0d9a073a058c489012e0bd433f81cf0d9a09e4242801d07020b5c18985470e42139c11a936106864c2a010c48509120224010869d19dd008634e8697090a122422c80b10cba09e400e827f05160d540108187048a025c11882890652140213fc279003a46a404b939d0106197413f82f3063a0ca4262427f8e420484196824b0f46016c16240b18cba12142448279003a19fc0e782db04fe0cc405882910702061c280c2e10f4502c624484850cfe073c16d8279003a09fc20882d70e420bfca654021804202c4990441184f246aa13fc67f039e09fc1c642db891204ce13c813284ff197417a827f030e0b6c19687a2871b0e041c68187012d04be208812f100d13ee1ad81f729b90bf60688f8a85f303740718e0e853b57ec06680e31b5d057600b815d0a1509e613c8017275a0e7a13cc01702ba09920bac1750a0207ea0bac27904aa057419c817521b608720bac27904aa13ec287946d01c6036406680dd02ba19fc0e7872102ea0be417e815d08121b9414e8e111d7256e473a4175867251b41ac919f215205d40b984090dca38d495b848c8a1f4ea413c44fb84f209540ae84fb0a174eb410e44fb84f24ea40fd84fb04aa09e428580970cfe073c39086e5081205747c792330539142e17e827984f2005a279d03d20b20efc71b4499812a126226ecfaf07963e5a26dce29077638d21bfc0e106fd042612782510565005e00b8109049912ce23382ab1f4508761a4821d049e0eaa253c6f302cd12662138404892f15ac8a1442f890600721c2c42f086605fa182c0070739042e1c5809705ba0d2c19683050d9a0e141b2810b0f8614ec3d58343261625421c2c18d070911fe19486c488fb05347e1437d821a0df220cd08d21061a1484d436d81a606fa157cf67213a3c8c7f180e9028e03ea10ac3b5054106fe23e8aab08aa2bdc1b6821516564dcc0df8b28842b115457b847d15560db419b938115ce1bd4390847f055e47c456082f715aa04ac10a841888ff11f4555847f002e28b223fcb2908aa2bdc23e8aab066e4e0457382df08aa2bdc23e8aab06da1c8419b938115ce4c1412490a301ea2b0458892e30a8e2b54095936088fb090422a8af715820db412783ff1651115620e82511651107620e8b110496091455583611581107622a836d080e092c1228aab15824dcc02d8b2b15ce0cb420e8b1a88ab0d7c1b6818704f228b20dfc36d0e924d2c41441078596041c0df87de87a3159c379845487730ee4305410787a2041a1e5c3cb020d11c6238810688cf119c083447b88fa041a1e4c3c9020d0f1e1e3810680f301e408343c5878a041a1e1c3c3020d0f061e08106877f0efc08343bd877a041a1ddc3bb020d0f361e6810686d344ac1b440018782000214dc013053511e62538498883b0b74a8e43f983ee23d21f7c3eb0839086692e821880ab0154259432f8b960fba174c3f92c410b6604c874285ab153c8c7803b217d0ad623f82d48553428c00e41bba2120ad4399412383160d34154815d01f20cbc09181ba85531d543a8867f05d106ee0dd8569050106ee42b818b03760fa4154872126261d44a36836c8553073c33f875502ba095e12780f883770d3437a835305b2095c39f886b0f6a0aa4424814508ca06ec20581cf0d9e1c3c1b684f9020d048e1a986f5215a4dc409144658dea1c8436683310ea206ec28b85210e4e048c42b441d803a14148a8441383ee0cdc1ac832486f7061c0ad407d80fa041a0dfc543037d0c0600e83012146093c50e4301803a428c4918a3281a7034c1bd86cb0a8a0c043fd935285c7104c17142f9883a042607c810905f2548c2794109821251d413e816909cd01c630180710ad64462208c12f14f91036108865481ab03546cf42c18626092c16044038c12))))) (q (q (q (ReplayFast.packedGroup 6 0x598c7b8400f8b8e079c012800f019203346f7400f804a03340128035005607740f385cd00a637846f191ad0cf6003a029c0c90049003e2ca859902f2003c2f682990f2e00c2012c079005600940f386110c26014c99e80e58b12124a029c0790056009407285891d5500d603c802b004a172c01a8079005600940f385cb1b5a03346f3403581ba1dba015c02b00f2162403c85c70b9218443098349006a014c19d8345021100d6308874d005700d40f385cb1c4240cc2e385cb006a412401a85cd0b963f4c30986110b8e172c03c803501d200ac672878d0cf24b74394821f239e412a074c1dd1fd63fbc0ee858906921a0c8b58fec806b184c01a83bf00f203942c480dd1f5900d60f3803500f203942c48e2c81cb123403c403580f21844309803501d2124c0f381dd00f2162470640358f9a1e3401a807903ce17342e386110c26165c2d980e501f600dca1891ad03464bd41c9870904d6368c25281730fba565402084990a2214542a780230afa521a07dc1e71bfa03ec8b58dfe81f71a0c1a485891c0503a630885cd03ce017401a867925ba3b8410f91cf1bfe00dc03c81e70b8e184430985b3239e39040b991ad0f2a1f4c0728393094a14542c48e4a806b07740f385cd0b8e1724308861301f600d4074838b1c52382c7218ce5232a1e3433c92dd1dc2087c8e78e4881f7370c6df8dbd1b8e017401b8ce50f1a19e496e8ee1043e473c6e440e981d212ac03c81e70b9a171c30886131bf2389c13982090eee0692074c4ab006a07740f385cd0c2216cc07283930f9a1f5433c8761284237dc02e92dd1dc2087c8e78dfe81cb184c03c86110eed030602e83a880f307740f383810b9a172c2e386110c2637ec16280e5037233943c686790976184c30885cb0702079c0ee85cd1bf601e407285c905860b142e381b919ca1e3433c80e90f2a1f4c1df8f0d095616d4060840702ba01f400e40e99c2e3fa4814872925ba121481c40e580f217341c08dfb03ba079c2e585c70b92184c2d983df01ca40dc70b8fe920763c1479e820901d203c40a480fb207a05d425284eb0a2103961ef83a100f217341c08dfb0b8e1724309859501ca03f483b8289092a3c4a07ec38107be039403c85cd03ce172c1628dfb0b92184c67287950fa616542d9817500fa032400e840707260a5c74684ab06fd039603c85cd0702079c2e582c51bf6171c2e48e311c6a37146eb8ce504e612ac07e407982e60ddc0728078818317341c08dfb03ce172c16286130b8e06e467287950fa616cc060839280f317341c08dfb03ce172c16286130b8e06e4672878d0cf201e400e41b988d240da03cc1dd03ce0e042e586110c2612ec30986110702079c2e581dd00f21314394834d239e087c0de81b90bda0a6425e84f281cb0ddc2e6838103ce172c1628dfb03ba171c308861304a6101c2d984a501ca1314221879b0e520d348e7821f25ba414c81490ff19c9110e3e7878f0726339481b40e58b66385c07284ba84a707741bb81e70b8e172c2e68381058a37ec3088613088601f47188253097513167f483bf1fe112f62cc872921de0d361a690388977385c7118e07061a4b74242c21f239d110e2e585c7088605cc30985150c2213121bbc17303ce0e042e585c70c260f7c242852b097a0ddc9578514890b0f7c0b985cd0702079c2e582c51bf607742e386110c261654242840708860a5c0a084bb053a13160558301025d12ee0b985b306921454252824f22e61e543e983931c2e3fa479e80f120791216309806d0909126e27283ae890b184c242437782e6007425e85150b0a0ddc7dc44958956052403f448d8c22184c249405380a6125214ec07d0539030620381dd03ce0e042e685c70c22184c2478dfb01820804b3294310f1a19e42a7848522d60c32242c5970b2a58d4896965d208d0c361868e231c0e4b7c719430d877e0d343948ff081831734203848f1bf6171c2ca8485061a101c24782cb091a0824203848f0936030427b816703f60aac00e807d1c45123614b912d2a52240a242ce3108d20a5c0648ed088d31cbc82944659bd60efc7d143d59e9e3ec40a68e3084ef1b3413b438b9faa0efc70043818c22184c1c0838b076b11c458b438d9bce0f0c7ca438b8716184c1c0861108ce171c2e585cd01c63e6c1c68b7d04123da21c6c5c70b96116405584428717171c2e584590c220e043098467088617342ca83c907760344071838d07160eac1d98fa687570f246f7438d9ed60ecc14b8da8871708240558b7c8703184c23d43798b1208a21bbcf55029a38e21b3cde7078e37b21b2cde51f160f247c343559c26404c1e4902086a30f247cc434d877e0f2482a433da0fe392c84483c32c6a419a18ed32324e61db4873431386260eec1e18e20862738b41e4903285870b0c82b8e35077e40ea183c3c7079638d2181d06d079238ea17ac3c7079638c2179cdf51f420b6e1df8fac85af391c83283bf209106ee2d085951a7e06ea162cdfb29de00dc70b42c3858640bc1e18e1c85870f2426d42c1878a37aa15ac469056a054c0a38dd8856b133c77942b387aa0c241da429189ba37aa144d0531ca63d3a141cfa11f720eec7d642819f423f0c1e38fb884fb0ef47e14229851208a47cc83bb1f4908a61e383c11f29087615582a68417406c80783bd202905a621d81470201) (ReplayFast.packedGroup 6 0x20c38181670cba0634445835902da028418081f7024e53c40df94dd012d020e00b818d0a9e15ac094853909fa01b2021c1471e2500a636692f722d9005e00b839f002e03fc1324017802e03b40b088590245005e01481210106005c09984110aaa010c04682ff03b602c4042806500be023c27d82c901f21d440dc8fa1014e48c40c140b1808602340ed801702660bfc0148121016204148d381d30aaa03e47028705030102c601480170086048404f808b004215545ae90a122ca44c40b09161044d027e0048007007216ba04bc5af00720414056408d8086023404280290042104404180971d32469c730409781061044014808d00420bf2046c083082202347c58043002e1044041887101a23a62046c083082200a405894cb2146027a021c017082204cc1f48083008601f46f282ff037a00a4046809e8087025c00b8133005219fc01086152b6a04e421b81890e42010c04681ce8313530c014413983e607b417f81c30392470204bc097002e10441f4802900fa0084afd4097802e04cc04184111bca0bfc01495fb012e027c0e980a70d2e4f5a04bc411012e57ea014c02902721d520becddf1bea053c709414382362bbc0698ae680b7428c02d406790b205b403381fb07d201f407680e1027a102c0a18703031200847a9413981da1d3204bd0a30161019e0b6806701ba025a033c16d00ce51b427c819a80cf019c0b6807501da1024372813880cf05b413c816d01ba025c0d480ed067206dc00e807d09f210243728d0b039a05f477e81491e5647b44d28067082646fa0e6c16d012e56543ee80b4836f05b406e809706724adc3e581cd00fa13e40db41cd82da0fa20dbc75f022906a619c937b017102c60588490833701f41f4416d82da0954180416d80fa13f40b6418b8e0607d20b7c12b027105b642c80ed002a1c0c37980dd0061040619886cd020103b619c80a50e420dbc1ab80ed005219fc0e740ed96ba02949ce872506720dbc1ac80b906ae0dc4a7b855b0e6a4efc2e782550602130caca81b70176130c10192392a921adc2be856b02ce05bc0f381ef0de610641698f60814b062c0b681a903ee1c6c2098749043e029432783590e8e4efc5ae8c4901da163c248819b0516537403585f1031d06a63a487470399065e38c81c50045062e3a48747069205b410f80a504ae446ca03918482db1d243a3816c813f027c32280a5043e074a04fc3470e4219fc0e78b5d0ab60f74a54809303a6087c052863f06b61e840cb819d179102365ae855b068e428c050808d0c8e062c0db81a9048a027a046c55b0eaa0232126c2250a0e185a112c00f21f10426189810884470b9413b420987a200520aac15902aa053c7168f110b5a3d2a0eed02320260ef480c41bd8ea237d20dcc75129963eb40f3827c833f16ec0cf418da78606320bbc50909fa09d428180bd05d61424300801c824304cc090824d235605dc12693bf2b2a06dc12280a4836f0d1c2ad8645283d06b6007929c834b1b2c2108147023d063e44282a082f3174c206415d801e185a029c47b076900de8259067077e392a012c0652489003e00783810b9a172c2e385c90c22184c0128dfb00a600dc0ef91fd058606e4072826f22d601543418adb05d25874855874e81fb11947cb4055869a38ca01bc5cd070200946fd800f0b96171c2e486110c26165407e901d206e41dc7fb803707b61e3433c815d07660a5c76890f300a905760078381004a171c07e901d0b9241dc2e68dfb0b9640dc01b83db0f1a19e47fb861120a6017496e8ee102b9015602a8e33203e48bc0a0907c82e7131470340fd8b9a0e040128dfb001e172c2e385c90c22184c2ca85b303d20ecc87980fd043e02e411240fd841203f43c6867902e63f9496e901482e7082407e879110721e3441e867902e64b74814905720aa09bc02a8683109e48dc7638adb1cf2101c4b3829282e73fec7f88ff904de19b43418eb115b605d40d6964881fb03f40cf95eb201d057610f91cf20e9014e1c080250b96184c02981df23fa042613f903e80a7009400783810c22184c02940fd806e50c41ae83db041241da072d00f202a0efc70740538b9a37ec2e585c90b6640fc7fe9647006e068c3c686790b9242042e3907b0b9a37ec0c785950b6645ac83f85e90c3201543ad8ed90d660a5c841905b2c9a0a3201ac0fd1c9d00962e586110c26009402980350212124c0ae91fd267e03920aece0d1d6a031c7c24109806a014c01281df1d6a03347c240538c22184c24985890c22184c2e585c700a6184c0848595052e00940ae8ff3077e38320aec6110c26124c2e385cb091e152c034802a8213184c01286110b9600d47f781df0926388406e85ea81fb41341df906881f705ac074c383211d03966fa82db0bd5032629b88a521ae1152012c6110c26003c2e685cb0b8e16540128035036e07a41d9916b00a63aac7668ee31d5e3b9c75d82090d060d8cb2540538926123c2a58052815f428c03cc2510425014e02f802ba34e44c42234025836e009401585950c26003c2e681e907661844247803521e6088c05781b70b9a172c11b8053168602ac22440538d06419c82591891fbd00d6308861301c900ae05786110055009606680af0b2a184c0db800f0b9a07a41d986110b96171c012802b805643cc11b402b849e1642012cf9b1f4e)) (q (ReplayFast.packedGroup 6 0x4e4036813303361a540c1819f00360a84047904703af18749e9872503971e0c00490be8037491c008801327a614e490b801b09c2127412a81cb040e54a20cfc145033e023c0a281f70356221c32995a50256075c78a8f090792372a0ebc153028e376a0cfc1ab110e54a49fc95a5042903967e2923103550136121819b026604e40368053009a067c13885c721f206b498e815d0bee0804459830f0e5a1cc40eb84f300aa05cc161870d01ca078ca0881ef858a170c6fd41d7845e49c491891412a0d067e026819f07ba195a0cfc04d00be491c0f74149a0b241c41de903c809b014c1218139009a3c9c0a4888f0452171c87c81ad02ba17dc0f38031128e1f44a8582cd053e3e2a0a4cfa308ca37ac7cb83c51f8a3ebc77c814904ad013602680bb82ea0072026c053027201340d6815d2a1622cc052837b03ae3d440f3814f203d01360a2819b00a6090c099813900da09c4447828901160134031827f0516080405382111bf60a4c8e482a30e4a020c135819f0f1a509405d42a39fe20ef47f44293a06a41447fa96631d9d0a2e32b95a516b909fe13f81ef8266221a05dc1ef0176415483783bd20710a2603681390266066c121827d04e30a84a4c8171a4e212dc0048270803705c400d427fa77e195a121c1410272090c0b3878b252a58d437980b0848701b4099824300224f4c8234243833604cc036912d0b3e34fc3c1883e834316fc0d0820d0f1a1e4433c883925ba198c91b411d823a0674121427d807609e601c81aa8007000c3cf427395ea11b457e42038b96080a138d3d30a7109be44f8af4802f0acc00b426da216005a133d2b5002d09961bc801682ef05dc00b4263892e005a038c071002d095e1f7801684ab0b5400b42538902005a119c309002d08be1318016844f230c00b420388d6005a0fec463002d07de138801683eb180400b41f391e2005a0f4c667002d0766467801683a717ac00b41cf87fe005a0e6d305002d07266698016838f596400b41c1a83a005a0ded373002d06e66e88016836f375400b41aba31e005a0d4c56b002d066e2bf8016833315f400b41978a0a005a0c6c4ff002d062e27e80168313152400b41838e8a005a0c0c74b002d05b6243801682c3120c00b41598b16005a09cc589002d04ce2c280168253160c00b41058a9e005a080c54d002d03fe2a5801681e707f43de9072816302c40798e37078e38f2079c3cb079241c2058d0431c3e0f3481e409b87820f1471b408d802e023498893c30a5a0604036842f002e162438d8d1300da0fcc1f88c95029a05646798d4d2662281c7568d98811b005c046850300d9023600b82550a5a060c0c080410e361f748e3959900da120c372808d0039020e29c92170ac1015e00b800d031a153c38c81c3038a020c1b0809b0ad6015c36d85a70e3a02c427b8783022902c600b871d0b4e15ac1b083430a9e590c3c1858e80af005c04d808326e600340e28719031a0d0c27b80570dca55bc2c781152c85026e00b9121002e0034041809b0386063409e81c50686163c00b93730162015e0e3820728e2076402b8017033a06642c486aa8163128413386bf252603ca04dc1c30e05020e00b800d038a070c38c8083031a0d0c0fb843d05fe02c409480ff0a6614d4192822f0136127c08040ff802e020c094818d001a070c17f81c7038a1c6407f8703051a511427b84fd073a022c0ae82a10b12048207fc017031a0bfc21e83430a9e549400b81010ad613d427e808b112902c600b818d001a071438c834303ee0c6419083d3016103569af8016815301f4099400d802e03540c690a3003a04140068083087a0bfc05480bd027a04cc03e848901fd04ce6f28dd3024f061c44b40a9802e0634006808305fe10f4851801d020a02a427b84fd0dca01f40958e1081ab005c1a1854f0302005c0c6800d01060bfc21e8105024e140c3ee80d5234e0702093c017031a003404182ff087a04141a181f7214616dc17c8364820b005c0068083031a1c6408284fd010a140c1fb82ff03d606ac09480b1024e565443c4129802e06341544127802e02a4372800d031a020c05e82ff087a02c408a87032ade067407f4105802e1c640c6834303ee153cb24808b046e08cc03281050301048e79e8f45077a3d32090c43d03b9041600b831900261c64054800d0106063408a836b09ee12e4261843d05fe1c0c35f8105001e06748b5410583d606ac0ce90b303b902c600b834326bd02a600680b1020a005c302818d09ee13f4054808a820b005c0c6808305fe10f4463801d26e6040605e80ff8e0604f43798f37112e094416940b1802e0634006808305fe0d0c2a780b1017a07a40c18211273a16240c540b1802e13f427b818d001a020c17f93730686153c0f483f527be208c0c140a98026564a006c01700b60f3c0c68907001a564c00b8719120e55d4463834326e607dc1ad87a1011e0da48fb82cd016209b400b93730686017ca3280a90a06123a058c1e30be2135a054c017054202a415140a7a242005a04bc503002d023e27b801681072164041408d82564cbc6854083802e0d649d88dd5014243a4982834303ee05b404181db038a065c0bd9137120a04ac6484083802e428c98280f506b24ec40c68301230a179c422808302ce023457781011595023600b93051baa46142f390a3108a) (q (ReplayFast.packedGroup 6 0x8ce835908307863942117c6f5123d082e0828181044d08161028461164211dc102cb1708da2c3a100c47b046107c682d9061078e40ca073c0e707860f347d24173852205cc1b341ef9f460b047d741d79c420f3482241c19f723f0c1e08fac815b221c05681aa82ab055480c41ad83be21c411b41a38fba491a0cbcf55078e3d6a091c0f501a90396091819701ca3cea058c0b11e95067e032820522ee07c20c6c1050319065e1e383bb1e8d06360e683390fba0e92072c0e5024501a603480b482e70a441e6835082e3379c047809702da37ac06283c72c6a37b20a9c4b7008b062492088870a72011412340e79bda0f046f440cf81ce07bc06783c31c7d039e839905b078a38e2067c3c103dd02fe05f820a818b0e341dd83c91bd102fe05f83bb078e405a05fd01107824032005c00b00720952027c04502e500160218005009e389c71883c11c75013e02783cd07864172027d06d078a414a021c005009e02fc02180c50092033c00e4049870a00ce046812903323f1402484c10866108c00f81110b3200cc077818d094503160738129033205140a980c51f8a1304219842300660442073cfa7078a3eea067c129033206340cb8397073216642cb8009001610142518110818b3c641e28f0e817f00140eb90031cde06aa027c1391c8d00ce02480ef217d00160028033009e04e472383cb0272421a027c033000a0bd41814033800a17d48fe8e87052e00cc05f804f038206b411b863d07aa033c1d540bf806617d4352815c809f36c41e48ed0806758d40d485f5052e44e405f808f020a063426f8159005f05740828007002204440b684050c42456444387730fb9009e0828158800b00cc01780c5009e039c0b891fd1ffe067c5d181411eae001415280590f361e7c3c786eb0402132c0d484df011e47bc21c90631e323a0c7ec923b004e16cc2ca81a3225a09ac3ee420181d641b444480cb1db505c60738125ac6a44e4003808f2c0d039e01790410bea00cc117802f208217d414b8ec1009e032c81b4033805e039c82096351d0e00ca073c78b0466001c8968595011e0e5a062cd7f1ab2172c1d34033831a00cc00e40558cf65082027c02f1c3638ec2e585f5009e50e41cd404f8bea172c646963522720a5c0038db1073a098c211842b1c6203146d1402f809e386c02a84ed005e3f1415a8148805f015404790631bfa16ec2768dd909d6001426f81a9191a10e46d191fd005e382402c879b0f1e068c135870b1c86484c1fe405582e212fc1008e42809f015403e83cd029203ac0cf827d0996023c27584ed20c600147a78dfb29de47f402785bb1fee0a9402c879b0f3e1e3c37581a323de04941358f1301ce0daa13ec14901d605c425f9077040305043c44171a25e05c41d7419f831a065c0e0912f02e316541824149803a065c0c686a681d704a40cc842302e2044426f912f075e004caf94055879a40dc09c90488087010c8208e1b078a40b2021c19f07960ef471340339e823e6c0a68e1a802f0ad40198097011e015402180171e3208149528f0f07763c1a00bc3c707823c1c00b8f0e80ab04e47904033856a051404b808f00aa3ca40a58f8d03ce059c7dd811b03b607847be8f7123d200cc3cd878f242a205c73382012b49015615a81470292010c0758f57040a4a9402a414982723d7a075c3c707823d0400b8f4880873ec40218f4e802f019401f8016813703ac04d821b02920f1c1e090308437026c0758139209e0ef4835409b8436026c82c80e30061026e04d803f028a086c07583c100620334b248ed684e306244439241087202b210dc09b23f600fc094908f04e2051401f808b0026086a138c0310272066425284c100da0abc2ec801e813703ac138809b1c560f3482c4271827241ac09c83c51ca103ae0a2905f04e238f41df83c3208641c40948031029a054c7ac8f1b09820124075821b843642fa138d05f028a09c483883bb208600fcb2480d11db909c609c908c84871094220422f82da057210ad04f20d60efc7284207820a089a0f7d061079a38b20ebc13905ad05c60c48170833f41741df8e3a82f33e747ca84511d3505ce02481aa82e3066425b811082d741941de9048826717d40ae40bb8176418481983cb1c5902ee05d83bd078a3882090c2ff0241044629c808d862e023205dce3f077e4112058cf4307763d5203ac0750fd60f3423a401787c6005a02acf4907763d0200dc01b174602ec00d908f0162014c9388139054206b498e815d0bee08042cf88b30e5a0b0c02a879b0f1e07bc0bc95b480ab05cc02a830d0e52385a05dc27d0162006c09c80bb25d201045d182a1014e4c7205dc27f0163006c099813900da1a7c05d80b1011e13a4a4c82a1211e00249e940b180361a7c05d813902220a8403080b10b5a53640d54111816214440cd813300da05c205dcba3003502c634f801b027206340cb816b29320a8442a84a70161006e00d80ba81cb0f0479f404d83560c7c2d7401b81ca013434f819b026604e400d82290222067c94a95fa833f01b4114808f208e051403681d6822301b409c8133009a1a7c072801b045201ac0889131208d0446026869f01ca04e400d88890451006e026869f01ca04e4036813303361a540a28183033e006c15082070a2245dc088931103da10dc85095bc840f01340a2869f01ca) (ReplayFast.packedGroup 6 0xf2c7a1410780b604140ac80bb011e002c045801304aa5694213811109c204d4083821b025d04d684785ad04f1041e376810500b60e8c8ea80bb011e056427a849f04aa00e4ad29649086a041c090c0cd1dbd041e346816a81f3041408340e3886606e40d5833f026a0752008c0e302ea1444036805b098212dc05e8011008a066c06780fb01f20aac0728a2a81f3416c7888f4b028e0802022d24108720112008c0e300da05d4288805b098212dc073803f011600440e0819b04e1038e0ba851100da016c0cc84c1096e228c022405b81c605d42888129033204e40468121026e070cb37805b0176027c0459649002203e40ab94a8826f054c0718019026e06d2090c15301c604e40ba8511262204820a9c0e302720dc4178870302ea09d40a9816682d33c2c1de8f1c82af06e406a8427242d03960c38af481c708a407181750a220a84072809f2c91039611480e5019a05a41de8ece81cb033475f409b829e0392030c16d0542055c0ba8511031207c40ac81fd080220ec0b394d900c20394b3780ab09a6106c3fb86ff013505b60ba8275017a07c41558a2a82d33b2476383c71d79055e0ba815729b2017c0238019022608a423380cd1d8d055e0ba8871003245920a9c6f3013504ee05e81c90029030690d920f0181047602a921a8227011c155816682170e8400c82650d32011c0bc83bb0fa103f6379859d01a6052c97c40c9ac2214a2015c7dd005605ba05ac389057245f2056c1330153119c023409997be0b9c0ba8a688113099c136823480e70cd41db406981fe089a023c04702ea007413a8a79048a294c1b08072808f01a400c8175008e082c19c836f06ae04f4381844502ce13647b3404795ea0d3c17380690032041411380bd04761b049e88187008d020e366833102d101ce1258a4080d305d45158069030e01ca034c083030606040ba80688107020c0c18b22810701cc1a78175010601cc04784548107435c1738a2a80e7060457a406982ce2bd4515804785ce0f441968b22805f04e406680b91b6d008624780198192073c01781290332023400c80fd019205d40b6801d00420fe4023808f022605ec90b80bd23a2026470282ff087a02a2023c02f025200640648047008201a48ac8095071e015a034c0c901fa054c01781750042144403481290332044424e84e1027202ec35080ac808f00bc0ba80210a2203240b6812907f20664046801902a606e45ae8311067e565437280b500e60444041849d008e022434b8238811308e434d85db033901ce017801902ea06e419f9595016a0c44064816d03fd01a60948199011a05b40108175225a071c2cf84410932072a017c129011a0064064802102ea004c003806923fa01ac49f80730a221f7485f81c709be0eb4484802e80e7023c2fd4069803203f40648069002204a40b680730a66456c20293d30b4e165c2cf802f00ae52a4188825e805f001c0098129033204e40108175022642fc01786a880e7001c009801102520664046816d004205d408892170106144485f84e9093a528c03981b303a206740444069800e00440948199011a006407e817502da01a4085869b108a047404194a1237d042e0038013025206640468019019205b401081750216044490b80830a2242fc270849d237e06cc17d8088823b001c0099217217d042e00880690252066400c80c902da0084085835b05b1042e202859f0b4e14cc03490d902ea1c0427a851105b20c44a54811300ad02b617d800f023900660948199011a042c07e80c902ea05b400e8887015a05fc1fc81f70022006404a91bf0a7204ec0ab8e0505fd04ee271813a821756cc00480c902da05d40cc81290216069c8f684e306b607fc08841a7834e56cc07e80c902ea05b400e8157082a05d40fb82fe8217069cad980fd019205d40b6801d004214441c18157082a042a0d3d5b3001203f4064816d033204a40d384cd0e060d6c12f81ff0d7604420d3c129033205d40b6801d09c213bc0ab8111080a456c2d3859f0c421c041ad82bd0479054e0b6802103d202340cc8fc502a503f60d38697025205d401080c902da03f4ad283f90ee6015a07ec0c902ea008443880fd038a03e40dc40fd825205d401080fc834f04a40648175004221c4083c23700c603f692294d902fd032607e95f7037a05d40b6801d0192061c12282e715920cb449881bf072a023c0b340c981fa57dc0de8aff15ea05b4579802102ea007413f810506860e940318065000e004c064807d0172116444390a101ea00cc04e828915ee068c16581070d96069c3038ec310a607aa144c113011e130c56681670d9a0aac765427f819200840ba816d003a01f405c827e81fb0ce40c0836f063606dc0e6804106e20324010817502da007403e80b902da00840ba8db72b4a079c03b85b71dbe3b341de8ec4819300840ba816d003a01f406680c9030206dc0e68371008237d403b803303ce0e8a064c175019a05b400e95f7114a03f40de8537065a0d3c1ca80c9011e1f6a0b2c08f02c909fe09c8db684fb477404b923084c702f41318695012e05d40dc831505fe13540d5802111564592131c175035603d40dc831516ba0bfc04b812b0fba565499880b51dd638140f7c36d0a6d03f617388a480df01c488c806f05a1039e07381ee818b031407e42478e0617e437f835b2411)))) (q (q (ReplayFast.packedGroup 6 0x7840ed8013028a007c377806529b200b47e18f851eee3f2c35c8e6c805b051c06c8e58803f0e8c0a381691e21004e00c803b248a01dc009805b0352023c08a82f704aa041c055848e802f05140078011000e000c0008017007601dc0ee814f0745005e00f8000801f000c000800f002e079c00fc01f0296053c780401f895a3e4a00bc0110032000c0ba81e7002d003e0018175001e079c0088019002f0dc42f1400f800605d40f3800f03ca00ec00880772c92077c00c800700020dc400b814f1f423eb47c28eab1eee598c126824f17f9005e7c980cd1d750046003800303fa05d4008801d01fe20ec21f8227007211bc030800903be592491382a9052a03e43c94011800605d40038001002e051c0a7801f03ce00b40329247002100b6103805a803f3c0c8099021248a0eec0328154802f0a0c140806503ce491c7c9814b1e0100467858f17078e3c72003c1750022000c003803f07ae022cb248063002e079c016801f1f8a01a492a402d800600fc909808a803f007c7eb8f111fe63b34834802d20c1007e00f83c11db23c5c7fe90811bf600b602a9284803f422c76f90011fb63c74a1085ef2121005e001803f0116018c0088017011e0cbc0f54017802e000c01f808b00c659241eb8011000e000494d91fb0a2204ec252801f0c76046c01680d11d1d00b60a59019204e04747f3401f80863c5c03f9080802f3f1400380ff044e0f9a008c00320c60784260800720c6023c001817507ae0044089804708ce416a008c175000607941eb800723f60044ab6902080230004100841707823c440a59018800f000c9fd8019007e05d48fd83d70066099c0248165003a4a8c89f83990022005c13482e28007000c09480070b2a007c019885b02fd00862018230803f000c0ba801f025206640368021017600b403591a72b661d7c02690be8043000c0ba801f003208c4099916b006e1984515401f800e16542d0800300320004002801f007a04cc112916b0bee0bcc10a8037029a38840be8e2d1c1a078c91c84d303220a9402c8e03006a03043cd85c50d66196200fc003000a001c2ca85a10002181c02580bb02fa17fc91c801f1ca1001e0018129003205d4036815d004202ec24783af225a023c0e38013000e109c85f404b879605340e9403d88fa38fa016c0190462100c71f8fc3018e3b7a010c003033205d40368033000a038c00e4005800211e40d840038006181c0678005005a38e41e38e210c0e033c0ba80210a2213ac728912d2426007a016c3cb079a40fc0a090830e1650dc8404021811e0eba002c0030c0e033c03685ff00420f2c1e6903f2106001426340218c0e033c2ff806d1c7239441e38e21000a007e3858e4e800b16542d08175097e4f7c3708511072e04041368429208d000e00080031c7238fc00280031c7e007c71c815d005a38b414b80031c7e057401e86931c9638e40108db6807b000c71f801f1c7205740168e2d007a49a413d403d800638fc356815c805b0e840898313011e454200fc0031c7e057471c806d003e0c4c716802d022613840d484391b49007e07f803c800b17dc2f885f50be638347258e2d04660a9422584d30181000e0368001000a41cc0018e6f1e2e1fac12b812520b6007c841802d0bee1e147fe402d824a204408981a9011e065406484f4803f01b412b812520b6172c0ba85f3044a044c0d4808f032a138421c960720c641ec0448e81010237ec10687b11496290c36590808007000408491fd2c6a05047fe84cb21060a9400f800300b1007e0848141210658d404791fd1ffa44e481f802d02ea00040a887eb00b20d543ee879b03c609ac3c784af1bf50016002801f015a042200fc175003e010e0548200807b126c0ac4021889e011a00fc0011cde11e40d74005879205d40eb8005003a3f1403a40058792075c0678175000200148bb83e7200201d4444932324e63b7c846833d089e08ac493831d0b450016067806d0352023c27584df0872418c84682ad1d0a3f6c8fe8005200216fc10680f0801305d413a400180023d5400c802102c200247ad801f02663d2a00fc0091eb600047aa802102c2101c00c8cf3007a377c1df800f1e8606648018811086245ac00f8e5d0bee010c7b1804b1e6a0684798403d82ea00247ad802100023d540f38f3902c200648b58f2f06e23d8c1b181ad02b500260008f55004205846798175033200247a583bd01c63d0a004c17500023d540108161080e33cc07586ef00ca01dc94a8f6329b2002401e81c71cba3cc412181191ebd00860008f551e5e00841f980dd1bbd008600080211ea900060008f4300be02442e580b11e960f0c6ef917d23f6023c7b2811303ce089479c870d1ecd02c6048805f000204947a1409180be00047a18f5b079a0f046ef8f4b23f60b3c7b2870b1ecd017e00081111e85000602f8001070e11641e480b12486377a02fc0df07ee000609780010d223d6a000c459032e3d6c1c38137080e062c0008ddf054200b40658e9304b23d8c2ef8738800304dc2038f5b0b7211640cb83e11e960004225844d1ec63a4c268805f012202dc79a821f0762462c96e413788b2065c06f83e1040a011c7a5844d2a1e3a4a06fc0df1bbd04be06d8e5c82230fb41f28ddf1eaa037e06f8f2e81d7377c1ec83cb1e860444075814908f23cba088c3d90066) (ReplayFast.packedGroup 6 0x7dc00883b71142042a024c03d02ee05d400e804708ce003400c86e51f6a23b412590a3149500f600b801902ea00f4024818b00a200f4082804b001a01243728887009e092c0c2404f8032062c0548fb4809700640068049002e00f40ba818b00fa012c02a8311062a01640d5804f003200f40c5817503ce536403294dd016a08a202cc6e5034604ac6f84055803205d406a80518346013e01d8010809b03540dc80410229012e01e800d0092012c1af82e10131012e00c818b01523e2a024c019002e0bb41738f8b007a062c054404384ba0bb40ba81c3042e211c8e940138c2a004a01ec41d05ce003400a8017069e035c536824b04761b0456e8ab305da51da01dc08f09d613b400c800d008e47f423382cd05da1b940958fb48073003400a8033007211bc0b84039803200de2598046806b0b9c49840138142004ca26401786be05d400b8097011e4c44089843d05fe00d40c3807d1f12379404f8220806b05d4258834f0069005e0078175002e0074851824b1475005e0008019020a0564007800d030e0b9c01b8c13069e00e40c5807d08fe2f5c0fb80f511820cac5ad90a30432006c00b8c0a80731c0c1be403785ce061c006832d0412061c0078175031601f41a7832d05ce0d7c86b88c101ea07dc17f840f17a5008e0008022804f0604013403181ee088c22d83c7060e068c78a400f8002003c011c1810032009a008c0e700460312007c299001a0044007818700620dd400a40318022003c0c382dd06960a640068019011e062c37a803109d60a34a8280370c0e183401188810e020314193832d06521af40f281e7051e2b7200bc01902ea11c41438deb1f16569400b81e700ca08a201bc0e722fa08a2007c01105ba0d2c37a8035011e0a640ba801d05ba0034851824b001d00d60ba800d003a05dc00a80330ace092c58390a32622292c3668a38805b03d419380d4802305d451282df001a19fc37a8011006a00b400a811b006e025c619899b26060d4c2b3843b10d621b45838bdb23660dcc028823f0f0e440c364833f03ee0c2c12d85230bca0a9c0dc80f50772017404e815f1062031c03d87590eb900de006802d002a046c37a8113041e0a9a016c6f5002200b201ac299002200c4381802d811e06fa008c4a505be0a64006801929fe02f400880312a0a00b43658f8f1f6a062ca22807d1f5237c41e081e71f7d00b60068afe802300340d28afe801b000400c810103060562002c0c30de1000600081a9000a00b41ab80010672066c1b740058de60012003c4a7005900160d48166800306a40fd81a9017a001c000800d271a21ac3c3818705ce0e5419380e10246058a000c007000a0064000800d030e0b9c7c5400d800e001400c801d0d1223a2003ca25000a011c00c81a9017a0034233846115e61a240fa8aa315fe0ccc07e8006801b06a405e80190de600040088703001a00d405c88a504de3b4a01ac1a927ae135432d822c801b1bcc00c80110cba146400640118336420a006c0470de606a43819263048e482435e81c3058e045c130821d000f025c0df4005835202f4379800515ea2bf413986610336066484191f720fd001649281a9017a1bcc018870323ee15ccaba8872800306a401c8511007200d4000818329ee1b5ca144001807200dc01a80190c2a00ec00080a70422185400c800500e20f840f64005814e149c443933101ea07e40d480bd031e066c0ed8085071e003409581ef1dd500060cd8035003200e401b8615007600047dc80d11d55000601c80350c2a00640bb86af000a00dc01d80470a4e00041c4827d009e001c8f18010800300e401a8615003205dc35780050542002c01a8019035200e401b8615007605dc35780050542149c00090bf0536098a000c00105361b94095813e800302140d480bd0992004c0518001012612d47028126800b06a4038882d256213c40f68005050a1f7201dc5270ebe56cc85f91dd2a5900d601b803b0336066401e841b03521fdc37f9129017a043401c81a9017a0bac021803520fd010e8ea866101c900f60d480bd2146081496988b30dfe24aa01dc199033600dc01c81a9017a53dc9e893bf05fe14c4ac993df0fba1d7c894921d2232551c09681b5214608140c986f306f641f201bc03b035204f417680390076149c0d4838323c604f415d852f238e221c01b8161087e56ec1f583ed03d900ee0cd803b02c2149c297843f273a0fac35885270a5e058421f83ed07d600e40d480bd000200f400280f52662050c176812b1c9e05347e7403d81e608c201dc199007200ec176819b03b24e7410286e50256420201dc01d007206a405e82ff03ee53d407a81430336000201cc0390352066c04b80fb000500e601c819b012e000a01cc1a9027a0adc15882bf007200ec05e8097033606643798232807706a42fa806e8073066c0cc80971746033a01bc1a90b0100d60c38272806705d4288402d8e0600b40188009028e059c08d80ed02862bbc9888083159500b63818175027a00b47a980e101b603446ee8e5b2a1e3a42016c175027a04e40004023809e080a010cab908ae0904579801fa1462a8a00bc48b0115004e0438085004500460a68000801f290c51d822f1495001e2398e2c800705d40018011001e001c0098fc310e20482009c0190041001e0078011000e000c0008145002e)) (q (ReplayFast.packedGroup 5 0x1404b808f000602f408b843b0061002e00293110086015c01e4005801606fc002818704a200d401b400580160014005800d037e00440078251006e21ec013400f801600340df8aff159a00b42a2895705ca003c13b4011801a06fc0058145030e00ec57f90a3159a2a8c4ab862b05ca003c014400da146002c00a800c801f004c201400d867e4f6400b8161027200cc00181b922b20042005c00f0682007c38d8101037e002c0128ab9001a02f4a7f845d15bd0036005802d0426062c005801f001e009455c800d0682006cb119470804b1fbc579400b807a007c00783410e36040422e8187037e007c007834100720944012800b29fe004e0c58166801b06fc007801f273a4f4431286c1008e004c024834f001a00e61288038801b0b9c9e886c104a21bd4583856900190126579802d0a8611dc56f82df0dea0d4c08f87a9160e03d4425851f0951004e9e886d5273a173c1a0871b124200640098322808f007c01e87fc801f007c38d8101028a2d749df800f2b2a586c0778875080a000200fc01f007a231c021401f808e2ae4120801e808f00b44638212802f03fc011400b802e002c02940138016004a022c00b0261010e0058572807b002c439403b8016475201cc00b15d900de0058b36805b002c57e402780162b6a000c0010a7100960058b16804700040ac401790fa005a002c00b15ea2bfc57e8af30cc215a41fd800508bd00668648056802f0b2c0e98f96802b002c3a74013820206ea008c08d04a5003e0ba9592801b011c590400b8026009c00580970049002e00b8023001e2b7c00b8023001a2bfc013800d001600540df80fd005a034a005c001003204140c58159002605d40df86cb0076011c008846700163e8c7da8c2110e2042a013c023002e00860ba8a248027000400c802702ea00e400e800d002e2bfc0828021002a003c56f8083006e2b3444380a726220bb40818013006500e600b8175144a003400b8021002a428c57f8083006f2a8c5668333262203f40df4031a6222b32010c08f002e05d40c58021006e07cc512801902ea005c006884115fe1b9457b8acd0a8a00c2010c021006f006400b800f04162b7a010c18b00da023c00b81f305da0974087833f03ee010c0108046802f05d400b8187055223a200bc017012e00f4012c07d0032025c047800d002a01b40c480450072012401b81751112009400c95fa809300640ba8887035654a4ad280c522c605ca022c001096e1304022403d802e023c006801502ea007401e90a3142a0bba01ed311002f000400b801902ea00f400e817701fe0564019803b008e119c7d1804905da09740198019067e) (q (ReplayFast.packedGroup 3 0x19c005808f000a0cdc00780a500060514372812b009a37c402b8139016604fa007c00f000600140a28067222237d41ab8359019a001c6db808f1155003e0018005020a019c0118df5218600ba001c003001b062c005c00b0009000e0028003011e001c0a28003011e03a400282f1033e1e040a2800500c6077c045803f02a5002e42c80068007051400280ed036e063409a90ab07220bdc001831900e6002c1328139013602fa005c1e5008a5872002c00b005a02bc0058af3001a0014008841f001e015c3f84011800a4c4405e800b005a003438d8acd0f3a2b7c007801904922ae2007c0790059003600a800b15fe) (ReplayFast.packedGroup 2 0x400180210002092c0ba801d21462872001c009000300140e68001000a003c3db80070316000c97180b88007000c09c829c8003001400780a5000605140058105067206dc0208453001a01b40008095002252a4047842d08561b940154011800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34881 : (runProg 6 (evenMask 217) (s34881,get4 s34881 0) p34881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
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
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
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
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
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
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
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
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h24 h60 h63 h64 h78 h79 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34881 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R Z7622 u64 64),(R u1 Z3 1)⟩,⟨Z1095,Z4667,Z1095,Z1095⟩,⟨(R u109 Z1905 109),Z5666,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),Z6803,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4074,(R Z7816 u64 64),(R u84 Z175 84)⟩,⟨Z1344,(R Z5013 u103 103),Z1344,Z1344⟩,⟨Z2051,Z5989,Z2051,Z2051⟩,⟨Z2841,(R Z7015 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z488,Z4327,Z488,Z488⟩,⟨(R u29 Z1468 29),(R (R Z5268 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2277 108),(R Z6316 u80 80),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7201 u64 64) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4491,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5490,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2469,Z6660,Z2469,Z2469⟩,⟨Z3422,(R Z7420 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R Z7711 u64 64),(R u65 Z32 65)⟩,⟨(R u24 Z1149 24),(R (R Z4924 u15 15) u79 79),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1950,Z5713,Z1950,Z1950⟩,⟨(R u113 Z2726 113),(R Z6847 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z281 78),Z4116,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1374,(R (R Z5210 u15 15) u79 79),Z1374,Z1374⟩,⟨(R u109 Z2128 109),Z6068,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2878,(R Z7076 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R Z534 u15 15),Z4363,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1495 93),(R (R (R Z5288 u15 15) u79 79) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2305 45),Z6388,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3158,(R Z7286 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z906 u20 20),Z4534,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1765,Z5530,Z1765,Z1765⟩,⟨(R u113 Z2512 113),Z6723,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3505,(R (R Z7452 u64 64) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,Z7754,(R u65 Z66 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z4958 u103 103),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1972,(R Z5761 u103 103),Z1972,Z1972⟩,⟨Z2772,Z6874,Z2772,Z2772⟩⟩,⟨⟨(R u8 Z355 8),(R (R Z4212 u15 15) u79 79),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1401,(R (R Z5228 u15 15) u79 79),Z1401,Z1401⟩,⟨(R u108 Z2177 108),Z6148,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2946,Z7132,Z2946,Z2946⟩⟩,⟨⟨(R Z563 u79 79),Z4408,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1533 93),Z5426,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2332 45),Z6504,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7357,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z962,Z4574,Z962,Z962⟩,⟨Z1824,(R Z5562 u103 103),Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z6753,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3614,(R Z7477 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R Z7786 u64 64),(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),Z4980,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2034 8),Z5809,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u63 Z2795 63),(R Z6935 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4235 u15 15) u79 79),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1425,(R (R Z5248 u15 15) u79 79),Z1425,Z1425⟩,⟨(R u108 Z2218 108),Z6244,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2993 u124 124),Z7165,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4440 u103 103),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u24 Z1620 24),Z5459,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u45 Z2384 45),(R Z6565 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3328,Z7393,Z3328,Z3328⟩⟩,⟨⟨(R u84 Z1029 84),Z4616,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u108 Z1853 108),(R Z5609 u103 103),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2577 49),(R Z6779 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3656,(R Z7565 u64 64),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R Z7631 u64 64),(R u65 Z20 65)⟩,⟨(R u24 Z1108 24),Z4686,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1930,Z5675,Z1930,Z1930⟩,⟨(R u60 Z2645 60),Z6813,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u84 Z187 84),Z4080,(R Z7839 u64 64),(R u84 Z187 84)⟩,⟨Z1349,Z5024,Z1349,Z1349⟩,⟨Z2073,Z6000,Z2073,Z2073⟩,⟨(R u24 Z2850 24),Z7034,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u78 Z497 78),Z4334,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u29 Z1475 29),(R (R Z5272 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 Z2286 108),(R Z6336 u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R Z3051 u127 127),Z7254,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u8 Z795 8),Z4506,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1723,Z5501,Z1723,Z1723⟩,⟨(R u108 Z2478 108),Z6676,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3437,(R Z7435 u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,Z7733,(R u1 Z37 1)⟩,⟨Z1161,(R (R Z4928 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1956,Z5719,Z1956,Z1956⟩,⟨Z2748,Z6853,Z2748,Z2748⟩⟩,⟨⟨Z292,(R (R Z4198 u15 15) u79 79),Z292,Z292⟩,⟨Z1383,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1383,Z1383⟩,⟨Z2153,Z6088,Z2153,Z2153⟩,⟨(R Z2888 u88 88),(R Z7080 u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z538 u15 15),Z4374,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u29 Z1501 29),(R (R Z5294 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),Z6408,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7302 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z921 84),Z4539,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1791,Z5536,Z1791,Z1791⟩,⟨(R u113 Z2516 113),Z6734,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3563,(R Z7458 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R Z7762 u64 64),(R u65 Z70 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4962,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1976,Z5784,Z1976,Z1976⟩,⟨Z2776,Z6878,Z2776,Z2776⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z4218 u15 15) u79 79),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1408,(R (R Z5233 u15 15) u79 79),Z1408,Z1408⟩,⟨Z2187,Z6180,Z2187,Z2187⟩,⟨(R u60 Z2957 60),Z7139,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z567,Z4422,Z567,Z567⟩,⟨Z1553,Z5434,Z1553,Z1553⟩,⟨(R u109 Z2356 109),Z6524,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3306,Z7365,Z3306,Z3306⟩⟩,⟨⟨(R u84 Z970 84),Z4584,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1831,Z5577,Z1831,Z1831⟩,⟨(R u113 Z2550 113),Z6760,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3619,(R Z7484 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R Z7795 u64 64),(R u65 Z126 65)⟩,⟨Z1304,Z4989,Z1304,Z1304⟩,⟨Z2038,Z5845,Z2038,Z2038⟩,⟨(R u63 Z2804 63),(R Z6943 u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4240 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1434 u20 20),(R (R Z5252 u15 15) u79 79),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u108 Z2222 108),Z6264,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2997,Z7170,Z2997,Z2997⟩⟩,⟨⟨Z599,Z4446,Z599,Z599⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5465 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6584,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3339,(R Z7401 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R Z4628 u103 103),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1857,(R Z5617 u103 103),Z1857,Z1857⟩,⟨(R u49 Z2588 49),(R Z6784 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3675,Z7589,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,Z7691,(R u65 Z24 65)⟩,⟨Z1140,Z4702,Z1140,Z1140⟩,⟨Z1940,(R Z5685 u103 103),Z1940,Z1940⟩,⟨(R u84 Z2667 84),Z6836,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z221 65),Z4088,Z7846,(R u65 Z221 65)⟩,⟨Z1356,(R Z5030 u103 103),Z1356,Z1356⟩,⟨(R (R Z2080 u72 72) u103 103),Z6020,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u24 Z2859 24),Z7066,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u78 Z503 78),Z4343,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1484 93),(R (R Z5278 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u108 Z2292 108) u124 124),(R (R Z6345 u64 64) u80 80),(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,⟨(R u60 Z3067 60),(R Z7264 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4518,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z5515,Z1736,Z1736⟩,⟨(R u49 Z2495 49),Z6696,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3491,(R Z7442 u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,Z7739,(R u1 Z42 1)⟩,⟨Z1193,(R (R Z4932 u15 15) u79 79),Z1193,Z1193⟩,⟨Z1962,(R Z5728 u103 103),Z1962,Z1962⟩,⟨Z2754,Z6858,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4202 u15 15) u79 79),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1389,(R (R Z5218 u15 15) u79 79),Z1389,Z1389⟩,⟨(R Z2159 u44 44),Z6108,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2892 u88 88),Z7099,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z547,Z4382,Z547,Z547⟩,⟨(R u29 Z1507 29),(R (R Z5301 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2320 109),Z6428,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3199,(R Z7319 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z926,Z4555,Z926,Z926⟩,⟨(R Z1813 u103 103),(R Z5543 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2521 113),Z6743,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3570,(R Z7463 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,Z7770,(R u1 Z91 1)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4970,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1996,Z5796,Z1996,Z1996⟩,⟨Z2781,(R Z6883 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R (R Z4223 u15 15) u79 79) u103 103),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1412,(R (R Z5238 u15 15) u79 79),Z1412,Z1412⟩,⟨Z2207,Z6200,Z2207,Z2207⟩,⟨Z2965,Z7147,Z2965,Z2965⟩⟩,⟨⟨Z573,Z4428,Z573,Z573⟩,⟨(R u29 Z1564 29),Z5441,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z6536,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7373,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z981,Z4596,Z981,Z981⟩,⟨(R Z1844 u44 44),Z5589,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2554 113),Z6766,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3635,(R (R Z7488 u64 64) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,Z7806,(R u65 Z130 65)⟩,⟨Z1323,Z4996,Z1323,Z1323⟩,⟨(R u8 Z2043 8),Z5956,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2820,Z6963,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z446 65),Z4314,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1444 84),(R (R Z5258 u15 15) u79 79),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2233,Z6288,Z2233,Z2233⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7177,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4451,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5473 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6600 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3357,(R Z7406 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R Z4643 u103 103),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u108 Z1861 108),Z5632,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2602 113),(R Z6790 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3684,Z7597,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R Z7704 u64 64),(R u65 Z28 65)⟩,⟨(R Z1144 u88 88),Z4715,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1946,Z5696,Z1946,Z1946⟩,⟨(R u49 Z2682 49),Z6842,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4103,(R Z7850 u64 64),(R u65 Z233 65)⟩,⟨Z1360,Z5049,Z1360,Z1360⟩,⟨(R u109 Z2110 109),Z6048,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2871,(R Z7071 u80 80),Z2871,Z2871⟩⟩,⟨⟨Z515,Z4354,Z515,Z515⟩,⟨(R u93 Z1489 93),(R (R Z5283 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),Z6364,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7278,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4523 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1760,(R Z5524 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2508 113),(R Z6712 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3498,(R Z7447 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,Z7744,(R u65 Z62 65)⟩,⟨(R Z1198 u88 88),Z4953,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1968,Z5748,Z1968,Z1968⟩,⟨Z2764,(R Z6862 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4207 u15 15) u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1393,(R (R Z5224 u15 15) u79 79),Z1393,Z1393⟩,⟨(R u108 Z2166 108),Z6128,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2928 113),Z7125,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z559 u79 79),Z4395,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5420,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6444,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3209,(R Z7352 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R Z957 u20 20),(R Z4560 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1818,Z5553,Z1818,Z1818⟩,⟨(R u49 Z2525 49),Z6748,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3585,(R (R Z7467 u64 64) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,Z7774,(R u1 Z102 1)⟩,⟨(R u29 Z1261 29),Z4974,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2030,Z5802,Z2030,Z2030⟩,⟨Z2785,(R Z6916 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u24 (R u8 Z367 8) 24),(R (R Z4228 u15 15) u79 79),(R u24 (R u8 Z367 8) 24),(R u24 (R u8 Z367 8) 24)⟩,⟨(R u60 Z1417 60),(R (R Z5242 u15 15) u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2212 u44 44),Z6228,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2989,(R Z7151 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z582,Z4434,Z582,Z582⟩,⟨(R u93 Z1581 93),Z5449,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6552,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3317,Z7386,Z3317,Z3317⟩⟩,⟨⟨(R u84 Z1019 84),Z4607,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 Z1849 108),Z5598,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2558 113),Z6774,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3644,Z7552,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z150,Z4064,Z7810,Z150⟩,⟨Z1333,(R Z5004 u103 103),Z1333,Z1333⟩,⟨Z2047,(R Z5972 u80 80),Z2047,Z2047⟩,⟨(R (R Z2837 u103 103) u127 127),Z7001,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z480 u14 14),Z4320,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1451,(R (R Z5262 u15 15) u79 79),Z1451,Z1451⟩,⟨(R u108 Z2270 108),(R Z6308 u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u63 Z3018 63),(R Z7194 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4464,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5479,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6620,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3395,(R Z7412 u80 80),Z3395,Z3395⟩⟩,⟨⟨(R u93 Z1076 93),Z4655,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1867,(R Z5655 u103 103),Z1867,Z1867⟩,⟨(R u113 Z2612 113),Z6797,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3708,Z7608,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3718,Z7625,(R u1 Z9 1)⟩,⟨(R u24 Z1096 24),Z4668,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z1906 109),Z5668,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),(R Z6805 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z176,Z4076,(R Z7817 u64 64),Z176⟩,⟨Z1345,Z5017,Z1345,Z1345⟩,⟨Z2067,Z5992,Z2067,Z2067⟩,⟨(R u24 Z2844 24),Z7022,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u78 Z491 78),Z4330,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1469 29),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2279 108),(R Z6320 u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7247 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4492,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5492,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u108 Z2472 108),Z6664,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3424,(R Z7421 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7722 u64 64),(R u65 Z34 65)⟩,⟨(R u24 Z1154 24),(R (R Z4925 u15 15) u79 79),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1951,Z5715,Z1951,Z1951⟩,⟨Z2731,Z6848,Z2731,Z2731⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4194 u15 15) u79 79),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1377,(R (R Z5211 u15 15) u79 79),Z1377,Z1377⟩,⟨Z2133,Z6072,Z2133,Z2133⟩,⟨Z2880,(R Z7077 u80 80),Z2880,Z2880⟩⟩,⟨⟨(R Z535 u15 15),Z4364,(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R u93 Z1497 93),(R (R (R Z5290 u15 15) u79 79) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),Z6392,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7292 u64 64),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4535,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1770,Z5532,Z1770,Z1770⟩,⟨(R u113 Z2513 113),Z6726,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3506,(R Z7453 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,Z7757,(R u65 Z67 65)⟩,⟨(R u24 Z1205 24),Z4959,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1973,(R Z5764 u103 103),Z1973,Z1973⟩,⟨Z2773,Z6875,Z2773,Z2773⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4214 u15 15) u79 79),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1404,(R (R Z5229 u15 15) u79 79),Z1404,Z1404⟩,⟨(R u108 Z2178 108),Z6152,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u60 Z2947 60),Z7134,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z564 u79 79),Z4414,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5427,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2334 45),Z6512,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7361 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u84 Z967 84),Z4575,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1825,Z5567,Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z6755,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3615,(R (R Z7478 u64 64) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,Z7789,(R u65 Z117 65)⟩,⟨(R u93 Z1292 93),Z4982,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2035,(R Z5824 u103 103),Z2035,Z2035⟩,⟨(R u63 Z2796 63),(R Z6936 u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u24 (R u8 Z373 8) 24),(R (R Z4236 u15 15) u79 79),(R u24 (R u8 Z373 8) 24),(R u24 (R u8 Z373 8) 24)⟩,⟨(R u60 Z1426 60),(R (R Z5249 u15 15) u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2219 108),Z6252,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2994 u124 124),(R Z7166 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z591 u44 44),Z4442,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u24 Z1623 24),Z5460,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6568 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3331,(R Z7394 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4623 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1854,Z5610,Z1854,Z1854⟩,⟨(R u49 Z2578 49),(R Z6780 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3671,(R Z7566 u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R Z7632 u64 64),(R u65 Z21 65)⟩,⟨(R u24 Z1111 24),Z4687,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1931,Z5678,Z1931,Z1931⟩,⟨(R Z2651 u20 20),Z6815,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z189 u72 72),Z4083,(R Z7841 u64 64),(R Z189 u72 72)⟩,⟨Z1353,Z5025,Z1353,Z1353⟩,⟨(R Z2077 u103 103),Z6008,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2852,(R Z7035 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z498 78),Z4336,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u29 Z1477 29),(R (R Z5273 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u108 Z2289 108) u124 124),(R Z6340 u80 80),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨(R u60 Z3054 60),(R Z7256 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z796,Z4508,Z796,Z796⟩,⟨Z1733,Z5504,Z1733,Z1733⟩,⟨(R Z2485 u80 80),Z6680,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3439,(R Z7436 u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,Z7735,(R u1 Z38 1)⟩,⟨Z1167,(R (R (R Z4929 u15 15) u79 79) u103 103),Z1167,Z1167⟩,⟨Z1957,Z5720,Z1957,Z1957⟩,⟨Z2749,Z6854,Z2749,Z2749⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4199 u15 15) u79 79),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1384,(R (R Z5215 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2156,Z6092,Z2156,Z2156⟩,⟨(R Z2889 u88 88),(R (R Z7081 u64 64) u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z541,Z4375,Z541,Z541⟩,⟨(R u29 Z1502 29),(R (R Z5296 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),Z6412,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3183 u61 61),(R Z7304 u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u84 Z922 84),Z4546,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1800,Z5537,Z1800,Z1800⟩,⟨(R u113 Z2517 113),Z6737,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3564,(R Z7459 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R Z7765 u64 64),(R u65 Z71 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4964,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1983,(R Z5790 u103 103),Z1983,Z1983⟩,⟨Z2777,(R Z6880 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4219 u15 15) u79 79),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1409,(R (R Z5235 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2189,Z6184,Z2189,Z2189⟩,⟨(R u60 Z2958 60),Z7142,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z568,Z4424,Z568,Z568⟩,⟨(R u29 Z1554 29),Z5436,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z6528,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3310,(R Z7369 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u84 Z972 84),(R Z4591 u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1834,Z5579,Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z6761,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3620,(R (R Z7485 u64 64) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R Z7796 u64 64),(R u65 Z127 65)⟩,⟨Z1307,Z4991,Z1307,Z1307⟩,⟨(R u8 Z2039 8),Z5853,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u63 Z2807 63),(R Z6944 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4246 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1440,(R (R Z5253 u15 15) u79 79),Z1440,Z1440⟩,⟨(R u108 Z2223 108),Z6272,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2998 u124 124),(R Z7171 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u108 Z600 108),Z4447,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1654 u88 88),Z5466,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2409 109),Z6588,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3341,(R Z7402 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z4631 u103 103),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u108 Z1858 108),Z5619,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2589 49),(R Z6785 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3677,Z7592,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R Z7696 u64 64),(R u65 Z25 65)⟩,⟨Z1141,Z4703,Z1141,Z1141⟩,⟨Z1942,Z5691,Z1942,Z1942⟩,⟨(R u84 Z2670 84),(R Z6838 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4091 u103 103),(R Z7847 u64 64),(R u65 Z226 65)⟩,⟨Z1357,(R Z5032 u103 103),Z1357,Z1357⟩,⟨(R (R Z2081 u72 72) u103 103),Z6024,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2867,(R Z7067 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z504 78),Z4344,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1485 93),(R (R Z5279 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u108 Z2293 108) u124 124),(R (R Z6348 u64 64) u80 80),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7267,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4519,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,Z5516,Z1737,Z1737⟩,⟨(R u49 Z2505 49),(R Z6700 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3493,(R (R Z7443 u64 64) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,(R Z7740 u64 64),(R u1 Z43 1)⟩,⟨(R Z1195 u88 88),(R (R Z4933 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1963,Z5736,Z1963,Z1963⟩,⟨Z2757,Z6859,Z2757,Z2757⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4203 u15 15) u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1390,(R (R Z5220 u15 15) u79 79),Z1390,Z1390⟩,⟨(R Z2160 u44 44),(R Z6112 u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u49 Z2895 49),Z7105,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z548,Z4384,Z548,Z548⟩,⟨(R u29 Z1509 29),(R (R Z5303 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),Z6432,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3205,Z7323,Z3205,Z3205⟩⟩,⟨⟨Z927,Z4556,Z927,Z927⟩,⟨(R Z1814 u103 103),Z5546,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2522,Z6745,Z2522,Z2522⟩,⟨Z3572,(R Z7464 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,Z7771,(R u1 Z92 1)⟩,⟨(R u24 (R Z1223 u20 20) 24),(R Z4971 u103 103),(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z1998,Z5797,Z1998,Z1998⟩,⟨Z2782,(R Z6886 u80 80),Z2782,Z2782⟩⟩,⟨⟨(R u8 Z364 8),(R (R (R Z4224 u15 15) u79 79) u103 103),(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1413,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1413,Z1413⟩,⟨Z2209,Z6212,Z2209,Z2209⟩,⟨Z2978,Z7148,Z2978,Z2978⟩⟩,⟨⟨Z576,Z4430,Z576,Z576⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5444,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2361 109),Z6537,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3314 u127 127),Z7375,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z988,Z4599,Z988,Z988⟩,⟨Z1845,Z5591,Z1845,Z1845⟩,⟨(R u113 Z2555 113),Z6768,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3639,(R Z7530 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4054 u15 15) u79 79),(R Z7807 u64 64),Z139⟩,⟨Z1327,Z4997,Z1327,Z1327⟩,⟨Z2044,Z5960,Z2044,Z2044⟩,⟨(R (R Z2834 u103 103) u127 127),Z6984,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z455 u77 77),Z4315,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1445,(R (R Z5259 u15 15) u79 79),Z1445,Z1445⟩,⟨Z2235,(R Z6292 u64 64),Z2235,Z2235⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7183,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4454,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5474,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2457 u44 44),Z6608,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3359,(R Z7408 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R Z4644 u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u108 Z1862 108),Z5633,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2603 113),(R Z6791 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3689,(R Z7604 u64 64),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,Z7706,(R u65 Z29 65)⟩,⟨(R Z1145 u88 88),Z4716,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1947,Z5700,Z1947,Z1947⟩,⟨(R u113 Z2708 113),Z6843,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4107,(R Z7851 u64 64),(R Z244 u77 77)⟩,⟨Z1368,Z5052,Z1368,Z1368⟩,⟨(R u109 Z2115 109),Z6052,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2872,(R Z7072 u80 80),Z2872,Z2872⟩⟩,⟨⟨Z522,Z4355,Z522,Z522⟩,⟨(R u93 Z1490 93),(R (R (R Z5285 u15 15) u79 79) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z6368,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7281,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z883,Z4525,Z883,Z883⟩,⟨Z1761,Z5526,Z1761,Z1761⟩,⟨(R u113 Z2509 113),Z6713,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3500,(R Z7448 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,Z7745,(R u65 Z63 65)⟩,⟨(R Z1199 u88 88),Z4954,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1969,(R Z5753 u103 103),Z1969,Z1969⟩,⟨Z2768,Z6869,Z2768,Z2768⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4208 u15 15) u79 79),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1394,(R (R Z5225 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2171,Z6132,Z2171,Z2171⟩,⟨(R u113 Z2933 113),(R Z7127 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z560 u79 79),Z4403,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1530 93),Z5421,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2329,(R Z6448 u64 64),Z2329,Z2329⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7353,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z958 u20 20),Z4563,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1819,Z5554,Z1819,Z1819⟩,⟨(R u49 Z2526 49),(R Z6749 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3589,(R Z7474 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R Z7775 u64 64),(R u1 Z103 1)⟩,⟨(R u29 Z1266 29),Z4975,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2031,Z5803,Z2031,Z2031⟩,⟨Z2786,Z6930,Z2786,Z2786⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4231 u15 15) u79 79),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1419,(R (R Z5243 u15 15) u79 79),Z1419,Z1419⟩,⟨(R Z2213 u44 44),(R Z6232 u64 64),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2990,Z7158,Z2990,Z2990⟩⟩,⟨⟨(R Z587 u44 44),Z4435,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u93 Z1590 93),Z5452,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6556,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3318,(R Z7387 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u84 Z1023 84),Z4608,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1850,Z5601,Z1850,Z1850⟩,⟨Z2574,Z6776,Z2574,Z2574⟩,⟨Z3649,(R Z7556 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4070,(R Z7811 u64 64),(R u8 Z152 8)⟩,⟨Z1335,Z5007,Z1335,Z1335⟩,⟨(R u8 Z2048 8),Z5976,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7010,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z483,Z4322,Z483,Z483⟩,⟨(R u84 Z1453 84),(R (R Z5263 u15 15) u79 79),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u108 Z2272 108),(R Z6309 u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3041,(R Z7197 u80 80),Z3041,Z3041⟩⟩,⟨⟨(R u78 Z714 78),Z4470,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5483 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6624,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3399,(R Z7415 u80 80),Z3399,Z3399⟩⟩,⟨⟨(R u93 Z1077 93),Z4659,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1873 45),Z5658,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2613 113),Z6798,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3710,Z7609,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R Z7629 u64 64),(R u1 Z18 1)⟩,⟨(R u24 Z1106 24),Z4679,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z1920 u103 103),(R Z5672 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2626,Z6809,Z2626,Z2626⟩⟩,⟨⟨(R u84 Z177 84),Z4078,Z7835,(R u84 Z177 84)⟩,⟨Z1347,(R Z5021 u103 103),Z1347,Z1347⟩,⟨Z2068,Z5993,Z2068,Z2068⟩,⟨Z2846,(R Z7026 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z492 78),Z4331,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1471 29),(R (R Z5270 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 Z2281 108),(R Z6328 u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z3049 u124 124),Z7249,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4494,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5495,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u108 Z2473 108),Z6668,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3427,(R (R Z7422 u64 64) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z7725,Z35⟩,⟨(R u24 Z1155 24),(R (R Z4926 u15 15) u79 79),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1953,(R Z5717 u103 103),Z1953,Z1953⟩,⟨Z2734,Z6850,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4195 u15 15) u79 79),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1380,(R (R Z5212 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2136,Z6080,Z2136,Z2136⟩,⟨Z2883,(R Z7078 u80 80),Z2883,Z2883⟩⟩,⟨⟨Z536,Z4370,Z536,Z536⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5292 u15 15) u79 79),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6396,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7296 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z908,Z4536,Z908,Z908⟩,⟨Z1788,Z5533,Z1788,Z1788⟩,⟨(R u113 Z2514 113),(R Z6730 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3545,(R Z7455 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R Z7758 u64 64),(R u65 Z68 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4960,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1974,(R Z5766 u103 103),Z1974,Z1974⟩,⟨Z2774,Z6876,Z2774,Z2774⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4215 u15 15) u79 79),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1406,(R (R Z5230 u15 15) u79 79),Z1406,Z1406⟩,⟨Z2180,(R Z6168 u64 64),Z2180,Z2180⟩,⟨(R u60 Z2949 60),(R Z7136 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z565,Z4415,Z565,Z565⟩,⟨(R u93 Z1535 93),Z5432,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2335 45),Z6516,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3304,Z7362,Z3304,Z3304⟩⟩,⟨⟨(R u84 Z968 84),Z4576,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1828,Z5570,Z1828,Z1828⟩,⟨(R u49 Z2532 49),Z6756,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3616,(R Z7481 u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R Z7790 u64 64),(R u65 Z118 65)⟩,⟨(R u93 Z1293 93),Z4984,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2036,(R Z5830 u103 103),Z2036,Z2036⟩,⟨(R u63 Z2801 63),(R Z6938 u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u8 Z375 8),(R (R Z4238 u15 15) u79 79),(R u8 Z375 8),(R u8 Z375 8)⟩,⟨(R u60 Z1429 60),(R (R (R Z5250 u15 15) u79 79) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u108 Z2220 108),Z6256,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z2995 u124 124),Z7168,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z593,Z4443,Z593,Z593⟩,⟨(R Z1629 u64 64),Z5462,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u45 Z2393 45),Z6572,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3333,(R Z7396 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4624 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u108 Z1855 108),Z5612,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2579 49),(R Z6782 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3672,Z7580,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,Z7688,(R u65 Z22 65)⟩,⟨Z1114,Z4688,Z1114,Z1114⟩,⟨Z1936,(R Z5681 u103 103),Z1936,Z1936⟩,⟨(R u84 Z2661 84),(R Z6817 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z194,Z4084,(R Z7842 u64 64),Z194⟩,⟨Z1354,Z5027,Z1354,Z1354⟩,⟨(R (R Z2078 u72 72) u103 103),Z6012,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u24 Z2853 24),Z7045,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z501,(R Z4339 u103 103),Z501,Z501⟩,⟨(R u29 Z1478 29),(R (R Z5275 u15 15) u79 79),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u108 Z2290 108),(R Z6341 u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u60 Z3056 60),Z7257,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u8 Z797 8),Z4514,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1734,Z5511,Z1734,Z1734⟩,⟨(R u49 Z2490 49),(R Z6688 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,(R Z7439 u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,Z7736,(R u1 Z39 1)⟩,⟨Z1186,(R (R Z4930 u15 15) u79 79),Z1186,Z1186⟩,⟨Z1960,(R Z5725 u103 103),Z1960,Z1960⟩,⟨Z2750,(R Z6855 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4200 u15 15) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1385,(R (R Z5216 u15 15) u79 79),Z1385,Z1385⟩,⟨(R Z2157 u44 44),Z6096,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2890 u88 88),Z7087,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z542,Z4376,Z542,Z542⟩,⟨(R u29 Z1504 29),(R (R Z5298 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2316 109),Z6416,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3195,(R Z7305 u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u84 Z923 84),Z4548,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1811,Z5538,Z1811,Z1811⟩,⟨(R u113 Z2518 113),Z6738,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3566,(R (R Z7460 u64 64) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3860,(R Z7767 u64 64),Z88⟩,⟨(R u24 Z1216 24),Z4968,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1984,(R Z5792 u103 103),Z1984,Z1984⟩,⟨Z2778,Z6881,Z2778,Z2778⟩⟩,⟨⟨(R u24 (R u8 Z361 8) 24),(R (R Z4220 u15 15) u79 79),(R u24 (R u8 Z361 8) 24),(R u24 (R u8 Z361 8) 24)⟩,⟨Z1410,(R (R Z5236 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2203,Z6192,Z2203,Z2203⟩,⟨(R u60 Z2959 60),(R Z7144 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z570,Z4426,Z570,Z570⟩,⟨(R u29 Z1555 29),Z5437,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),(R Z6532 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7371,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z979,(R Z4592 u103 103),Z979,Z979⟩,⟨Z1837,Z5587,Z1837,Z1837⟩,⟨(R u113 Z2552 113),(R Z6763 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3632,(R Z7486 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,Z7803,(R u65 Z128 65)⟩,⟨Z1321,Z4992,Z1321,Z1321⟩,⟨(R u8 Z2040 8),Z5864,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2810,(R (R Z6945 u64 64) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4247 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1441 84),(R (R Z5254 u15 15) u79 79),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u108 Z2224 108),Z6280,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2999,(R Z7172 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u108 Z601 108),Z4448,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1655 u80 80),Z5469,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z6592,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨Z3351,(R Z7403 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R Z4635 u103 103),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u108 Z1859 108),Z5620,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2590 49),(R Z6787 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3680,Z7593,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,Z7697,(R u65 Z26 65)⟩,⟨(R Z1142 u88 88),Z4704,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z5693,Z1943,Z1943⟩,⟨(R u84 Z2673 84),Z6839,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z227 65),Z4095,(R Z7848 u64 64),(R u65 Z227 65)⟩,⟨Z1358,(R Z5034 u103 103),Z1358,Z1358⟩,⟨(R Z2082 u72 72),(R Z6028 u64 64),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2868,(R Z7068 u80 80),Z2868,Z2868⟩⟩,⟨⟨Z509,Z4350,Z509,Z509⟩,⟨(R u93 Z1486 93),(R (R Z5280 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u108 Z2294 108) u124 124),Z6352,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7269,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4520,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,Z5521,Z1749,Z1749⟩,⟨(R u113 Z2506 113),Z6704,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,(R Z7444 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,Z7742,(R u1 Z44 1)⟩,⟨(R Z1196 u88 88),(R (R Z4935 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1966,Z5743,Z1966,Z1966⟩,⟨Z2762,Z6860,Z2762,Z2762⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4204 u15 15) u79 79),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1391,(R (R Z5222 u15 15) u79 79),Z1391,Z1391⟩,⟨(R Z2162 u44 44),Z6116,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2921 113),(R Z7106 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,Z4386,Z554,Z554⟩,⟨(R u93 Z1527 93),(R (R Z5305 u15 15) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),Z6436,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3207,(R Z7331 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z934,(R Z4558 u103 103),Z934,Z934⟩,⟨Z1815,Z5547,Z1815,Z1815⟩,⟨(R u49 Z2523 49),Z6746,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3575,(R Z7465 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,Z7772,(R u1 Z100 1)⟩,⟨Z1254,Z4972,Z1254,Z1254⟩,⟨Z1999,Z5798,Z1999,Z1999⟩,⟨Z2783,Z6893,Z2783,Z2783⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4226 u15 15) u79 79),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1414,(R (R Z5240 u15 15) u79 79),Z1414,Z1414⟩,⟨(R Z2210 u44 44),Z6220,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2979,Z7149,Z2979,Z2979⟩⟩,⟨⟨Z577,Z4431,Z577,Z577⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5445,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6540,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7376 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z1017 84),Z4603,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z1846 108),Z5593,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2556 113),Z6770,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3641,Z7536,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4055 u15 15) u79 79),Z7808,Z141⟩,⟨Z1329,Z5002,Z1329,Z1329⟩,⟨(R u8 Z2045 8),Z5964,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2835 u127 127),Z6989,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z459,Z4316,Z459,Z459⟩,⟨(R u84 Z1447 84),(R (R (R Z5260 u15 15) u79 79) u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2241,(R Z6296 u80 80),Z2241,Z2241⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7187 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4462,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1659,Z5476,Z1659,Z1659⟩,⟨(R (R Z2458 u44 44) u64 64),Z6612,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3366,(R Z7409 u80 80),Z3366,Z3366⟩⟩,⟨⟨Z1042,Z4651,Z1042,Z1042⟩,⟨Z1863,Z5645,Z1863,Z1863⟩,⟨(R u113 Z2604 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3690,Z7606,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,Z7707,(R u65 Z30 65)⟩,⟨(R Z1147 u88 88),(R (R Z4922 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1948,Z5708,Z1948,Z1948⟩,⟨(R u113 Z2713 113),Z6845,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,Z4114,(R Z7852 u64 64),Z247⟩,⟨Z1369,(R (R Z5208 u15 15) u79 79),Z1369,Z1369⟩,⟨(R u109 Z2121 109),Z6060,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2874,(R Z7073 u80 80),Z2874,Z2874⟩⟩,⟨⟨Z528,Z4356,Z528,Z528⟩,⟨(R u93 Z1492 93),(R (R (R Z5286 u15 15) u79 79) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2302 45),Z6380,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7282 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z904 u20 20),Z4527,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1762,Z5527,Z1762,Z1762⟩,⟨(R u113 Z2510 113),(R Z6716 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3501,(R Z7449 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,Z7746,(R u65 Z64 65)⟩,⟨Z1200,Z4955,Z1200,Z1200⟩,⟨Z1970,Z5757,Z1970,Z1970⟩,⟨Z2769,Z6872,Z2769,Z2769⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4210 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1395,(R (R Z5226 u15 15) u79 79),Z1395,Z1395⟩,⟨(R u108 Z2175 108),Z6136,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2934 113),Z7128,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z561 u79 79),Z4404,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1531 93),(R Z5423 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2330 45),Z6496,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7354,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z959 u20 20),Z4564,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1821,(R Z5560 u103 103),Z1821,Z1821⟩,⟨(R u49 Z2528 49),Z6750,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3594,(R Z7475 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,Z7782,(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),Z4977,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,Z5805,Z2032,Z2032⟩,⟨Z2787,(R Z6931 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u24 (R u8 Z370 8) 24),(R (R Z4232 u15 15) u79 79),(R u24 (R u8 Z370 8) 24),(R u24 (R u8 Z370 8) 24)⟩,⟨(R u60 Z1420 60),(R (R Z5245 u15 15) u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2214 u44 44),(R Z6236 u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2991,Z7161,Z2991,Z2991⟩⟩,⟨⟨(R Z588 u44 44),Z4436,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5454,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2382,Z6560,Z2382,Z2382⟩,⟨Z3319,Z7390,Z3319,Z3319⟩⟩,⟨⟨(R u84 Z1024 84),Z4614,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1851,Z5603,Z1851,Z1851⟩,⟨Z2575,Z6777,Z2575,Z2575⟩,⟨Z3651,Z7559,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4071,Z7813,(R u8 Z159 8)⟩,⟨Z1336,Z5008,Z1336,Z1336⟩,⟨(R u8 Z2049 8),Z5980,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7011,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z484 u14 14),Z4324,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u84 Z1456 84),(R (R Z5264 u15 15) u79 79),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u108 Z2273 108),(R Z6312 u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3045,(R Z7199 u80 80),Z3045,Z3045⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4476,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5484 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u108 Z2466 108),(R Z6628 u64 64),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3413,(R Z7418 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u93 Z1082 93),Z4660,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1879 45),Z5659,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2614 113),Z6801,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3712,(R Z7611 u64 64),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3721,Z7630,(R u65 Z19 65)⟩,⟨(R u24 Z1107 24),Z4680,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1924,Z5674,Z1924,Z1924⟩,⟨Z2628,Z6810,Z2628,Z2628⟩⟩,⟨⟨(R u84 Z183 84),Z4079,(R Z7836 u64 64),(R u84 Z183 84)⟩,⟨Z1348,Z5022,Z1348,Z1348⟩,⟨Z2070,Z5996,Z2070,Z2070⟩,⟨(R u24 Z2847 24),Z7029,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u78 Z496 78),Z4332,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u29 Z1473 29),(R (R Z5271 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2283 108),(R Z6332 u80 80),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7252,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u8 Z794 8),Z4500,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1712,Z5499,Z1712,Z1712⟩,⟨Z2475,(R Z6672 u64 64),Z2475,Z2475⟩,⟨Z3434,(R Z7434 u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R Z7731 u64 64),(R u1 Z36 1)⟩,⟨(R u24 Z1158 24),(R (R Z4927 u15 15) u79 79),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1954,Z5718,Z1954,Z1954⟩,⟨Z2743,Z6851,Z2743,Z2743⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4196 u15 15) u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1382,(R (R Z5213 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2144,Z6084,Z2144,Z2144⟩,⟨Z2887,(R Z7079 u80 80),Z2887,Z2887⟩⟩,⟨⟨(R Z537 u15 15),Z4372,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1500,(R (R Z5293 u15 15) u79 79),Z1500,Z1500⟩,⟨(R u109 Z2313 109),(R Z6400 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7299 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z920 84),Z4538,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1789,(R Z5534 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2515 113),(R Z6733 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3547,(R Z7456 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,Z7761,(R u65 Z69 65)⟩,⟨(R u24 Z1210 24),Z4961,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1975,Z5772,Z1975,Z1975⟩,⟨Z2775,(R Z6877 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u8 Z358 8),(R (R Z4216 u15 15) u79 79),(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1407,(R (R Z5231 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2182,Z6172,Z2182,Z2182⟩,⟨Z2956,Z7137,Z2956,Z2956⟩⟩,⟨⟨Z566,Z4416,Z566,Z566⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5433,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2337 45),Z6520,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3305,Z7364,Z3305,Z3305⟩⟩,⟨⟨(R u84 Z969 84),Z4583,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1830,Z5573,Z1830,Z1830⟩,⟨(R u113 Z2549 113),Z6759,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3618,(R (R Z7482 u64 64) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R Z7793 u64 64),(R u65 Z125 65)⟩,⟨(R u93 Z1299 93),Z4986,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2037 8),Z5843,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2803,(R Z6941 u80 80),Z2803,Z2803⟩⟩,⟨⟨Z406,(R (R Z4239 u15 15) u79 79),Z406,Z406⟩,⟨(R u60 Z1432 60),(R (R Z5251 u15 15) u79 79),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u108 Z2221 108),Z6260,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R Z2996 u124 124),(R Z7169 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u108 Z595 108),Z4444,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1639,Z5464,Z1639,Z1639⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6580,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3335,(R Z7397 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4627 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1856,Z5613,Z1856,Z1856⟩,⟨(R u49 Z2587 49),(R Z6783 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3674,(R Z7587 u64 64),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,Z7689,(R u65 Z23 65)⟩,⟨Z1131,Z4695,Z1131,Z1131⟩,⟨Z1937,(R Z5682 u103 103),Z1937,Z1937⟩,⟨(R u84 Z2664 84),Z6831,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z218,Z4087,Z7844,Z218⟩,⟨Z1355,(R Z5029 u103 103),Z1355,Z1355⟩,⟨(R (R Z2079 u72 72) u103 103),Z6016,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u24 Z2856 24),(R Z7052 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4340 u103 103),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5277 u15 15) u79 79) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R u108 Z2291 108) u124 124),(R Z6344 u80 80),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨(R u60 Z3061 60),Z7260,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4516,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,(R Z5513 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2494 49),Z6692,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3489,(R Z7441 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,Z7738,(R u1 Z41 1)⟩,⟨Z1191,(R (R Z4931 u15 15) u79 79),Z1191,Z1191⟩,⟨Z1961,(R Z5727 u103 103),Z1961,Z1961⟩,⟨Z2752,Z6857,Z2752,Z2752⟩⟩,⟨⟨Z300,(R (R Z4201 u15 15) u79 79),Z300,Z300⟩,⟨Z1388,(R (R Z5217 u15 15) u79 79),Z1388,Z1388⟩,⟨(R Z2158 u44 44),(R Z6100 u64 64),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2891 u88 88),(R Z7094 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z546,Z4378,Z546,Z546⟩,⟨(R u29 Z1505 29),(R (R Z5299 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),Z6420,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3196,(R (R Z7306 u64 64) u80 80),Z3196,Z3196⟩⟩,⟨⟨(R u84 Z924 84),Z4554,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1812 u103 103),Z5540,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2519 113),Z6740,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3568,(R Z7462 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R Z7768 u64 64),(R u1 Z90 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4969,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1987,(R Z5794 u103 103),Z1987,Z1987⟩,⟨Z2780,(R Z6882 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u8 Z362 8),(R (R (R Z4222 u15 15) u79 79) u103 103),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1411,(R (R Z5237 u15 15) u79 79),Z1411,Z1411⟩,⟨Z2204,Z6196,Z2204,Z2204⟩,⟨(R u60 Z2962 60),Z7146,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z571,Z4427,Z571,Z571⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5438,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6533,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7372,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z980,Z4595,Z980,Z980⟩,⟨(R Z1840 u44 44),Z5588,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2553 113),(R Z6764 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3633,(R (R Z7487 u64 64) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,Z7804,(R u65 Z129 65)⟩,⟨Z1322,(R Z4994 u103 103),Z1322,Z1322⟩,⟨Z2041,Z5910,Z2041,Z2041⟩,⟨Z2817,Z6951,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4248 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1442,(R (R Z5256 u15 15) u79 79),Z1442,Z1442⟩,⟨(R u108 Z2225 108),Z6284,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7173 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z605,Z4450,Z605,Z605⟩,⟨(R (R Z1656 u80 80) u88 88),Z5471,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2435,Z6596,Z2435,Z2435⟩,⟨Z3352,(R Z7405 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u84 Z1039 84),(R Z4636 u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1860,(R Z5627 u103 103),Z1860,Z1860⟩,⟨(R u49 Z2591 49),(R Z6788 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3682,(R Z7596 u64 64),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,Z7699,(R u65 Z27 65)⟩,⟨(R Z1143 u88 88),Z4714,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1945,Z5694,Z1945,Z1945⟩,⟨(R Z2675 u124 124),Z6840,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4099,Z7849,(R u65 Z232 65)⟩,⟨Z1359,Z5047,Z1359,Z1359⟩,⟨(R u45 Z2084 45),(R Z6044 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2869,(R Z7069 u80 80),Z2869,Z2869⟩⟩,⟨⟨Z512,Z4351,Z512,Z512⟩,⟨(R u93 Z1488 93),(R (R Z5281 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z6360,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7271 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4522 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1759,Z5522,Z1759,Z1759⟩,⟨(R u113 Z2507 113),(R Z6708 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3496,(R Z7445 u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,Z7743,(R u1 Z45 1)⟩,⟨(R Z1197 u88 88),Z4952,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1967,Z5745,Z1967,Z1967⟩,⟨Z2763,Z6861,Z2763,Z2763⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4206 u15 15) u79 79),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1392,(R (R Z5223 u15 15) u79 79),Z1392,Z1392⟩,⟨(R u108 Z2164 108),Z6120,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2927 113),Z7120,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z558,(R Z4392 u103 103),Z558,Z558⟩,⟨(R u93 Z1528 93),(R (R Z5308 u15 15) u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2325 109),Z6440,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3208,Z7351,Z3208,Z3208⟩⟩,⟨⟨Z936,(R Z4559 u103 103),Z936,Z936⟩,⟨(R Z1817 u103 103),Z5552,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2524 49),(R Z6747 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3581,(R Z7466 u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,Z7773,(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),Z4973,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2001,Z5800,Z2001,Z2001⟩,⟨Z2784,Z6896,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4227 u15 15) u79 79),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1416,(R (R Z5241 u15 15) u79 79),Z1416,Z1416⟩,⟨(R Z2211 u44 44),Z6224,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2982,Z7150,Z2982,Z2982⟩⟩,⟨⟨Z579,Z4432,Z579,Z579⟩,⟨(R u93 Z1580 93),Z5448,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2363 109),Z6548,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3316 u124 124),Z7383,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u84 Z1018 84),Z4606,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1848,Z5596,Z1848,Z1848⟩,⟨(R u113 Z2557 113),Z6771,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3642,(R Z7538 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z4056 u15 15) u79 79),Z7809,(R u8 Z146 8)⟩,⟨Z1330,Z5003,Z1330,Z1330⟩,⟨(R u8 Z2046 8),Z5968,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2836 u103 103),Z6993,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z475,Z4318,Z475,Z475⟩,⟨(R u84 Z1450 84),(R (R Z5261 u15 15) u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u108 Z2269 108),(R Z6300 u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u60 Z3009 60),(R Z7191 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4463,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5477,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2459 u64 64),Z6616,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3368,(R (R Z7410 u64 64) u80 80),Z3368,Z3368⟩⟩,⟨⟨(R u93 Z1070 93),Z4652,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1864 108),Z5653,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2605 113),Z6793,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3707,Z7607,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3761,Z7708,(R u65 Z31 65)⟩,⟨Z1148,(R (R Z4923 u15 15) u79 79),Z1148,Z1148⟩,⟨Z1949,(R Z5709 u103 103),Z1949,Z1949⟩,⟨(R u113 Z2719 113),Z6846,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z263 8),Z4115,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1370,(R (R Z5209 u15 15) u79 79),Z1370,Z1370⟩,⟨(R u109 Z2122 109),Z6064,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2877,(R Z7074 u80 80),Z2877,Z2877⟩⟩,⟨⟨(R Z533 u15 15),Z4362,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1493 93),(R (R (R Z5287 u15 15) u79 79) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2303 45),Z6384,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7285,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z905 u20 20),Z4531,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1763,Z5528,Z1763,Z1763⟩,⟨(R u113 Z2511 113),Z6720,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3503,(R Z7451 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R Z7747 u64 64),(R u65 Z65 65)⟩,⟨(R u24 Z1203 24),Z4957,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1971,Z5759,Z1971,Z1971⟩,⟨Z2771,(R Z6873 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4211 u15 15) u79 79),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1396,(R (R (R Z5227 u15 15) u79 79) u103 103),Z1396,Z1396⟩,⟨(R u108 Z2176 108),Z6140,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2942,Z7129,Z2942,Z2942⟩⟩,⟨⟨Z562,Z4406,Z562,Z562⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5425,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2331 45),Z6500,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7356,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4568,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1822,(R Z5561 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2529 49),Z6751,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3613,(R Z7476 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,Z7785,(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),Z4979,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2033,Z5807,Z2033,Z2033⟩,⟨(R u63 Z2789 63),(R Z6932 u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u8 Z371 8),(R (R Z4234 u15 15) u79 79),(R u8 Z371 8),(R u8 Z371 8)⟩,⟨(R u60 Z1423 60),(R (R Z5247 u15 15) u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 Z2217 108),Z6240,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2992,(R Z7162 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R Z589 u44 44),(R Z4438 u103 103),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z6564,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3320,(R Z7391 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z1025 84),Z4615,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u108 Z1852 108),Z5606,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2576 49),(R Z6778 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3653,(R Z7563 u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4072,(R Z7814 u64 64),(R Z165 u20 20)⟩,⟨Z1343,Z5010,Z1343,Z1343⟩,⟨(R u8 Z2050 8),Z5988,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2840,Z7012,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z486 78),Z4326,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1462 u124 124),(R (R Z5266 u15 15) u79 79),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u108 Z2275 108),(R Z6313 u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7200 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4480,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5486 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u108 Z2467 108),Z6656,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3417,(R Z7419 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u93 Z1083 93),Z4666,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1886 45),Z5661,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2615 113),Z6802,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3713,Z7618,Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34881 ok34881)
