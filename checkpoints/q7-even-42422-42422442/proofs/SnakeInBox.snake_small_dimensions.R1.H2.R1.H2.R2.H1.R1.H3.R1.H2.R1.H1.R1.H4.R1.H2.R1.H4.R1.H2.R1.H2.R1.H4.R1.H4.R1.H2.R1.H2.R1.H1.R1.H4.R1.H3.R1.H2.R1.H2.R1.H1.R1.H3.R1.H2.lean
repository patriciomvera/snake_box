import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s40129 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 15570108464) (lf 57349)) (node (lf 828746454143238280) (lf 954868685058244672) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1614019) (lf 7822338316140471222316) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 127552476479496) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13356032135) (lf 3408225) (lf 8707908129171172032550) (lf 13356032135)) (node (lf 92919941079177) (lf 92368640999440) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 738675560167014408) (lf 59928551661581) (lf 59928551661581)) (node (lf 6912794663) (lf 8707502790911056789516) (lf 6912794663) (lf 6912794663))) (node (node (lf 7526974222789667537028) (lf 963849490866135056) (lf 1071971069114302544) (lf 7526974222789667537028)) (node (lf 1071952929991475342) (lf 7822194189957278826520) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1744981) (lf 891797948437413910) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 118756785979406) (lf 7986913395) (lf 7986913395))) (node (node (lf 83418980732527781374738436) (lf 98967322124340) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115288703145) (lf 954848888547246108) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287348809) (lf 1107993270875504708) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326211) (lf 90170020102166) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3375425) (lf 118760409858116) (lf 1204363)) (node (lf 846763051944411276) (lf 116561319460936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026937276495052932) (lf 8265006131814288850990) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892581) (lf 1044909887320358920) (lf 1892581) (lf 1892581))) (node (node (lf 92919001391241) (lf 3260781) (lf 114357799878704) (lf 92919001391241)) (node (lf 3154485291) (lf 7527055287578597376016) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 738675560435449868) (lf 130305886822541) (lf 130305886822541)) (node (lf 1621353597059760200) (lf 129751768203276) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 79174434898054) (lf 878297595049787416) (lf 79174434898054) (lf 79174434898054)) (node (lf 12148170899) (lf 7527136356769936703512) (lf 12148170899) (lf 12148170899)) (node (lf 134705007239381) (lf 15973179502) (lf 134705007239381) (lf 134705007239381)) (node (lf 1103514964915290292) (lf 8560172033800502018062) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822122132367603810436) (lf 878300894926897196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548467) (lf 810743601713020974) (lf 1548467) (lf 1548467)) (node (lf 123709622493337) (lf 1071975468972752984) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244301) (lf 9076536757075279380502) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 129756331606096) (lf 4630814725)) (node (lf 1400995) (lf 963886874261880899) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 918833285130944564) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 7969885227341442498568) (lf 1876069) (lf 1876069))) (node (node (lf 24740152582155) (lf 3375485) (lf 891820486949388356) (lf 24740152582155)) (node (lf 59926672416805) (lf 954842291477479440) (lf 59926672416805) (lf 59926672416805)) (node (lf 1504262754050588686) (lf 738675560569667598) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7315693645) (lf 7305739392490930634764) (lf 7315693645) (lf 7315693645))) (node (node (lf 10035389073414974177288) (lf 1008895936929988632) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93091568025196665124454420) (lf 92369446305820) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426915254355) (lf 828753601303609382) (lf 65426915254355) (lf 65426915254355)) (node (lf 16443580633) (lf 9076473705580984451092) (lf 16443580633) (lf 16443580633))) (node (node (lf 118207768879239) (lf 864786790463569966) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094074909) (lf 1008911880922333248) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 78074452492296) (lf 1728667) (lf 1728667)) (node (lf 3473693) (lf 7969885235038023893014) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 15972958318) (lf 4764803079)) (node (lf 6641602578041397330052) (lf 7895891089861657165840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874249) (lf 7896161332227578953792) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 9002983960264349253640) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743115) (lf 783715955024183312) (lf 8707800060372300988486) (lf 95117487743115)) (node (lf 26941189349415) (lf 7895909108658213191704) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085556881) (lf 747682760227078164) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040943791) (lf 972854493916626956) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 918823944650850332) (lf 10134659219) (lf 10134659219)) (node (lf 3825623063) (lf 7527055294175667142684) (lf 3825623063) (lf 3825623063)) (node (lf 119311441649815) (lf 130852286480432) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577847519) (lf 6789149498030877360148) (lf 16577847519) (lf 16577847519))) (node (node (lf 48932092846101) (lf 918833290969448500) (lf 48932092846101) (lf 48932092846101)) (node (lf 70922862567473) (lf 8264925065921484406828) (lf 70922862567473) (lf 70922862567473)) (node (lf 15101304989) (lf 6789077433839769534472) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 127554355527716) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548875) (lf 3522869) (lf 16509747248) (lf 548875)) (node (lf 972878684850667656) (lf 963875879145463872) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1613893) (lf 8265096202707324796972) (lf 1613893) (lf 1613893)) (node (lf 123709958062288) (lf 9127854088) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9739988966106397196292) (lf 3162467) (lf 936849882931986480) (lf 9739988966106397196292)) (node (lf 128104447402121) (lf 1008898685172187152) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939107644646129676) (lf 882790748243132424) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257831) (lf 82472767504396) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980976582788) (lf 1008895936393117712) (lf 1071975467160813656) (lf 7527046286980976582788)) (node (lf 26941189365777) (lf 7084333434206809341976) (lf 26941189365777) (lf 26941189365777)) (node (lf 48933972254741) (lf 1071941933532561430) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 135249460641806) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235091) (lf 11275624520) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622761) (lf 7896125283639350624284) (lf 12416622761) (lf 12416622761)) (node (lf 53332287332377) (lf 1062958374113345606) (lf 53332287332377) (lf 53332287332377)) (node (lf 3514795) (lf 107762206408726) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3522881) (lf 134153572876356) (lf 1597587)) (node (lf 8117414155484147122316) (lf 123151745351747) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4899528711) (lf 1008901980485648430) (lf 4899528711) (lf 4899528711)) (node (lf 1876131) (lf 7674674271766769500168) (lf 1876131) (lf 1876131))) (node (node (lf 756688309476966532) (lf 3285391) (lf 8560172056890246201400) (lf 756688309476966532)) (node (lf 15772000427) (lf 7084360451406527102992) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132620) (lf 882790748511567884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257833) (lf 6125057699778824273932) (lf 15638257833) (lf 15638257833))) (node (node (lf 95667109314694) (lf 864774695835664408) (lf 95667109314694) (lf 95667109314694)) (node (lf 1482805) (lf 918817891968155672) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 90170355744804) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880279) (lf 891790800135438350) (lf 16577880279) (lf 16577880279))) (node (node (lf 7822230220957885309060) (lf 94568939323436) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564843) (lf 954858789789138990) (lf 1564843) (lf 1564843)) (node (lf 761939) (lf 1108013062084804712) (lf 761939) (lf 761939)) (node (lf 3490065) (lf 936831191234248726) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 129756868477016) (lf 13221568645)) (node (lf 10773132750418740527108) (lf 1008922877850550356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453641) (lf 7822338320538517733428) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 9002902895471056437256) (lf 7047258149) (lf 7047258149))) (node (node (lf 15944059559941) (lf 3473789) (lf 9002947964452679057476) (lf 15944059559941)) (node (lf 90673421238059478307651620) (lf 7896125277042280857616) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436448841) (lf 882790748645785614) (lf 5436448841) (lf 5436448841)) (node (lf 15906726093) (lf 7305793435686459179020) (lf 15906726093) (lf 15906726093))) (node (node (lf 114908697059469) (lf 107213659275292) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916265447573) (lf 1008898685977493532) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 972868789379727398) (lf 65426915254295) (lf 65426915254295)) (node (lf 135256306680024) (lf 101165002326036) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 963853893275631750) (lf 918841538044854318) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499741) (lf 123156577386568) (lf 499741) (lf 499741)) (node (lf 6510321749) (lf 7674485120582419595272) (lf 6510321749) (lf 6510321749)) (node (lf 3408159) (lf 8707800033984021921814) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3539287) (lf 9002758795676143108132) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 6420169578360718196752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 630859) (lf 1008918473160097864) (lf 630859) (lf 630859)) (node (lf 15369543845) (lf 9076842994153359736840) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835723) (lf 864780748316999696) (lf 8707836089169320017990) (lf 112711552835723)) (node (lf 61026184060967) (lf 810740302104395800) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728595) (lf 936833944576983060) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 675618012652552206) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 954848888547205148) (lf 14161207443) (lf 14161207443)) (node (lf 3422871575) (lf 7084360458003596869660) (lf 3422871575) (lf 3422871575)) (node (lf 122609976533143) (lf 891813891691561016) (lf 122609976533143) (lf 122609976533143)) (node (lf 16510599358) (lf 7231952420594004721684) (lf 16510599358) (lf 16510599358))) (node (node (lf 10330573028832560988168) (lf 963869282075697204) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441222253865304112) (lf 7822230229749414133804) (lf 1441222253865304112) (lf 1441222253865304112)) (node (lf 15101321431) (lf 7969669054559328321544) (lf 15101321431) (lf 15101321431)) (node (lf 3375405) (lf 11006902308) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3473719) (lf 114361557975096) (lf 1138821)) (node (lf 1269899) (lf 1008911876090257472) (lf 1269899) (lf 1269899)) (node (lf 97926681079912863791333380) (lf 7527082325669036064814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827427) (lf 7969741112153366380552) (lf 827427) (lf 827427))) (node (node (lf 9740205143287027277830) (lf 3211625) (lf 972885277557686320) (lf 9740205143287027277830)) (node (lf 128105521160329) (lf 774698305577123856) (lf 128105521160329) (lf 128105521160329)) (node (lf 112713566560397) (lf 1062934733338279944) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781959) (lf 91268860657676) (lf 16577781959) (lf 16577781959))) (node (node (lf 3154255887) (lf 734172511369134104) (lf 3154255887) (lf 3154255887)) (node (lf 1369121227842879504) (lf 7895990173451506008088) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 102762974726248130400632852) (lf 1269808) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724904574675183108148) (lf 828740400520232974) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86321931657349) (lf 117660831776854) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526425) (lf 783720904437121068) (lf 12953526425) (lf 12953526425)) (node (lf 12691792317210304249880) (lf 108862054072390) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211529) (lf 127553416003606) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 118760544075846) (lf 1409359877)) (node (lf 2342926) (lf 954875284275494988) (lf 2342926) (lf 2342926)) (node (lf 127008023044231) (lf 7896161322331974303790) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892515) (lf 7674728314962298044424) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 3228021) (lf 8560226100085774745656) (lf 1006739467)) (node (lf 1417261) (lf 7896017190651223769104) (lf 1417261) (lf 1417261)) (node (lf 7449747527) (lf 1044920335097200652) (lf 7449747527) (lf 7449747527)) (node (lf 7449976939) (lf 7231871351402665394188) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898509) (lf 918817891968114712) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412501) (lf 7896125281440327368728) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 972867689868099620) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880279) (lf 8560262105793049591822) (lf 16577880279) (lf 16577880279))) (node (node (lf 204823) (lf 954857689941966892) (lf 204823) (lf 204823)) (node (lf 1400987) (lf 98967321378868) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 5239505895649074839560) (lf 1827037) (lf 1827037)) (node (lf 3293461) (lf 7305739397988488773654) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074183301) (lf 3408207) (lf 130857453863016) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 756688309945827344) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852101) (lf 8265105214304626065460) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564549) (lf 8560226073697495678984) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957888517) (lf 123158389325859) (lf 8707836088069808390212) (lf 24740957888517)) (node (lf 130304812884109) (lf 8265105194513416765456) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436416017) (lf 1044920335231418382) (lf 5436416017) (lf 5436416017)) (node (lf 15906676909) (lf 882782501369053196) (lf 15906676909) (lf 15906676909))) (node (node (lf 936828446616682632) (lf 878297595318222876) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702322458773) (lf 774704902646890524) (lf 134702322458773) (lf 134702322458773)) (node (lf 12617969311018801217558) (lf 1098969578946330662) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 135255501242552) (lf 118757188632596) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 13745439023113) (lf 1008901984982138926) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 1008922876038611028) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 81372987424776) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 8707908120375079010326) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 891802894763343908) (lf 10134560903)) (node (lf 127005338443943) (lf 7526974222785304559632) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980235) (lf 7896161338824648720460) (lf 13758980235) (lf 13758980235)) (node (lf 7986815079) (lf 1071931486695702536) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293082253) (lf 89619861930000) (lf 1062958372301406278) (lf 95118293082253)) (node (lf 61026049777679) (lf 954855490180513816) (lf 61026049777679) (lf 61026049777679)) (node (lf 102158438002440724053245970) (lf 1071941933398343700) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040927441) (lf 675618018021261326) (lf 16040927441) (lf 16040927441))) (node (node (lf 29139004465171) (lf 963877533110681628) (lf 29139004465171) (lf 29139004465171)) (node (lf 1396180759429398550) (lf 7896017197248293535772) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 9076798002144061571222) (lf 1107986673805738040) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 7305793440084505690132) (lf 3162371) (lf 3162371))) (node (node (lf 119307280507029) (lf 1008913530995081268) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953567420) (lf 7527136367765052981292) (lf 12953567420) (lf 12953567420)) (node (lf 70925010280529) (lf 90169080578056) (lf 70925010280529) (lf 70925010280529)) (node (lf 3359023) (lf 130853024677926) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 135252279214136) (lf 1138823)) (node (lf 1279072875734867988) (lf 112155286896707) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 117111747289221) (lf 864786790799114286) (lf 117111747289221) (lf 117111747289221)) (node (lf 876611) (lf 882780298319101960) (lf 876611) (lf 876611))) (node (node (lf 92919001325703) (lf 3342697) (lf 972886377069330480) (lf 92919001325703)) (node (lf 8560118005452542083208) (lf 8264916043329066860560) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 121510062301325) (lf 698136016963354636) (lf 121510062301325) (lf 121510062301325)) (node (lf 1908841) (lf 108861046964236) (lf 1908841) (lf 1908841))) (node (node (lf 385039) (lf 107213659242520) (lf 385039) (lf 385039)) (node (lf 434227) (lf 7527082313574408159256) (lf 434227) (lf 434227)) (node (lf 119311307530389) (lf 13959913552) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443547861) (lf 972855590743572494) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136316053) (lf 783720904101576748) (lf 117110136316053) (lf 117110136316053)) (node (lf 499755) (lf 918828893258481708) (lf 499755) (lf 499755)) (node (lf 15101272279) (lf 1071971070926241872) (lf 15101272279) (lf 15101272279)) (node (lf 3326217) (lf 135249997512726) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 134153707094086) (lf 2483134469)) (node (lf 352291) (lf 963882483530252364) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 7527136372163099492404) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 9002893888271801679880) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3252619) (lf 7969885260326791331908) (lf 11476787339)) (node (lf 59926403964965) (lf 7822284257551779889168) (lf 59926403964965) (lf 59926403964965)) (node (lf 5033746447) (lf 1107970729880502284) (lf 5033746447) (lf 5033746447)) (node (lf 16040943787) (lf 747674512547692556) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175837705) (lf 963859940656201752) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987297813) (lf 774711505353801756) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 1098968479434702884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896633) (lf 6124994653782087483412) (lf 16577896633) (lf 16577896633))) (node (node (lf 5838659603) (lf 1008900880973979692) (lf 5838659603) (lf 5838659603)) (node (lf 4362575917) (lf 105564391145536) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 7305541231908302716936) (lf 1827027) (lf 1827027)) (node (lf 3490073) (lf 7674728322658879438870) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3342675) (lf 134156257230956) (lf 1105927)) (node (lf 99517145063557) (lf 7084234350616960499728) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166948361) (lf 1008911876090298432) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 936823497874341896) (lf 16443580645) (lf 16443580645))) (node (node (lf 80999653353768227677749252) (lf 92369916657680) (lf 1044942874280263748) (lf 80999653353768227677749252)) (node (lf 1062952877763674252) (lf 6641530511643681980440) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750395921) (lf 1107970730014720014) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449960495) (lf 7969930265536739541004) (lf 7449960495) (lf 7449960495))) (node (node (lf 1543675923) (lf 878307490923020316) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 8264916049926136627228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 114359611818032) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711438234930479196) (lf 135249863294996) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 48929945346057) (lf 864790088998453300) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575599) (lf 783720897994670124) (lf 12953575599) (lf 12953575599)) (node (lf 6241755165) (lf 8559955857719852957704) (lf 6241755165) (lf 6241755165)) (node (lf 3260709) (lf 107763145932836) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 8707800042780114944038) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 774711504548495376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551710733) (lf 698134917183275016) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449927751) (lf 7231763265011608305676) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479093893) (lf 918823943845543952) (lf 8707836094666878156880) (lf 112710479093893)) (node (lf 131403384938639) (lf 6641602569237720039448) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 747682760361295894) (lf 16309215443) (lf 16309215443)) (node (lf 15973843152) (lf 101164599672846) (lf 15973843152) (lf 15973843152))) (node (node (lf 46732801155093) (lf 94569275613228) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 7822284264148849655836) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 1044942876092203076) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 8560226080294565445652) (lf 3260675) (lf 3260675))) (node (node (lf 101715094446217) (lf 918839888039215168) (lf 101715094446217) (lf 101715094446217)) (node (lf 565315) (lf 918828887084433452) (lf 565315) (lf 565315)) (node (lf 1585337444088905808) (lf 107761266884616) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3178801) (lf 13153894448) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 548869) (lf 3391797) (lf 15838576688) (lf 548869)) (node (lf 972861642219094152) (lf 954868679756505152) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630403) (lf 7896125292435443646508) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 129751499767816) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7305658333200028598407) (lf 3490145) (lf 1071947979370119206) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 918826692624613392) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947140) (lf 747682759421771784) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040927463) (lf 81373255860236) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046280383705464964) (lf 963859940119330832) (lf 1098992666878574672) (lf 7527046280383705464964)) (node (lf 1071961176664260750) (lf 7895981166252251250712) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 936833944711200790) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 127552879132686) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980840614172431630340) (lf 107214464679988) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288703129) (lf 963856087936204828) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348761) (lf 936857584546742342) (lf 53332287348761) (lf 53332287348761)) (node (lf 3350935) (lf 91269531746326) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3408193) (lf 127556503011396) (lf 1335435)) (node (lf 990878240020267148) (lf 117653516124227) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172895966150788) (lf 918829986596061230) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 74775381016584) (lf 1925349) (lf 1925349))) (node (node (lf 6198790635083801870468) (lf 3309933) (lf 118755846455344) (lf 6198790635083801870468)) (node (lf 3154468875) (lf 7822203192758487072784) (lf 3154468875) (lf 3154468875)) (node (lf 8707854109071898132676) (lf 747682759690207244) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 197919140266056) (lf 134149814779916) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 783705509597364358) (lf 810737553325326360) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16308936883) (lf 7822284261949826400280) (lf 16308936883) (lf 16308936883)) (node (lf 121510599237781) (lf 16510050422) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 7674737325460087685134) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957885309074) (lf 864785690750451747) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548459) (lf 864786797241565230) (lf 1548459) (lf 1548459)) (node (lf 14564368537) (lf 1062977065811017832) (lf 14564368537) (lf 14564368537)) (node (lf 3375377) (lf 6789149499130388987926) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9463472261) (lf 3375433) (lf 135253889826896) (lf 9463472261)) (node (lf 1466531) (lf 963886881576763476) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 954862082686779444) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 8560181037701221892104) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957888523) (lf 3391869) (lf 7969930296323065118788) (lf 24740957888523)) (node (lf 59926672416781) (lf 963849490866438160) (lf 59926672416781) (lf 59926672416781)) (node (lf 1504262754050555918) (lf 747682759824424974) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7315693613) (lf 7674674273965792755724) (lf 7315693613) (lf 7315693613))) (node (node (lf 10035389090457605750796) (lf 1008889885857701912) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93091568025198314593222676) (lf 918826693429919772) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106587159) (lf 882796796832153638) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443580601) (lf 90169885884436) (lf 16443580601) (lf 16443580601))) (node (node (lf 83573018345606) (lf 878307492130979886) (lf 83573018345606) (lf 83573018345606)) (node (lf 499765) (lf 112161460944968) (lf 499765) (lf 499765)) (node (lf 1663131) (lf 6124958618387998687240) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 9002902903167637831702) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3408215) (lf 135256305746036) (lf 1543626759)) (node (lf 8412526040113757855906) (lf 8264825971336519286800) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333745161) (lf 8265096213702441074752) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 9076770936559321677832) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787531) (lf 783705504496336912) (lf 9002947965552190685254) (lf 112709673787531)) (node (lf 26941189349391) (lf 8264843990133075312664) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027432081) (lf 828747553519894548) (lf 14027432081) (lf 14027432081)) (node (lf 1958119) (lf 1062926486464200716) (lf 1958119) (lf 1958119))) (node (node (lf 12013707411) (lf 918820090991370268) (lf 12013707411) (lf 12013707411)) (node (lf 3825524759) (lf 7822203199355556839452) (lf 3825524759) (lf 3825524759)) (node (lf 135804116164807) (lf 134150821412912) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577847487) (lf 9002758786880050085908) (lf 16577847487) (lf 16577847487))) (node (node (lf 48932092846089) (lf 954862087988478004) (lf 48932092846089) (lf 48932092846089)) (node (lf 70922862534705) (lf 7084360466799689891884) (lf 70922862534705) (lf 70922862534705)) (node (lf 14832804045) (lf 7231799291609604079624) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 129753378816036) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 1048624) (lf 548883)) (node (lf 972878684850651272) (lf 963877535526600768) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 46734412161093) (lf 8265105209906579554348) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709823844560) (lf 7969732104954111623176) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 79791760533807327459983364) (lf 3309923) (lf 972878680487821360) (lf 79791760533807327459983364)) (node (lf 101716168319113) (lf 6420241635954756255760) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082885) (lf 891797947497889800) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577847527) (lf 7231799293808627335180) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 1008885487811190800) (lf 1098997064925085784) (lf 1171471)) (node (lf 35737416622097) (lf 783709902878392344) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610133) (lf 1098963531296833558) (lf 64327403610133) (lf 64327403610133)) (node (lf 1108019665060905138) (lf 9530507278) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 99516339626131) (lf 13087604808) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622745) (lf 8265060165114212745244) (lf 12416622745) (lf 12416622745)) (node (lf 48933972287513) (lf 1071965573368102982) (lf 48933972287513) (lf 48933972287513)) (node (lf 3547567) (lf 108861718052886) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 135253084520516) (lf 7158066364012550996100)) (node (lf 19193315342) (lf 123158389325896) (lf 19193315342) (lf 19193315342)) (node (lf 6912925767) (lf 7822338317239982850094) (lf 6912925767) (lf 6912925767)) (node (lf 1925351) (lf 7969822176946659196936) (lf 1925351) (lf 1925351))) (node (node (lf 756688309946753158) (lf 3482023) (lf 882806690624864312) (lf 756688309946753158)) (node (lf 11745452171) (lf 810727102596153360) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 891797947766325260) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908965) (lf 7305649320498383061004) (lf 1908965) (lf 1908965))) (node (node (lf 1187857) (lf 89620398800920) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 954846689523990552) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206597) (lf 828752501791981604) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023655) (lf 7969930266636251168782) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 107213927022636) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 963865989043896366) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 1099008061853302892) (lf 761931) (lf 761931)) (node (lf 3522835) (lf 972859988790083606) (lf 3522835) (lf 3522835)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 135254426697816) (lf 10000375941)) (node (lf 10773348927599370608674) (lf 1008923970718318659) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57730333745223) (lf 7896125296833490157620) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852630117) (lf 9076689871766028861448) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957921293) (lf 3506557) (lf 9076734940747651481668) (lf 24740957921293)) (node (lf 90673421238059478307651596) (lf 8265060158517142978576) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223437) (lf 891797947900542990) (lf 6510223437) (lf 6510223437)) (node (lf 15906726061) (lf 7969876222341210996748) (lf 15906726061) (lf 15906726061))) (node (node (lf 114908697059465) (lf 774708756574732316) (lf 114908697059465) (lf 114908697059465)) (node (lf 101716973625493) (lf 6420241642551826022428) (lf 101716973625493) (lf 101716973625493)) (node (lf 47834326425623) (lf 1044926383417786406) (lf 47834326425623) (lf 47834326425623)) (node (lf 135256306679992) (lf 107762072190996) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 117657945956486) (lf 954858784151855150) (lf 117657945956486) (lf 117657945956486)) (node (lf 12953559221) (lf 963882481718313036) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 7969633025762309292040) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 936831194455736342) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3178841) (lf 9076545771971115532324) (lf 4764917767)) (node (lf 1368103) (lf 6641530507245635469328) (lf 1368103) (lf 1368103)) (node (lf 876619) (lf 963886874261880904) (lf 876619) (lf 876619)) (node (lf 9003074085041038983332) (lf 1044909888931430408) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 86321394720901) (lf 864770297789153296) (lf 972886379753832518) (lf 86321394720901)) (node (lf 61026184060943) (lf 864783497632940056) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 972862741596012564) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 6789077437138304417806) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 954870333855924252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7986274327) (lf 810733699665920028) (lf 7986274327) (lf 7986274327)) (node (lf 135804116066455) (lf 936849887965347896) (lf 135804116066455) (lf 135804116066455)) (node (lf 15973728446) (lf 7305739396888977145876) (lf 15973728446) (lf 15973728446))) (node (node (lf 10330573028832560971784) (lf 1008905279020367907) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115624304824) (lf 7896017206044386557996) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843423) (lf 8559964864919107715080) (lf 1843423) (lf 1843423)) (node (lf 3391789) (lf 11140464678) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 118759604551736) (lf 1204357)) (node (lf 1286173) (lf 1008913531800387648) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 7822230230848925761582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 8707610875103090622472) (lf 876647) (lf 876647))) (node (node (lf 9740205143287027277828) (lf 3228009) (lf 1044942872669356080) (lf 9740205143287027277828)) (node (lf 828755251310133384) (lf 7527046280379342618640) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121510062301381) (lf 1071941932593037320) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577781927) (lf 9395634188) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154239499) (lf 702645109250031640) (lf 3154239499) (lf 3154239499)) (node (lf 1369129474381430800) (lf 8264925054926368129048) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 102762974726246480931749908) (lf 12349300792) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662549) (lf 882783596853985294) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516339658901) (lf 123156577386531) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416524441) (lf 810742502201393196) (lf 12416524441) (lf 12416524441)) (node (lf 123709622509781) (lf 972891879123910736) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227913) (lf 129752439291926) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 127556637229126) (lf 2483101701)) (node (lf 19193315342) (lf 963882476215304227) (lf 19193315342) (lf 19193315342)) (node (lf 126458200121538) (lf 8265096203806836424750) (lf 126458200121538) (lf 126458200121538)) (node (lf 1990891) (lf 7969876220142187741192) (lf 1990891) (lf 1990891))) (node (node (lf 9814001136676590682123) (lf 3277173) (lf 936849886153408568) (lf 9814001136676590682123)) (node (lf 26941055131685) (lf 8264952072126085890064) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436399631) (lf 1062934733606715404) (lf 5436399631) (lf 5436399631)) (node (lf 16040960235) (lf 7305658327697637818380) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854089) (lf 918841536568459288) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339638464533) (lf 8265060162915189489688) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 1044925283906158628) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577781975) (lf 972855593428254734) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838675991) (lf 963864889196724268) (lf 5838675991) (lf 5838675991)) (node (lf 855787295240175770) (lf 954862088324022324) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810643) (lf 76974940848136) (lf 1810643) (lf 1810643)) (node (lf 3375385) (lf 7674674279463350894614) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221666949) (lf 3457359) (lf 134155988795496) (lf 13221666949)) (node (lf 99517413531813) (lf 6346364587667236257808) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874309) (lf 918839882200711232) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 8707800026287440527368) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143932933) (lf 684626310546522128) (lf 972885280242204740) (lf 42333143932933)) (node (lf 846771849111306380) (lf 756690509505986584) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223377) (lf 1062934733740933134) (lf 6510223377) (lf 6510223377)) (node (lf 15906480301) (lf 7969885229540465754124) (lf 15906480301) (lf 15906480301))) (node (node (lf 114358941237388) (lf 810737553593761820) (lf 114358941237388) (lf 114358941237388)) (node (lf 6936804533563976614036) (lf 7527046286976412385308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419557713788950) (lf 1107976778201088038) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 134155989614776) (lf 127553281785876) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 31337759301653) (lf 1008901980485607470) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058205) (lf 1008923975550238806) (lf 12685058205) (lf 12685058205)) (node (lf 761941) (lf 7231790284410349322248) (lf 761941) (lf 761941)) (node (lf 3178789) (lf 1071939183277096982) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 972867688056160292) (lf 11208302727)) (node (lf 127004935774343) (lf 7822122127965194256400) (lf 127004935774343) (lf 127004935774343)) (node (lf 1053954476615417994) (lf 8265096220299510841420) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047274567) (lf 1098953084459974664) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479126669) (lf 79169669586960) (lf 1071965571556163654) (lf 112710479126669)) (node (lf 11142049619144025096206) (lf 963862689435271192) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 14430150867) (lf 1098963531162615828) (lf 14430150867) (lf 14430150867)) (node (lf 15906709713) (lf 90169483231246) (lf 15906709713) (lf 15906709713))) (node (node (lf 46731190509587) (lf 1008895937198424092) (lf 46731190509587) (lf 46731190509587)) (node (lf 1396180759026647062) (lf 8264952078723155656732) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 9076770979996205891734) (lf 891820488761327684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3187075) (lf 7674728321559367811092) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462601) (lf 105564055601216) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953567416) (lf 7822284272944942678060) (lf 12953567416) (lf 12953567416)) (node (lf 12987084341976316444752) (lf 91268592222216) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3457327) (lf 135251071254566) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 12349079608) (lf 1204359)) (node (lf 1279072875734867980) (lf 112163272884296) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1026937276964839618) (lf 7527136368864564609070) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 942147) (lf 891787497708060680) (lf 942147) (lf 942147))) (node (node (lf 84122371432581) (lf 3178861) (lf 1044943972181000240) (lf 84122371432581)) (node (lf 1044936279962468488) (lf 6641611572038928285712) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130306155323533) (lf 698139315498287116) (lf 130306155323533) (lf 130306155323533)) (node (lf 1621353597059760200) (lf 114358605185036) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96216999387275) (lf 774708756306296856) (lf 96216999387275) (lf 96216999387275)) (node (lf 3557187603) (lf 7896017195049270280216) (lf 3557187603) (lf 3557187603)) (node (lf 134704470319301) (lf 14496784472) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443547829) (lf 7305793436785970806798) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108525670533) (lf 878297596391964716) (lf 117108525670533) (lf 117108525670533)) (node (lf 417835) (lf 954857690277511212) (lf 417835) (lf 417835)) (node (lf 123709622509721) (lf 1098992668690514000) (lf 123709622509721) (lf 123709622509721)) (node (lf 3457291) (lf 10067378198) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 135253218738246) (lf 4630618117)) (node (lf 417827) (lf 1008918477656555596) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 7822284277342989189172) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 9076680864566774104072) (lf 1990819) (lf 1990819))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 8560181070686570725444) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 7896071233846752313360) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449665551) (lf 698139315632504846) (lf 7449665551) (lf 7449665551)) (node (lf 1071986469458493610) (lf 828739301008605196) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 44531361882121) (lf 963853888912908312) (lf 44531361882121) (lf 44531361882121)) (node (lf 93089501971846011145191444) (lf 783718704608559132) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834291348) (lf 1107975678689460260) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577798361) (lf 6789077440436839301140) (lf 16577798361) (lf 16577798361))) (node (node (lf 5838659603) (lf 1008913530458210348) (lf 5838659603) (lf 5838659603)) (node (lf 4362575901) (lf 918839888374759488) (lf 4362575901) (lf 4362575901)) (node (lf 1827019) (lf 7969624018563054534664) (lf 1827019) (lf 1827019)) (node (lf 3375389) (lf 7969876227838769135638) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3375445) (lf 135255768875116) (lf 1006706695)) (node (lf 125906229469349) (lf 684626313029550096) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259970569) (lf 7822338327135587500096) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 8560262102494514708488) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017446539126980612) (lf 774708755769425936) (lf 1062957272789778500) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 7084252369413516525592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750363153) (lf 698140415546802196) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449927727) (lf 936825696897597452) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570207763) (lf 89620667236380) (lf 5570207763) (lf 5570207763)) (node (lf 9002857884217955877012) (lf 6641611578635998052380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 118757658394672) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711438234930348092) (lf 9933160468) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 48932092846103) (lf 98966985834548) (lf 48932092846103) (lf 48932092846103)) (node (lf 1581247) (lf 7527055302971760164908) (lf 1581247) (lf 1581247)) (node (lf 761885) (lf 8707529810309797806088) (lf 761885) (lf 761885)) (node (lf 3309861) (lf 108862657576996) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 936839990548758566) (lf 13355835527)) (node (lf 1035920284480454790) (lf 783718703803252752) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928820162629) (lf 698136016694919176) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927719) (lf 7305550241306580729868) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835717) (lf 918813493921603600) (lf 972891877311971408) (lf 112711552835717)) (node (lf 131404458745999) (lf 7084324427007554584600) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 85222217875478) (lf 14430134419) (lf 14430134419)) (node (lf 15973810384) (lf 107761669537806) (lf 15973810384) (lf 15973810384))) (node (node (lf 29139004465157) (lf 107213927809068) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543129) (lf 7896071240443822080028) (lf 4362543129) (lf 4362543129)) (node (lf 53332287348821) (lf 1062957274601717828) (lf 53332287348821) (lf 53332287348821)) (node (lf 3285391) (lf 8707800032884510294036) (lf 3285391) (lf 3285391))) (node (node (lf 119307280490633) (lf 918839882200670272) (lf 119307280490633) (lf 119307280490633)) (node (lf 581699) (lf 954857684640268332) (lf 581699) (lf 581699)) (node (lf 1585337444088873040) (lf 108860778528776) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3211569) (lf 13288128560) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 15972810800) (lf 90119)) (node (lf 972878684850667668) (lf 954870336271843392) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1663171) (lf 8265060173910305767468) (lf 1663171) (lf 1663171)) (node (lf 123709958095064) (lf 134149546344456) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1122313) (lf 3514795) (lf 882806686598234160) (lf 1122313)) (node (lf 101716168335497) (lf 954855489643642896) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344237589254090412032012) (lf 85221278351368) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577798375) (lf 7305577262904345001996) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046286980976582794) (lf 963849490866397200) (lf 8707908156658962727000) (lf 7527046286980976582794)) (node (lf 1071961176664227982) (lf 8264916047727113371672) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 972862741730230294) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 129751902421006) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657363) (lf 105564391891008) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526453) (lf 1008892084880998428) (lf 12953526453) (lf 12953526453)) (node (lf 48934106505241) (lf 972886381565771846) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 10066722838) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3440961) (lf 129755526299716) (lf 1597579)) (node (lf 990895282651873428) (lf 117660831105096) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 954858784151896110) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 7231952413996934955016) (lf 1990885) (lf 1990885))) (node (node (lf 684626317392527492) (lf 3342701) (lf 7305793459875714990136) (lf 684626317392527492)) (node (lf 11745468587) (lf 7895990169053459496976) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 85221546786828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 197919140249672) (lf 135249326424076) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 95667176464522) (lf 878300893584719896) (lf 95667176464522) (lf 95667176464522)) (node (lf 16308920467) (lf 7896071238244798824472) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771141) (lf 1269888) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684411689229664342) (lf 7969885230639977381902) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 7822230218758660702340) (lf 864785697394393132) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548443) (lf 95668786495534) (lf 1548443) (lf 1548443)) (node (lf 15101272217) (lf 1071984265065775208) (lf 15101272217) (lf 15101272217)) (node (lf 3408145) (lf 828744798566744086) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000343173) (lf 3375437) (lf 13959692368) (lf 10000343173)) (node (lf 1351717) (lf 1008922875703066708) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 963869282075738164) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852597349) (lf 8707754990291166740488) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143932939) (lf 3416479) (lf 8560226106682844512324) (lf 42333143932939)) (node (lf 59926403915789) (lf 1008885487811231760) (lf 59926403915789) (lf 59926403915789)) (node (lf 1504262753647902734) (lf 85221681004558) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7315497005) (lf 8707691942095406694412) (lf 7315497005) (lf 7315497005))) (node (node (lf 10035389090457605750792) (lf 1008913529116033048) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101716973740181) (lf 954855490448949276) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254343) (lf 891803996086911014) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443449529) (lf 91269397528596) (lf 16443449529) (lf 16443449529))) (node (node (lf 963853893275631750) (lf 95668450951214) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094009373) (lf 116559507521608) (lf 4094009373) (lf 4094009373)) (node (lf 999920077649821850) (lf 7231763262812585050120) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3522845) (lf 891795198181949462) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 16375611508) (lf 2617368583)) (node (lf 8412490009117514285188) (lf 756690508969115664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135164195684672269221896) (lf 8265105220901695832128) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 972852294893371400) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049483) (lf 878297594512916496) (lf 936857582734803014) (lf 95118293049483)) (node (lf 61026184060971) (lf 774711505085366296) (lf 61026184060971) (lf 61026184060971)) (node (lf 15101206673) (lf 882790749048438804) (lf 15101206673) (lf 15101206673)) (node (lf 16040911023) (lf 81373390077966) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 918841536836894748) (lf 14161191059) (lf 14161191059)) (node (lf 7986421799) (lf 7895990175650529263644) (lf 7986421799) (lf 7986421799)) (node (lf 118211661586583) (lf 135250333057072) (lf 118211661586583) (lf 118211661586583)) (node (lf 16510730462) (lf 9076545763175022510100) (lf 16510730462) (lf 16510730462))) (node (node (lf 10330428896601853558792) (lf 954862082686738484) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1441187618913452080) (lf 810742495758942252) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 14832803997) (lf 7305586267904576503816) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 134151425392676) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 107764488110136) (lf 77978150488493595035746308)) (node (lf 1286299) (lf 1008911876090232867) (lf 1286299) (lf 1286299)) (node (lf 55531042086981) (lf 7084360467899201519662) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 8707601867903835865096) (lf 843877) (lf 843877))) (node (node (lf 9740205138888510980100) (lf 3342691) (lf 891820483057057840) (lf 9740205138888510980100)) (node (lf 128105521160357) (lf 6641602564839673528336) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724082829) (lf 936833943771676680) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911047) (lf 675616918509633548) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154255887) (lf 1008913528579162128) (lf 1099008060041363564) (lf 3154255887)) (node (lf 35737416605713) (lf 7527055291976643887128) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327135043605) (lf 11007123492) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 7674593210272011567118) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670547) (lf 116559508168788) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288604825) (lf 8265096193911231774748) (lf 106115288604825) (lf 106115288604825)) (node (lf 53332287234073) (lf 1098987171132375110) (lf 53332287234073) (lf 53332287234073)) (node (lf 3383707) (lf 114359276273686) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3178821) (lf 13154385988) (lf 1089541)) (node (lf 19193315342) (lf 954875282128011340) (lf 19193315342) (lf 19193315342)) (node (lf 5839052807) (lf 7896125293534955274286) (lf 5839052807) (lf 5839052807)) (node (lf 1990887) (lf 8560117987306438590472) (lf 1990887) (lf 1990887))) (node (node (lf 756688309946753156) (lf 3178869) (lf 7674737348549831868472) (lf 756688309946753156)) (node (lf 15772016811) (lf 7527082309176361648144) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898083468) (lf 936833944040112140) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638241449) (lf 7674584201973245181964) (lf 15638241449) (lf 15638241449))) (node (node (lf 9346855575561) (lf 107212584845336) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864371) (lf 1008889885857742872) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330671253) (lf 882795697320525860) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023639) (lf 8560226076996030562318) (lf 2023639) (lf 2023639))) (node (node (lf 1677910035) (lf 918828892922937388) (lf 1677910035) (lf 1677910035)) (node (lf 1466539) (lf 1008901985317683246) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 1099009161364930670) (lf 680011) (lf 680011)) (node (lf 3195157) (lf 1044917583901753366) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3539277) (lf 14496563288) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 1008923977362178134) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964745) (lf 8265060178308352278580) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693637) (lf 891787501600555016) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143965709) (lf 3539325) (lf 936856483223175236) (lf 42333143965709)) (node (lf 90673421238057828838834188) (lf 7896161305839299887120) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436448785) (lf 936833944174329870) (lf 5436448785) (lf 5436448785)) (node (lf 130307900154029) (lf 8560172032700990390284) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697043081) (lf 783715955829489692) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025317) (lf 6641602571436743295004) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 1062940781927301158) (lf 65426780905495) (lf 65426780905495)) (node (lf 135256306548920) (lf 108861583835156) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 117657878806662) (lf 963865988708352046) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953559213) (lf 1008918477992099916) (lf 12953559213) (lf 12953559213)) (node (lf 794717) (lf 8559928836122088685576) (lf 794717) (lf 794717)) (node (lf 3473695) (lf 8707836062781040951318) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3211609) (lf 747687706687225892) (lf 4765048839)) (node (lf 10847144907794593103878) (lf 7084252365015470014480) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 614411) (lf 1008922871206674504) (lf 614411) (lf 614411)) (node (lf 1892455) (lf 9003074032256896827400) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 878307490117713936) (lf 8707908146763358076998) (lf 95117487743109)) (node (lf 25841409253391) (lf 92369177870360) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704933395) (lf 1044920335634071572) (lf 5704933395) (lf 5704933395)) (node (lf 16040960233) (lf 7305586271203111387150) (lf 16040960233) (lf 16040960233))) (node (node (lf 1220629) (lf 963859940924637212) (lf 1220629) (lf 1220629)) (node (lf 1396146674166186006) (lf 7527082315773431414812) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 9076798002144061571270) (lf 972878684984377400) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135255903944894) (lf 7674674278363839266836) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 84122774184073) (lf 1008905283517022260) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115624304824) (lf 8264952087519248678956) (lf 106115624304824) (lf 106115624304824)) (node (lf 1827031) (lf 8707538817509052563464) (lf 1827031) (lf 1827031)) (node (lf 3457325) (lf 107763280150566) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 127555697705016) (lf 1335429)) (node (lf 1279055281468375052) (lf 112155286896675) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 97926681115943859833552900) (lf 7896017207143898185774) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 747672313524437000) (lf 942183) (lf 942183))) (node (node (lf 84122371432583) (lf 3260777) (lf 107760730013744) (lf 84122371432583)) (node (lf 1044936279962468516) (lf 7822194185559232315408) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130306155323589) (lf 1098963530357309448) (lf 130306155323589) (lf 130306155323589)) (node (lf 15503777959) (lf 101164465455116) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154239499) (lf 878287699444989976) (lf 3154239499) (lf 3154239499)) (node (lf 1369129474381414416) (lf 7084360455804573614104) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 119311307530437) (lf 13154607172) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662517) (lf 891790796242944014) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108525703317) (lf 123156577935456) (lf 117108525703317) (lf 117108525703317)) (node (lf 864792845361676440) (lf 864785697729937452) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14564384981) (lf 1044949473161969744) (lf 14564384981) (lf 14564384981)) (node (lf 3260681) (lf 130851950936086) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 129755660517446) (lf 4630585349)) (node (lf 303139) (lf 963882481382768716) (lf 303139) (lf 303139)) (node (lf 117661100425350) (lf 8265105211006091182126) (lf 117661100425350) (lf 117661100425350)) (node (lf 1925315) (lf 8560172030501967134728) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3309941) (lf 8707908139066776682552) (lf 9597722763)) (node (lf 26941055131661) (lf 864770298124697616) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747471) (lf 1071941932861472780) (lf 7449747471) (lf 7449747471)) (node (lf 15906726059) (lf 7969741114352389636108) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898505) (lf 954852741401444376) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864357) (lf 8265096191712208519192) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 1062939682415673380) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896681) (lf 82473304375316) (lf 16577896681) (lf 16577896681))) (node (node (lf 5838675991) (lf 1008900880973791267) (lf 5838675991) (lf 5838675991)) (node (lf 1548349) (lf 963869287578779700) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 6789032397843495747592) (lf 1810635) (lf 1810635)) (node (lf 3408153) (lf 7969822184643240591382) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3539279) (lf 135255500439656) (lf 13221798021)) (node (lf 95119098552453) (lf 6420151563962208682000) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120437257) (lf 954868679756546112) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 9002947931467330224136) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217674757) (lf 734170311808974864) (lf 8707908145663846449220) (lf 42334217674757)) (node (lf 1062952877763674276) (lf 6346382606463792283672) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 1071941932995690510) (lf 53331750395977) (lf 53331750395977)) (node (lf 1067481769849749676) (lf 8707754992490189996044) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114358941237384) (lf 864780749122306076) (lf 114358941237384) (lf 114358941237384)) (node (lf 9002857885867424759972) (lf 7822194192156302082076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713690646) (lf 107762541953072) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8658002029) (lf 129752305074196) (lf 8658002029) (lf 8658002029))) (node (node (lf 48929945346069) (lf 1008913530592428078) (lf 48929945346069) (lf 48929945346069)) (node (lf 12684992669) (lf 6641611587432091074604) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 7305577260705321746440) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 11006246948) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 882796795020214310) (lf 13355786375)) (node (lf 783718705347707014) (lf 7895909104260166680592) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1679437) (lf 8265105227498765598796) (lf 1679437) (lf 1679437)) (node (lf 7047274535) (lf 78074720927756) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552868493) (lf 107212047974416) (lf 1098987169320435782) (lf 112711552868493)) (node (lf 11142328842871013457934) (lf 1008898685709058072) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16309199059) (lf 10403102742) (lf 16309199059) (lf 16309199059)) (node (lf 15973843176) (lf 91268994875406) (lf 15973843176) (lf 15973843176))) (node (node (lf 29139004497941) (lf 1008892084880957468) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 864776895194464284) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 936856485035114564) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195139) (lf 7674737328758622568468) (lf 3195139) (lf 3195139))) (node (node (lf 119307280507017) (lf 105557948653632) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953551032) (lf 7896071249239915102252) (lf 12953551032) (lf 12953551032)) (node (lf 1585320401323098192) (lf 9127198728) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3506479) (lf 11141120038) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 108864805060676) (lf 1335431)) (node (lf 10478164998020038557708) (lf 116559171977288) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 954875284410613892) (lf 7822284274044454305838) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 548899) (lf 936823494652854280) (lf 548899) (lf 548899))) (node (node (lf 92918464454789) (lf 3195245) (lf 108860241657904) (lf 92918464454789)) (node (lf 1044936279962452104) (lf 7084333429808762830864) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130306960629957) (lf 698140415009931276) (lf 130306960629957) (lf 130306960629957)) (node (lf 197919140266084) (lf 118756651761676) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 96216999387271) (lf 878296495538143256) (lf 96216999387271) (lf 96216999387271)) (node (lf 7717953587) (lf 8264952076524132401176) (lf 7717953587) (lf 7717953587)) (node (lf 117112149942421) (lf 15570526312) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443416757) (lf 7674728318260832927758) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136348821) (lf 810742501865848876) (lf 117110136348821) (lf 117110136348821)) (node (lf 172627352502314) (lf 963864889532268588) (lf 172627352502314) (lf 172627352502314)) (node (lf 14564384921) (lf 1107999867945271376) (lf 14564384921) (lf 14564384921)) (node (lf 3178765) (lf 6125057705276382412822) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 13288603718) (lf 2483200005)) (node (lf 1351843) (lf 1008918473160097859) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 7896071253637961613364) (lf 44535120453701) (lf 44535120453701)) (node (lf 1597603) (lf 882780302345797640) (lf 1597603) (lf 1597603))) (node (node (lf 1155085) (lf 3187075) (lf 8707755023276515573828) (lf 1155085)) (node (lf 33538393350181) (lf 8265006115321614434320) (lf 33538393350181) (lf 33538393350181)) (node (lf 1504262754050588742) (lf 698140415144149006) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1941613) (lf 972854491231944716) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398541) (lf 963877532842246168) (lf 44533509398541) (lf 44533509398541)) (node (lf 93091568025198314593337380) (lf 810740302372831260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 90170356400164) (lf 1761367) (lf 1761367)) (node (lf 16577798329) (lf 7674521155976508391444) (lf 16577798329) (lf 16577798329))) (node (node (lf 712727) (lf 810743593928343587) (lf 712727) (lf 712727)) (node (lf 532541) (lf 954868685393788992) (lf 532541) (lf 532541)) (node (lf 1826971) (lf 630578723212591112) (lf 1826971) (lf 1826971)) (node (lf 3391773) (lf 8560172038198548529174) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3424597) (lf 15838740588) (lf 1543577607)) (node (lf 99517413499013) (lf 7526956208386795044880) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333810761) (lf 7896125303430559924288) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241445) (lf 8707836055084459556872) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017453136398098436) (lf 774698305241579536) (lf 7969930297422576746566) (lf 81000834017453136398098436)) (node (lf 1062952877763625100) (lf 702645109585575960) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12396644407632368042000) (lf 10403086356) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1648378493627318318) (lf 8560262104693537964044) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 3422740499) (lf 85766739353628) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424645268) (lf 7084333436405832597532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 127553751547952) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711438234393477180) (lf 6125057704176870785044) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 31337759285257) (lf 98960878886964) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 7822203208151649861676) (lf 1564847) (lf 1564847)) (node (lf 15101305045) (lf 666607520231620616) (lf 15101305045) (lf 15101305045)) (node (lf 3326245) (lf 114360215797796) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 8707836071577133973542) (lf 11208417415)) (node (lf 1035923583015338118) (lf 810740301567524880) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 698139315229851656) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798663) (lf 7969633027961332547596) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552966797) (lf 918841536031588368) (lf 8707908152260916215888) (lf 112711552966797)) (node (lf 855780147877691534) (lf 774702703623634968) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309182611) (lf 828747553654112278) (lf 16309182611) (lf 16309182611)) (node (lf 15839592656) (lf 108861181181966) (lf 15839592656) (lf 15839592656))) (node (node (lf 46731190509573) (lf 95668787241006) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953542169) (lf 8265006121918684200988) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106603593) (lf 1071964473856475204) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293443) (lf 972858891963138068) (lf 3293443) (lf 3293443))) (node (node (lf 119309428007061) (lf 918841539252813888) (lf 119309428007061) (lf 119309428007061)) (node (lf 614467) (lf 963864884029227052) (lf 614467) (lf 614467)) (node (lf 123710025179345) (lf 114358336749576) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244337) (lf 13959299120) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155659) (lf 3506485) (lf 16375513136) (lf 155659)) (node (lf 7969822186296669536392) (lf 963875884313002048) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1728707) (lf 7896161321232462676012) (lf 1728707) (lf 1728707)) (node (lf 123709958095056) (lf 135249057988616) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 40133852274697) (lf 3539297) (lf 891813885987192880) (lf 40133852274697)) (node (lf 128105521160359) (lf 963862688898400272) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114947084) (lf 828747552714588168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257863) (lf 666609719254876172) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046286980775231620) (lf 963877532305375248) (lf 1062968267906056280) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 6641611576436974796824) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327403610181) (lf 1044920335768289302) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 130851414065166) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190675) (lf 107215269986368) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973658265) (lf 7822338307344378200092) (lf 101716973658265) (lf 101716973658265)) (node (lf 53332287332425) (lf 1044943975603830854) (lf 53332287332425) (lf 53332287332425)) (node (lf 3482023) (lf 101165136543766) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3506497) (lf 130855037943876) (lf 1335443)) (node (lf 990895282651873420) (lf 123151745351715) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5839069255) (lf 963865983540854830) (lf 5839069255) (lf 5839069255)) (node (lf 1876163) (lf 7305739390291907379208) (lf 1876163) (lf 1876163))) (node (node (lf 756683911430455428) (lf 3162479) (lf 7674728341350577111096) (lf 756683911430455428)) (node (lf 11611234443) (lf 8264925050528321617936) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 828747552983023628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908967) (lf 9396289548) (lf 1908967) (lf 1908967))) (node (node (lf 95667176464518) (lf 864780748853870616) (lf 95667176464518) (lf 95667176464518)) (node (lf 1089970077883973778) (lf 8265006119719660945432) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 119311307415701) (lf 747687708499165220) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023667) (lf 8560181040999756775438) (lf 2023667) (lf 2023667))) (node (node (lf 7822230220957683957892) (lf 864785690951942188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564851) (lf 918829992770109486) (lf 1564851) (lf 1564851)) (node (lf 1008925627905638552) (lf 1099005862830047336) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3457297) (lf 891795194289455126) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 127557845188696) (lf 11074084997)) (node (lf 55528894341157) (lf 1008922871206674499) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874311) (lf 1008905279020531764) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 8781541966586139164680) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217674763) (lf 3441021) (lf 8707800059272789360708) (lf 42334217674763)) (node (lf 90671650296583557193433100) (lf 7822338300747308433424) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1712209) (lf 828747553117241358) (lf 1712209) (lf 1712209)) (node (lf 13429720636300764741676) (lf 828739305840508940) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 79724190736521) (lf 92369916755996) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916265447589) (lf 963862689703706652) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 936839992360697894) (lf 48934106488855) (lf 48934106488855)) (node (lf 15638143161) (lf 9932505108) (lf 15638143161) (lf 15638143161))) (node (node (lf 117657945956498) (lf 918829992434565166) (lf 117657945956498) (lf 117657945956498)) (node (lf 499757) (lf 117659019165768) (lf 499757) (lf 499757)) (node (lf 1810525) (lf 7305550239107557474312) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 8560226081394077073430) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3473751) (lf 16509829238) (lf 4764852231)) (node (lf 8412526037914533249156) (lf 6346382602065745772560) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 954875276826345544) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 8707908112678497615880) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479093899) (lf 810737552788455440) (lf 8560262136579375169606) (lf 112710479093899)) (node (lf 26941189316623) (lf 783718704340123672) (lf 26941189316623) (lf 26941189316623)) (node (lf 123159329734800) (lf 891797948303196180) (lf 123159329734800) (lf 123159329734800)) (node (lf 1958063) (lf 82472901722126) (lf 1958063) (lf 1958063))) (node (node (lf 12013723795) (lf 954852741669879836) (lf 12013723795) (lf 12013723795)) (node (lf 7986421783) (lf 8264925057125391384604) (lf 7986421783) (lf 7986421783)) (node (lf 135804653068487) (lf 882806692436803640) (lf 135804653068487) (lf 135804653068487)) (node (lf 16510730430) (lf 1098959680723877908) (lf 16510730430) (lf 16510730430))) (node (node (lf 10330573028832560988180) (lf 963869287243235380) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441222253865304120) (lf 7527082324569524437036) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 14832738461) (lf 7674521149379438624776) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 135250937036836) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 108863999754296) (lf 1106053)) (node (lf 1269907) (lf 1008911880586788928) (lf 1269907) (lf 1269907)) (node (lf 97926090784102505085681668) (lf 810743595270570030) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827459) (lf 738665114269679624) (lf 827459) (lf 827459))) (node (node (lf 9740205143286557491204) (lf 3178857) (lf 936856480001851440) (lf 9740205143286557491204)) (node (lf 128104447385737) (lf 7084324422609508073488) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871749) (lf 1044920334828765192) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911015) (lf 90169349013516) (lf 16040911015) (lf 16040911015))) (node (node (lf 139279) (lf 702645107102547992) (lf 139279) (lf 139279)) (node (lf 1369129474381430828) (lf 7822203197156533583896) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762089264516544363790356) (lf 11141341222) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 747675612059320334) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136283283) (lf 117659019796566) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526441) (lf 8265105201110486532124) (lf 12953526441) (lf 12953526441)) (node (lf 12691760790363645214744) (lf 1107994370387132486) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178761) (lf 118757322850326) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3195205) (lf 114362497499206) (lf 872488965)) (node (lf 2342934) (lf 954875276826345539) (lf 2342934) (lf 2342934)) (node (lf 98531217821732469624815622) (lf 8265060175009817395246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 7305793433487435923464) (lf 1892547) (lf 1892547))) (node (node (lf 1138699) (lf 3195253) (lf 8560181064089500958776) (lf 1138699)) (node (lf 8633859947400709554314) (lf 7822230214356251344912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436432455) (lf 972862741059141644) (lf 5436432455) (lf 5436432455)) (node (lf 1908905) (lf 8707601870102859120652) (lf 1908905) (lf 1908905))) (node (node (lf 26939175854093) (lf 918823944382414872) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412517) (lf 7822338305145354944536) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 891802896575283236) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781975) (lf 936826796409225230) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910023) (lf 918841537910636588) (lf 1677910023) (lf 1677910023)) (node (lf 1466523) (lf 864790095776448564) (lf 1466523) (lf 1466523)) (node (lf 190221686292554) (lf 1108016360619688046) (lf 190221686292554) (lf 190221686292554)) (node (lf 3277077) (lf 82471962411030) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3359055) (lf 129757942218856) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 5756068777307456864272) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259986953) (lf 8265096207105371308084) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 7969930263337716285448) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217707533) (lf 3383707) (lf 8560262135479863541828) (lf 42334217707533)) (node (lf 130303739076749) (lf 8265096187314162008080) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 972862741193359374) (lf 6510223433) (lf 6510223433)) (node (lf 15906676941) (lf 8707745985290935238668) (lf 15906676941) (lf 15906676941))) (node (node (lf 79724123619464) (lf 783712101566103580) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025301) (lf 7084324429206577840156) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104419557713788998) (lf 1071947981182058534) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1108019664322756792) (lf 114359142055956) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1253401) (lf 963865983540813870) (lf 1253401) (lf 1253401)) (node (lf 12953559197) (lf 963886879764824148) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 8781289765007005958152) (lf 6510321693) (lf 6510321693)) (node (lf 3490079) (lf 972859991474765846) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3277145) (lf 882795695508586532) (lf 9597689991)) (node (lf 96218610196615) (lf 702640711539064848) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772262603) (lf 1008923970718318664) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 1062924287440945160) (lf 7449944167) (lf 7449944167))) (node (node (lf 112709673787525) (lf 79169669324816) (lf 1044943973791891526) (lf 112709673787525)) (node (lf 61026049810471) (lf 918826693161484312) (lf 61026049810471) (lf 61026049810471)) (node (lf 5839151123) (lf 1062934734143586324) (lf 5839151123) (lf 5839151123)) (node (lf 16040960209) (lf 7674521152677973508110) (lf 16040960209) (lf 16040960209))) (node (node (lf 15944596496403) (lf 963856087936163868) (lf 15944596496403) (lf 15944596496403)) (node (lf 1396180759429398566) (lf 7822230220953321111580) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 8191327264458147414166) (lf 1098979474550980664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8657838145) (lf 9076626827968315326484) (lf 8657838145) (lf 8657838145))) (node (node (lf 101715094462613) (lf 1008905279020490804) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115624304824) (lf 864785691287486508) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843297) (lf 675614719486377992) (lf 1843297) (lf 1843297)) (node (lf 3506477) (lf 108862791794726) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 129754720993336) (lf 1597573)) (node (lf 1279072873654419468) (lf 112161125400648) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125908377247941) (lf 8264952088618760306734) (lf 125908377247941) (lf 125908377247941)) (node (lf 843843) (lf 828737101985349640) (lf 843843) (lf 843843))) (node (node (lf 92918464454791) (lf 3309929) (lf 936857579513495600) (lf 92918464454791)) (node (lf 1044928033423917192) (lf 7895981161854204739600) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724033677) (lf 1107970729612066824) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266164902) (lf 107761535320076) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154239495) (lf 92369916723224) (lf 3154239495) (lf 3154239495)) (node (lf 1466419) (lf 810731500642664472) (lf 1466419) (lf 1466419)) (node (lf 134704738771155) (lf 13288824902) (lf 134704738771155) (lf 134704738771155)) (node (lf 134706483601589) (lf 936826793187737614) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108257235077) (lf 123158389915744) (lf 117108257235077) (lf 117108257235077)) (node (lf 499763) (lf 94569274867756) (lf 499763) (lf 499763)) (node (lf 119311441764505) (lf 1062963871671484496) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293449) (lf 134150485868566) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 130855172161606) (lf 1409392645)) (node (lf 319523) (lf 963882476215304259) (lf 319523) (lf 319523)) (node (lf 126457193447558) (lf 864790089333997620) (lf 126457193447558) (lf 126457193447558)) (node (lf 1925283) (lf 8707745983091911983112) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3162487) (lf 7674737355146901635140) (lf 13624254603)) (node (lf 59926672416811) (lf 7527136352371890192400) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449698375) (lf 1098963530625744908) (lf 7449698375) (lf 7449698375)) (node (lf 16040943819) (lf 8707610877302113878028) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398543) (lf 954846689523949592) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325255864341) (lf 8265105198911463276568) (lf 64325255864341) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 1071946881670430756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896665) (lf 6051207677487115059220) (lf 16577896665) (lf 16577896665))) (node (node (lf 188435) (lf 1008900885470511148) (lf 188435) (lf 188435)) (node (lf 4362575925) (lf 1008905283852566580) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 7231754255613330292744) (lf 1810587) (lf 1810587)) (node (lf 3424537) (lf 7305793441184017317910) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 15570305128) (lf 7231862348606289805445)) (node (lf 125905692598437) (lf 6641512492847125954576) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745221) (lf 963875879145504832) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 9076734907762302648328) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 734172510832263184) (lf 9076843027138708570180) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 6420169582758764707864) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388905489) (lf 1098963530759962638) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 891789700623810572) (lf 1957999) (lf 1957999))) (node (node (lf 114358941221000) (lf 864776894858919964) (lf 114358941221000) (lf 114358941221000)) (node (lf 9002857885867424759956) (lf 7895981168451274506268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419007622332438) (lf 108862053597232) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8658002013) (lf 134150351650836) (lf 8658002013) (lf 8658002013))) (node (node (lf 31337759301641) (lf 864790095440904244) (lf 31337759301641) (lf 31337759301641)) (node (lf 864795044384964764) (lf 7084333445201925619756) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 761933) (lf 7674512142180183867400) (lf 761933) (lf 761933)) (node (lf 3227941) (lf 101166076067876) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3473755) (lf 891803994274971686) (lf 10134610055)) (node (lf 1035923583082487970) (lf 8264843985735028801552) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 42336231399437) (lf 8265105231896812109908) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986864231) (lf 6051171644292049518604) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293049477) (lf 918813493921341456) (lf 8560262142076933308496) (lf 95118293049477)) (node (lf 131403384971407) (lf 6420241640352802766872) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916691) (lf 738675561106538518) (lf 14295916691) (lf 14295916691)) (node (lf 130857723298000) (lf 9529851918) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 46731190542357) (lf 1008913529384468508) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543157) (lf 7527136358968959959068) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 972885282054144068) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3219847) (lf 8560181044298291658772) (lf 3219847) (lf 3219847))) (node (node (lf 119309428007063) (lf 107215269199936) (lf 119309428007063) (lf 119309428007063)) (node (lf 1597507) (lf 8265006130714777223212) (lf 1597507) (lf 1597507)) (node (lf 1585337444088905816) (lf 101164197019656) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 3522863) (lf 12348489776) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 114362363281476) (lf 1597575)) (node (lf 103914386137229) (lf 116553870278723) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026932878448541828) (lf 7896071250339426730030) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 106994141370981130044981282) (lf 972852292208689160) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001325701) (lf 3244397) (lf 972891874627551280) (lf 92919001325701)) (node (lf 1400875) (lf 783705504831881232) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 10403020812) (lf 121509793800333) (lf 121509793800333)) (node (lf 1621353597059760200) (lf 127552744914956) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 783705509597364358) (lf 783715955561054232) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 417811) (lf 864774696171208728) (lf 417811) (lf 417811)) (node (lf 121510599237829) (lf 15838961772) (lf 121510599237829) (lf 121510599237829)) (node (lf 134705544077493) (lf 7969876223440722624526) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 6641530511650192507012) (lf 810742495423397932) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564861) (lf 1008900885806055468) (lf 1564861) (lf 1564861)) (node (lf 15101272277) (lf 1044953871208480856) (lf 15101272277) (lf 15101272277)) (node (lf 3195149) (lf 9002749780780306956310) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 127557308317776) (lf 4630683653)) (node (lf 1368227) (lf 1008918479804039244) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 8265006135112823734324) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 7674737322161552801800) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559947) (lf 3219847) (lf 9002902928456405270596) (lf 15944059559947)) (node (lf 26941055082509) (lf 918813493921644560) (lf 26941055082509) (lf 26941055082509)) (node (lf 1504246260973486094) (lf 10403037198) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7315742797) (lf 7231952416195958210572) (lf 7315742797) (lf 7315742797))) (node (node (lf 44533509398537) (lf 1008889885857439768) (lf 44533509398537) (lf 44533509398537)) (node (lf 93091568025198314593337364) (lf 864783497901375516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 91269867372582) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577667257) (lf 9002686729286012026900) (lf 16577667257) (lf 16577667257))) (node (node (lf 118207768879251) (lf 864786796906020910) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074925) (lf 963875884648546368) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 5534662808028219293704) (lf 1728715) (lf 1728715)) (node (lf 3440925) (lf 882787998927192086) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 135255903092846) (lf 2617319431)) (node (lf 125906229502117) (lf 7822104113566684741648) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852041) (lf 8265060184905422045248) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443613413) (lf 8781623031379431981064) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321394720907) (lf 783705503086960656) (lf 8560226107782356140102) (lf 86321394720907)) (node (lf 1433647) (lf 7526974227183351070744) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 738675560972320788) (lf 15101206733) (lf 15101206733)) (node (lf 1958123) (lf 8707836057283482812428) (lf 1958123) (lf 1958123))) (node (node (lf 10109185075051545919507) (lf 107212853280796) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 3825623079) (lf 783712101901647900) (lf 3825623079) (lf 3825623079)) (node (lf 135804250415303) (lf 129752774836272) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711431637323710524) (lf 7969732111551181389844) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 48929945329673) (lf 107214463893556) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 7895990184446622285868) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 82472499068936) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 118758262374436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 972868787567788070) (lf 13355901063)) (node (lf 101716168335525) (lf 864783497096069136) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162573) (lf 10402988040) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798631) (lf 8559928838321111941132) (lf 7986798631) (lf 7986798631))) (node (node (lf 6346382602072256233604) (lf 954852740864573456) (lf 9076843033735778336848) (lf 6346382602072256233604)) (node (lf 1071961176664260774) (lf 7527046284777389129752) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929188018558074372242) (lf 882790749182656534) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 114358739402766) (lf 1990771) (lf 1990771))) (node (node (lf 46732801187861) (lf 107214062026798) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405158271937314840) (lf 918820090991411228) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 48934106603545) (lf 1098986071620747332) (lf 48934106603545) (lf 48934106603545)) (node (lf 3318163) (lf 1098959681529741332) (lf 3318163) (lf 3318163))) (node (node (lf 119309428007049) (lf 954868679756480547) (lf 119309428007049) (lf 119309428007049)) (node (lf 680003) (lf 1008900880974020652) (lf 680003) (lf 680003)) (node (lf 123709890961617) (lf 118756383326216) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309873) (lf 14496235568) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p40129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb7c09152858806195c941c04f0942107a24fc49f09221712940c5630b8949fe393863e916f08fc13d4093917a22da048c0910002024a93ec3f9006a104a93cc40124f149ee3d487c8a40f0ab41d9482fa40e20ba93cc053084146f634491bca4ef0b9c136527585be04a2939c88f0d3d226644c87e6a4e3149c0d0526f8b76128a936d1f3111d49ae174826ca3f30fe43288507082515d620191f88ae715cc2dc8574a4d302048c5526789e615c2932c7050cca18fa931c50908254986332852523f544b6200912c9133207c44c869c9d5b00cc0178eaca4bf19f42a6842ea4bb48ec030889724b7023c92cc87d0f2d495e0fa80710151495602181472451479611a91e4a4a7004c00781c2a4a3003c0e24433880610ca927c2910155493603d843686bb1cb40e3435986ba0e841ac524b8bba17a43015173810245ca924c1950bca14d2923c55f086549161de83c717c5072e0e58f4903be404a0e5c1dd03c63d420e3c1cb0036071a832d0651fd20ce47ad52439ba2381419c8df0a48308f40268260a47f05840cf523d91921fb645587eca47719cc350523985420bd291bc66904d1147628e85c4a46b02d407f523382c20712918c81f1131093611a8039058a0932917c16103491f763508235058a00e43ee522d833a0d5a915c0b5023d48a605a810284fb08fc349827ca44f10042ee85df084548961c780ac8c170e8c1d483f08c13182c2d88608901f22ec40752238bca444a113c20d044d48861c783eaa43f02d4080521d8422083408044f589ea1c2a457c8bf115d486e05a8120a4330904153802aa42f0f641f55215803a18fa909c3fb00da10ba459c7d9115322a44595211874a0ec4169520f847e1a3c31f520d91121e3a2adc1690ab613fa905c06f02a5482604687d58faa481e45f8790a40b224c3fec8b90ff9480e34f826d2403222444747f9917a1fe241cc839117a1e3a8ffc01b004204828fec8c710bb22ec42e51fb880247e60248420a3ef0eec1f3441187f210428fac7d323e722f441c51f1800a036a8f7c235049947b603880a4a3d706f453051e987f2191c2298410a3cf1e843eb51e58666192401e824ea3c7191c22b86a0a3c30a9405c811e8213042409e812f1dfd042673a81371d35041608280110211477e26c8142a3a347442fb51dd836208ba8edc119046147661ed87270ed1475e1e386c50eb947561de85cd23a717e48e8c3e9239f220c4428826a39b17ac8e451cb8b92161c2f951c987b61daa8e3c55307eb1e143e541a98bee142c10c41a38346004c0d443f3847a011c333834d0516099a056c3f5073e0fca055c0ad001e02aa8e2c05308391dde3c88775801a1ddc3ba46b78d6e11ca8e1c0b7091a040a21dc07f08751ede39387690b721c2a2b5c8bb0f6d10ee201856b0d2210ea8e0c3dd0ed946fe32d841aa37b08fc143827a8f63018409c87b11ff546ee324824c8873100c21c47b18272017c02c918b1fd51dfe3bf87b08a57146c29585c4a37319bc35151b78bc612a28dac71d0e9d21be1de83e88ef71dec437858e902b22a440a4435880610d28d9c401047a015401551b189e617128ced19d0b1d46be8d486a0a35b0a9416947ad917e1eb2453c8bd114d46ae66a85c4a353469444851a78cd2015420f483590fa20d28d2c8bf0fa9468e1bb8ae8886b158421a51a18d0e465a21cc5610871467e028835103491f7644c824d0f071e0c3ee40bb842202ea8cec895233722a44375199880610d28cbc403086d465634691938d2a0bfa8c5c40323151f1e8b08cc48f171f442fc878b110d066e0cd87c6a32312fc8c7c7870f994636349876ca3171a5421b51898d2609ea8c3c23f04f946160b081c2a233178488c518387aa08920cdc8cf10fd065e0cd818d005506260c48197005546061528302844b1794112517f832200aa8bec403087545ee2018695087545be106916ea2f308fc34a827ca2ef0f3c1f8483190621e8645c87a0a2db08348b6484f919e213a419c18310661ebe45487ae913f22e444f48098f1620228bac8bf105d45ce34a827a90c3233c43048538f5222023c3c78710a51fae46287eaa2e3230c44047858f0a21928b7c5e722db0f3c113516b906a21f43ed5169905e22fc436511b8bce446a8b3c80511761efa8b2c6a122c720bc45f8890a2c30844090515f900a22ec463515d854a0bfa8add117119545661c1911ea2af03e411351558482090c1d95153854a0b628a8c06f014e0044090514fa26e0f9a8a6c7870f4e050a3dec8230f5323143de47898f121ea28a5c25307a20b4a8a4c33f1046200e4628802a28f101420385c4a28b0c6419f5143878e176c88a514189d6154a89fc0fb04ba0b6a89ec4030d1a01fc21b513b854a0f441d951398bb6086289bc8c3104544d61e9819322251e363c688610aa544ce113822307a60692898c31906e144be2ed875aa25b1994210512b8fa6222645e87de824f043477b4125824a006409348298f1620a23fbc78b0fed1dce3b988890c3d1fce45587f28fe3233c3f8512982c200aa893c4f30a69230e46288c2a24b2084891c8cf0f8d1f3e44287cea24302f416c511f87960faa88ec3d105a9446e10680fd22330f5411351178f121f0a88ac0cb04361e960a187bd118a1e92112c20d032a0892889c20d044944462e783bb0431443e35d83b10b89) (ReplayFast.packedGroup 6 0x4dd633d805f026a4dce1789371811a4834136536f80fa4cfa9b6c4470d3d4dae3ce80daa6d307d48f6536788fa2f0a8b2d16508214d960378147016a4a1a9b1c039057e47ba9b0c03f0666093a9afc047051e495a9aec56125d94d6e3338266a6b346a435152058622481435153578b6215c29aac621232d4d4e1e89152a6a303d4253534f85ce2e929a6c07103e602a29a5c073267d4d260208655268a0ccc9a3c8370f06093a9a2c50908254d0e32a91ef22d6104a9a0d1af10ed4cfe34488b6a67b19a4133533b835a1dc299ccac30366296a99bc3a905b120f633482648ef74afc2a3877b10794cd68f293338c9246ba998c075014d4cbe8d288910d391ebe3d787d8a65b0124053532b86ea0812994c19307a64c9e2f39112a64b0104324869f112245d48d2841123de11d41589254a5a7192435052018082104c127850125a512b633a9200894f129c2da84aca6474a1c01081c8a50f1a040368889250e09b2990c2f9263f1a3c8c3513385f244ca8b1d16324bd148e4489175099a47a228cc5230a314afe03592bea63b17dc3d58880a6370ab431f53198e3a14c2418c64d016200ec16180db1062104298bc81b0f754c562ee8532a403480495d46a58d4a4aea989d17526232244351530f911e48ea986c6b310f54c2e44b86a28d4b22243525309831e05aa983c6450d41497e01d925ea60b19442095303836a10ba980caed03662f1a97fc64711554bf602492fb8cb6107a8ead1d51fb94be61e791129f033e047ed52f7837a309a97ac28900e6029a979c5a308414bc62f38222a5df16fc25246a5911e1a8e352860d0d453f7e0ac803701621dd27c0cfdf0a8e3e02896c54718dd14be297912ca5db01d48cc52eb80ea233a974c4cf15114b9e23880baa5cb34bc2e24fa186c60d947d052e388fa10428b1d16324c948069009264a5b74994323803f112245d420952bb80ca4aea959c67504d94996323869ea4c71a348be525f88fa47a292ec7530e0a1d42901c661083d47567f084471fb5037e06f802aa377178411151578b7214d2899c68f04f144c6323923aa22b190c34e400d8f5e0032467c68722f906a62e781a8918b01bc8cb48bf889e497245ec76f23a922ee106913291730f1488a48ab8cea480a446c6430d3d222e20092da910b112c959488380b64aea43ec05f24ed21ee200926490f30fec92f4877846a46ea43ac5e722ad092e11a824a84a308d41284249846a0922127c235049d103e1fc840e882b0fe420a487386ee44c2217c3fb085d09b611b826c9057115c931415f9056057a409c82b10251f4641587d08f8b20ac3e24819910a2062425c8851105207e442884a8f7322143dc4781903e1e023ccc81f0f311df643e877c907f21f441f40b3915602ca424c8ab10911e9e45587a6900b22ec40247ab918a1eaa3bcc8c50ef1211e46288469037233c40d480b919e202a42bc8b910ad1e7e45f879e8ee322f43b8461f911a187a438c88b0c3d16be43d85ae90b321d42d7481d90ee16ba40dc8710b5d206643c85ae8f5721cc2d744f190b213c21cec81d07391e6e40d839c8ef320641ce415f8f56057a059c79b016500363bc800c8ee31dc4006477d8efa00323c0c78100194a4e1069292a5c31a34219524b8b26492a927c1ff249d4936201924ca46f08f491b424d8c9e09322adc4070ab51ade20286b6a38b10048e2443580fe10d28dfc401237d10e603f8438a233083488c416b841e05aa157c241055d09e611f827884ef08fc13b4473880a11ca110c20d0441088e1068222845308341144269847a09a2133c23d04cd098e11e826284cb08f41324275847e09d220ec4010839108e2008422864f090c19344ff880e13fa130c23d04c144be1e4912e883f100420f441b8802106a96fc07d231146f603e91bca5bb02048bc51a78802469a96dc497083d478e279856c85bb115c8f142d785ae0e8c16e52d982da08128b4d1f922d21642931c03f24c54b5e03a92d58d1a465a941c66125051f0e3e1839d110a207213dc073047e1a3c13d52d3865206923f3c81f0fcd4b462d9856ca40708dc1749202a59f012492b51c18bda47028f1c03f23c6458c93148658b5e21942a952cda4021a82965c01102454b2611f869304ed462611f9188a48f1a4492352c78652060a931c3f90c8e498a962c7bd07c94afe1fd92bea2f701fc8bd452d810245ea28ec52d0a39104e1fc8412a58704b404652c180fa09f295fc547085d49ae11b926aa57b16bc432c865117621d295dc67524ed4ae603d917ca56f191c337869ea56b04e404652b38c8a48ea918c79924621a7a958d2310f314abe417808ea53b07e494e52ada41a0222940c56725011e5e3cb831110fa1ffa945c07f2515146628c85c4a557178c29a52a98d0e10de2018075086d227645f889ca54f012432d91fb0b4602a2947c2c30c9a120494752a58fbe0c42951c12905be0c42950c02102511fe611b87f8a53f07ec94ec045015149e632d9278a53717ac30352798a4e49e240bc8cf102e0e7294cc3db07e14a5e0ac81d50a1200fc0c15277846e49da94ac1fb008a02928b9c23f22e514ee0f680a88a6f14dc2d9853a8843100421052938bca088a3fcc26d06261f7e3fc87dea5071004941529186920d141d9528f8d621b1a946c34f03454a2e3438438a51318bc318802aa50f)) (q (ReplayFast.packedGroup 6 0x18492c808d2a3304ac8b042638422083c8d98ca9005a011c0288c791936116c96d869f0a1a225c65b92590cce545c0ee8ca704fe098aa8bc211012211b409581211931545622089aaaa2706cc1164263869a098aa88c26f04e245f2a87c0d7043554363729196aa171b24367863eaa13132c2e580d70436505ca7d55078cc2197c29855058ede17348a7875caa07090411f82fcaa03173ca1d54ff86a2535a155c2ab060553f62008405094553ee2e5949090cf12fc3c38866a9f3173ca7654f789a6173ca7688530bf153d608784d30462066c2fd54f38b7e16ec2b854f1846253be0cd85f6a993165ca6454ed878a032c10d54eba18a394422190dea9d302f40858152a9cf16ec25484a500a651caa72c5270949538e2cc944e8c0717a42cc8602a9c313ac2bf8510a9bf167c30454dd83260d62a67c3b9060e533aa6dc0a102ad536627184a6a9af199c13454d58e5a1abc3a854d387ba0c1639685ed0ed10c0618283a9060153460ca9292a9671cb42b8544787a652ca8ebc5cb288e475aa67c2a105955336275881aa9971b9ca6254c9832a14caa63c5d1271953161ee876aa987178489a541b853e506aa60c0f3044552fe42487cca2b30f6c8ac480190162002a5ec70f067d52ee1ec94b987224f3aa5bc4e10c1152d62f691c8a967064c11047f785ea1fdc260545182da5142a58c3d922b1509e1e294270e1e1f14466949aa7930a849e454af82ca1c1c27f54ad85660ceaa55c07d230952a6a5182f4a94f198c13154a58ef220341b654a38f9e1fd28afd15f0679528626f85df253550762ee941ca93f1fc417a549d81e645baa4dc6c50bae1d7aa4cc5eb0c09525e2eb91d6a2ff02841c98209029e082c0b08077023645faa4ac0a10726524e357829ca92311a4243548f8b4a1812a46c5e1291717ac2728606a9131df443854878da21b2c31f54858e1a44baa41c59f289d52061e1870f0eb551fe1ea80f1044206140c8809501424864a2e547d88d2206a96cc1ab25b1038607680e0a8f71694a27547984a60d4a070c0e1005551de2dd84a8a8eb11c425484a528e7198421054719032232a42fc33f1012217aa08d1370eb9120ea088482a8df11a4241546d833214d2a35c80f0f9551a6332841ea8cf1a3c13b54658dce0f7417f80790605517e1ea945ea8c717ac30154618f8a217aa2fc5e128155176078822105b20b4c0c8945b8cc6099aa2cc3cd2531515e1e485db0d7a1d72a2ac19306ad514e1298354a8a31c341ab544f89ca1822403c5db100d51362f4859b0c09512e1c880aca89301bc09454479196212c2f9541585165052a22c6d301ea0b62a21c119046551068c784c0918f1a44219480786320f0c387817f067e201c4029117118e08743af80bd0d7a0b62a1fc1bd084e50f68c88232a87705d410c5439875a0b52a1bc5eb284550d60ce9112a8670e1405654318bd21664302542f87b20fc228bc5170b8950b62f092f8a8570c6440b42cd865e0b32a0ec5e9283950a6a0b8484a84f0efc2e880d702fe0872a11c59f284550962d094238bba1812a10c38d0159507ea0b821ca83b164c302541b84d60bfaa0cc68904ed1fde3fb885483cb50240f2541790921f02a0ac0470151504e3488436a823207c465540f88e61712a06c6c523ae035c4648849090d502e0788226a8131ea43da54078a6a14c4a02c0532405500e0288260a8031e1c25f53ff8bc245b29fec07f2331477e067810d061208c48ef93fb8f4e1f3241cc05f089a1a040478839085d4fe632a9362a7ef046452a479b8cba011c132446d80b604cc04442bd83ba4d843ea8090816708d41fd87910f1e46948f991ef085e0af4159836903761e6c3ba846d016544a603b9128a7eb04fc04853f38d0209b29f8d363027248229f7d2590121058e0b18326a7db01e4990519f8a52467a950c077254207329f5c033027248249d853e9811e1ec404853e785ea1fcc3cd53e58cea4b4a9f1c08d24b2225c91d53e187c602b45dc53df8bd61da29eec07b25a94abe95791f8a7b7055c54152f38cba015497953058a1a4c129ecd17500be08dc01a86470eea104c208846d0ba213049ebc78710394f56334888aa26701e489953d390020cfa9e8c6750d414f3e1e783eaa79b06dc3ba53cb8c9200cc02d87910f1e46944448877049e220c9598319077e0bb49e4c8170fd20b2a9e3c03108b24d129e2c04d04c94f0e23086a2a7830ccc12453a18cd24e829dfc653067202249dec7d5049d4e260289388a403195490053bb82aa04129dcc3e306fd4ede028866706a2099a9dac8630a9d4ece027841ca76319249b153af8cd2015421153ada61602429d5d30b01194ea6339844f00661ae6324939e855f1ae415753a7806a023a985d25926154e96324866f235e4d8a918d231258700bc02d92c2a74709fc8b953a180aa10829cfd23101194e762ae85590b891ebe3d7824ea737496444b91b8a733191c9c853978a4e47129cac655082247bc23a82b124514e4e32d888a8a5f014c297488b809e222a9c8c41308224e3e2e884eb271b121c424881ca7170a0c99f526b8cf649aa9c4c28d0cba4e1e1a58266a70b02048d053838cf621f29bcc33526f14e0603f91a0a6ff11d49bec65508214dee343924ca6e719ec017812d26e54de6329824ea5c71954971537788de1aea3d7c7af0305) (q (ReplayFast.packedGroup 6 0x1ffc44e9259251e022467281cf03a254d69298cfeaa6332a42219530aa37084410791b3011a1e443c991750ffa0c441618ca9193619349e39305195e32dca8d8741196154ce16f8cb51afa0b0c2408b990506369422d9204aa5f084410791b300c254c4a97952b1b1554c6a958caaaa5f0b0c18887fb113a4a3c6b9952b8d2a4932a91c02d0b8616f42db85c11966328469b81392a460c443fd87ff113a49649478d2d00a6337ca96808900c254aaa96c20f039e07446d5c1c319ed098e1318dab1a1954ae92692e4aa4719b434a86891a5e34cc0308643089e4e7aa8ad2b1011936ae6d582631a4232cc12687d70ffa54741088129197d36ae6d5847704c63484659802d194231e432791ef0fa62224a8a8ca32a43017c93555159942193c01691ef234a2244a8a8cb10d12461aa8ac66f0d3e113c96e8caa9b57327c2db85c308ee012425583a507620b641318d210d6232cc10895150c9e09343eb889f0ffa4a3c3638d7b2a3a36ac664551d85d604bc188551580920844696848117b62e64175809d023e33028c6c16f0ef9357e09491aa84c734842db85c30422083c8d984ab08ee0144023802d074a0ec416c9515231a32a463c8c9b0c9a357c65182790cda1a241318cb0a31b0844161951d09022f6c8c6812919dd46362de83ab231a09e2a8ec2c3191254746a182790d2a1a246b98d79089e2e5aa8ec2e91721545602880470422083c8d9802d04b25454161951d1912339409c95211a860ba433d805f06221f7c13655218422083c8d9827f0506359c6bc81dd0cde548444692b127d1548622792dd1ae55476161820d090219349478bdb16a62f9c45182e9106a104420a817f19c231f4141845b19d9545602880470422083c8d9802d195231e464d864d1abe328c1418cb10cde098a6afc21105d219ec02f826d0fc21f948ba9259278e32bc0948c99097611b465581d1086a327223bc4771a6b16f41d5876a996734d4a8e8cb29a6b0afc1618d3499df33bc17582e71a9d33be2e185bd0b6e170466182e9235526be108812888ef0e941d882d90b86083c2db821108ee357c6528cef1a5226bc2558401005608fc3188d3f232e09346ab87d30d0201b4444826d05be04a408c8cc4935f34a4162820f042226bc2408d55080200ac314841e99df32946af83a507620b642e1820f0b6e084411e91b3133600ac2558d55080612046ab8a1b0882110c6ae828f1909334e6a182e71991266e107821119dd11de23b83a507620b64a8a85c3041e16dc1088cd305820b0c650823d236600ac2558ca9080632ac4cd8d7b195a547e21e8a1a93370b0c2018cab0422083c1608ca1236632a42db85c30956328c1d883ab13360bf464c82e70d8a27224cdc06d0d02266c63c80350886368e108812922c20b7c09593709b2f48340464cef84ca08f4313802a99a70e941d882d92a2a11dc66985b70b8612ac67789af1af6131c08586d708d2362626088550fa208c24d7c20f042226b44d7802a9af735ec23f847b195135ee65684811ae935361078211133635ec01589af1a9a26aa6bdc9ad135235362648d1899df0ec410783ab04220bf4a8f8d4d005633bc4d64d4d935e33be08c8cc909023262669c3a507620b64108820f080200ac31491b308ee54542e183ab0b6e107c2548d4d12f2334c65186f1052e266ca818cef19313536108820f23663432677c2e72a3d334e108820f080200ac4bc8629083e11d48d983ab0c9e09343eb91a5113e224437882971336540ca8f81190d8e3344648c6130d39266e0a5916088ef0e941d882d92a2a170c10785b7042232cc6a68477005608f431486311a6a32446bd91971b12107c254899b0fc246949d895229923353411e8d35196618c49fc87d31112266c8cb8d8893370844340806d133511de1d283b105b254546a68cb30dae084420084031af6362401d868100da11dc69a82bf0caa47bc66987d288ef35342018d8900da1a042008d7b0076189c108826504d211dc6d1828f192204e4221808d0f1e334e444899ba4ee09b493a8cd288ef35342018d8900da1a042008d7b00760ec410683ab0882191c6778d97106a20fc209841124be10bc2e8847709d61eac42884c102160b9c17e895101ae266a6cbc06d0d0208443f28897257609b49b68cd305be365c6d5c14b023d33be2008d7b0806362422086991a9a01b401d8c91053604e41a5834d011a33bc6d5879122ea4c12a8ac5c3041e16dc108823f005610042018627095654846598d7b1b1200eca8a8d3504ca0a041418c911b4604e422d952980c219cca93c647273d54562008d7b057e26bc23e8d972a2a548e3788da2aa2b100c6c484012a2a35eaa90c5b70b86100425584032a420b0432789af2a4632a465580412a4e32c433984412681549e2db85c3080212ac16089af2a4632a423d86f11959548e2008039090211fc6ba95232a4b1bc46bc55238582100c2008d730c9e19cc9978876aa43189c20184012a420b0c4d784811a5a35cc1328281050632246bc844f13555486107820d195232ac650864d04ca09fc1408283194e31e4658803508b60184339869f1122225c8ba92590826023c28081cf03ba068464d551f841e08444cd8999005554761608ca0aa37084410791b3195219bc11f82630056100c3138cab04ca110425d82810d3e326463c8897006a) (ReplayFast.packedGroup 6 0x224444b91a524b24ec49f4808d1a5a078c030805f1ace35cc9d18d4299073444107820d042246cc6418ca10c9200cc3518891112e469492c824f2a2e0ca40e781d903be327464d8053247d320e63e8211041e46cc985802f041e4fa40e781d91b5531f69ac93b086a302449f4813f1959015e02b8d10869f01842174057a61631f41a89313006a191c204882b082647e42808d13069e04e49f4808d039e015c02f820d1aa24a346704057869e04e4046806127d207640e7820f042208fc641827f190e339c02b9552990f0834643434f841a326c65b834f0346073c0f7808f00ba3272641c20d02724fa404681cf03b201846418c87a956068c1a78d0a990745cc6734c7d86a231e46438c7d0cda19bc33886751926325c6419189230e4fb413f82df18f6320409782bf240931f601d8647041e083435082dd112231f48ba91a5082647e49fc8501192a32041a78051034d0d46323820f041a4c4435082dd1122225c8ba91a524b2554463c8c7d00764fe420991f91902140464a805106a2069a988d3110cea19cc107821122ea469441586a3112e4964aa88c791916320c63e93f9047e32040289553880600aaaa8c03503c64fa4a8b554f841e15840e2554d8c8e19246aa80551a51552e12e82d2aa931984aa3c495083d55162299162aa870184a9fc1e3011d4a2610782112511549666284bb1ac1548e25d8cc4996732cc6ab4d918c561b526bdc6f304c533ce6ab84b11ab132ce6ac84b3198922763ea808890633644126426384c634423eec13d08fa2a4a131c2631a3d11de02e81d10111098e23b83a507620b641318831196633cc2e085b70092011429985c30956227416187dd090230046bd8ceb2a7e4b546734d7b8a12346a3eec5c10b6e012402285330586548c6bb87dd1aea35ec09e8bf918022a4c2c5809b15fd1f7696a8d732a4a193c339844b0fb95506058812f01b554fe2e185b7081210fc2558bf899e720c463f4cb3874a0ec416c847704c620c463f889d009234542db85c3009212ac0228047058612046598cf2aa1b1a3ca86827899e712042db85c309560e941d792d517f2339c2208ced0e820d6c6794cb3a5aa2fe4659953d9a2e110468e553397324f8e04e8a93027a3462659c049008e01143a0820d16a60e942db83af0b820d6c29c8be702fe300244ec02d0b8616dc63c8049008e01142558ca9196632849f18cb1113a1bc46bd8741193632a42db85c1195e14cc2848c00913b326c6508ca9074a16dc1d785c1196e0d6c29c889ca7c7193443b91a511224b546558441247520c64188c9e9a7b0184108812905f2328c3408da29063098c23b802d027234f4a998061106248c466889af05be0be46a5868104da368c3f08443234a35e412680551a6548c60308643089e4f8a418c06107f604e4161802d016248c44188d7900aa014c6998ced046a09343e987d70fb61dc43d0925901b205bc04448318272110c41852318c86113c3399230aa6700b496a81390586361ca9987e10ff60c4416f89af19964aec98f8d44aa67190c2e1820f0b7a16dc2e0821122ea469412692e5236635cc240845b082154666bc8d4300be19d46d14d918fb649649f44d3d82720b0c1318477005a0e941d882d90b8608342db83af1a7a091411a864f26c61f4c3ed92592a6654f42548d9107f601849f88089088611246ba8d9b00a60d6c6748339169a2f9c062816f0ee136462e185b7095254cc32793630fb649643eb87a10fa608d409c82c3010a00b41d283b105b25464044953f02a24f746c687551b2154fe016820d1526299c46e847f1af60314029877102de33a2a8cc00500b6036c23f9518aa7b1bc413155338c9e4d8c3eb87a102720b0c016953301b600149f886f102720b0c04283a507620b642e185b709522a4c0a893dd0e8254dea9b8d8308be3612a9bc449089a364aa99c02d2a66014c23f84750c9e4d8c3ed9259237e14943788ce91b26077c9f4846d089a546666693dd1b0534f613182c308ee0e941d882d90b86083c2db82112a3254dc69e91b300a2096414684ab19e654f42408d671a860d9439a8d80aa7b08345a98be70b6e1704a9e817f18021d04299553d99ca1d045fc845919d533ce2db85c3095608342e085392a662f9c5a98c010e1e05fc6794d3d810a0a4c3a18d3d1a7154ee2089539905e0232a9bc2c304c60e941d882d90b8616dca9b86f109523f7423f8b989a7b1d5469e55378586098c1d283b105b2170c10785b7042246cc2558b992a671bc46bd551982720b0c0428263074a0ec416c9519226629e43788150aa33098c14195192a5f0844a8dc2f9025154661318139058602143789518906312044185519874a0ec416c85c30b6e12a40a88fdd08fe2a4a44ec50d06722fa2131c3b10756098c18182df08ee0e9416c82112a3254bc016951b113a31e40248047195232cc650864d062247bca98d1a50ff5227616183110ff622748d2928f049a548ea91805500923202a91cc89008e34b2a8dc5c30b6e32d464982c3009212ac6be848117320274549551987620eac13182ff06060b7c23b802d2a3632cca91864f23de1f5c3fe831107620eaca8c8302aa370ec41d5826305fe0c0c23b83a505b2170c10785b7042246cc255951b2a5f04ac090551b80a2084410791b305be00b4a9795332a3654c416183110ff6)))) (q (q (ReplayFast.packedGroup 6 0x98c2e185bd0b6e170464792e509621842647c173005e34446bd8d0b04c6015ca94840f0b86083c2db8211236612946d68bc30506351402f808d0f221e3c3cf88892a8249ac6474d5f9afa357c6644dad80c235ec108820f236605cc0178d111a16015ca94840f04c6023425887910f261e7c3fe95411b5a323e1418c8e9b5b170c6bd85b7094a34441088a83254605426afd1331a85323e37685c3076216f41d585b70b82084417f8d5e942b12c46be4173942a1e3c44487911a220afc0178d7b04c6015ca94840f191e4d6425881730c231bb469b417389620fec8ba82b1005e170c107820d0b7a16dc2e08211236612943768d7d0822183430886511b5a12cc46e91ab19e2368c6a7828302e54d668ba82bf0562170c107820d0b6e084469791b3094a35cc37683f90822362c308865124d636346a288dd0506339c0b9cb43018605ca647cd111af6342c02b9529081e170c10785b70422018402f8d451a5e46cc14184a527b5285668882bf056235ec68580572a52103c50a806100be01746a28d2f1a020a0c4cd91bd00a235a467381dd01212856688802f1af6342c046440f8b86083c10685b7042232c46478d951b0e00bc685844907f60184aa89553057e34cc11e91b3094a35e45bf8a151436030c015805119da05cc3c8808b039e07449ac4173a2ea1dd40b9840eaaa732c46478d951b0e342caa88061089200bc2e1820f041a16dc10895531a6608f48d984a51af22dfc5fc8a1b0056014412e8ced188205d40bf808b105e103aaa9d55100c211240178211096202349f88da50f2218343cf954119a2368c09482f91a9555460308449005e083c108847d1af246cc69982bf011a1e4c3fe84b325463342a94c057234234729d2c455274a4fe2a8dcd6703c635daa8cc6ed1969545e046920d24d554563768262a9ff014c67453e999d207746b552ad80be4ab493553a99b3211546be53a5a2d64b8a9cdc14f14f535ee02b8d7b1a3907f6107820d00a20d2c0fe819ea6b3494c683533b9a9e351425d8cc2a3cf0bfc4d74ead805e00d46544c898caa4fc2640d1e701b531ee63d844d088635da63dcd7308b2361263cc033005e328246ec05129fd015e1318d350dde015a336d2d511ba116c227866c91bb322c2208c8880af098c69a86b300ae34441d8820f074a0844989866123660b4c46e8c791902323415f80392762111c3eb8c8b0f424f7463d954108ea1b5246ec3a5076208441078057262646cc1698d351a22118c230844f1a16364c6568ead1fba360c11a82bf27624f7493187d30fb60544666856124b22374058805b1a064cec2365313a626116c2308d74a62732342298c88a62311dc674528d8b8616f42db85c125ca362c32493b10cde4cba91fc0d71515464e1d883ab042204a48c9924c9a631e440444ceb897633225ecc05b00ba333c21c8cbc8cdb4b546b94259aa9e33fa02bcd1118fe015c131821117b2342c91f802f0cda0964675867300c236ac7ee84b1096634dc6608da302520be46934ceb8b8616f42db85c125ca4fac9d2805f00b6362c6a29321199531f66b98dab1a5909660178d0b0d32170c10785b7042246cc25282591ae635d425884b31afa3324a8d951884b300bc12c95291b05096611e802f041e0834108925f08fa458c41b8a1b17862dfc3398799005609649f48051188205d4673466d98fe098c688805717b248fc01785c3041e08342db85c10422100c3368d9318fa34c411e91b3005635dc252805124be11f42998ceb106e2dfc63381770f324fa263ed3eb274a017c02d8da11a9254bc667466d84c6344402b8c7f17b248fc685928d1a1a2f641318d1118fe015c91f93111a164a34201820f042208f48d9802b00a219b46be8ce518fa46e2319c6330da931f60178891112e45d492c93e908ee073caa793128cdb100c017866d1122225c8ba925926b2497c9f48477039e553c681466da56e4994336867118fa36ba988cd0b26164c429acc20f042208f48d9802b00a233a492f8ce4a627083c1088cf71a0646cc92f8cfea62300bc9f492c3011a073c02f805d2a9e33e4a978cbca51b00bc15f93b127d61f5c3ed805b00ba1ff492c831127d20b7c0e7954f135e32f291fcd0b195e48fc9468ca100664c2ca8b808d039e0174988528da47e100c1078211047a198c8d9802b195200b40288c9b251a545c23b81cf2623553c64e528d8f2249648ba8897260a4adc9328cb7196a19c433a86b31972328c382920ea47f083c1088cab22f219cc03091b3195247e601a95269a1704fc09c8cac97b331fc6888bd91a1604e464f4d0b84c61bbc68885c30b7a16dc2e08d0b22f247e497293a51b1547e601780611b5602349cd8d36a2f332846558dab80c24ea2685c2630dde083c10891b31a1632a465a8cab006a4adc03095149a17084410791b31b5635f46c586731a1536ae108820f236619bc68a8d0b805e499444b9259192f02340308d1697b331fc34c82630dde344435e8bd922c234441d883ab0606325c54f917919dd325e099813919312f661d8820d0756084427284e3232e4a2434a82ff025233bc5af8ba51852308c14b825904aa303c5ec83c12a1132560ab9160990f322c64984b11919320e03688aa98fb157c8be40579a22083c1088057190631e464491b318fa3202641cd11190632a43518139005e) (q (ReplayFast.packedGroup 6 0x2a323eecd791a660afc3ee4c8f991e35e46998d8708fa00ec15f865523de10f4650d16b0821323e2e185bd0b6e170464a8c8f24be458c41b86730f064ec49724c8f9ae634b43398c8ba6664ec24cdc00500ae08fc4d4899b191e322c64ac44708a635ca645cc8f00ae231436b8005047e26a41358c8b1ae612cc6af4c8b8422083c02b823f191600ac68888c52266327c09e85c30b6e00144d484a508fa054c47e4c8b991e34444cd8057000a08fc4d488c52266327c1d883a5008e0b4c645925f106e1e0c9d88cc1096634ba647c0572a1a2312645c04706a22e5a4cdc26300ae170c2db8005047e26a425288c50dda44cc6888c9f0762083c1d282111af211f44cd84030056011c1698d33057e54ca4cdccd10966361a462c00500ae08fc4d48d11041e0834462899b050a0a0464a8c8b194232c465a8ca9194e01043248453256e22448ba91a50826093c8f285010652326c02281a6991734440028057047e26a4462899b050232548c58c8f19160372647c5c31a22001402b85b7047e26a425288c513360e941d8828105a632548c58c8e992b32b46ba8d991b2a3f749fc866f0c8e4cba4cdcd19000a015c11f820f0422266c023802b08062e724cdcd11000a015c462899b047e26a41d883a505a6462c2e185b7094a323e9518a1508fa2fe421e84531b0d285650a8d7293370ac44cd8c8f1911266e023899a992732c415f8d32991f323c8b980dc991f10949518c8b857e12c469b4c89995a0afc7ee435186a232a2462c3b10756015c3448005051209e418188c5173b346468b897b8962348206ccd2507c6344a02bc057081e015c06c93dd1a2d03762e185bd0b6e170465582bf25c9015e06c80dd1a320014688826312f6015c67786ed0ff600e415f89c927621f5c3ed87a1106a2e7492f8cd2973b1984024841f08ea550466580490ffd272666882e71a951fee69382e71981015e688897b07560ec417e80d9074a037416980570c62266415f91971a5d015e68c8d1112f604f41d583b105fa0364002820f0422015c3fd802a9353083c1088401009200aa4bdc3ab07620bf406c8d19000a34446558ca3193204dc17387fb0fff4a248cb47fb8b8616dc02484a50ff62a842648a9e8ff702745d284c9174d036606c8d19096632fa0b9c4b31981036606c83a5076203741698d19000a344413185c30b6e05cc20795150ff612943ff8447087a35e23ffc13d041a1ffc44e809d26ce345244ecabf14de035c54847ff841e08443ff802a8ff7083c108804900561fec3ffc9a9057e34323fdc3a5075e111c22294731a66367c2928527057e369c676835b06722672207c3b10756479a0b9c425194632840b98cb10dda4a8a0b9c68100da084422393e5111e222493a826c81b30e9406e8d191a22098c2de83ab0b6e100406c8ca91946328421e806d0d0201042588cb50dda32c49328891111e45d48d2888923d221dc136830709960fc43038a1281b305cc1d283b101ba0b4c2e185b70802129400b8d19000a34446a680d906a30afc69641738762098c2e185b70802129468c8d1107560bf40b9835119de1bb42078d4b1a8619cc2239162881f1a041738cc9087a458c6684351939211f42598cc882e712cc64c40dd9a32084410791b30b8616dc252823d000a011c0158057193e0844107823d008e00ac8d98d1501b311f4a8f40578806345a002c3b1075608446bd9529000a360c0b98d9900ae0bfc09484bb1999015e6bd8005191a54a46c18061192634446858cad00ae103c1d8820f074a084411f80d905a63f7415f8351050e35ac3fd80dd005610046ba84431911037603080dd00a6110c6ba47fb9ad633a49f48797913a4f021a8cfdd057e360c11f820f0b7a1704108897b00560d448de91890aee340c6ce854d17390d467ee82bf1b0601841d283af1ad60374a9b87411b360d5419a8b9281bb0afc04693f10f2219548d28d75278253fa06ccd111af6015ca94840f0d1205cc1d883ab050609e464a8302800b322c64980dd1a22015c6bd9529081e098c2648005191e11f46558d3d2545001606e8c8b192613246888d7b1a16015ca94840f04c6170c1d8820f0b7a0eac2db85c1042210048d986ed25461e5c9728d8b057e36b425a87fb0ffe332c3cf91a524b204a4124808d06a20bfc002823f01b200ac0ba805319cd1e5e2e185bd0b6e17041088061096212cc69b91ab057e04a404682df0f2d4a8e9518caa9927083c1088c7923663ab206ec0dd191754a464581730962324a0b9cd1104c6015c6bd95290dda103a06ec2631a22015c6bd9529081e170c10785bd0b6e17041088d0b02e6112422a9537195635cc93c91b319ce4b9415f80dd1b5a1bb46c54dad8422547418892751995037601787fb0ffe1e7c8d2925901b60374124800502ea02220b9cd111af6015ca94840f02e636b465552a3896232d269ec4b31a7a32626d6c2630c2312c4a8c41739a22015c6bd9529081e098c0178611274a05cc647cd730dda28520b9c1730c220e941d8824505a62fe420083a5076209141698d111af6342c1078211191e00ac0ab88da991f0e941d8824505a634440178d7b1a1654a4106805308322a445a88bfb02a2323c673817702fe02443ea8248991f00bc03084b127e202343068791234a09246d1817f19c24c8467846119a2235ec02b9529081e) (ReplayFast.packedGroup 6 0x140b9807900b234749598d0e9a6700140b98079036e007400f8c8f010a347c106950b0c7e198c3688cd7052e35345a08b9701ae2f0a683c68b1a0e35146c78d009a0f32e40178d331a96341c1b58da89a67113c9d54cb9993a328c1b58cb899a305cc68f86ef010a49d20dccd871956360c0178461275505ce0db81730372361c6658cab1a3e324c98592c299330464540826f153d324e2308d8308b655946b941b98372347c649802f193212ec2598cb50dde32b2649c005089e016464793aa90f3191c20842738d0221f20dcccd12aba347a0b9c1b7000a01646478d1f07620eac63c8cd7011a1e443c791a523e609cc1fd817305fa01f443c8d5d1a6632c46688d07046a4fc405887750c1a06e42174879991e001402c8c79011a1e3c8f98673085e21e40de8cf690f3323c6d542739b0e355c06e88771a5d05ce6498c8f04e605cc6d5826282e7347c3778dab02e63f72139c005010a0a5c139807d191e016463c8d1f036e335c046878f23e61e448d2801d1aba34cc6588cd11a0e4fe49f884bb10f235e43298da51b524c346d34cd7800a003c9388cd71af7113c6b2cd650892365266bcd87195611846c186ef2519324e90881b7000a003c0428d1f1af6324c66a8cd71aca037466581191721359622784432a9235e266bcc8f036e324c2e185bd010a16dc2e0939b2aae33540028059191e35349f5811919a13356a928d5699270214ab043518dde347a0dbc005010a020403d81b7052e35ec0428005010206dc14b83ab00f60ec417e8059001e347c377954906a2352c6938d3f1946324c6a14351800a01641a88d611b4a34dc65a8d7d1927116c9f5435198f248440028059191e33543f29259011a335c1788b911ac60d4422d8c929ac7357422d8d5499ab19ec935826d03fb0bc466241b7800a01ec040807f00b2323c0428d1f2ac60a6c0db86ef2aca07f46b08d551a7e33146ae8ca508b64dca0fec1fd1ac633546688cc325fe33226b1cd650f1e4964444889719da220c9c18da499db352c6a792b71a8507f668f95651d5a335c676845b23ce350c67f81fd110633943f2925908ed33b666b8ead1962341c6a589c91af202c422c8cec99af334422d8cc8836f021400280812ac60a6c1d5807b07620bf403f8059001e323c0a88d6319ae06dc6688461199906de0428d1f1b3e118498984631a0632b46a394731b2600bc05882e70a4e06dc674878f08ed367e6588d071a9627246ca802f0162117c676c1b71b3e1e3c0fe847719d9335e03d807f0102016466b8cb11a0e33446a589c92a4d335e040807b19ae33bc54f4cd9999a340c6568d471aca00bc05882e72a3d335e00e8d1f0d66198c00f868d0c7e01ec03f808100b2497c6618cbd193219d4017808d24b2225c1b5869f19b219143828cd6a4bf02046b2878f11124aec6874d65a586327a6b1c00500f6020403f801d1a3e34fc6628d5d194a33ec6ac8675005e11849ba92c31ac21e4492c86b30d1a45d444b925f06d635546b2887b260e358aab1c00500f6323c04295671aba55a40a895631abd55a6652800500f633140408d3f00b2021468f956926e6558c6b0556988b655946aa5567800a0eac03d83b101020bf464780852ac633bc9cd5565892a469aab1c00500f6558668f86ef1af705446bd555f9a8e0b9c666555d897612cc6d286ef1b29556e3778d58aab30e2c0e35555809a5552646d18b1919366e0298d9aaaaf098c97255558cc60b3c1325179a26245e425d8d98aaa7126c90e5551a2c2551e0a380049b1f0dac6c7553d801e010c002553383420d6aa98c06f1ab245e46625529800a01bc03a8cb28f5f194c19c87aeaa4f00bc96180b12a3f06dc3c75519951a035c5565515809e125c90e550d87620e9410682110202041402682d4a9ff053402180a6a7d3083c108823f010200aa9f1c6550082482690491ee836f08dc444826d0c2e06dc3b853db88c219d435c53a58966345a4d7c07b135d4d9e03c8128a6b34c4ca938d74a66735646cc926b1a8d4c862ed83c90eb94a968ed92a3a24a0f9a93ac157024949c66ae844f1aad479e22d84631aed479608c8ba4a31744c48bcc4b522c712cc6c551318b8616f42db85c1199a46ac2588cca9b5b330c6a784b51a8d36762c281b31a09366e107820d24e135ee64783a5075635ec5448d2507e21dbc53f4d7b8b7a16dc3034d5f8b860ec42de83ab0b6e17041818a7b0232331466691ab19de12c40408cca9a9b45e46584d3da76254c41884d0b85d24a94935400d801a060a669c72d0ad932860ec85471071323e0028d11193e04bc09c8cbf00de31fa4d4c9f7061a26aa462c0410caa32849fc4057918a015c22084571b0923166b98d79089635da02bc0571b0d098e69b84bb1981001613180050b7a0eac377876a913b198402495468fbb54f468a4057887e367a002c263118a1f7400286ed1b29001602b88c50d1e22dc0028057047e26a43ee8d750c8e32b42e185b7094a34441d8820f074a0844142828105a632247ee9363234a224444e802b0806360c4cdc441226122767ee8d6b074a08341d78045013a33a41a993e306662d340668a8c8fbb170c2db800500ae08fc4d484a51a220ec410783a5041a0ebc1088c9f027a266c144828505020b4c64784030056011404e809f06a622743ee845306a233945338a5302ea))) (q (ReplayFast.packedGroup 6 0x32fa64ec8370f320234048805b00ba073c9298cbc992f05e41274c939a6e34ec69c8c7d8d661c1432f920e942b04ac09f8135243633123e3c1b7001e2854095813f026a1f1a50ac173036e012c007852301da2854046809100be01740e78ce119f2553c0ef8d48942b05cc0db804d0096013c00a852301da496444b8a1518fa017c9ed4c7da4b2225c3c891750806347c6a18ced19c21acc346930524ca3544338865f1aa61c1431f4a159a5a349c32393d0836f148c076840302e6347c107821127d206dc23a84a11926285463e808d0f221e3c8ba8889194647a46968d43047a220c015807b193931f6107821100b2017c015823d1a4d28560b98523036e324c076840327d231f450a4c939a3e0834108812b027e03fc649916b194531f668f84a108ea1e4492c9175112e47a49f28d42836f03b420193e90a4605cc1068211020e4874158812b036e21dc3ed9259142b0234352c05f1a1d06de90e812b1a3e08441068107059e100c9f48d291a4e017c33a808d0f1e4964444889711064acc93281b68a4703b42018173010a347c1068211005a00d40198031142a4fa409f80ef0942041c15882cf1a4e1a9490281b7993a0b7c4d740ef9a5a33943319555059e09a41a5829a81db05cc68f81b70a4603b40168035006603bc35cc4a11a2903be1068211020e0b3c9418d2c81db347c106821101da03bc63e812b0202554c07f8ca505620b3c41b86b91fb931f607780ed1a3e31f4030808d0f2245d464b8ca588ea21e46534c9780c202343c891a51a3e0834108810705620b3c43b86ef1fb931f668f820d0422360c24d95530292041c66582b1059e016c697808d0faa21da077c0ed027e03bc3c88c9681df04fc05e8d1f0b8608342de85b70b8208448ba91a501de34548f48475020e0ac41678877194a4b92077d2831a3d03b668f800f009e012c02680ed18fa11d40778cb922ea21e46b98ca71a5a04fc6d540ed809a012c00782b101da32e48d288771a1932e665c820f0f2220ec046808f0266073c68b8673085e14f48b081c51976074465e4cb98422018402f805b1a8a332c17c811e98fb0134025804f017a0834082812b18fa1e44046809100c201740e792531a0131f663e91750c8e32946738d2f057a4c144158d691b1a1d146c24ca580c219cc046878f24b247cc44b8cd7085d148e68f820d0422355c0308523142a02343c8925922ea469444b8c931946041caa6923a994711d424d84a11ab247a46aa4c939a3e0ac416788771a51285610682111925148e0308d1f041a08440958523005a00d408084a11aa9148e0958d1f041a084429181012aa603fc23a84a11ab20ac41678d5523d234a441b86b98f0621da291c12b0ce602f4106804f009a55346aa8d290a46041415888770fa61f6c8f98835085e104423484cd2731148e0278d550ce6347c24d8d590a4649920dbc1731a3e06dc09586b91aae35840308ca3005a2852651cd612aa633ca50ac673017a347c106804f009a355469484b11ab2126c08282b110ee1f4c3ed91f3106a285235cc12b1a3e170c2de85b70b8204cc09f86b9194646ac6cc9553001e4582651c6731a3e08346518ca7243a0414016804f009a0ac469686492681328e3398061017a00d495b8891111e45d48f98a15885e12dc9cc46b99a3e08346c58d830936554ca8a8105005a01346b982b11a5e4adc8d48876836f05cc10781b7047e32946518d8b0cde1ae495b889724b20234048805900ba073c0e18d008d73347c10782111ae61004027802b142a016435c4ca3817a347c106821100c219cc04687910f1e49648ba91a523e6225c2178cb919a2335c6be8ca3094221dc683c2b1020d335e339864726da33042084cd18ce602f4027804d1afa34dc323937d26da330623493909973347c25d84b1256e36ac65c804f009a31f265ccca7041a084464e8101020e052465bc2cf1fb9329e24d84a11ae9329611f8d1f041e0834108802d006a00cc6518a150976327403c802b080231f41678107093612c46ba4a158b8608342de85b70b8208449728a151ae5328e10682111afa285469b4c9d841a08446648a151981324e0168c92837305248b041b782e60ec41d582ff036e355c6b084bb03723312649c035006635546948a15894206ee1678106837333cc0a48124836f06dc0b98d2100be347c106821124d622ac68587e50c8e0ac492c808d005a041c24d84a1142a35d20dbc1731a3e08341088d451a9e36ac69382cf009a041c24d84b11a8d05ce68f8005191e003c02c81b702e601e40dc8c930376328c6a28d4f005e12c40468d4724b2225caa48cec837700140b980790372347c0db8c9319a201dc0dd802f194a32ac64e8cb9196a320c1b18645194e1ce465b41bb8cea001402c800f191e347c046878f24b2222444b92b303760ba4679954924ca35520ddc00500b219d4647808d0f1e47cc3c883b1075601e417f80770216003c0428d1f1b1634241fd842f0a9606ec0928157098e55249ec8d7c99a3001402c8c8f1aba32c46a58da5005e545a649c005001e335c6498d651b0d324e2278c928373347c359800502e601dc03c81b700b2003c64786ef1a0e34cc0dc8cd105be35ec647800500b206dc0b9807900ee06e46a68cb1194632e433992b30e0a222465b888f260d35360028059191e00bc046878f1112) (q (ReplayFast.packedGroup 6 0x350c67c84591a921cec3a38d5306ce35020ddc0ed1a22098c20180ef27d20af4647800500fe01ec68f83ab07620bf4376954903761a1c67785bd0b820d44308873d0ae210ca308c61108b235f4a8d92ac8c2334141b18d6c86a3323c04283a507561d1c1f6814f01b22a7215ec0ed26f6347c07686ed04c6347c9418b9d2752346422a84b51991098e68f80ed0de6098c68b82bd1a2203bc0768d1f08064fa4942866d06a2458409586a51a2a100c9f48211041e00ac11e8611041a00d404687910f2645d43fe8da3135e183416f841108ea041c15883108c2318446a14351880603bc9f4835100be016c6614351880603bc9f48d110422083c336802b047a0af40768d1f250a1bb41a84611841a084469386110cfe4f8a336c2bd01da347c942840301de4fa4688820d0422016403f807b142a1bb467783512aaa0b3c146810708ea19b401a808d0f221e3c8ba888908224ccc306826d198612d46a7466d99fe350c1b18d6686a3285433683511aea4ccc01a8d968cdb08341088d371afa00cc9f1808d05621e44083917526fd0d46106821106a20ac408384750c2249ac3f29259011a12d401a8cc88c23349c6a180332a724df21a8cd0b1a4e4f8c6a142bd81de34441318005057a016400f8d8327d201fc03d8cd8857b001400f8c8f1a2203bc68f80ed010a0ec41d582bd27d201ec17e8151153e1bb467742bd800a016464782631a2203b468f8cab005e02343c788890dda01646c5926b1a8a01e48c5426381de03b468f8263005e06ec15e861119590af613180331a1a347c0778263006a083410882cf0d72041a0ddc033006a083410895491d5a34b424d81ba84c701840778d1f041a084443e8351057a552424d95530292041c09582b1059e098c9f1866c857b0d4443e84251a2203bc07682bd22f2347c3fd823f017a083c1088079243600ac095840112f60184046878f23e61e448ba8d991aea3f7433c937d0caa330421747fb8506555215ec06107620eac17f82bd024a04ac046878f11121fea15ec4252262462c15e8d46942b04fc50a4bd9803e4852441c0b1279921f60308c8f011a1e3c44480051a2203b40428d1f0dda2e7443e8425191e00140a88883193244c25cecd1f0de603b2441c425267633bc9f9487d80f21fee690926b1a1d1f1e208916b23dd19fe23a8d068cdb33ac6be4523836e077492d87da81df347c07680ef06a21bcc5ce435181da1bb468f42bd80be09ac099808d0f1e222493591632665096612c844308aa360a12ccd73089235d20fed26b04da19fc6d741b98caa0af20dbc65526c105ce0b98a5702ee29aa0b9c17f02f2293a077c00f234203b60428d1f07620eac0b980ed2506358c68e844f08c2116c98991e7194e35cc077800f005a012c3368ce51afa464c1818cc9026606dc95692dd1a8506de0e781d104b103be2018d1f041a08449f49553020e350c0a482b1059e19d46648d2d10fa00cc895887681db34740b980851a3e083410880ed080606dc0dc802d006a00cc01893e9194e03bc08387fb196d06e60db80ed02e6347c0dc83510a4607f468f840327d2013c3778d748a4705cc07681b703720d44201852327d2013c025804d1aaa324c095813322c23322291c17301da06dc0dc83511a3e083c108852323661fec7ee8d991ab2351c3248bd88a47350c3e3805f1aaa3324099852301191fee330888a8a4735546778c9686a3347c65380bd041a08440078059010201ec083921d06a20b3c09595491a5a02346a193cb199106e60db80ed02e6347c10682110812148c0dc800f00b201ec1a8849b0dde554c083812b05620b3c04693e31a521fec64b43519ab2220c6a341b98a4606dc68f81b903fb1bbc6a3805f03fa19d41a88da3110733340998d97110507f6aad8d1e8373148c3238409036e03b42018173010a0ec41d582ff037234fc6ac8d6100be328c0268297232607f45d24ca39a3e126c107820d0422554c0158107025608f415893e31a5106e63e38cef0372016c64b8c9d8266023264bc78f24b2222444b92b319d906e666181b917b3017c45547c7810a042c8b081b9025605243378d4700be4d62291c1b701da100c0b9808127d2012c3e3812b1a2204cc29191611975148e63e812b08064fa402686950102191c09981b90a4619bc448889725b6469492c8509192e023c8b08bd898fb020496a4a15826633323e3c17301da100c9f4804d0096191c0db8d1f193a1f1c67492b70dde33c23e3c0ed08064fa40b9804b009a191c64e8081036e021468f820d0f8e1e448ba91a5194a2854a9783511fba21dc15893ba942b02041d883ab142a0c0c96e4a158216148a3e3c40327d2012c0268647193a1a54040808d0122016c0ef8bd92a5e148e95b81b98b8616f42db85c1235606e46cc41b781da05cc29181b7001e013c025804d0f8e285463e952f1926191c3518c9d801e224444b9175234a4964209808d012201740e78c9724a6336a64bcc972a59324e6968ce50c9235f4337869f112e49640488477039e54d263ec00f009e2854026804b0806347c6498d2d19ca3324324805b011a1e4492c91a5112e093c34f83390ce219bc6bf8d8118fa35f2649c00f142a013402584c70806021468f820d193a47a423a8155020a0ac4651879124b2469444b8877256e499466f8671260a324a651c08d00b6) (ReplayFast.packedGroup 6 0x321611893fb028931ee1e98224801b02c401b800c98f306cc1174b9d88d217442d74a158b6216e44e4c71d28d9237e1e8838904a650e4a2948bf8bb6086a43ec3db07ba306455a887d18b2476c3e487a911be171c2f085df117d27161d4839f0da60b624e1c72306e5237e1ed83dd1832476c3e687870f4e049443e8c590bd62ad4086839f0c0a181c26394a118a611a426087ff11be050c1748ef525823b9c0de81b118ae166c58f49af8e5a1d3246fc0bd019a089c5ba487d91be0f6c1ee8c19156a043411887cd0f0e1e9c3e488470bde0e7c092887d09a625ec4bfc4e71dfd25ee2f3822691bf0f6c1ee8c19156a043411887c90f5217bc1d4839f16ea173ca7c8bef024a134c77f84e70da60f24890821a917f2dd462983c91107033410d487d817a316455a8c1909a6050c1848bef01fa314c273846929f6130435e86d70df1219e1ee86e70ecd1ffe3b286d71b111fe6395927e831703c41ea82530712452c14e83ad012e02741a9818b24311f7635787c784a60a7235cc39b0cda0f92352c30705420f941ce866d86be0bca24ec04d059e09a2247c48f093a1712308c0350c8e22fc3398647247600d4448888f22ea47cc209857f069d170e27588670aa117060198649117d16f602f92b28b6f45d48d29200881f01cc14492a686a3010432a841284f3138c97a426380e205840f681c883fb0ce412740ef801e465a076d2cd04d9037603b81cc80b3191c22b88aa80af03b463f805700b201bcaa3405980b2347c06e826300ea03bc68f805901ba098c03a81fd1b0a333c6bb889d0966364a0fecd1f00b2015c06e826300e6025c038807504f222740fe42798b7a170402c856f07560ec417e82791b06103c6818547175509e668f844508ba332c6c386ed096a362a131d53d000a4a241319283232e09e46c28d8308a235ca13cc2791aee11146ba4279887e10f46c941fd9a2a03be68d843f1a2d037602b953d00b2347c107821101ba00141318cbf1a3203bc0158403274903be6888cbf075608fca8189c505ce343a06ec3b10b7a0eac2e0807500e601c404b809505fa15bc5d2930104f233ea02bc0591a3e0ec42de83ab0b8207f40028c8f00ea01cc037807105fa15bc06e80ef06a235746ab8cfb1ab6015c2a38ac286a301640fe8005191e0eac03983b100de0bf407780dd00ea16f42e080710ade347c4e4805704f22a0404c933884f333e41738cbc80af015c44e840f088e11746c240ef80ea16f42e080710ade2a7c53d8aa50132367452a40dd83fa001403a85bd0b820164038856f075601cc1d8806f05fa323c68f86ed01de33bc06e828f14f503be03a80ee81bb001403a806f075601cc1d882fd191e33bc13c8a9f154a109c06e41fd9a3e54f40fe42bd8caa01042db405986a2016403a953d0ffd036605280a703fe0a5202cc0ed18fe036402c8d171a3212ccaa88cbe80b30364a9e866d1a3e0ec41d283ab075e01cc03782fd057a01646a28d8319964aec17381370fc61a943fe8c950622198493091fb25060ac406e852704ca09a4145835680b301bc65f866d01b20af41d58073076201bc17e807100b254f468f820d04221ae48f286a5012e323c09b928301fe04043088d75056211d47ee86470b851ae61fd8d1f0882111c6ba8d471a0619848fd9283046e4aec2938cad0fc23f7c67446a5a3ca025c33fc119153d0af60378cb281b354f406c8d1f07620eac44e8263057a0014039806f05fa1a9433f8d108d4b01bc65f467f80e61f74687934f05ce025c54f466d81b23472308c20d04220b3c07f45c380821f1a2dbd30506724d1a207d55f1ab10d460768c7e84f3323c1d883a5151629ec14782d284c70534aa94259808219548f740ef9aae3584037952281b31a9c68f86ed0de603b4077800501b209640fe8043190d03662078cd5081e0ec41d582ff000a083c1d28211190e33bc02183f104c60a4406c89bf138600aa131c20f042225f44bf802a84b3321c00283b10756051c144830304f103be68f86ed0de603b400780ef03fa096403980791919096612c9531190909661d883ab05fe321c0378cef074a0eac04b83f10e8e03645d141fd841a084407f81bb8da60402077cd1f0dda0eac2e186f301da0ec42db8c8f18fe01bc03982fd01de54a42528cef24162a7c550835109923662077c01d001e007c1d785c124c2480c336950a81db347c1d785c101da03bc13181bb0c2207f411f86890de60964200920328e6542c292866d8e761c2a0fecd1f01da1bb468f80ef04c606ec0fe861198f65524a9b41fd9a3e03bc13181bb03fa0ec41d582ff1a2203b40428b9d04b24a0c93c8005191e01641a8815100ee19b43f292590c2200bc0188c9a8cdb49ac99984491a891846308844919ce11dc6804611a622340a1a8c125231644c425d8d82857b04acaa98c8e83fb362c22184491afa55246cc41bb84c6344407780ed010a347c1d885bd07561704201868727d20af40028c8f00b201fc03d82fd0dda06ec0a88d5f086636b40fe857106a2366422f8da086a31cf41a884b51a060d8c6b54351997a0d8c66341fd99de36b446f88e30abe07f43f087e524b218441a88d0b051a31e46448089096a06c465e46118b8616f42db85c1196a46ac684802f11050d4633d80d90ff106ee20180ef27d20af40028d1f01da01fc13195490376))))) (q (q (q (ReplayFast.packedGroup 6 0x365c1f583db07520f440cc819326b2318c5be87c50ba60f24466875f0d7a0b529acc16d03262df49a7c3c922714d1e6cb943323162f028e3c4f90e521c546c643eba38e0faa9a2c4eb190d4d0e7fa836520354cee891822aa67316742b95333888238fa802c56b03d10fae6cb900517820e241f5531b919a1d7a802c38507d506ee0dd82d285e33fac77b82f120094a3603881c29ac30eb416943eb9b2e4c6c129933307a20fac61092dd1ac20a74344918700f204346e08ef71dfa04e409f8e751dfe4e4c77d844318b135861e883eb2636094c9998c21025601cc99c8b271ac204340d88ee7251a070a99cd33300e64b9498d828925ba0f441f58c21025631646b0810d1dfa3c247818ef906ce112c77381f51e014cce8c5931aa63f010c052531b87a20fac5e05313a4a601c405153118a1600320f2c3c903ca44e2986c80b0f754c2e0b68206a60b01e403e8ee6a60301c40e452c9a8ce4b243b3427b860609ec17e4f1980e622da75ecebd1c3e04b478c52ff853a0a54972c07304f94b8e039931e9a0b1b4468251418afe4502966c1b106e135262f28d48a587175c23f875ca3c3021c5e44d97a38e365c18585ad1a9a2c4c1bd838923c14ace0558df49b2f04ac6cb9178a54f0dec57a48b391661c42946c32102c20d4a944c3ad06b54a161de875aa4ff0e641f252778d924dda93ac71d03320d62938c25305ad096e38d825b06b14996129925f8da60b5a92dc10f0fdd491e93d8882a46f032c7495215a58a220a8f0c12b1b51369e1dd88828b5b0e2c2d64ce98e2a33a22d6cda723c216b40c983d30256485491b830d137626dc1ee86e7248e219a91bc3d30dce53142d892370451491e3578d850e561bec37a950b09cd48de05e810f1a661f343d38143098e48b635786faa457126c27352159ada1b9ca6285b1045202f40878d330f9a1e9c0a184d1179148468c988208b5b47846d385ad23671eec8c9d1231a6516b68c986e710ce531469987230bda1f343e5810f23661e1c3c285aca41f1d7435e920b8d5e1bd28d9d1b3171d480615283dd0dce219c6b5869322b947a60858302a3cf456c45f51e58b6251da8f0cda7238f04ac6cb51c18b8e44d23f8c3d104be1c6c1aa42f3a2461fc41798816a29b01bc0534d7581fa35d26d3c12b1b4d1fbe8a687cc8f13050c3c487ee8b5b06f42abd1ab084e16b42ab51b39a2e302a8d5c4d12353109c25f5193970a345c5ff5179821e45e28c5c6af04a60a528bcc12b1d59458e38691618b2e13cc924439b8bb61d72177c39b05de0dba89dc8c30eb944c61078321227536be2ed83c91b5e08627e5d07b1f960d8c8594fdf821a08c2756c1251ded36be8ad912e9b5b533c3f687c09b5304940878ef89b4f043c0928ef91e160f8c6ab4da58e1a1d6a16dc3d10da2097c16d4d739ae61f226d1c7bd07d1368689283e89b3f20f429b4d9d87a648b26a3c5d70d8a351a6ccc4eb1739365e433872b0dce0f741528d5d1ad6519490d914a90df21bc4108d95a246476a6b3c3ad07460ec46b34d93837a2cda6c7c3ad07460d526c6c3230e15362e1aa835700a209926c4c9b7137618fa3dcc7b9104d361e1bd8b049b0b0c8c38a87b69b07175c2ed8b8a9b031cb48e04d7f864200aa6bec71b0e9535ee1e8913b22aa0c8c31f4d79a952476a40fc30905420f1c2eb86c5019e343c3f7881f1a890bce1798369045535de46488491a8935d62f382289ae71ea468b4d6d861a2e7a6b5c2ff1ac60c0a6b4c19306b5359e8aa931b07653596185830d17c1358e03c88b6821304247498ffd02623bda6b0d1e12456452a6afc13b1d2535761ee91809ab70c8c1d94d159a2a0d6a6acc2a90c7d355e092810f1ded355612f82d69aa74a8c8ee4d51a24a0f926a7c04f084535361858bac8e0f1c1c31f4d4b80e609d26a4c19d0451051608884cd028932ae2f28caa9a8f033c6a2c4cd2921343e3628d0e9a870aa49bb4d3f90520f9a69dc70d0a6d34e61ea80fd05b134de0d8822a8dd31ba49bb4d33821e08c2697c82107c934b637386f49a5320a41f44d218daa1acc37d4d1d8fa22e7265dc3d31975346e0de822e9a33066429b4d178bb653b268ac3ad05b534461bd83e49a1f033c1654d099a061bd2683c3d3222534161e8825f054a0b52681c6e10dca18fa680cc9328fd33fe01e93be8c231104308488d8cea223267dc3bd2a0933e61e2950899e7017ca9f4cf1889a550a418c039106133be339936c99db0a0c9b744ad88a612b264bc5e5192d07f632981fc99d713cca644477806211da674c3d328a9339e1e0943a99cb0f44a294cdf807a4f0266cc03925c5335e020934299ab00fc9a24cd180ca49da278c3ff09e132ce1e28cb2942b168c50a48bf879222fa667c07529fd3336020937c999701b49f94cc980fe553a663c5d32901330e01f930483df07bca554cc1878e526a65ec3d5281532ee2f294349973100c9234875841a21d265bc3cf04491276331849c907b015441e479b851e1e6a65ac055246d32ce2ec950e995b469c94182d29957444c11380b5032d329e1e485db0f52230c10c9451225d32962e9817707920862651c4a3094e16fc05e853902da085264dc5df09be180264cc3b9061a0f92441c5d91105325e0ce8c958e3a14d2649c0f1288d323607994d083171abc0c54c898b9e17da643d1c7045d) (q (ReplayFast.packedGroup 6 0x61c0b555b195420c1c54955a18612307aacfd59f2b410d368d3834d0a6d56be89191dc9aff45546bf83b29fe30bac1738ff0ab432e8cad28b94ab3f5684acf5137877a44dc942497b81e625eaad6c5f9033608c2ad5c0b50086040aad4d2a30461569e09c92acab4b0c2453f55a386162b9aacfd59f14f55686186830b1721567e1838a78ab3b2beca4b8b20ab37179465e5599a872565e93d8d1aab2b006c00781a6a6b71c4c9ad559381420552ac8c39f0ed1563e41e94a72482129aa9ac5a30312082a1cdc3c90f52230c45f839b017a54d2ac6c1b327d231e2176d1231016205c11582ed06d9562e18c9552ab130f3c94c4cd78882335a8b5d16b036d33ae2f28cea8a4700d429147d5811e1f548f75575aa7a55d431f55778cc609a206ed57701b9561e3aa8f92a77755dc9dd4d938362364aac2cbb706ee2f0212dc38904b5560e2f28532a7cf0a849f3558181ee0644110557f86324f9aabece931bea04b477b557b8022003c09055798bda1daaabbc0210036047a383d1470e0e1712abacbd9004a047a0b3c167064d55ce6278b1d0afe3142193c709064d55c618c939aaadf0e4c10455678bce0644ab34d7587aa35d2ab6c10d190954960ba9524aad7463ca89550f8632543a19fc3b7067d55a60bc954caabf1c342bc955eaacf03e4111556386ee305aab0c3bd0eb9557e39187488e5f1ca4397950aaabb0b841b6555b82f25382aabc7cb101e4b32aa9c2a1077e1de269cc6d31a714b3618c8379259955461e1875eaa9f188433193ccaa9b1f24401833eaa8f0de419f5247a48e34caa28c3771aa1502e011801d281544e6a289138aa87095c16b54558e325152a9fc3930d5e0a6aa87c3c12a1e50e2a9ec023003a047a3f3c7e7114954263969508aa730de41b85537879a54ba248c5e30b8a124429c55358d7a0b5a8b3d16719cd1f0e67383190f8554c61e081750676339aa97c3db2441514e1e0943922ce514a19ec319067913f627e870aaa5b54b409e813f1b7954b676d81391cb154a636b9512aa4f46948f7521586164852a62d139225e05b4a62552582f22e32a91d43922b6331aa8fc37d26e6339a12ac255013e0a72a8dd15b1b2d545e11e823f0529545612b8720aa2711a426684c0aa1f05fc9ba55098b2a499aa82c8c10f760f0489c8331225d540e1e683f0a9ff168c10354fb8576205aa76c17f1d0552f614a94bd0535535e0879512a99f049473a54c9a24a346aa62c70d275151ae36b86f4a7cb4f943df42f7879251aa05cc2f7017152f602394d6a95705c40bd8780a9531c343a5548185a6198ca40404d85aa0134a4dc65d04cd524638984f4a903011c133547fa2463f7aa3bc6bd094d51b6386874ca8d71ea44619139066e44baa2ac4170cd5514e0bf94bc9ac71a246b15451867244baa1dc7190ea550e61e085d502fe08629e0c82307cd4cf602a933c86771efc402833aa73706f41b8946b045d4dd68b3833ea6b71c6431f531b8bb60f2498d88bea4a70b6416a804d26b548ae01180150201443e8878bd8a3c304d46fa512d87720b22165c3b90595447e00781a09b030c0c17f8079243516b600c800f02050fae1e981932782511a1c3c5ad223e32ec1f5838702560e2437391e11b02219c05581c70b4e1cf44638e011bf6377c6ff844b225947b690883e4a23f0e2c1f54d878f7a32622d6c3eb1b0e16b41c3812b07120f7437391e1060a1d9c05581c70e7e1cf44638ddf1bfe38046fd81b108962cb22d6c5ad26e9361e1c283eba872447c1f583d3070e494c373812b298a16c411386af0dea48ac37d43eb87d6361c8f68d32a6eb4dd45be525382564a9c05591e11bed47b63e491230f52208468b8ae316fa0dec64c4d878256361c582939b036237dc7c3925323d950e688f85ad070e1b9c9ba8b7d226a16c4a62537587d64dd45fb511f870e0f7488f52a7a54e2f029cdd39b160950d603e8300a8170484a81540984e20c029bad1b31a2d4ace2f193a8a2f3012c0268358870f0faca04838722f24dd41c492b2a363178c8d852b382564acc8f0d1e115e90abe2db8890817302e41574387a2f216b41c38bc0a8130e148bc5375a6ea0e046b253fb89f617126c3cd8717ed4fce1dc83e8a7d31f2c9f2c56b03cd28ee51d8a3f00554f6e10691470bce28fa6cec71d1b394f1638e85e527b54f069e093c506a54f061a9866706ad45e605683eb22f235966b293c118414f8e2bf9344a7b706749d453d98f9e0e728b7c0bd22dd4f3614a829d00e6461a91ec2a124794f2e0678e92a7830c2c1848bf6a77f0f2c9c153bb80ee070a163c2a1058d4ea62ca9126a26f44dc1f453a588f63332251c5e309454e6e0438bfea47b0f1c660923d1a1d1dde3bb808ea7331abc37e466d8f921f343bc87f30cd94e462ce8750a6371f1498d538387b60fba9bfc6e30ecd49de36f9276a6fb0d8440b5377841608042ce81cca6eb2eb41848b9e828713340a153738f7a0f9a0a1c11102854dbea0481eaa6c317549b0536d8baa0eec9b0c17704314d660868eac9a9b35345e0534788464ebc02782d2a60b005c01481a099cb033410b43eb87d60f746724d978792220a672cce50712365a802d0050f95365e1f583db1b2e2f02672cd9707d60f6c610810d074e0f4409593471782094c67283530e1a4d6459381b1260a46140928ee6a6b3) (ReplayFast.packedGroup 6 0x1aac210841f0bc61cf445093930de2138c2458563213a43c476b90f3005e0b0c09c92ad20ee4b7c53c8a5105ae53fca4d45638d561a1446391a10e52158c2b3910e9143439421d93851f951e0e72693851c2a58ac21d83631bdd1bfe13c84010842107c28084751b3e11142268e731cb24e4caa486f11b7a39bc7118e710586192c35886c711422294454878326c6383c11e949b04ca0ca41e8871105b21bfc6ac4d9f84f23994224806121f64e4caa486f109c63b8488390a322120b0c09c8a791a1612ec16b907f1e662f6603c938a84f309e4732844321a509e621f844d1c79038e39d80e304f2413450ac43f20591f7e03682e924d61f7c187472f8e5e434c21e90fa8e5f109422296268dbb1b7483942798d0a10dc81e40e38d5658ac39e84010842107c2f1827901c628542718d9f17b201d4b18872f004602b48414d9f89c6178c35586d309520b5c237823d0ff12f6639a90f50d561a1420f8a1509c61084200962b0f363bc419a86531dae00e42f1850126f21f6445487110dfe367c93a80a9003a2f64a85846f0951367e4c08b932a160b148784a15a6624bd4996907700e23f141b1962a81c709e4355841f08421cec9c980e31de21e6ca4d80f51e1e4cc4055914d1e52439450a813719364ba2071c2790d56107cb1580e301ea4cc497a932d20ee01c41b18fc481c709e49c986ab084258ac39a873b01c64cc405590f521ca367c19a84d114f9038e355841f2c561cf407180ad207a420e355841f0842178c20087350e7601d497580a9275206246cf8fd3930a0ddc4c04f0fa5524272778d2a920e109e613c8ef1088a4e4c8224ef18e76413213cc73b0d0a1aac20f8ef11dc23c3c13c90a31e3241fc0368fd30dda1b4c884879b1a160afc8394fd38e7643ec355841f0842178c20084a90b7611bc64d86ab0d0a133c2138bd3132a1ca431f4279913a09e437890a3220e41fc88482c300da342a787c12b229a3ccc09790a29de3111477886ab083e01c499684e320893bc639e86851de23c647e54ef18d56107cb1582790de2138c8a68f0f06c63f4c25d8ef09e1f420c25d8f0eac6701bc05256318d561a1425488c7234211bc3948bd8a56b00bc95a562f80660232b16c05f0119484e3409212ac571cf480d5629a15a10fc8535627a19a10fc872562586f62bb2b11cda3222158862ef9498ac3f43ac21d91732c3b3f3c1b1907eac37177429856198b721802886d6192219440e7ee9103066a42ca8b4c50722d1447e00d911eac33441c28390daac2f397473287551cc141be2dc86048dbb41c421f906e8cef19dc36e5615836253bab09c5e10451449e2ee8593224d34561e882531a2958462ed85f322e244baa3bc8810f52230c45f9321017a51dab07d34f24f608bab06cce724f631e2b05c3dd0ecd58263438432aa030464a20518b87820862849d09308b6113c8464ce58bb233926c1c389231533c60198cf08dd30ab437447f58b9a360a0fec03d03f913f61e09500864b0c9427e43b18762015c35e83a505b102ce03680b28d4b1fd4352532380ee4c8a9cac041272951761ea945cac0f2e242bd8b86ac0b581462a8589163d58162c68587164557661dd95d8ac072ee42c08bbeac0338cc2298e5aabff0f1c3ad55fd878a086a6cfc1990e3a367c93a55fba92e2d3aafcd5f1144a15ec510513b877a44eaafbc59d22f949d61c59274abe316042c38a42abb34dcc10d5121a2b6525a653cca7117e0eb4890557dab7217e2098d57d0262370409c8e74a3c3013c20f4ebd9d7a372eaf88dcb027239f26a7c4a11a9d2b0eaec8a5b0b062b0a38bd1e10e2e370409f8efea13738942208e26a127424c221909aabeb42a422190aeabe757cc5e2857b178d57ce2c38581179d577638d95dcab6756cc20e55dd84be19aa710d0b91c66577472d4e199c4238642208e1aab9b573429c55f1825e04cc6dd55ef8b7e16d429a55ed878a0862af5c3a7073e0d52af4c1930415579e01080130205579638e8538abbf05940d0521f847a577a8bcd179243d57662c695d8a9ff0664a7f4d4987a63522af1c48114350c8627b832089eb0c8c27a50c388b6430aaf0c3bb043542e685c90cf0886439aaefc24105a957762208e40a173113c22d90b8abb74e84253472f88061a44397917cabb3160453055d786162f6aaead1a70836471433283588cb3196432e8354aba7196c21055d1aba22c8c2c18c60aba316242bd8b24ab6b173c2e585c9170d56ce02a95b49b6b36d470b813d1c51357ead98d5e8c67189431955cf877a0f9aae1c23d2b8557368d38358ab97107c00a863ea613266447489bf061226924ccc99911c20c1c46d4999861a0c2c4cc432186424c22ae4c6290c6e1b526c8c6211b21571e68d8aa4869b0d2c1a64717a3c204cc09b8dfc89eb1c5c27a4521aa0e1b5228bc5210a2d2e965408ba506162ee2ae2c39f0ed9570e11f8292a1bb437487b844f1c9d5706330841a9a9f19846a755bf86ea0f9aadbcf031e0a3bf477d8e7508820b0c2408bf8826304cc0978db2825b56dc098812d1d3556f60de94ee825b04b46fe4131826204d46d955bb80ea011c05355b9833608baadbceff1cea04ec6e051e19dee47847fe54efa9de08baadac3d1009e014c68a55b3ab663a6c09c8dfcab6704f409f8db29abf3ff46af8df4830f18b427f416b8642))) (q (ReplayFast.packedGroup 6 0x2244447889722ea47cc92c8673006a49f41bf834f082213ac23485d110c932c6030803103ba023a458c01324a11dce0289386801322b445887730f42002406d4ca980ca342a1bfc05d03ae0dfa449cb290d8a2bf2446c64708b649f2426c69f256258b2351c02f027602322c8c48108210dfe22d93a6861f191434e421d8d023344895825881db1bc407684e509be32c2076c21d09ca137c0828db309ca137c0828e930de21bbc2f792d7061e1a8c037884d111a03b47718ed51d6e3b3c323889306fd03b6082888d00de213432185911dae3ae4768867300da03b434f82df1122223c091917523e600440528ca911263b82654ccd5257e3a1c0f68e8c8b23190c082888d00de21342f78ca91d220dfe03781050cea1a7c448888f112a45d440a919b06fe16447648ed319aa3a1402281f9014916468f9867500de4a1c00880a503e63a7495f8e8886ff01bc08280ad1d324a1c00880a5039e3a7474a859107c60dfc5f78c53284e2dd2654c643020a22342638ca91d32224e03786730d3e223c9438011112532a6037810519523aa402388938b4a0292446c06f109a22344498eb308823ac2449c8931d3219d43218441113235626cfc2c123dd35660378ccb05be048c00880a526d207fc74583631d7d224e449844108963b2a449cec908ae3b4a426d1a70092107c20e932d109a029433285dd052a07e48378534911b3b54220844b1d9e213476f46a3861e4b5c27284df020a3a4c37786a311263564024841f111a190476a8eb70ce632ba6acce9908823a5a446c64325ae22347598675195d223633984410896223474b4ce5803211ca446c88d1d6a32be44c92ba912739ec220844b1cf239f4446c0490b3e1072351c4e509be041426388930c9232a433a888d0d3e3a0444882c1234a1a8a654c6491d6e3acc1608673235e1a8a449c4df11263adc7408eaf111a469c3238ece9127190c4498eb31cf62236032888c912739d432180671d22223617380ec861f4b5c27284df020a3a4c37886ef27da32a4657830f1d1e19cc08284c70c921a7c448888f112a45d48d291f323361a8c1608e8100ce10bc25c888d0082104c9c78ccc911b01cc2f7888d1d9e3b7c024841d014a14040e785908d472fe45a8824b23de096423485d9078200f4a0f8484861f32a476b8ed51cf63aac16086a315222e5c4498111050a1ff476083e3061d32be0398ce50af2112c22b8caf1d9133960398e99088222347658caf8092107c9968665050a1d4a654c073008e0a04053488d911a012474b488d80e602942d0841d1d2d213602480a50b42107210ec4e509be04147498d5909ca137c08286f10dde131c36b8ca900c232bc6cf8673043a04cc750888d1d2108763398061010a04145488abf14de2a0423483c5052e469c8fc85d9090a3b3c42692310f8a00c410e488d8c862234076888f061247cc67292129b3f137c27286f11963041474f4caf889e3a7a654c4e509be04143788d9f1d321a3496a84330032003c2f486b7195232c46578edd08b237747664caf8bfe4e72654c45b08c632bc2ff8593083a32a49ce4caf8bd23b2c6578ddd883a107c28e8dbd8cca449a6cfc4e509be04142638d9f15222afc53784690d8a1764243884d0f8a32ca6cfc1331d324f7473a4d5989ca137c08292691d32137c27281051d26137c27286ef0de2041474f844f0ce6131c36b8d590266367c75086430d3e223c8f9834f19ca0c341848e7505f202b460c4d9f9d4204cc22786730dae190c34f888f23e60d3c6728d9f04fe44cc73a4ce597f22d4423485d92a2621443d488470f56339424284eb25b5367e16093ed1ced35662278dab15022a4455f8d5904fe1b147574d59889e021414e91a7015a2ad46ac9231006a3b441f18ebe9ab33b8c1f18ec497670e1490b4b93879e0882457c5e325de14e2076c67501d90bb61db831907ca0bb441048a582ee4f949b048a18da61be2436c10f09a656b23eac823104e1ea4461884b0f0706a4897477b87b61da2397c1b123ba0de49f44729806a193420946ff85821f52342c77b0a8e18542c78711115e21b229dc071008a14ea2b3c58121f500b6357802c8ac7159c463443b8c2a1c4213cccd12a821e843f140e3a3e20222016c68501c6003c45b873b2c56038c13c805300921ca439a873d00aa0d64027802d001e10ec37986f105ae158c37f872f1ce639bc711833505822e4a397c72f089a018488590a31efa3b8409c8cfe8e5f427483b8ed72b4e43ca21dc72906b21cbc212843b040e2ba4881961f08be39cc19a8e0e8e5f1cbc3c190eb089243ea3c1c44d08be4392397ce651cb2111472647298e5239940f08ddc8e53078c0ee8f7c8dff383c839844d20e109e6071800f0d0a1cec13c91970dbb1cbc87290c108a243aa13cc0e304f2010c379804705ae1cd439e804506b21cec29b800f2c56158c36e86ff0e520ccc19a8f7e8e532ecc5c982c122191bfe851909d087e42522b1c685232d09e634280e3001e1cec13c8783232e1ca2071c6ab0d0a1cec07185630e6a58ac37f87830e5245cc21d88a120ea0d8c7df48a188b25872394d0c108b243aa2b1c73b0d0a1cd4355962b01c61bfc2b190eb270a10ecb0e45638d56107c39d86850e6a58ac07186ff0f06117c0f18563092a128437690e5214254b476d9101270a00bc956907a8ac7) (q (ReplayFast.packedGroup 6 0x40341f18ff8a0ef423483b4eb791a2007c94e8017269a029c837840308021d0c39e84e50a6e15cc75b508d88ae10fc841c403206541fe83788d1080628541489077087e115c819507788061004811844b2039285683b906f080640f42008a14a0f717843025077a0de100c83b900f080210fc806507787c6100483b843f1ff141de2018ffa8dbb41bc36e9071880610fc228902e8dbb100c20086dd20de234483b907b20e2005c00f88d120de100c200934d253a1d0c39e85730a6e182475b507ba0ee100c200829120e341c41f1908d088a423a83bc403080241dc85d845d216d41de2258445218941c620184012c521114852506fa0de1abc838507585820962502c9fd08162812838c401204241c42209046a0e3100c818506f880640c4213892513213b5e01480170802101c76b81a49f9742e4226846308b242ea7bfc5ed0b893c3e21f844b1c693b5e29885e5033d3adeaf88a4d0afa2922492c5ed1dad234620088d1124a11346c4c43f1bf1268622b8e42924b234449284030802116480e4925880637ea468c403080217ee8109031088637fa0b7c4b120bd019e033802d02de17844af416f805a019c0b78ed887ef177ca7e416f841a257a016c479005a019e75b8403207a3c3c21f8ecf209900b623c862f080610047bf802d1f96407480f9023089e112c6fc902120de23442fd88810f52230c9a7912f26421c3403381ff03ea40347c483631fda3c642008fcb0806407423c8f7f005a408c22588d10bf622043d4934f089e37e4810901f20de230c990912f0e1a019c0ff900d03ea3e241b18fed066e05b41408ff907360d6416189a080cf1af401b816d017a1004201901d07ee007c00b80a50152052c7fc8efb0586019c05890771b121df40b8816f124a345448e4d89846e08d483a48d1a0de3f2c2008403203a11e47bf802d2046113c6fc901f07ee007c00b88d120e2128c0a58ff91df6019c05890730152251483b8d891e9600dc8c64d89802e007c23c84011f96100c80e802d2046113c6fc844b204241c42519073015227c483780bd04264c142948d88a0ef1f943ed92bb276241d67f682811fb141ce0508996a0e33f2c2008403203a11e40169023089640842278df904260ca4a918a4920e641c47a550738052005c0fd819ea0e305d42d18944a0df3f2c2008403203a11e47bf802d2046112c810844f1bf2407c00f8017117e3a5c3d487c5029a22044669295014a17ec8978f4b03fe128c19b900c9f9711e47dfcfbf088200b482b4fbf880640f2016c403207a3adc00b8443087e4134704802d0e8e419c80d8fbf24ae0d9c7cd4fbf85124d0a7bfcf0f08f13df620184011e52407422390229e5310f422990329e1f100c200902d087a40f2771c45b26653b56014801f002e009426484cf1475362631a862f0c4e00a400f80170c72009476a8a3b1dc6232c88b934f196605b46c48ef187a2094c944914a9dc718d431786270c724c84a4b86bd24e2362276ac4050802101c2f18539095605b435e8ed5269d3b868908cb29dbf3b446cb4edb847208ec3bc4bb387962eca767cecf20893b5e201840719a53b4606694289d8305b49a7448388d2120a75fc401203d143e3df885d0a1d3ad61e583f0894724341c389f088f33afc51584790bb63b045108ed11d6a22042fc84c70946132c50d4ed5a2b64c82768c4790802408476888810f52230c76a88bf2642178caf14ed19d7e32245154ec19d7e28ac23c85db08023b048108ed1110217da768c7a911864d3c286912e9d831004284902c9d7f11e4a278ec11436177c26f8ebe9b5f1c340b68dae9d8323d423c83c90426005c200802508ea033444181010f8a2334897870d1d82288476885091dc13b0620084072c3511e676b8edb144213ac23c85791d82286c2d28a21125a32943e28b9c9db7167c23c4ed98bd6451a76ac401080e1ea4461934f225e05b4386853888f33b5c2bc8ec11436176c51585f711021ea4461934f117e32cc897932102da02f423c89ab0d7a1eac2758a210b461c3476a4ed78af23b0450d85db144a166451585f711021ea4461934f117e32cc897932102da02f423c89ab0e1a1af43d585051442165c76ac92d19ce277c68a898a9d9f349476a4ec18bb63b042638eb71a4a3b5451585f72c223b3c44085e30f522884286934e9dab17f42ff91469d9f176c20084070bee5844440870d0f524d3c0b6850d0a722882760c5db08023afc2ef8a2b28ee17da75fc405080253f425286bd017a3ae68f393208a13141c2848dae9d6f100481644a3880a100420385e30a62128c252870d0d7a02f498d4eb591861ea4200912f269e1c340b6850b0a6e2882759c50d0829219622d864710c91bfe32786fe9d633b647ee82bf213d3abe01f865522d610525a2c17902ea2d12755c07325393aa602d813508c20232743c05d1d0d3a368f993029d17018401992089d0f00cc0eb808e90671434661833710653a161e7942e9c33424c70c48c588fa23122c8c64d0b213a067c78f8d0be23e6a73bce771f16152481d4e778a8e15147cc4e759cea3d2c2838f569ceb142c28490289ce712cc7844d9f8c9e367a738c11913a1399699e871d274138561e4914f2641383e38e83569bdf1dcc955484d8cea04fc4264ddd85d216f26acc13900be4dc22c8c03b0b21342e29e826290cb) (ReplayFast.packedGroup 6 0xa941ee83ec9a3b07dc20184011d3e3d347a58d1d1ea53a7e48689450806007c2008ed7252a28ac0438dfb1bf2110470049bb865207dc3138029002e18e45248721034a12463878f56855f0ca451f8a1303ee189c31c8e9f1d8a16745158a490e4229343878f5703e24402110c329147e284c3138639044202847628a2b14921c8438790fa8443091c1948a3f142625141be822112ee176c18c9530844300a400b83d50441091e1948a3f1426189c2018017080226ec1348f51061a24343579495048e3f6c7ec8d1d1fc1091e51f8a1313760c3448681f70c6a189c2018029002e100412382c1057e015c248870d263625dc25286d5206a40947aa82af209d124619481f70c6a189c01480170802101c751870f1492401c0cf8f551d0614e436a85b10921401e31a86270806100425286d5206a409468e904e9d4718d43138029002e3d5c7519059033e3fde07986d49ea30ca400b862704d207dc7a38fd51ea23fdc2008ff90caa100c7fd8029002e1abc1c99001055f1104157923a9ea30ca451f8a130c4e18e41be8335128a401c76287209dab0c1c6bcc2a1023235e2252c4050802179c27180f309490886078959b034a0882762c5a31d3d35260798d489d2f06c479a4e0f9cea3d4251fc0ad071e265a1f6c01f004a04841c0c6e7060507de0fb8945147e25dc0ba89f1132e0fb4509816d03ee28fc4bb90a1128a05d41c089f09a3b11045154a3f9a3a16c49ed85e5149228ac20581f7128a05e44f883d30946179c51f816d0c6a189c20184011daa088480e901f01e2113c0a690eb0daa38da68ec1f7128a05b484d816d25f2284c0fb89450052007c2008407004a43d429c8e0f0b2a1d1439b89f1149a0df40e288670366275409481191dd528fe51f801703ee007c0528e96947f3a5c0fb801f002e28fc0544b9389d6347463c4a3f83ee25140b68a2b11a22e4c4f8817502f225dc52485e525f2284c1be84070802179429c86350c4e41ccacd8a3f0daa43ac3a2874121692e4e0fb816d220e284c5c98977070242825c9ca2b02da32eca4e8b93149228fc2058ec4a20f28ac0b683ed12ee0f4c8868a3f1976292420582211d8b28fc31a8627080203c436a90eb2049383e20084070bca57921f6c1f7128a05b431a8627002e10042038025042642841c4871d0a720d642f18253147e041c36a89bb21d6035c1bd8ec487030f2c1c083ed074e383a74bce9712ee07dc4a2817513e2265c01684030802442450983890d5e28ac883908ca2130e040564e9782da442448681f7128a442c524817913e20f4c8868e97044228fc31a862701e243ac36a8e02a13729240bc909aa21b179c0798228a21705b420384010bca14e487a910d1d2f07dc4a2816d0802101c0ee8e97221629242f2853914561d0420184010e8a57d2885c99703ee25140bc89f103ba100c2008a2b07121abcafa510982da04ac88490f52215442609581f7128a44240fb894502da100c20084070bca165429c8a2b149a1d0404384271c8544363a08e00a21707dc4a29109949205e425150f58802101cac1509b9a0e27c2839c5e72981386684d844f08b642920fbd0f520e6420c515859d149a100c20081f7084e40720fbd08303ee28ac2d18a492896284c20184010a1a43ec3a08fbf22120f8c70c5109a01e37dc227901483ef07dc8415107a066440e2218e00a1f7100c2008e0521f640e287ad08321ea07de881832903ee189c00b84010b3a168c3a28393149a28ac524910104ce143419c8fd8a2070e2c4f850f5a10643d40fa84a32106168c5248a2b0b3a2934313863906521c843879101880610047cb9029207211042a690530e76418a87dc443205143d6515944b1426100c20084a306ee37dc8068443201d43ae36289baa1a7132c8eb50b98712094c1ac50a1949205dc4a24a31946205dc499508391a23a7ca2589f6a0e3476c4724ebf8d8a33e274fc98711a23a7c75f876f14553a7e74f88d113bd3a7e4c388d10802101c515876f005a24944af90710b9a3a7c510906f9102230c6634ebf9d7e00b4468895e9d7f0e2c4928029003e064c0e682049d3f57e42fb4e9791a228aa4d5c8d113ed261e304898709ca137c0028ed8930f23442ef8a1b0bc2257c4c38627003e005c012944f0d5e23d408086090de6029c0668ea10d8a26ac16b826726a6048c0984db3851e099a002c01f002e487400249a9841a41ba4c3c8d10c12139426f8a1b11ea420c4c380cd019e257c88c89aa930f182446884e5130e100c00f801708023a7c74c8e971d3a262c3088393014a36ca4c3c8d1130e18244fb84e511ea137c50d89a9210644644af80cd1d7d420e30484df09ca005c012921d020241be2f08ed89d7f44644af84791d260f8c74a49a989ca23d426f8a1b002e009408189ab13524f2a4c3c98701593ade0878ee6942b17a42b7498791a20e3c4c548d1930e2344a25801f002e489405449878dba41bc4c38a130b02249450549878dba261c837844b087e3adc468801f002e100401284e5014e23b4090810f0d5e3c824c3c9871d7e3adc50a80ac930f3afc36e86af130d3afe20084031d7e407283fc3a905a541c60ca95829d7f41bc22b90829d6f41bc83884031d6e41bc2228ebea0ef0e4c0524eb78802407250ac8d105223ada36ed06f0dba41fc83b8eb71429427e1f18ffaa11b)))) (q (q (ReplayFast.packedGroup 6 0x1a8e66c882f0d451c9602f962e8127024c3924965aaa6208a4afc67325a525662248e8a92a3193402082c1268124b60a6931e923b04bc31e48fd89a617e2468c37d12d514c627985930a6118f615f8d3c81bf001407580de8c6b3e1c6fb81d11e9118be317863517a2160c5e746358b1215fc5e9462f95e22bd42bd8af28c4f57446318c650afe2c9a201d0250a1a4162002c005080510162d89134846b08d432a8041291107de18693f2800b290c002402d876e0df41f34005880600b446880050c7a18d43178627080a17ac3b5876507561c1c39d85ff12bd00b6002802d03ee261c2cc859f0af224b45128a2109d606cc643872311eb17ac3b248ed82163fc417844a581e20b4a201c02d03ed10061c7949287070e0ca6e43f787b61d9a08fc1ff03e615ca014d03d0962418200bc44708c238ba002c02d03ee26a4002802d03ee137c1fb85df0d7a015c76c4005802e00b40fb898709ca17fc2fe8005228d005e00b9459002e18d431386d5005a07dc4c386fd004b1d1c056401f8366109c7c54017805a07dc00b8025003e27f44ac8029020223b40668a3f09ae27da033d2bd228100a600f89fd005213244fb4029805a07dc2728987080610042cc859f0949007e08f802d03ee261c2d2891d11ea00b40fb88fd130e16642cf8029003e019a014d3050806259451c8a1b1462109c7a6401f803e00a401681f7130e16640e48951003e18bc373802d03ee461c4c3859f0b32100c23d8a49149a1bb41678f29052a262a526d00307c6405a524c4030e8e3ca45128a21172624b24a8c01f0c5e1b9c01681f7230e261c20089511f123fb439f836b205525462008933a11a40b248ec02d03ee1b9c272801f002e009408388e491fb00b40fb84e5130e100c00b8401004a3b3c47a81070562407c8178ffd07c6404447e90410dda0b3c81f895f1fba191c339869b0082549c44848fd805a07dc4c386bd0e8e1bf247ac02d03ee1b9c272801f004a23960948152823f00b40fb86d7002e0094080811f147e1b9c47a88fd11ca41c4234950091eb00b40fb8025003e1b9c09189870dae00a447a85a5038624cc0d8891c91eb03344a8812d823255ac8ed411f91ea131c01280170202007c52486e7023e02940964a49805a07dc521c5a5130d23d647e84c911e928fe4c38e9b0bfe17f464f9146940b0284a9f44a5940a129485b4a05940a27da51dcd5118f128ae2f784e6941738f45058e4c942702f40a94a0b888239aa10bc16d017a085a4f8c3c50586086a4c8c7ef046125c62e787b492d74a8c63c495f9efa100c200901f205e110481f493d87762292492c5a9190d24560d8810d1dcd241e3b7886c894b1294505451187b652e2252c42713ed07162278e30805b00b40e284a50a22241c269810f0462448c43f89150af2168c2fa85c9148524564688a248a2307140168511124a100c2138914924b420c2bc88f50ede53d248ac76f2079071601681c51229091e1858ef6838b009400f8121048e00a40e281bd123b100c7c58ee70976043c08c8f950dce239248ac02d004a007c09082470052071449e8907021e152e0d88ee688f312bc3d542afa6c205dc9b7402d8a220abc23c82470a9614443b7802c8a97007c01481c90806257c4b88915084e1dbc0da8fc488f30abc288854b0b4623444af876f08f1152e25282af0a221dbc2a584e3080600b44af8971099e109c872454b8a221dbc25282af08061004016895f12e225ac4b2842708164302157c511123a0abc252c59d12490abe15795f9094a100c20085cd0ede53bc81e902d1f7e286c51284690a964c7248ec247094a2472490c427097924762e685111322132c4f8876f2b5a17e408581191102248446186e71aba525c48e49f1899614443b789df8bf226aead7887e9323173451c89330b0606cc3b794ee930717343b7928487030f741c04977a39e0f9a4a4c4cb0bf124662348119287d144628883db060a512c8bb8949070a0e3c48c4949815a144248cc5cd129224644c8960d130514464d58977141615e42e6851113ab17d44ddc52910fd265e31c91da92ef167412348b98b9e22e24a2c1790e5d1ed62fa885309f918e60cd85f48a23144426984cf11e9144628886390f6a12944a284cf12bd2516267944b125a243627e8825ab5e1eea31cc6390f6b133c4fb46dd836a229231cd433099e277a288c4cb099e286a251d1db08d20464265944087db1c742d18d18855f06542d190f4844350e4a30851083ef265c1108a3f142607dc1f68a2b055e168c2ce8a49149a128c4bb9597269d14a68918d1a8947128c4f881f70052007c00b8401004a12940c98a3b08163d2a203c25327990abe51f8a13044227c41c486af1456251415783ed06f602144a2857903ee07ac3da87a9269e25dc65d82470b4d0abe201840106f63864afa8e2c844328fc50983bd03ee100420382210d5e0abc4a2837d07ca208c41287a9100615ac9a789770a52179431c85310e1a451231cc1f7080610042bc81eb212628aa294c32903ee189c01480170c72292439081a50e1e3d9a123c4030052007c20385ed0e5a070c2bb4221848e0ac41948a3f142607dc01480170d5e0abc4dd850104421b740cf959b0a52347236ec40308023d347a58cd71ea514a61ea85e5222614a41f6c6dd1455088651f8a13048e0884486830b13aa) (q (ReplayFast.packedGroup 6 0x3ce44738f6111a906ee1e68015048208f401181bb243d217620183cd1e7218dc3188629002a090400e863b047a489416980f5289e139469e80a90b3e1664495917d131a260448b81791a55108e49389d70c520054013863b0e4206948358a0088073ce431b8629002a009c31d823d10ba178420194370e42069488983d5084641cc36a89531ae228b4362891b02f226c2516c92f02f228b26b8cfe3067241624a9cf551eae1c3c89086c51361108e00a80271e7250dc0d286290c761c842018fd311aa23fc0bc8dd2880721747e98f3911ce517ca41899d0c6e18a400a80270c761c840d289e320e6278421186d50d8a100c7aa485d9e720054013819f286e35c474b895313c605dc42e4e979d2e05e48bbc17512cd3a5e00e802703863a5a8abc8e711ae23fc0ba84909fa718a400a8f3913fa167c2108027034a18ec390812b003a02944958a1d010e35c42f58fd2943b08f46fc8dd12486381428689e29257005401381a50c5218ec390892b13b62874835c179092127f60958015003a029431b86310c5218ec30484df1eba34f42fd8989047e08f435782968bf727f42fd506989763bea7e9c5e12862083479c8015004e18eca118607034a22ec27f911307aa470c2e24d719e7235c449a4fa3821e3c2a79ccf9d0b4a3ce479489469e733e7479c944b13093ce67ce898107be17aca118fd31e7226327d0c7a911860bdc89c8fd69f3f0ddc7b24f9d8726336a7b9c393072226127a8c3931ea13dc61ba8cda9edf1774a4c4f6587364f027b1ccdb13013d8648188d70bb658327aec631003a465a7a0d375269d3cfe1ee940a9e77029414b46dd8afe1b7279cc31928a5374e38781cf1ba53cde2ee859f0c0121766b88027002a067c318801d1e6e254c2e9870f10ba25b42cc872d0386455a79bcf3713ae20949b64f378e1e18a431d85010e42374e00e8027038606c479f4d71924624444938d6f8e1e441a6a0c17702f2254a695cd2b1a823dd422a8f709a83110c2248f729a5737546e9843d1bad349e73b9031209615347c74cfd88d24e3267bc2bf229933860d88f8699b71abca8b49398782547a14cc23f047a0a644a3436599b64554056892712220f0418c8365004e0054748819f047e00741ee81c3123e338449a8ce3127206f468d82ed0f921de41708fa299c717b4a844ce1847e05fcacc8f611e7624e41b5872d1edd0d96013801d0386009c00a8e91033e33841b28e9712450d960138015033e08fc11e8379122e338c79c8f3706ca0cd47a091771e7d338e1bc8917047e08f41b183671eba3d9419a91771ec53386748823f047a33841b1836703a6248c19b8333122e41a48bb906a99c33a4411f823d19c63e741998ce099c708f46718379066e0ccc48b8f9f22ee3e82671ce9119c3248c1bd89812a5e275a66dc015003a009c1068e91033e070c8c68cdb124606c467a4cdb804e00740e1823f047a336c6a08d2b19fa338c1b583391ae245dc6b74cdb847e08f466d833319ee0d8c6934cdb99c20d8c66d518d804e0054106819f122e251c4c0817506f2338a748c015004e090c11e835506a61c740d04e899d223a541b18e88a2ff005401180ff264e040a8bbc7352a2d45ae4cc82e7137d455e8cb8572a29b267448d81751295451e0ba8e82a28b17aca6541278612049a782c6e705fd3bce77982c51e09400e8958fe3057e400a895c2c505863f52894c015003a0294ae1512193c21c3c516510f9222032c48d510b863254e2884c3772ae1441e1bb950ea2031b9c3b64f3da202379c7d981dd1e7944068808dd703ae3db2880c1d303a238a287dc387158938be7878e2ea1eb00640078100a1d74f949a750b5a54608ba850c3ed234e49d23dac5cf0b1a1ed284dc2811e31424ea118720a107174c3d54da1861636847ef50719b2a1eea820cd3309a6496a803c1b30b0653ba375c72b0dd6582a399c5a51e511cc639987310c7d3fc6980801326d13fb61de941107d12176a70885d18f13f8621385509fb317ac3bd47b98f52230ca6241eb83d61ee41f34fc5a24608ba7dfc5ed0ec93df69f4822e9ecf109c7e04f518142082a7a4d50123b53ca62f09498844317540bf82209db306cc9f1485d90ba1f2a417c333105d3b5e01a845500be54ea767c2c301b5012e05a804b00093b16032926a9d471acc36a4c9d80b6327274fc07b23313a6e95d920d08d93a2e8218f09026a381a735c5c90bed00369a7800d117d386627585509b6717a48f14d898bbe13843034d7fa846167c8ab4d7bab7217d26b3c1492451354622493f4800b00148944d3d800a572a68ec0052a6934660028d7e9a1300149ad4d03800a35ea680c0051acd32ae0028caa8ff300143fc418b800a062a66cc005290d335e0028d02993f00146844189800a0622643c0052a15065e002819681c300140704bcf800a45fa524c0051a01290e00292188c7f001431f402b800a00aa51fc455274928e68cb862b08e5123e8cb91990c5615a42b2848f083e570400884730a5528c68d0800f25f528962f6872d0ec9002600487109443052c8a6443b8c8a10ec9834671827e4eb2187c671061d286e0238db293fb27f46c48dfa93fb1164226901c88271044a63841293ef012420e45b782c207b402285b6935320a44c5c37707cd261e0398289253d25ae34482891e3120be0e981bd1635) (ReplayFast.packedGroup 6 0x26b635e805722a9245600a801d124e26b4474475991d2249c4df801d004e070ca9e891485a30b4405e86bd1d7226c44aa89f901e2175c3ac88e893b73dcc66d49b38d7a2604120823d05a60f541e8895513ae0e6c2ed93211102232c88b8ce7124e1b4c4fc89b311d251ec50789cd93e613542fc47599aee090c11e875d0eb20f0c3868d6913ad26ce2eb83b507aa1d74a8d8954936302f407e8eb912a926b64c280a5047e08f414b86f313e6021c26b8e58933b44ec411499987763e7a252c3d5094926064bc81c9037626924b9c1bd1f3525b61c4812091db00e464091ee85e323b41788f0705d23bd248fc1b1123d259e034926b06d6417a4b0c1bd0af64d124add4511a35254e3919108867f0ddc18c833e92970eecb1148b98612044445c491189fe503a3f7cfdf021a1fba481c36b1de923fe1dd85d904310d561aa89d691ab281c4c2823f0d5e360ca8b89d706ea0e4c49381b511a9236e11f824107ba3c1246ac1750b0643aa1aac3550342028c4f688db0ede0eec1f38823104e212c46a89e10bc61ee44ed89e711e3160464448d5877608f47708f651339100e031931086ab100c051835511aa278c1dd88db0faa0f9a46dc3751ec5235646a837707760f9c1dd823d1f42208a46ad5230b9e0eec11e837507ce0c6470a95d91042205c15d8f651361100e3b783558342028c4f68d6f148906860d0859908060d540d0801d004e070c7ae85728bf70e7c18244038e5a06821aac1a10b3617a43028f5d0b66334a162c3d106a906861ef840303420e7c16285a512a50b1648896212456028c0d0801d0c6245f431896210c7618dc3148d3d002a007416280a513fa17ec47842c5ac420e7c8a28027003a07341ef84030bb60eec11f8015048608f41c595eb06a60824386816d014e4d3c6c187c51d12266446689030ebe3e0416288db248e26b20d0c911228a009c00e85eb039a0f7c20187690ed6068446a838b11fd240e4d98903139a48f451a48ff8c62005400e823d0c12082437893cd014d23561ef84030bd61da40d096211222508c4fe88ff120623545c988f883430054013823d0b4a0682488c3df1296100a0d0c59f034224424a9ce91002a009c121823d0b3e1d14a99494ba8f617ac00a8027048608f4a11944f034224443b4839f125f0d6c3a2835292231cfc39b835886ab090c11e83551b5e0d4a161ce1505865762248cd871a2d028e49783bd014612444b9876f11ae2442300c1c319c512464888631003a009c01184e50922177c2f59145038618044a681b10b3225b44ad917d025204642138eec89231394248896091af0dec6a944918922244400e8027038617ac30085b30bba259c5c994b312d91246488859f0b32259c5c9896c8533173447e40a3925e235c1de83df047e028c1ba8299061a252c4a38d83080625cc2e6876f09220f9a14cc91111ae005400e895b014a021c6fa40a392a6005400e82992a2e028a4a9c6af128d24be7ce894683d70ef48a7875a83773e7400a802303d606ec89480ff0712009c00a819f047a3fa48058f5b19ee3a9a0ddc1eb047e0054013823d004604ac497819f1fd23fd48058f5b229a06ec01e82bf05821404753905d020e126c2508475208a40b432a8ed71d5e1054704901b105a0a440a3888920ae4aec7854923a006248c75041eb83d624be1c48cda83d707ac49a491b8b9a12420f5c1eb0392100c4f6894106fa254a0f5c9810b9a07ac50b891b125e28b6ab088cd143b20a47b883e6925f08f4362892301e624ba50bc37d1aa52806ad78820924744ac74782c11d2507ae4c08923133a1abc11f823d2a2e0a5c1ba808513b6163467d81eb0d8a05b483989e0931b0c1c1f24981876e0ee44ce495393da25041db8d52926b08fc00a801d047a1abc79d492ba9e612a2473c5891cd521761e996128e43173489b4491904e212c47e41bb892206ec49a44919a8245dc4f141c987b60722200c38f19b507260e483f1015a0f3c1e5838f289625e40138015033e08f44a38981122e05d47a382c11e85072602b91550392489400a801d289602a2149c23d017a400cae484e302a61bec9ee91d5057e3ff480084471ff5072611f823d03920e3c14941c9879e0f2c00a801d004e251c4c080ad0722067c48b8175060a07244c781b51e690d9627582208377248c0bf89108243100c79c8015004e04840dd85e125f2520c0d241bb880604849128f39002a009c0cf83650376245a1b2c629002a17742cf94230c1216e4270841f0a6506ee0138015033e18a431d8721131a26045a28490824306ec2018f390c52005400e80270c760d941e7819f0242167c39080a51256108450e8401010e455a200c015004603fc013819f12462354488910f29da24d2090c01d1e72100c0dd801500460d941e780ff015a0e3c051840111ce04840984401880602b41c780271e7200540cf86290c7617a4a18941d2126489c4c68981122e2d147074365880606ec79c8629002a0074013863b014a10042cf85990e420694210892b143a45fc9ff88e7010e0d9449144018c520054011860909be3d74081841f27fe17ec4ed88f1142e256c1e192468377100c79c86310c52005400e8027047a0f340dd85e128be444c88d9431034a167c8be80a5083e10042fd89888377100c79c8015004e067c42e81ba86cb0d941c7891691cf))) (q (ReplayFast.packedGroup 6 0x40ec0598e0700ea0914135806505223a94021843902564b5c82f91a120aa036402c904a887302cc7038041000e40ec03a8439208612b42ded1a120a910e60598e0705223a9403282e702161024003903b00ea09ac96b892d029a417c180926b153e1f848d28d9f04b2416c158849b154204142058aa319d64bb2148c0650166381c003903b27f21f4c444926b016b4b5c82f40b385224154059902b0066001c81d80b5062b4dec78440b5826602d2148c0b320561954019805f0cea116c4a888ab109a416c82f826d8dde410a059c05f000e40ec059905504da49ac95d905f27ba3c22136c0330fc246949d88d9f049b3a94941905a816700cc02f80b3049a3c241738c9d0f221e3c8d288891b3e09b482d860d25064d8c752424d800e08769bd903a81670874825845f0166410a10ec00720761a1c21c8f99027b0d8c3a39018816b0b9c05a8d9f20b604f482a86ed0de6417c82184551a7d04f633a845b0b7a22246ca41238e8e412a05ac05f0fa61f6c444925924d64aec64e905f20aa115437890428167001c81d937b1e124aa49c981311d4a0afc65480b4800f02cc09e80071c0e00cc2248443089a410c815904b272649e47528f5902721d1c703901903ba1bc4956905e800f04f4059868100da001c8158041087a10fc821904b043a493c80c81230fc207f68d2937902931d04831412384da33441b182df1e123e6403792cb26d1001e09e80b30d02012497e865b084211d428081230256087482184452096498493c90631eb200f40fe87d30fae22243d087fd19a23c240a3806f1d4a0afc06d80070f5e073c054829120320dec18a41238166196c09e8049084214040919043088a412c9b4924f24c249e47cc901920c63d6401e815903a61eba091c0b300da048a09ec0b300da0524703813d20861c948158123913a4e4c82d8ea5049a048c3e9472581660524703813d208608742128d771a16406414881f301550526392814920851c9601980b3096204fc82f87250f22469413c4149806602cc0a487d31b0f367c645c6f320b505260368123911249ac05ac6f120bd02ce03690550c92048c05a8e07006621344cc80b3208502d682a81230d0204f48218c8b0169048e82a8681048a09ac22784470882112c70390432056412c10e80b5009203649d8806f0fa63c244448cd0816b4154122826b1d4a02cc22784410896381c815904b043a010c24b80d921ea16b49d985e507aa149c88940b39d4a1924340806d1b0e381c0198d95111209cc2de8f0905be052405a812300ee3e6474680b3011d365632492729b0f1924987885791124d9495d8f08827b1a042598f09027a41543248cef1916223c9b28ea4827b12cc784806f027a3a940219365028e1f4c416939520564a0c996905b0522193c6cf82c1203200f41258f59066a13762979062827b12c482f88c5027a0afc81592fd08ea361c3eb87fd10ae0c5426e876f20cd361e01c82799b3e1bb482d421d8d0205340a58ea51e120afc01c8cd104f208743f084752056469497e887720a9342e6858f59057a4d2483187412095342e2db883b1a16484a6a9d2a91aee01c49b480a7014a412c14881ed1aa640626bbcd710522493c8258bc78ae639dc5e34d719f3235a61b190189aa74d247ac4d4380ea091413592a920aa029c052864911560a540f980691f31350678480790962468481d4d3f8e4a4834a90466f8cde08fc09f846109624e7c34f903b00ba225c7cc9259009602447ac81df22f615848254d3d85020b3c8048ff324aa3b147844d2ba3e6484a694d2bf1f31343e7ac85b711211a8e35185231d4a012c7ac4d0183be07647ac804b1f3133de355943a99a7175c23485ae8d6f003c8cc40b7816e123435b4ca3841a17b4279849f19d5124e20f84210926122c644c5150b89320601a8459255d0fce1f9828b1bdd2d1610780e10761291699e84a6946b0eec8e84a2d8776208441191230f5208bc0ea8218943b06ac6714a1b9926517245cc4d31171285e2bd8e1891a30edc4684a07807e3aca4fec44d1e1d27b62298ee293cf017c95a49e38cde44524f0c5931b65276e1ee91008a63177429849cd850a3aaa4e4c3a91a01197632e8a1a8d9b1b346a146a5904e1a9235cc5e319450e5e1cb86b8938f0f0489c49b3ab8256ca4d8c6572a9d26b61e38d0e933300e49f849818b4627224bbc3072b4925362f687310ed121560ca8d748fef0f6c18245ab854a34e2260c5ab09821fdc42a83991a511fbe18487ee926b49d441e83ec91f325dc2fb48d99b2a21fa168c0f524bd0b164c082c5079a487c121c6bd00ae090412183db07650b164c08241047a0b1490f911d07aa0b4446c898513b624d246cc23d05ae487c1ea89550482447407a89f90bb60484507839b11022732168c355014608f44cc42c591b6260416882c5073e090411e82d3017a1af4369894d11b2271c1de85d70eba233450e897c91b30c2c47c88d9077a175c516494d848208f42528eb901450b1635e8241047a0b1425280a31d7202f416983d113320d52162c6bd0da625344d683d505892536121824100ae271c4d883b307aa2532162c0a307761af411f823d2642385446088cb06ea445c162934f06aa0cac199881705c241b24d8c8e1019a3ae248ac3751a7d0b4635e8981136602f41688eb9136225544fc80f11229) (q (ReplayFast.packedGroup 6 0xcce018831104023f9c145828120323fcc1b18f9903ea071a188c089006208047f386692742469c04883f30ea10b3e8da8266812308047f393a10a02016481d808920aa412c22581ed1e1200c4037866900aa146c83186450e9e0a2c9a6826701523e6419481cf0d09016601882011fce19a40f68f09011241547ac8d2327ba15d482f91a70122410c02c904b08ba4bb482585010a7a13cc1f9901903c246748dc40598cd210dc34a8ff30aea01bc02a80591d3e02a42b0828b1ae102463348575234e01bc02a8a210296122c14580a525da0164102856909e614ac955403184023f9c0f68f09011241547ac8d231c0e00c4048831120760b3c23084632742469c821904b0a3e122c9ce8e9e859f3fcc703905506664934167868d20bd0cce7038ff300be0ccc82a43119c0e02447f9805f011241547ac8031089e0c44199d043027e4eaa188c08920aa3d6401882011fce559482d923102720cca167c67500be015417488ab1ab2190c752905b09420b3c6b34091811241547ac803104023f9c048905b062240ec918813f0272410c199d3d51d490c460f6952b1e1102461008fe703da3c2404490551eb2024482f913304fe40640ee86ef208611843384091811241541008fe70122496444b95652786410a048c08920aa08047f38f5901225594821409188c204fc2588091207607749d19018840307b4784808920aa3d6401e80070c923fcc1008e070666416c3308311112246949d888771d4a0ac402784a11ace3a8c821866f20bd0c467039055081e0c4481d440f800e54ac7f943339c0e001c7f99055007a367c8d28891062254ac81d4311889e257a100c0071fe6415410091a5112254ac188903a84034ec443b8d9f1d4a0ac482d84a124a907b60f68fe7000e3fcc7ac803d0402416c6cf91a51122022482a824906231924339869c840307b47f380071fe6022482a8f59007a0804175905f0d1e0b7c324866125063a9409780b1057e23b423a841f0523003c8c34201800e3fcc48e8ea504020926934903a840319cc324928320b64cbc6cf41ed811241547ac866903da00dc0188ea51c0e08047f992bb1112223c124903b0966222c82141ed83da381c1488201850201cc8b98200852307b47038669011241547f992bb0fc222243cf888f049240ec2599043113a469c445905b08ea3a9409780b11d9d092604490551fe619d433480551a4615d421b80750d1a469c82f8249051a1a744f1864520b6123c831428da0323fcc132c3631f31092603a828b269a099413395bb0642290c1a3944483db19a402a808920aa3d64691813303da07740e881df20323e6482582491fe64aec3f292591d5258b4821844f092640ec2ae93fc849309fc9d1807d040322dc81d868f01c507b674d8ff30266469c934903b246212cc82d8495208502267ac80891e1240240f6903b2552381c0188133270a3fcc0038fe700aa46849d0807f0a023e640e8815906c611dc80c8791051a1eb4963949a83db022478481ed027a410a0f6c0891ce504f637880e38976417a044cf59011201dc037807b00f23e64703903b1fe600c4650813d209502267ac80e31fce4e2c7f991a120760804036904b27421494831900904920a3c1468e07203200c40f683370112410c1488d50811307b49c98ea502720224148c795102a4ee4833424981c63f9c100904b20120154979874720ce02a480c80ad1c0e07b41f18aea8403468481d80e31fce0804703938b1fe63d640ef8031194220e42268f990a7a017c047878f1112332c16f92a0840315e402a828f015219749d0838b0e3a1d32071cf5901b23fcc80480e320864e4c9bd8ea52076080482582491c0e0a240248a2084930afc01e813903be018467f808920c61e448d28cdf0e864062100c2bf007a103c703813900c24cfc143901903da1e5a071cf5901b23fcc804803d0cb60a44188904b081e381c09f933f050e40640f683330402149420d842108ea013c75282bf04921f5c3ed87a124b2038a100cf5920320ccc703824520c60d6467f8a5700c20804945903a86233d6406c8ff3052240241888e0705124cb2188c579010a04fc22f81df1502296c143820a85230a4482590090622381c14492a9226605bc81d43118256131c01e808508be077c0ab809125061e4482d91a51b3d0a4609584c72012103c703815725064e1482d903b0c9e0b044ac4123824640620f6c1e303ba412c93c8f5881b3001c80440b383da3d6202cc5971d3d001e003903b0166381c954905506223c249ee905f05d2016409581470c7a3a9202cc059205602cc703800720760c4478493dd20be0a4482192a920aa012403a824504d603646a1845d20950c460598e07000e40ec02c902b25524154148904305ce4aec48e81370fc63a943fe9283062210e6160905a852302cc703800720764aa482a86750c920a446578f08852302cc70380072076016481592a9009201d4122826b1442052c83b829480b302cc70380591e1210e4821814b052110e602c8f09000e40ec21c93dd20bd10e602c8f090166381c33d8439118a3a940218147264a354c82a4439800e40ec0598e0700ea114c2de429180b23c2402080b31c0e001c81d937b25ae415482f829110ee1f4c8d288891122259c95b8f9908ae4d74825429185620b0415f905b1d4a126cad54059800e) (ReplayFast.packedGroup 6 0xe47ac8031205600cc1418fe70caa0a247038035050e4064804823f00b640ec03089991d4a01e43c891a51b3e017482d90430dda05ba03cc031205600d464e8e8701210176018902b00660a0c7f390090512381c01a8d8680b700c481580330512381c01a8287203240241418fe700b61e443c99175234a1ff46cf905b0dda419c82f83e304f200cc80482831fce0a24703904300f201f4175831280b700c481580330512381c01a9009193a0c5201cc031205600cc1448e07006a0a1c80c900905063f9c0ee81b70fb649642368f09043a110c6584033a012016c7f380392696381c018902b00663d640998f0926f640ec22180610a460af4124901880b700e49a58e07201204cc5ec8f08807300e49a58e07006240ac0198f59007e40246b18f0900b620dc3cc846c80b70174645934b1c0e358c784805b007200cc7ac8031205619349e3904b0e82418c6618cff08863f9c81d8081271501769a58e07006240ac0198f592086115403c805d203206e47f38bd920864d2c03c8e070062099c8154079a086381c09f900880bb4d2c70391bd1f320174018902b08aa00e40198f59007e022c3c891751986092201cd34b1c0e00cc7ac81dd03a240648de8f9880671a240198f191c0d00ce01c9043006240ac042803508aa00cc7cc805d01c63f9c9c4938b276e406403c906303ae3a2c328808b0f2245d4208847b08fa416c3fd8ea481c700cc7cc80392086038c09e901881c700c481584551d0e1e448ba8a3f20b61bb482f84b500fb00c48158a3f20b61bb46a0905e806700cc29e868900fa038c8be903a81c701f49c58fe7237a4064018902b0072410c22a823f00c21a8c09a8f0880b3038c78440398072412c3a090630de6080201cc28d1c0e00c481580330a7a14b481d84430de6416c11f8e77237a01f480c938b0072078c7f38f0910620162146c0330a7a261c975904b0a7639da13cc03120561bcc804907520b509263a19062827b00c48158455008246f47cc874720ce1d0c82585f120c607648b44135a08604d40858031205611540428248806700c4815934b1c0e00cc09e90431d16099e22a824982aa2a0209ec0331e1200e609e824880674d2c7038031205601e4899938b2012417c7f3803320864dec379903b20b6110c030867920ea47d42174033a266417c2588248806300cc703803920aa00c44b58ff280634024018803920aa00cc70382670a763e640038fe704e74e246b44267807241540198e07049b0a3c0c14033807241541268f9900664e0481d4033806200e482a80331fce4e2480c824d1f3233b47f9816124f2412c0f1823d04ce3c2403b804b1d4a00bc41c853d0399099e0198fe700724154018824d1f3233b47f99279209611349c4901903c64024139813327de1f92126c0310072415493c904b00663f9c9c4901903c602140d58209049a15cc73b83631fe60a0c579424d806200e482a80331fce4e2480c938503db0d8c7f9403380724154019903b270a0222019c0310072415493c904b089a018401981ed1f32076404787910f1e46948f992bf0cf2417c13c900883db03647f980310072415493c904b237a40640f684dc83df014c97d41ed8ca600cc6788335277902467cc804b1e1101660258ea4807300c4029852f20c6191402c80910072381c0f68fe700664de48d2889103de51cc82d89e320be099c91d824c84cf113c126cc7d207507be0f68fe700b200c429790630072381c0199379234a22443ec88a9066a1404293843b08c6412a0f6c0310a5e01641ba86992742149c3a74039812200c4029807300723f9c33493a10502099c0cc80a8807307b4825809100b200c429790630c8a07bc018852f20c60cd49bc824b00723a949418439201107be8d28891110a09220f6c0310a5e418c02c864500a6149c8e293a128e6402423a8fe720b60b0419a824b0fae469444f889119221b1a048cff30062024429393a1030703647f3409180b20dd434c80310a5e1d3a02cc0310a5e418c322901901223f9c11e93a100b21404293828b04fe412c8048e071fe6118c02f93d11156223c44a889720be22248cd92592576279c7848ea527ba012c6808e770b1d024680c80310a5e418c32280530122060c06c8ff3050a4024703803303da149c8e2947308ea416c6cf82c10fae469444f88910d8e184c34f41ed81220a1470380332012060c018904b03de3e6402e81d927d61bfc1264183812202241428e07089e0922048c0d91fe6024470380310a5e418c02981ed0306149ca398201a0b61d5483341838062412c0c181ef1f3107b60e785c122e640ea0c1c46303b22bb2048c031139a022606c8ff280b319a43b940318062402202ad2691fe500c602c903b011241540f6904b0896060c29e803104023f9c33480551eb24e848d380910a020fcc80c81e1059e163c140886b1a563fca0f6c1830a7a016481d81ed1e1200c403782011fce19a402a808920aa49848fd859720c602a4322828d0502410c7f9844719de49b4909418380b240ec01882011fce01540f68f0901124154188828d2086111c0c1428d9442052c145828126d20a320c1c08920aa00c4188926120c6191402c903b0ce61a7c1008fe70cd200c418891fb0a0207b4784806f00aa3d6444887ad0666099c05480a7259e0ca40e781471f323a940ac80370305)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e40358a0f12aa0054120823d004623a4038803f01fe235436985fb05a900fe03e89a501963a4c184803e80fb08f492f407191d2249c4aa8015004e27e49158071019a067c8a389d680e30904030922b2295018631b8629002a008c4d2810700c21b540388ea080f33e7400f406b92da336a01fc8db137d007e120823d003e26542e6803f130a07241e6824305a900fe11f823d077a1dbc01f897900d63f547f58fed07d20ae441088230ef2448c1b4822e80d70c1c46d897c807f0ef411e82b1058a3fb41f486bd1046487c1cd83d5128d007e00f8985007e02b200fc631003a06842f0806b122e04846838989286248cc8be801f131d01c636289f880d70484a6181a080d30edc4ad406781ae36b4659406581462552030c9a512aa035c4fc405f8bd2166464d405d8d5e016e1c9875080b30c643bc4055837a3b9a028c1b31d6d01062ad85c4807f0e14090403989be181a01acd090bca065c9d440318df61acc37e40078536011c14a400582b2018c3b84001800a4154018902b0002110481d80390c8e22640029055006240ac000845b1c0e110481d80071fce402496b8457209600d42b08f9912ce3fcc34a909a806b001482a80312056000422d8e0708824bb481d4007806a406400080312056001482a84412076115c825845b1c0e001c0fa8f9906c60152003c001006240ac002905508a6410c220903b08b6381c03a892d1d4a40240029055006240ac000845b1c0e110481d92d720be191c0034035800a4154018902b0002116c70384532086110481d92d720be01d422b904b0c8e07fc49690091d4a50547f38007a6c6001c15f87d71fe61ff434a951d249a3c22000c0412012225c92c888f111200fc81d8031205600047038035000a415464e8f0927ba493482f86951bba3fca01fc03f006240ac0008e07006a001482a80610ce618444cd904b1122223c44b917523e649644468879069e02342e8846909d6206c3a2884520ce418c3aa8d450272402201fd019006240ac0008e07000a41540208897007e40ec92c837f1f3210d43a84041806240ac00290550c8e48ec3508039207500fe30888648073001482a867500a9000601f80011fe601cc020929f1eb2402401c903b000a4154018902b133622448ba8cc320c61d1480c93e120cd0106804800520aa00e481d867300023fcc018902b05020a147f390190082266c99a8d0e80830a047f38f9900d6001482a8673006240ac4a880410c8e266c448888f22ea46948f98ccd06a24ec412c842f08ea11a42758ea5056249547398412807f001482a8039207619cc0008ff3006240ac825803f05020a147f390192692266c7ac8891111e16dc8f98d28807f412c0029055007240ec339803120562f1c29d82dd1eb100e602a80018072416c0029055006240ac3239009000240ec641905f04da001482a8675006240ac3238cef111e551442b8ea4800303647f39009008e001482a8675006240ac0288f09000200fc5108ea52a8a410a028c0312056001482a864700ca22ac05a400180ea03647f3803920b64024023800520aa19d4018902b0c8e4f7482f88ab256e00040348891111e45947cc9175111211d469e8ea52a8a4d74821904b0296335405980a4807303647f38047047a001482a8675006240ac323869f1122223c8ba88890b223a9401c903b007e0a2c804901925760d8c7848f99028e012c9b48f591056412a01fc00520aa00c481595bb199e051c8219009095a3c2201cc0312056001482a86750c8e1a7c44891750b223a944478857201100ce0fa8ff0800b00cc7f9818300a2412c3a380051c0e0144825935f1f3201647ac8159006240ac01f80392032074c419814880b30014703805120964d7c7cc803304e63fca028c0331fe6001470392a920761a0432e8329007200c4815805100e23e6495f883b0f5a4a5c1398f5880a30014703865d0f36011c01c8051006240ac05380a91492512c1f6838b201240645a08bb9178a0f8c284403980a200147038031205600e4825843f255240ea028c0051c0e00cc1268ff28073001470380391fce011c028903b00ea1a1cafb80a880a3001470380391fce011c018902b087a410c3788a2100b100160029019006240ac0198ff300a2016c7ac81df00be3204124405b800a40640198ff32712060a028c123000b00cc7f9805f006240ac01a80391fce014400287e10fca45d492c883f19e6023c82581cf03ba075c7ac8f9902c24a2c8cf903b20c6484c328841124fa11a42e8850300cd0146018902b00663fcc22184592076412c9458264800b00cc7f9805f006240ac01a8005105a20dc8f9879919e6023c046904b039e075c09580511f324a2c81d92130a7a4c8a002c0052076016c9c08f9880b700cc0f6400580663fcc02f8031205600d41b18ccb1f320b7c00288410f32023c04681cf02564eec028cf0902664022002c0331fe60d7c665836300723f9c909800520b61bb482f95212011001602f8031205600d411b864d0e52104427585d108d2001442c87910f0a33cc2a9400588d23e6411e803120560fe4275840d0ba221643c2855319aa3d6402d80510eea02bc08a80051e11016e276815f173900e60448033806240ac019828905060a1c7038fe72012406401a80390886116481d904b25164dec7cc8f0903ae11b40fe87908073) (q (ReplayFast.packedGroup 6 0x4649eb84c485fb070c1aa82fd1496242c1af831306c717b40e183fb07fa532c51289d30dae04640c4885109890d7e182839f12f50d5617e835483730c2c0dc4355877a070c52583870bda27bca6589d306a30ddc1a7c30b23d90cd63e891dc86671b8c512431585ba25bc18a87f712ad0c560e1897505fb173417e421587f20ff410a95608627070c2e685d714790c464dc86c510362114244428d87f20ff44d3828d13f50bf63b782c485bb0ffc1fd8288859f0c3490893f2858b0ffc1fe931c85830ef447c42bf872e0dc2146c6c5091109ce2e685f684db17343b785f6843b1cfc9e741c38386473436b821d04e60ffc1fd83fd2106214425e421d84e6174c146821d1446131c304857904da070a10ec4c72536177c26386090af2070c10e826d9fb21c8c136421d851a132451b41c384e6174c14681c3141227d42be81bd043909ce0e182731406167c13981c31ede280a139d43704e509b61ff83fb04d909cea258937051a287c13982bf12d2176c52081b504390afe1e78fd907b63ca439f83ee857b17f42f092f927fe08348e680b70a310aee3e48d1a851b16641464293a31e12f20e4c3ff07f60ff408781c8851b1fdc2f481c305261fdc2f486050bae070c4fa85e112ae513c47584d705190a4e64d89fa851b0fe41fe8ede850b11bc0134283a69e176c98b423d83aa4d3a10ec3ff07f60872100c0790046106429941c3850651ec14181c3050a09241008a1912c617aca11823d145d0a260de8d1b050f0fd42a842858506080449882498bbe522a0e1c2130492070c2bc944e8387520c2f084e50c0608040e185e109ca03cc83994e71b110a0e10082830af252842d285991262070e0e18a368507588410088fb0402286426881fc84f310cc8cc8621001e107a11bc41f0a6108062f594cb046e09e4a27820084f308dc794427384e6162c2c28a4084e724dc2be893a84cf10cc46382668403080413984d703f909ce47184c9047d0806479820112b909661ba92d8849b107420d800f26a907f608781fc846f169412685990af2167c2eb8259148224ec11b896e84db06249da42678dc623d2126c5a5291a17aca6585d70b3215e41268265927609660de81ec849b070c51189cf120a135c126810d03624cec421424d87f20fec04384648493523448941c383860fd463c42438d6e1072120c3bb06fa4b14673423f823207f211ec58b046f0fe41ff85d502ee143c9b64201899a080210ec18910c6154210ac8c910921222100c3f907fa369c2ec8ed083fb0fec1fe9191046107b61ff83fd0b5e1f4411741e38776491a0e4d4011039070e1ff83fb036615420ddc2570d5a0a720dcc11109a613048e988fd0732527c43f41b7836e436422190ee836f116c22790c08343094c97f419799ce4c34885418987fa0ffc3d54183a6e608520b7ccc71196212c473416188d208c43e487cd108e1e9c3c384850282110c25f415f80f6233a0a4c185014904f615d82b71b46086a09ac76f1b41048e1de837b05e634ba090c0cf05420c243c489ac822b22c49a64107a1f6311a07fc3d5044d038e1ee915c81c33efc0e340df81be038456e817f165503860ba81791701037e5b58b1702ee310a06cd26b0fce4a3a01ac3391166093a00ac015006902d600a8b44816700544a6404b802a012a057c0150e61029600a80de814700543834091802a3472047c0151a11023600a8caa811700543fc4089802a3362040c01519ad01f600a8c9e80f300540c4406b802a321a032c015032d018600a80e0807f00545e7402b802a21ea013c0150c7d008e00a802a803f11a48d5401d94020f9200ac03f003e01e4013948d048200fc11e801f00f2009c25286370c52007401180150daa236c07984e311c9005603c801f007e100400a8241047a009c252823f00ca131c030808100d501864d288bd136d0056120803f047a007c03c8027094a100431b862900c200542f386d500fa01ac9cc823f047a0206357814d052d005603c801f007e018401380650d5e005203ec9a500fa26da00ac401048208f425286370c6218a411f8015003a0a5c496814b044e0e7c17e84e3232e107c36a95b71ce201ac4d2807d8ede0b12035c23d1245019603c801f007e0194120823d004e129431b8629003a008c46d86fd02523fdc0a940658d5e007a030d48d004f100411f8241003a08f401385e100c201941ea911905aa4a6c379892d052d018679f953d1dee043c08c88e0804f1004030802700ca236ca9e806b137e1dbc4e8406b82323bda032c8db2611009e2008241003a009c11e83d505aa236c89486bd038654f43ac837500ca01ac185810f123e3b9a035ccfb12110196a9e801d004e070c7c28ef70232247a030c06505620182032c40111b654f411f900b1fea45ac785403f803e489401f4061858a402a01fc06500c200fc00f83bb047a01ac1f48823073606ea035c2c5056206ea030c03f003e01e40358015004e336c1c4819f06aa01840ba876f1281018611e801f047e1abc14b88db0c6e18c4314863b1e8e3d0c7a28f530c9219d434e8891111e469444493b119a23a0c77281472ae900fe03c801f00d6283c4aa803f00fa018446a823f003a009c6c18601084501f611e82d1134a01f44f986af052501f64aa83c9117e445c46d8cdb137e0e2415089d700e30c641ce403f803e) (ReplayFast.packedGroup 6 0x2b4409e8abb152e451411f8aa4843f525c8b8894882bb0574552813d15762a5c2e686e707722a1c90788c11196448c42582310bf2042c25a84b306025444879415d827a2aec11f8a96827b562453a8a97043e2aec00185db078a240411f8aa5228a2b4412893f3226e3fb48e8894b1042208c09e8a2d22461ea43bc8231045e22fc0ae8331080509462ed823f154a0f140e49123046208bc0858381053e205c1b082c2847f0c1c437421f952e29d410f8ab12a462b347708ac904a22a948a294cb15a216e411f85db0f7621fc460934f0bee57fc0b685790e1a4aaa128d1db0f92448ca829552847f448c8ed8aa50462042c3058380843f0f2c0f6942f154907b616f81db823207560928f0a8393176c3dd88c113e24c820e1c5cb129106a61de81a91562530c46b8a6083530ef42f5837707ce208c4618cc70313508c566418189f2009a037c7bb10fe230445f92c30bf1002e129949480070724005806f0b9e000c162413789c600260508150800701bc0e4800b0b9e0ffc1fe8003079216bc40c81890fa21f144658881043644bc3ae85f9017a4b0c0d486bd098e28bc8f294cb0385000e03781c90016173c1ff83fd1032232c0c0948500160f2400583fd07fe01bc2e7881911960724a2b800b00de173c1fe83ff0b5e1f1410d80bd0af257bc0e48189110217e42638819119614048db9321001601bc2e783fd07fe16bc3e2821b0392062444085f908fe000c4fd800b00de173c1fe83ff0b5e1f1410c857903da06ac0ea893107220812001c1c900160ff41ff806f0b9e2064465912f031222042fc85af0f8a086c23f821910521f4430e861b0006185c3078619026e0f9c00481da83fb028410341db83920fa20c0c16d0301002619b89f1001107260e4800b00de173c1ff83fd0b5e1f440ed87f7060a0f741f741db801601bc2e783fd07fe16bc3e88d1b14124774a25893a83b31e1c26241c98ede01ba0e1d1db139506362d1838b07da49d438e86690e9a1d4c04590a10d5e1b7c366883c8303002c1ff83fd050503e61dd808d837a42d2037c1c30016176c1ff83fd0f5607b43e491db13a60f740e18305037a292a005c3fd07fe070c005806f148e02345259083057502360e1800b00de291c2e9836280df002c0e1897500de03e44a181c929a2023448540f98016070c1ff806f147a0cd4669406f80de002c0e1897501f241cc48540f983fa070c00584d1145101be00581c312ea0b741fd8195031a250c0c0806f011a242c0878efd039203e403a8a29010e37020e4c1c3147a0c4c26681c8811b02f40e1800b12ea0fe41ff83fd01e603c451e8313062101be10f804b011a01ec0378f8b03b237ea0c0c1c3001625d42f2818122da28420c0c1c3001625d40ca894303b628f40ce89ef06fa0f0c0b6823f03021d5c12889d323b61f24891880310420d0c1f2824506160c1c48582d1137109460e194cb10ce17b43919109149508fe0e1800b12ea06544a1819d13de2804016418183860d8c0c08a4a83b7002c0e185d703b60d8c5254215933a00b20edc00b0386175c4ba8195128606060d981ec8017173416e800b030225bc2c0895c8303002c16e81810be21cb42f689db047e253a0c0c00b0302133c4ae41818bf2062444040f981ce03e4011400b85ba002c0c081db042a16242c187f71481085649b87f70af624ea0edc1810b9a076c4948937077a1dbc2bd893b0e5a0dfc00041db8b12280c3b785cd07fe0ff440d81ed1042076cae7418183021dbcac489290b1a27d20c0c5cd030208540c487c923b908563fb8264830332ec0c085cd07fe0ff440d818910421f2410a8d1b127508562c18a09005a27a20c0c5cd19c606ac0f641378b9a0ef43b785f907d204dc118400b84a20b7410a8cbb03260a341af8475039e173400593af07060d645018375077a1dbc1f3882710962522005c3290c360fe400580030c1e3d2c81481810efe22d4388428d85ba094410a8cbb0e1a0a344c1915914050a362e683ff07fa51c210ac35f08ea0854386828d0a22280c3b78370851b11d48c18cb729a202f42e683ff07fa207440c88491196260c146421586be15e41aa9183196e0654a6891610a6e02f465a83690b9a1dbc10a86c520ca267a1aac47507f227942888a030ede40b49d791c520c9094616e850104a20d542e683ff07fa17b4288872d0f561f244ed83efa3b62702128c2dd0b0e17343b7825102da064c4ee83f907fe1c3c66391fd0a25094616e835f0ede0ef42c385cd07fe0ff4a38825086e30dc41ccc66508350dc61fc902c84a3140423a80030c2e183ca4b875b198e1c342858e75275e3d0c12891a511221a6c8df8f5286bf0d7c1b8839907de29042c08a1e87e71b7c04543ef8ede0ef42e6857907fe0ff43d5881b1046230439695cf0eb60dd4a3643998b0e15ec511835f06e21dbc2e6872d00020ef41bfc3ff07fa206c0f6882106ce0f9a1b8c3550bda17341fc83ff07fa1fdc50189fb0bce4ca44ec881b0e5a1c3c42d851302da564488943558a220d521afccb729a20d7c4fd8ca306d328242c089f486bf08941da81950b9a15e41ff83fd0ede07b440d81ab104256fc1024355941215ec501431590fe0a6217ec4cf0bf10b7618a82dd03860bf41aa8a4b0fee28421aac3552b1228221aac5cd07fe0fec1fe85ed0fee532c51289c10dae))) (q (ReplayFast.packedGroup 6 0x246c1f44411800a512c208443b8722485a1ffc36907fd106637383dd054a36049a944118822106421cc8670dce1cac393806b0dd2022c217c6ab0de9108e2e6886c88333194208802918ba0d7c5fa80cf2081104e2e685f922e2525a208c2f5057d0f663d48ca685eb512c00242bf80524d6460f41278da64e6205bc0b704561c8c3e6912311ea1fcc41086d705e902de1bd81b104561f343e591230fe6203c41082be800b001409380b700520f64a508b3087b30ef48a28b11061604342088b0307b20a8417987e888234514588810d061613346998c852246021441083e506ea0ddc57987dd16350586066828e82471abc3a54121821e13340b0400582420014a508126800b049c09180b68007000c002400d8006003211ac0030469103e0018776881b000ca55440380061e02200c0030ee10ffe001887087fb000c30f436980061df2141c0030ee9048e141802906d230b4601830b0542048a1b4c02906d22f7c69994bf1a8d0da61de836887f3207c5ab4123821a048a141c029077a0fe41418c2c87f300a41de812506d2043c23484cd1a6617ac3e587ff038e309c40787230e561c9c1bd81b1259a021c0448eeb1b7e305439c88df01550da601482838616477489188211a2104868a28126816f04845928127016e137c2f591cd1fb2588437191d90e760a0a05bc029016e2b84598812d8792491a090c121025a0da210fc15f0df504b6093812d07f200a41ff85eb043e0ff46b991dc87ff0f349c18fd90e7e58821fec3cb180d0fee89181c887f3049c09683f907b63f6439182511d6a312a1fcc029104a365a096c127228a04b21fac5d30e1e5542096c029025a049426f8fd9021e0d745c181b109a23bba096c029171247348a286d7025a2d921f7c73f01590da60908369024d0fb68ed8c1e87b30c2415089ac86d32dec0149145183e0da4a508c5c86d304446cb80cd099a1f043d3836902810f2e0d8838382ee583a147c7a5117d048609380b7024e4514093812109be049460f8029021a315c04384d11b923214055832b17ea1b4c1b8828f0df90486093914518ba175c01481270bc2083460f810d024204948ed881f099a11a43e487cd17ea1eac3c384e92a2612fc78b86d70fbe23d437c85eb1e1a1b2c2e28ce504f9048660f810d0bae1784263812118ae2fd40b080bd01fd0dfe2ed8ce686e303f492f4369810e315a17ad27f05e90cd668b8d9718050c562c68c26824f00a40938315166e319419a8c35070e09946284335966e0e1c628837d077a0d3a18ac0290b9a241c0148127066a0c521afc3dd0dce457415288670d261c9c6b5808906ab1abc6964335964a1734433872309a606c41288d7b187a2efc2bc95d10e3a1abc1c48752862b00a42e6835f10da17343b78c1f1fbe448c43f831507920f0c5bd8c3d223632ec62e95d106a90c563b78c1f1fbe448c43f87c90f520cd42e68bbf06d20c5488d8c5d09b20d8c2fa436989fa086c4418c3d017a499462e435f805217341af886c86c7163462b435f866a1dbc5fa8c1f078e0cac1508fdf021a1f243bc81c7036219b418c8f87177e0e2461e435589b217d21a1c10d06163ab219acb25162204d61de813486570c34ad0431596f604d45b241278052049c59b838718a20c54132c6e704ca582a18ac31528b2302a18acc3500520c249ac4127824e0c4e1ec83118dce582c94c80ad0746519417f838f2311049e0149459024e2c44581830923be22e48208b3122de2b82093d589024a5164014929907960c440938b65182a134c3da8c2686232d5c5ef8beb1fbe49ec27e42c5836235ea146c3c705190b0e7ef912306290af618c82ba851b0a84336421d8b4a526205bd42d27fe178410685eb239a3f6494d8f29016e0af4a5785c483134bfc3a7405b8e5623d2014c029051a2a9410e8abb03122ac41bb8319076e476c3e487cb22461de4407882107ca0aec1708a8703620dbc3578a610e46169402d42bb8f921f2c3bc880f2ab9062610e8abb005217aca658aa503120c1c1618a968313062401494c314c2087455d81b1038e0dec1628fa48313062415d8ab08313087455d802906ee0c6453a85eb28a6062215dc2bb005217aca6582c3858616941c58a8705bb1abc0d0875085870b0c162c389150d0aee15d8a968587087455d8a61038e0dec67042bb94ea087455d80290bd6532c5528307057629842d2962115921b1403342bb839e06c40e38f84850701ac37e421d805217ac1ed8fd90506087453a428385062a94146d14500510a0e1419537150d0a0e54b85db051900a656880290ede2aec1419459152d0a0e56880290ede2aec1418a751d7e2b242e682bb051a2a9215dc3db0dce219c1f8872b0e4e0e8c035920b1ad50a361e483db05be476c08c82a1024a1f243bc8a870f52230c910838f269e0f2c558832b06623c444f8875e85070f6c1e79221150d09963918251aaae477210fc59f193506a62e6821e827b0204181402980522b442f5813d03522aec1ed8fd9043b087483d413d94ea0f2409e8251157609943e491230f52230c41088bf26420f9c05e86bd05ee2a1c9388ab084cb45148ed8aa484a3516409e41ed87660a941ee86e710ce45746c087090d2602248a940298b9a07b4552813d054a0f74373886728ca35748ae810b0d2645f401495ac82bb0464785413d82ba) (q (ReplayFast.packedGroup 6 0x19be2e6866f13be2c22337c5cd0bf221fc89191dd1642172c0b84669961e07ac583466395ee32cc56b465d860e4fca32ac1771875193e2658ab68c93471c38d80268c8f0f0c92245738792086a1d8c0570ae60ec21ecc8c307b1036ea2c80da8c87162416243d9a8ae0f6231fd1a7195a0b5231dc6df004d18de2f184170a6518c613b94670d121bd230fca4305a5186e1ed80b28aeb015c64785738d7a5432281c5b124dd0a6e9f6829a89f70124022853288031a1c14d404d809a0b620f0c1d71ba1072e0e58dd11bee07846ff43ab8f92448c3d488c310fe1e0a1adc2531b1e452a13ed2dd04fa15ca12fc6391fbd03fe58785871615039616c866305a502ee01180e5017503ee15380fe81b703ec06d857507a2471c27d85ed0e5a0c1430d86d322360e9c1d483ab0be21aac12f871b1afa140c200835a8aeb03ec06d85750bda532c2f8911b0ede2aa454e8ab914da184e83894388aeb03ec06d84fb8bda532c396876f156e2a74265860c8933457caa8448d863205d4aa340fb8c3e17b4a658305144a043c092863101f6134c30940fb8da60ea41cf85ed0de221f416c8f0301f6126424b848d1df615d4220845b09f63bf403a8dc08c6317b4a658125021e17bc269897e8c53118c22b8e308c3f1dbc06d461d8b1a35ea24fc38905b90d6eaee835b0716577c24f460d88d204643ff415d89e6165498c40db81b6471c306815c8c370ccc16d802682bb057430cc61903b62a7230cc1251f45185e26090a08c2704940878efe8c23131cad6415d82ba036c8e3860d9a0a020430686d30d9a1bd4307c6a7004d18368e38d05010228ac297c6fb0df21a9c044440187a244fa0c1c1832bb905ee38d86ab0ea5057621180db0a5e05ec092815d14d10bd689191db15450b6e15492768307106c33289b280ff13cc2b6807f24cd05ee8e383bb07a21cb41828fbf06660e9c1d486df004e097c38d82db0fe20d6c05e837502da060a0b9c469099612fa0b8c1192b59036e29785ef05ea173406d8ab5155229b426785f911021ea4a1c84fd157229642cb87a928722ae48c5816d11860f044e3875b0f721c342f1853709ce469c7ee40db8a5e0bd40b9860d0c16173425682b11042208c89187a9045e08c4af0911100c602c40bd81710996133c06d88ef08021e72306c4cf14dd182e2678aaa82e714bc17a85cd0bf221fc891822f110e20a444087a9095a06ac53583bb22220f9c0b6817306ea074c1028a5682e716542ce81728c0314dc8d382d68bf70cac2fc42f585ea17c62ca84f30bda1cb467185259f7e44f42b644db8b9e17245bc42f589a60bd4297859d034617bc2f6872d060a349426d87651eb60e7c1d484e70dde1bc406f82d505b2415c9d0848d093240b49ce844120790bd629285ed0e5a0c144ed8765208a0e7c1d486ef0de20bd492987488a4b14bc0d185ed0e5a276c8268f5b2c0a037c805858d0b0e14922eac5710ada070496a45d1a7420b5a2e0c377181d16f662a8b75287230da26dc1a3208a136c7ad45b79102221c41484648b6b1f24891882108c91646a918c3689b7136c06f458f8b1e164422091028b2340cc22d8dfa8b1f4074811844f1bf115d610793fa89f713ec074802282e705cc5398a5f02ea2aba2b4d1230abb476c54e455ba0a63f9481c8dab1c09154e08c94f08a5f14bc2f6872d13b6446c0928f0b0bde139c33f84cf208914ee88d84e68a5f17bc88d84d309ce4112292c30b161d148e1bb88f88a3f132cabe451b89962b1a28cc4cb14b9144e55c8cc7155114262848cea8a1f16cc9ab4509a8d2458227dc4fb0045020e05580828a070ea416d41c5a9d627b40e290b6836f06dc50544fb94864b9a276c4f90e15008601084fb281d12b61db898a81ef070425640e581ca03da26ec4250aed134662d8cc7187107ae1bb870f03d5130627985e3130112c626a91ca895b06fc01140ff81ca02ec2da80fe89531e2c7ef44a18036003c0d2449b81161b8c1fb448f8b9e21b2244c08b2c1512162e485cb18e103de07b8022881f1ec4207447f82f2079a1fcc5cf0b962e22195c88704af0edc4d4400582c20014014825708fe512c8a2832b07f111fe002944b08fd09be13780992a7d0956357839304a911fe12b914500520584002825708fe0e4c2d286af0ea61d4492e872b05ea022404786df0de911fe5df830b17550bd61c986af0ea20b743a9925d2a2a4bfa12bc2f504ad11961de82f707cd095e0b0802904ae11fc242830d08ca302a242c6e717ea2efc433872b0e4e1abc37a8d3300d61f2462e88471a8d07b615283dd03d911fe1af825782c200a419583f902c200a412b830b186a11962e6890684af00140148c65183e17347ef8bbf224621fc1c986af09a617d42bc875124ba1cac97f808904ae0fcc37a441181121bd21fccbdf06162fd219ac3c104350afe87a921a82c30014a258411228a104400282bf07f200a41de85a52c42043c19a81610bba0634a3184c7051e0334625945123b50cd69238c2c82c3043c2d283bd02c231c48ed87c922461ea4410833528720f94625837505ba2f2a1fcc2bf082200141de80290b4a1cccb108b6517120fe48ed912310420f941ba8377168e0b745b84161899a0582208c029082211941c38c5108f70ef4a288d3288cb1044232802888ef0f54ac0446d898e12a2232c76f077a) (ReplayFast.packedGroup 6 0x22c3b4808906d30e9c2eb846923b61f2446187ab0ebe13a4386870a86a313949cc86cb0da2517c56b85eb011618342648adc80cf03948a2806685e755ecb19424f8f4210ca090caf31b322bc2033c0e500ce04845908aff161a297418383b90542043417988210ee619b48ed4121849e2bdc52a80cf14aa175c0908b0a849f093c57d881f14b10b7640f8a4e849f17ac1278a53021a2bf426b846905971834a1f872d0009093e40f88d3049d016e371805a842f04648d4406781ca019c5908aff0faa2c320ecc1190cfd019ea46806715ee198c56b86c50f76035c891931b1a361c34588847f0b320c1439683330dbe0e9c3a484ed0e5d019ea4682170bae52342f5806715aa0b2c581847f0b321cb4a1886d70b6611a48ed81190ada1f3421281d885970ef42728d1b037a1f24b0788c302da0b2c57286af273200c435e86d50eba096c1f182bd15f10b2e272806915f22b94357939904b63482033c6c500ce243c127d1db022f1ee4362830705420ef43e487cf0fd6230c3bc867f059644b4660831f022e044c06a865306d21f6c1274217842e2bea129c4c9287d085e3da8ada81cb039410b953715e9085e072821716662c1436285d71d0a2b8c06b8cb30f822124234848709922cb210bcb05162603940ce94331639067618c95530d450396072835f160a03945938b330dce0f74a6994cb0ece2cdc2dc85b10e46346c2eb846922121f2458e87a911861eac6598cc109d62b8c3868b35033a325c39f95cc81cb2ccc59385d716261f5458280e5163a0e1c5318b1323b61f243d48af50d5e062c129838915c64f3416e821706661c742d340e586320ddc3ea8b05077a175c1a88a6301ca2b8c8ed945322462cd441083e5057606ac6718d9281cb0f5418c837701e211a48ed81190f921f3489187790f561e1c410829f09d20f9416c80e505760b9436581ab1b26131404585ed09b91f568ed87d382321f3c33f47b986ee0c644b287728f6b41c465940f986ee03e23d7c5d92bc11eb658c9439165d1e9686290f708b239423d0ce9f0f311e7e7108fcb1c5d1e7656d8b2302fe2c523ccc68d24d20c0223ed0ab1d8e11f4859479596122b5c5839107161d1e4e3c980cf019a2b523c9ca4f01ae294a0acc1c712e500360ac800c88ff1cb447a44798cd21c943c187970f26160c3bf81b518f21f243e591230f0a21fc23f8795197617343cc85f509d611e450b472f8d56009a23fc7250f061e5c334879318f21f2c407856b0f9206d42c1877f08fe4b3439783190e4605b4433879d07aa488c3cc479d8ede1e6e1e1877918360a845f847998ede316a3cbd5890eff1dfc3c187250f2e1dbc5bb47978efe19a43c187250f26160c63c85cf224621fc2fa876f0cf11e563b78c388f271dbc62e477f87b63ad433487250efe160c2e681b50f2635ec2678b7e8f271e3c6bd8791899e31023c7c3790e0f1c1c673477f87b63ad43bf478d8b521e323c5c1b5038e3e6a3c4c5cd200d00d632980348f0719a43c0c1c703623e6a3bfcb89121a312a216c5cd2ac110ae2158b6d02f22e1a215c17502ee31221ffc42b085a0ffa197c70d06620cbc29b8cb51ebd1df61be8777876e0f9219fc809067d1dd6892877387722632392c7250ede0b12383c17527c91a961e693828c3b06d400242c58cd21874ac482c48c3b1a94a198669058b0b142e581b10c3a315a352c6690d4a0b145bd890d18791a9633486a5058b132c2c185cb05891a962e5870710ce26ac391877309aa1a92383c4cb0b961c1c2c6877516ca1acc60a477589461b5c1fb87230ee7094462247718996265a3acc87f224631e2383c9970e0d1d5e387955a8e9f071c7c747319196212c0e14729a92e2d2a20cc6e3004d02d605a841881a710b421580d2854b1cfc82640b587ba44c415283d10702519408d80b500c2552c68c4171899605c2392c5cb0996277a390c8d903851c261d683a306ad0d6ea8389c8842f094c1ad821706b11c1e60a897116c91bfe41081c927e511fe1bc847e8dcb0ee41db8a8c8d9b0cac0e14669a9a619a2360c6e528111afe08d811d00451ade1de88d689e3100c18e84f080df0f242e5806e8d6706c433a46698fee19a2166c3c70d8a32cc06b87bb0f824c6c40b87ed05991ab62c489448d4b16342fa46a38f92476a30ec4d50c391a8642981c2897b213c23484bd084a15b4274881a8d3f127437b469b8da235520dbc29d234e06da07fc0ff0b1a162461246998d3203340678b4a8d3348fc534469590fe070a327c4d30c9d02ee52180ba822b07cc08a46938ede1c82246c3c109191a262f0948e893718ac24d46858af639aa340c0db000919463288a068aeb04ac2ba42ed86ee0bb233fc3b90d4919ee1e487d48cdf17746bf46698cf61dbc3378669099e2ca461191db224621fc2f888e718cd0b062e682c08cf719a433cc4cb099e314a33ac1752c1d19be26586698cd21dbc3378c1b1612172c0d885f11af6162460e466f8cd21dbc33746738c920e243a5466f8b9a19bc2f6872d23b61834891887f0bea16242f88c5a8cdf2c842f6872d0c19034e45f932101a6031435f86c107fd19a633786730b9a17e443f912323ba17342fc887f224608bc0d588871052220446183bd0eb6573c38683750e5a338c1998fbf0e9619a436f86ab238e009a339c5cd02e119c615382a908e5)))) (q (q (ReplayFast.packedGroup 6 0x3044294806e84fb0ad4350827d103f049c40446a1856a108c54d44b1856a09f44de80ff039e1a043088b5b0b9e0eec4128c1100de448c117823109621a8400644b1856a09f4340861116b603fc4128c11181e161c25884d5110258443d48469269e1414841461184fa03fc257ccbd01e229242e3814f02ae042c308427d856a09f4606944b01fd09f615a8bd5137a03fc0e783b90b9a12bc5ad86ff224608bc118827d182a210400687a9103e303a13ec2b517aa12bc5ad86ff224608bc0d5827d19c6304a13ec0ff0b3a0ad45ea84af16b61bfc891822f0356123c54d85010cf6573c1ba8ba101422814103959504f912be15a84af03523042257c2b501fe108c54d87e917410ad607f944b05690d862578a16856b03fc42182b5109e06340cd800b175217341b08baa909f17340c6818f10821a02421c5cd0ede06340cd8c1d183e06f4275857b045e35ec3e487cb0f561e142578550856b03fc0c688430b9a213c0cd82b51862346c0de87c92afa230c263842d17521af49cc42b58b9a0ad41b0c57b2b790ad61de8bdf10b62d9433d8ee123ee1bfc9f98c2d22462eac271822f27320d8435e82b5102d216e9948c2d0826135461342b5856a3ae2427c5cd03360014ade857b0b023092421c843031a3072421c19b183e21064dd868483370e2c199819b144a207636f86488d6f1674a6a419b8b3a26ba031c231001b018c0068218831f21b455140ff81fe2c1c0c785cd0fee30542c181b3108235ea091c5830245063e07f8c0d0ede03fc60686b7160d048e0cd94d681ff50cc09180ff0ede2c2207fc76f108617340d891dd0f921ea407f8b5d2c1e32940b68c1d103a063c42740ff8362173465d80ff109f213c6bd412390b62c2409180ff0be20564588412384da0b0443f88812246230c4c1870d06ea346c5888ae70e5a048a42dc6b70b9a58542c68c1890b306f4abe419b8336205242bc4d31539213e2678c18909b512c606484396121c9460d4841899e303a14ac0cd01962f9a003c295000e55da305c4d30c150d8e2c18362897312e450b46f7a7da1bda2f9c4cf0b0217ca41fc64f0be620ee2bd88398b023152419c4cf16e920c65b8858116d51e462658790905720ac59e482589c603d4a6d8808864303d436995db05a10c563d488c31049063e2c1831482d30c840c7816925550b1e1dc8307058d20b615392e69057138cac9482593e210b240fc88111e1207638e92b29033173c51a481589a617d2173c1b1057608ac17382e32949049e27181269013138c07a86d3148a0b423fecd1b0f921ea43bc82b5117d1fee27180f302a51fe62ed82408fe301ac14247ed8dce1bea3f4c4e301e6536a3f3c20b11ba1d4a3f1c5db0dfe3854a7d95d88403178c10044ab89c6563a253d24109550a1625391b7082e0a12314c4510fc50ece009800f0399058e0b1819507ae0eca228c4510c521e92228c45108ba117c71a41dfa092380c0ef8f548fcb394486e844b1c7d1f8eb008e4e8a6b014c20f42a98ed61d9c2dc85b10e7214d2059c3a9055202ca3efc68b004d1f76001936a8fb7471481042ab82360aaa3ebc3bf100652b43bc42b3856a0adc1598e95202e12747eb47c1971613245c2478d860e2eb20f3c17503ce1e3438347b386322eda3d6c4f31efd1e363c687b28b5316a42a844ab996a529c25547a18af224aa3cad4a324711e4e2bf88a48eeb0df48a4877c8ee71dd48ed46a386ee0cf2276c1bd10e5137604a8022898b0a0c698442583564c2a1b4d597196508ee5fb80d716f908e611c823b102d0d463558080866f1b9c433872b1ad5039623484c91241019e033945901c90b7606f934e81cb019c072914506a20b7457f8b0d066e297216ec2dd06a3513c056873f1fb10cdeac481050612562491b8ade85bb56243c982dd117e1eec89191db1a66295216ecad505ba2b5a166c2a1059909769ec91da80cf03948a280668243177429a406781ca019c0908b2104ba2974586830b077a34cc891882107ca016c1ba837715de2c64198c6af080d0b2e35586d10df90976a2f8adf0bb613941de8b0d23b61f243d4821915de48b412e84dd166217c43d6425d837a1f2446183bd161a4e6491686bd09ba1d7c58c833706621312090c0e500ce0484584825d14b2043423484cd1e921b5c2f5876b059621f2110c70f04410976a2f8adb07921394584805b06a20da412e4351884a4e62090c0e500ce0d443518ae70d4613b4185810d077a048426384691a663d243e691230dae1e1c41083e508fe001400f9624824313b4351812115a6369ca3f87ba82431a8c27685e1099a11a46998f490fa21b5ca31847f0b3e0482351c6af0d4629542f5805b08d21334699810f0ffe1f343938787011251aca8946a3868613b62f593f714b60b2e23484c905950d5e36b8f4886a30394033835128be139402d825d0da21b2c04484ed011623d49ef86ed074e52441ab8715238e363458884e91a36198e3e88cd286af0e54a54879484bb016c37c86fd0dbe1aac045802727be0e9c1cf83a929220b54026825d0e2a3634aef85b306ae1d1ca3143698d7a1b44365808901160da49ef435189ca4e6436586d1245a0d4426e84ed160e016c045831906ee02249ef9453074e524458744ed877a109226ec6af0712360c97187c6898b0aec03444258d961b4435e85eb00b6) (q (ReplayFast.packedGroup 6 0x22043d487e2905714141398b770af256d42fb88811033230cafd47e38c722fcc38cd43917c518e6659863918b605fc61c450584e61414ada85790dff0cac2fb45058af256d42fb88811186073c363881900060eec2fb888111861ea428246c781622db4a4b8b4c84e715e4058827309b6138c2fb88810f52230c36386ff198e2de2363cb6917c6284cafe42738d8e0cac2bc82728d8f15e427186c7016220aa34fd4950d5e1a7a363c5cf0bee22043d486c68dff284c19a46c794265782360cb6b155653e45f2464b8bc6171423882008c2f168c0ca85e5249214cc38c91e08a0b27c43ae43c586320f12202caa929ee2f8a1e2c3770fc50ad6837868484df132c5b041cd93921aea058c159078a47040e6826f04720564058818d0652018c15a883b299219721e2c5cd065202c40ac806304de08e40e685810af60f140c68b80878b0ca405880630af6160415a8159079206340e78c550cba1ef4006426f865202c415a815900c606342a985810af62fea11cd44b02b1073619480b10aa60ad20b4c8c11196448c88b8168801b173437f800d1f8905a6117800da24608c411c800c8163056405889350b461c741c581990c2e09bc10290a102d20732058c15901621014a65425b8b9a0f1209ec25b0d822724040813d06020e9c84d8352878b21b454742b797e615ec5fa40ff8b0e2d42058c2b7084617340588b5529a6219c5ab872312c102c6194815907ba073c001857901620e2c4338d8502f61cac4e48865066e1af405080fe82fb346c5fa40ff81fe4c82058ca950b0e2a42001c3c90bee53c4a7788810f52230c76d8219043600343ad875d02fa02c432585050006420c44d846b08d21b1a15bc84f0b9a05642fb887f1102448c46183c5078e1d74a4b886b29620adc35e8b7709c621be37386f890d7213c2e685f71102230c21183c5078e1d7443f912317660adc53643c5909e17342fb888111861ea40ac83c52bda05b4aff875d0e1a1af41c5870910cb0f74373920b066d0ade8e882c1056e08ba42dc1a916ed213e427857902b20f741c594d310ce05ec6c2872b0116272493b81a92c0d213e0ac94b107ba15e4770884f0716534c6c2886702f61cac04589c924ee213463885290dfd213e0ac94b10af6161c33d94d318ad19ee33d83ab078a1bfc11783e70462042c1c0829f26f90ade15b937c909b31742bd8c5a9087534c002483d861a2ce226ec04f28d110be6c886f480ef01dca1a415982b20ca41af828482b305643b784dd085e19a423c815906520a145d9879f0b9a532c2dc8b2115f61b140de84cb19f235ec56d8579192d1376217866908f20564194828517661e7c3b784dc8f3f1dbc5924159885e11e433481590dd319a459881a916051b262fb887f2246346c3348b3121a62c0a217c329050a0f7437388671b0a1cac03586e9085e12221b0c7c90f960d8484146b986522ecc14246a78b022ca2350ce210f3e3f2c4fe89a08ce71124873442d8b0610b2331c74106b1192632c8d8a83c3074c0f0451989a6146231cc3c50b9e0862308c6632885145608793f6850b50cc142876f00c614f40ac442d8af616045954285850a018c29e842d0b9a137468d871d037a1f243d4851519762b6c1e4821902da42e457545158f521c742e68afb078e32ec56d82190436345c659816d017a296459084e30a29137659184eb0b9214f42f786271a3606f43e487cb0f5635ec1b0c78506c110b6037828500c618442c08b1e850b018c216876f08f210b42c181b318f21f243d484dd0b9a35ec26386490da61c7431c83c9117e1ae405e8417236e11bc2df91e50e3a022c3b28d8d0dc60a12324c583036611e42e68d7b098e31e43e487a90a7a1c7431c960f117e05b405e8515915e105c38e81c71d023e5c28a87551f261b240458d8d00d61b8c35387670e960e9c1cf8389107a24ba31cccbb0b9a20cc6bd44dd8bde160c0d985cd1af6131c29e81c70b4e3a02216c53d0f15045e08b8d1a87f31dfc59843d9a3b6133c31c409b81361372031d43300c50b163578752847b1be437d80b38d4e01aa031c06f016608f416280630b961dbc0b8406380de02cc11e82c5000a28cc1ec81cf085a0fe45c480631806002c5e540638ede0eec32e86ff104619ec89187a900c608ba216c3d91926300c3b7823e87b311e459842c598ba0b142e5818d18c2132c8ed912310fe19cc62b42c5858a2c921b1c783166108f6059819b0cd1054e1e883bd1102221c48a83d8816701bc05983630ede0d8c002842d1a9218440c6815323b621bc0e387c9060e3e6c3d48b57047a2c0a216c61109c6476c3e488c3085a1af49cc95f286c71734350818d164a06c41b186491af51a8663085cd23b6448c43f8c57099e19ce2c385f48c93133c62b43ab87920eaa059c06f0c921dbc21280b30b2a19ca059c3d10d02511407a869b01650a6e14d86fa8c87172432146738b9a471c39683330336289403586d70dbe009c35586730d422bec5f98bef099e190a350cd7912ee138c37e464980de173421285790aa518462e68552896315e4212d1c70e5a0ccc51286df0c92009c35587488643138c190415387a21a04a2280f509c60a9c0a9944902ad09f68ed87c90f5227c46bc40ff9182232c8919117045e10949a7406f81fe0ad4426876f01fe0ad442682b509621a843088b5b04fa) (ReplayFast.packedGroup 6 0x4740028c4b044a4a4c1cf83a301d61ee407c8c2c823b04741dc808d0b91047600680ff0b46065403c80b107ba0474a6586e710ce16e42dd82a90e4e1cac67b92491392022c38686bb0d7a1a4c67d830d06ee2ab208ec3dd00f202c400680ff032a089494983a301d603e61c083371ace03e207fc1a900f202c408e848501fd047603c80b1023a2104094823f185504a64a98866823b2104624411ba9de23e40d5932a81ff312c0f58c7080f301e407f825b02360a64058800d025217b407f8079023a2304a6585688253046c07f8079000a0a6455a85cd0be5046e07f8079001a02c443f88812246230c08d8d33023b2aa428983bf0b9a458c3ad411b80f226ec00240ff82360a6407f411b90fe448c69980ff823a01e408d80ff04da2a442f885810009047603c811b01620cac54640ff8846046c03c80b1151a03fc54a411b859e0034106811d0b3a17b4396811b19c613cc03f81bf0c95046e08e80790b9a534c2e4812903d6046a094d3f30d26208438782f4823b02c403c80050b9a210408e812900d20c1c0b886c72b8d05c619a82ad24ed04a63058858823b2abc034811b860e2a1455186af0dce219c37a87270e5601aa089d123046101e6006897b074641cc0c2956701e632342f385cd00f2042c35f95ad098e055c04a9475025101e69738023012a053a006c1f70b9e05c4006810b034e01e432795ac80f305c40fb81a704de003405885a30226532c08d811d07ba1b9c43385b90b6201e419a872b0a660ab42c88d6a84df069c0b881f70b9e02c43f187a90f8a220446685f9099613420d3c00d016209bc09291ff034e0f5c1ee88671a4a0c9c9038334834f09bc006957b246a05c40fb82fd23fe02c40d38ea71eb605fc18a426f82e207dc2e784e3075605a42d1826f0be2136c5f743ab82e207dc006810b0162191c0b483ab2a462fcc60e91db0542448c3e7950507390eae61d83ab04610c5655c80cb17e50bf6058840485f301bca1c8c1c83ef05c400681f714da042c26985cd2b5907de0b88b4f10b605c42e68b750b7a05a45ae41c3814255ba0b8c171001a042c11887c90b9e448c41095ad0386119405884cf17c9070e1dd810b0462448c41083e90f92173c18a417182e200340858231224621fc41080b1038612b45b64171801a042c05882f90462448c4108171077207dc1f3837714d50be6006810b0462448c4108169095a02c432e8b4c82e312b45a6416989c61b9c4338727047903e650294db05f21a7a006c0f9001a05a47d185cf1e16046454e86e729a6418401484b510b105a67d18a6c801b03e40b4800d091e173c78581190b6e17e426784b520c21b9c54f400d891e02c4546823f00de05c455781cf001905c6a698841005105a607c80b1077a3e8c53580ff14e60ddc85a81bd0be2001207fc5cd03d5003628083bb0b9e182c2fc8853001903e607c816901fe148c089c5cf0162044c770817117ad044e61c8c1b23b60c643cd87c881ff05a42e780f901fe04ac23a85230be209bc5fa82fd022509be27185a30be2159c13745c186324f6468d456789b6067460c44db8b7a133c2b38c1e84df02c403785bd186d05a607c80ff0b9a136c5ae85bd16e903e607c852304de05a42e085cf0bee16f45fc45f7847e170603783c517b509be29180f90b82172c0b8826f08262d2a2e0cb53047e2d822c8ccb5292905a60b485cf0dfd148e07f84db87020ab419ac6e70b46532c2dc85b109121aaca8386f482d316dc0e140f981fe02c4323833509b6148c05885f102d2164411f80f917f916462e092f7216905a62e785bd02d1148e03785cf016216f411f8be489b702c42fb85a30be2136c29185cd0b2117de5af823f16a116462c085bd16c9148e2e6852289b701bc41881191e650cd6271865682d301bc2e781688227173c2fb88810f5202c44d18be317ae0cd48c5803729e253bc08987dc85fb16045f742738422192a0b4c5b705f903fe07f84db02d209cc2c88c1d18aa16f608c84cf2b59164641c94d318c109ce0b480ff0b0e09cc058859084e705a42c380ff16e905a607f84db016217dc44087a902d230ec5bc8bf3066a18e405e84e300122ef20b4c0ff04e602c426d85f711021ea40b4881916ed09ce07f84db0bee22043d480b10cf650e45f195fd017a02c42718009095603fc5f184db0bee22043d482731d62133c2de467b89b617dc44088c30162331c5b441698c721c6207fc0ff02d219ec394952317ba16d62da91da8e53173c1c082ad0b6e17e426385048cf702c45f481cf0cf51bfe0b8806e8cf7173c05880030b0e2f920b4c0ff078a05a232bc381055a141637387ed10de195c24443c587760f120b4c0ff016205a42828ee1189105a607f81cf0a0a05a22e4c23f00dd05a627183bb0b9e08fc03781690eba1af44374505847e19ec03740ff8a0a56d42e48b5501fe02c437f8b4c811b0ddc04645c9847e1722363d123109d172628295b50b922d84363826f0bf11b1e44088c30e5117262e485052b6a0cac2fb81c329a6581a2e4c50501622db42e481c28cbb197403745c99102230c36345058b9a17242fc85051055213e41084ac9057133c5c0450583d614122e4c32b0a0b02c45b785c9224614122e4c5c9016221fc2fb858716d5141627180b123b601bc59e86af0fd909ce058857904e656d4282882b0bee))) (q (ReplayFast.packedGroup 6 0x138c2e681fd1066133c1e48c1917de0a848ed87c90f521de42b98319017a30dc5dc838b01421abc14d800883fb17340fe82598b0227520fec5cd16ea30645f783c90542476c3e489d50ef220ec18c818d186d059e669853f02e5058e075831504b21b9c69a88670e4e0d7c1ee85a3031a0cd41eb82ad240e058c19b8167055207f218ac76f0b9a14f433c89d50b020c5460c84690232476c0de87c9287a14fc3d5432d9376173429e86790bea160418a8b751d7e2fba12cc76f04b10cae976919900f6053a193c6e30df50bde38786c509310b8e26784270b5235ea075c76f01d5093e5848b152b162bea075c0eb09c603cc127897b07420e7c1d182fd24ee023c3db87f0849f14f42f782e30b4e562431380eb038e093c08e897b20e60e7c25082fd22fa0bdc0da8f8e85c703acac48c8d0fd21dbc2e682e285fb1cac9bf42e3907627542678bb884c3172c3b840eb8ede03acac481a9049e2c24ac481c996422c7c26a891881d71dbcac48679039231ecac48679041a14f409581c92306179411285a3032a534414c839f1ea203ac2dc85bf09ee1dac3b48261014a1b8c36f87230146231c04a808f0d5633dc2ad8375175e580c197939a849f1dbc17188670e461b9c742853d02d20d74127867903522c8458f82f708d206f42c08427287e15547e0810b10d21cfc39b83011976204c7d88fc304d62c54196837285ef14f42f785a70c4e2c7c0de8f6685c7532c2dc8e8502d2096414cc61729a1096633c81c98b9a20ec4ea41538b9a401c07f853d02a205640a9949d04b22b6440f8af902d201bc0e391db037a448c0e48fae84b303fc0b4815302a203fca4e81590a7a207c0e3819904b20f0c0de83190ffa3eba12cc3c315ee476c0de83190f923ebc17b82ba83332b5c0ce8ad482a703fc0a98199023205a403741998b9a05440ac94f10b022c5a0a9c15101fe05a40f58b090b9a16f458f40ff82a2054c07f811b28b21ba20a9c1510236069c07f945902a61a9c36441538a521a5207fc151023603fc590815316120d7c57d86790825054e0a8811b01fe1c8459040ff82a20564334811b034e03fc58c8b1b037a147a07fc3b702a203fc046811b06be1ba207fc1510cd2046c0a981510236056407f81eb163103fe0f580fe82a72c44390829882a3512c001c32b02a209640014151801a000c0a4c0f50da6138c1cd91b7140a002423893668007000c0cc85cf0cf217e443f888122461ea40a491db05f105260cc85cf000619e42fc888111861ea400685a3079244bc3ae934f117e1c3435e816d017a1802001c003001a05441904003801a0d7c0cc800d00060c9c0a4879100c6054c34288f105f905262da806f2a46133c17e40038332173c2fc8887105247dc1ba88810f5244440b6887f224608bc0d58149039e08142bc85cf0b6e000a12cc321001905460068151064e13044124151801a0c9c1718327001a03d412c84c706c6168c0cc83ab0142054408582310f921ea4888816d2542081a1d5c4c7064e00341cdc5e301ea1b4c40491b70b7e2602193c2590332428419383770f210c9e1dd83e7064e208a1b1c1990776173c1ba95a929d2576212cc5a30332173c2fc887f1102221c89187a9105208bc888825923ed0b8e36980f509c60b8c50286af0dee0022195c35f00190c9e3d4911102da230c00685a3073644bc8d38d3a84df1b4c16884e3024e4d44137818d27410c56629858118b90bf6612872118cd066600684af033106de396859d0baa28920ccc00d06be06640508a0507261abc0939269036e0c520ccc00d06be066417e831596be1c845bf42fd801a17341af85bd1675066636982d104de0c8407a84e326a246dc73281990b4657ba171c6d305a209bc07a935284e717341db95ad23a617e41718881110e1de44618829250a0cb41f342018b4617b42798ce3037e0704139820085eb134c28d42cf876e1a8a14cc66906c50a162bc845084df2024255426d839e1e5a12dc5d30ead07de28c80668353073c23c41a78b9a019a0bec621093505c60378c1682930ac40064129839e056208ec3290509018e194806281d303a4416411b839e1e0a07cc4750e4901e60e7877e807b00bc2074021841e008201ac03d00690036a25800c807f0dd4056401f821e007a006c0f900f20034058803f17e22f8c2e5811b151e13642fc887f1102230c1e18cc70eb62fcc38685a3249213a4a3e411b81f200fc03c8bf101622f8c006811b02522fcc3988cc6823703e403c803f17e202c45f183c3001a172c5fa82b517e606542d192931ea205f492087c911863694832403f835203e403c803f08462ada01fc0b101f201e461c800d007e317415a8c5b032a168c7a88bba807f04a461c83190b3a0efc26888c1102e0a8460d8bbb038600fc7a881c1029103e608e86cd023a05c41de85cb0b3a03e403c800d016204a45f2811b17d104760b880b100f203e45f3800d02522fe408e8c0082e303e40b881a70b9607dc5fe84d50bf507de07c8171034e07ae1de808c834f02c45f58be50b961604ade417181620ef407c807917ce0234601411b8b0e102c3ed811a81f306a407c8079001a04a403c85cd01f205c40f594d30f7230aa08eccc70b0e04744654171a9a61722094c19519d64a4c0278508823b212c13640ff8b961bfa07cc1a9001a03fc0ca80790162) (q (ReplayFast.packedGroup 6 0x242e68051031a346c0de87c90f52182c1ae86c083fb033c3628d4719fa043c42288472246220411685430be907de1bb877683831d4c3a894bd25fe4b9496088dd040d06fe9209403045104062c0881480f33f7c086879480e306f44928d7a80ab0b5416b866b054e013c24b810080a306fc1ed8311001206fc3fb800500a20f6c02a950300f207049128070838329540fe8a6880f300240df83db00aa540c02885cd0fee05f4194839100f21abc9e682690dea1bf436f84c703ee15e42fa887f2246476cae3407994f601c68ed87cf14ca29e41e0807080ab00240df87f7000a05f402883db079e144491092c900aa01e4ae38a550f9606f42c1878505c62a7a03cd1db0f9e29e41df8071854201c202ac1c7024a294413686ad01062a12028c1bf02fa0f6c02886e725320e8c9128d6a80a300240df87f7000a01e40e38009024a014402a4079837e1fdc004800502fa0ca41c886a503821abc13486fd279a1bd426386df03ee15e403c41f78ea21d4c333808a838306fc35280090fee00140e081f71722346c3e487a929f22cea0fbcfdf0f921a94ac58fdf224621fc2e688150b022e5a0e0c1bf079e0f6c0be9221038217940fb88670dce532c90b87270e7a1bd42dc83370e7e0d6a0fbc1bf0a221fdc0e38009000a03a402ac1250a2a0152074c5cd0245020e0748d7500ca10cc04141cd835207dc0d389d4838306fc3fb8009000a0f6c1e792210a2217bc0e08291098e17344dd862f0be9070600481bf0fee001428881c1039a160c2bd8b0e839b17340df87f7001200144dd8814838306fc3fb83db079e488428885ef0c5e098207ec5ef01fa10b405585a71d7906fe0e680090ede06fc52c81a900120c648ee82510f921c8c3d4886709fa2a74536955322362a3a0dfc009039a06fca6986e70dd600140e384d3021e173411392b91a3606f43e88d7b1f2a3e2c29f84b70b5d06fe00481250ede043c0e6822701b617c477b81bf06120702113c005038e01520e6c5ef0012089c0e6826f87ba219c37386eb24161c9c03584e70521073611383930d5e073412cc72d272107363b78009000a089c3578393039a15e42c087530ea21cac41d8c19156a023c69980eb06320f0c3e48c530ef20a7c93b41cd801200140e68261156a1734267825884c33f7c891887f0b9a2052113c009044e036ca698a250dae0024acf876f174635e45ca4181944a1b7c19985ed0d5606040db42278ede002400285cd14fe06f426996031af50736004885700f103ae8ed87cd0fa21e1c07540798b9a2752031c6eb039a1222004c22700c601e4a4e83db0fee002427181691d6a001e40f8007176a2d1c3598af280f3089c03187f70012562403c83f900c61fdc1ed8eb500122c6cac48ae104c22c441af8ebf1605098618c83c1059a476c2518b030f921f2c36b86a50ef2203c1fb83750e460bba113d44b00c505ce8d386a082cf0cec8c540a5877e0bda031c00900c6534c0b480a503521e7a052c06307ba0a4426394d302d2532c2d885b906be1dbc00485cd18ba2fd462b86c519f22dec14c913518c205cc205848307e9018e052800900c6059c0b9876f0be22c5461d8643099e30da0b3c0a50012018c0b38669103e17c43b78221837e06740e0cb090d5a30720dfcafb0d5a2fca0b3c0a500121e7c3b780f981f2018c62e881f17ea06fc60f40a58012018c0b380a502e61dbc51285f10b9a1b5c39685ed0b3a01bc5b481c123b630e43e484e30f5222fc05e94db175d02960b3800900c605cc2ce80a503861dbc5d741738ede30f20b3c76f02ce0f0c00481730be20884137822716ba307417c8bd7063205fc38787bb0f7e1f1440b8805119a0d0415c83f4844f476c3e487a92b162d3ca1c8bf2844300240b38173144a17c436b872d0bda16742e681c116ee306c3098c5a8383132c25184bd16ba1eec17c41738b9a307c0b98c5d04de2fd40dfc22107d905ce60f83ed0996046413084a30f921f3436b88470f0e05cc62b843f28de1af437a86af177d059e3b7800902ce1fa44bd839f060a2efa0b3c1670b3a17b439680a5038619e45d1860d1775059e0048c1f18ba059cacd8c6118ae161c130416786322efc0b38393292a1abc05085a30fcd059e60f8c5d18c22fd415086c50786205c46083f4814b0c141cf85ed037e070405282270b6606da075c11902cd0026004944b0d7203aa0fec5cf0b0607f2003c38f0d5e4e6437d80070d1e09a2075c0eb28b20022075c2a90b9e00241ed944b01d60cbc0b4829100f2131c4dd85f50b022ca457e889319f10cbe004922505520024a25832f06c6160c2e781fd099e2ec21b1c5830b9e1d642fa432f9a361f245738ae52b162ba218ac06b06290aa6004944b01d60d8c1979537103e0aa21b1c3db289605a414880790b9a131c12c8adc86bb16046bd432f801248940758b3d1672067459d42918fda141415686af066d09a69e6800713620a44134419983322b62196c6f10e7a0fda18ac6f90dfa0af636f872e855301e4569429b8f3a1954127c17502f22de20e4cd1b037a0edc03483770579002600480eb0ede05642e681c902d2207c14d824f0b0607f403783d9186d093e58491db049e1f2214dc15916ba2da40ce8b4e8443562c3e441c980f20724584835f065907f60da878e82c713ac11040098ede058c075826f02d2) (ReplayFast.packedGroup 6 0x2400680ff02a20054003881f248a235c11f8af8805b0024006815302a200540038b15187a173401685890be230ea016c0090aa50036016800d10860054004842300121e2452b400d801200341af802d802a01bc0168135002a01bc00485cd0b7a2aaa016c009002a001c1618aa8802b0024016811b00e20df400a816929a6219c002901b0b060a9200ac071005a00242e68939001200b40b7801500e20df408d832900ca014440f80790be22d8c3dc8b5480f32d943b98b5680a300540028a250be21b5c0288a7280e30024016811b039e01c40b494d30f160012038c009005a046c0e78329000e03a440f80eb0be20882032c00911a1014600481b916c500b6016800900a2054407f815302d20ca440f8015011a0664a9183c50be22c02028c02d00ca0144a69808300090196004800d03d61a02016c0150652001c004802d02a203fc0b480eb15b62c2440f8a2500e22bea016c007002a002430c835f001a2bec56d94f714b10056004807901fe0194194815302d2207c06d837d005a0054160858d184e1dcc5fe402d8012036c032807901fe05a40a985e701e600b4396807e81b7002403c80ff0652207c0b4815302a2019406d80150119036e032800900f2054407f815302d20ca440f84e30bce03cc046872d060a0e7c1bb910d19f60b0425091850d7a1e82046cb11047e2c0a03fc37d0b9a0edc00483e7216a0854160882703561af42bc884b29e611b42fc402d8b9a0df41db8009005a23e441085892246476c6184079801202342e6807900ca01fc4368009001a17342f88ac323d653ba046c0650d02020e1db8009011901fe1db837d11a242d450e800480f30ca4004807f0bda1cb406d8079001a179c5128305073e21d488984a1245e06940b292d50aed01fe0028065001201fc00685cd056a0024468886d14bd01fe032800522360d7c00485cd056a0bd40048273031d0196004808301fe03e407e80158e5a17b410684f3236216542b6846f08e201fc00a80650d1a571488640fd81f2002404180ff02a20ca400394d3103e088207cc08301d7002407f8151000e054c0b480f91649020e0038009010603a44338723084603aa074c00701d1020e0418009001a21541af80070012193c2e685f910fe448c2f781250aba043c2738f2e81d7094452c4083800e020ca6980e980121862041c0070b9a00242f780050106189cade40838106002488d800c8107001c2e680090236020c44088c301d20034ace40e98012001c19485cd00f2020c44088c30a26001432782b506be12a460e408380f20014004883e80f3002433480db001901c636b91db07f635e2028c0090a2a0752003d58900a21fdc11c800900e203fc0a984e302d2001a038c0510fee00240028313024a071c7858f9b036a1452028c00928b20032004c0e909a60144433872306be0024041807901d205640cd8005031a03ac038876f0b9a0adc0fe884c81d70144a6585bb10ce1c9c39186eb0dce002403c8159033600141c5806b00c605ec2bc807080a303a42698079001203a40ac818d01fa1734028806f0106066c002825f0ede15ec0758c5a81fb03a4269805100de01e40748159071603f416d85cd04be15e40bd808b0e9a1d4438a860e81fb0144037876f01d23f7c891887f0f920434004808300f205640cd8005031a04a42e6825f020215ec15b89ff06121fbc15083c7018232143bc831f007901e6074808300a2002407e80050d02534c512806f0dae01e43b78be281fb03a426980e900a203f408e806f06be1dbc041805118722f8c2e681fc823b1dbc07480fd0106014461c85cd01d6097a07ec0e900a204741af80fd00dd0476028811d00de219c37394cb0dd61c8c39385b10b7601ac031920b0d56129ca2a876f010620ec038411d81d203f67ef912310fe1734080876f0106014461b40e9823a00240748159033600140c680fd09d606f41b0822e823b00240748159033600140c680fd09d615ec0de85cd0bea21fc8918861103612e411640fd810600243b78ab881d3020c02880090ede2aa203cc30900f1020e041812322b23a1408e408380121fdc00281bf040e069c02880e901060d7c037408380a2069c10381bf00121fdc00280e905be020c0d481cd01d62c62074c0e915f1020e004812502460f3c1ed922102fa1fdc07e81c72592020a0dfc207034e01440048a57151a17341af868100de160c11441a7844e081c09183cf07b6014400487f702fa488400281bf00de219c3738291242e1c9c6b584c7065a272437a86cf0352069c0fe8b18837f089c103805123be06fc0d48b18837f048c1e783db24420ac418480790dae47242d881bf07ee1c9c00482df024a04340be805104c2182c3f7426180d63bca113c123079e0f6c9108226840f1444091c20700a20024130945902b209a457c85cd0fee048c002426984c205641038051244a0c4c037805111722cf2130d43300121fdc00285ef07b6540c103805104d201bc13085cd09a6097c2c08be484d30f6c134426180121fdc10383db00a217bc130806f04d309bc21d83a3066d09867ef88b9224621fc2e688311029081e00485cd00a2081c0ac8a570fee001468d8583224621fc30585f4840f00243fb8005040e173402885ef044e50cc1378aaf00de15ec114c3d91555089e0288009286629f2103c3910d4a))))) (q (q (q (ReplayFast.packedGroup 6 0xdbe0a49071269d0d8e39387151b0a0c8c3a5839f0d5e19221b0c0f50da653621aec2d706b7137c8d343438bd250921a0d0470a8e40ca19fc1b30705000e00195248677000c3e0432f80061eca196c0030f19019e00180668477000c11d41078006041a18fc0031b250c4e00195728623000cac243038006558a17cc003254d0bde0018d4c85eb000c4da42ef80062c12172c003154d0b8e0018be085b7000c58942d580062af2166c00315950b160018c768587000c63642c180062b3a15cc00318e50ade0018b34856b000c63142a9800630ca153c00318150a960018c6e8547000c5c74291800631d2142c00318c909ce0018b2684db000c50642698006317a130c00318b1097e0018bec84a7000c626423980062aca119c003163908b60018c4e8453000c6284227800630fa112c003127d08860018b36842f000c571421580062cb2104c0031531081e0018c0483fb000c5fb41ed800630220f5c0031325076e0018af483b3000c5e941d580062eda0e6c0031759070e0018b9e8383000c5ac41bf80062df20dcc003170906a60018b8a834f000c5b941a580062e320ccc00314ed064e0018bd08323000c5a4418f80062f320c2c003151105ce0018bc882df000c5314159800630ba0a9c00316cd05460018c348293000c61041458006289a09ec00318d104ee0018ac4826b000c6234129800630a2091c00317fd02de1bd81b10616043405b411d87121f1a08dc6d12a8504062f0913500c903fe43487d1288503f604089c9060503ee1dd92c526d903e6acb8d9681d703ac59c80cf168503ae06580cd173103a61cf933681cf13ac2be8fe081cb178468340db800602ec61f8c2101b606745fb40db8006308463280030232207c62f846904a6316205dc00328f6036c5b9800318a203942d18d1b0f921ea4073835f029202ea073c00317da32cc626816902e203a43b940e58006314462780e517da0d7c40f80bb82e2313405d8c4681cb000c2758d1b0f9e1f445ce8c4d02d207640b840db800651ec0728b8f01d6039c5c680030b462e3c07c83dd066a1b9c37582ad1ad6036c5c240f980062e2c2348b6702321f04a1f8b8481d7000c275870f0ba6039c5c58469299a420c460885119822d641af87c1170a085c5b340e7800605a440f8b67033a2d62072c00328f6039c2d183bd01ca0ddc18c80eb18ea11a407c8c0b06be30d463791db09921f248918f490ef22084172877681f3000c36280d7263603e45e940eb800605a440f8c350f72302a072c00328f604ac07580fb05620d7c1bb8319037a07240348d1b18521f343e584c908d21e1c407943f01ca32a41b640fb80060ef418c81c900d244243fe872310ce2f8207cc70d00b103de18393c881d7000c1de80eb0632072403487fd185e0d7c60240eb80060ef40b4881f0632072403487fd17c103a600183752b0a1abc0e040e7800651ec07380e918ee000c1de8319039201a43fe8c3306be3022074c003284e03ac605835f01d103ae387817f09d60cfc66940e7800651ec0738c7518ee05a4074d43920e230d2073c0031ade31cc0b481c91865036e05081c3292a1abc9fe817280f701ec93140bba3b611a421384c90232464200fc00300ca007c54c8ab30dca001c00294d300de2a9c51282a1023202ea032c007000a16740328003003e01745fb83c7187e001c00294d300de043c6108a25054202ee36b957e80bb001c002859d00ca001c002801f29a60604037825906ea017205ac80106dd02c60ca916129a2165c67584dd2ace080c97880e701ed02360018d6c810718a414280830f4a1154867408388c2430a03fce17211204ec75d406f80de01e60018d6480e3000c5e0406f80062af454c8307154d0136376804c803f0d7c00380050e5a007a032c5e920f5007e0928007000a167423b80fb01ee53cc1ea850f2226007c99c843100ea08241c9820d0bda3dfc27c876903021d2404483a924a501766999123077a34ba00fc191030a02ea003c01f00ba511c99495e70b5a01941c5800703260f4c9bb9255008604f4053406587160c8c674405d8e66001c02e94bb000630fc559835f04de2fb4ac294c91931017600394bb000e000c13788672b0a1c8cab8405987260b1200fc35f000f1ccc0018007003e05c4553805180060e1a00fd44b0006001c0e7801f070e000c00381cf003e014454c8003157a1f4c68d4051800606f41e9911b15960894567803d89d6184200fc003156627ac61f81bd021a0c2c11987cd22461f3c3e887a70fe61e1c4108397077a19fc1ce8bed053e0a8c69c8c4d19a6050c00f814509de00f2003c0510b460164001806500a2001c55380030b460f7c88480690e4601746a640658392001a02cc6890c1216e426f829880a31ccc001800700a2016461984eb065234cc89187d110422e74617911b17c2558c64c4059800e0d0c028c0030e662b3c5538119005a2b2c88d8a99054200361e1800c805b13ac5ce87d123b5001e3998006802b0c245f84007a896000c55e8003184204341e1800717ee0a84006c0590f9208c2003c003001a000c61084eb2236001c62f400da306318a004c7a90782462c76d840c800f06f4308400380120034058800702b2000c1e88015016a1b4c1d881ec802b0024006800702b2000c00a81db00dd0036004800d01fe05a400a806f005a) (q (ReplayFast.packedGroup 6 0x2dc41083e505ce05cc18c818b0269094610a837b06d204a40b4835f10ce04f40918d1b0e462e4c12887c927360b0c09a87a9062e05cc65983891b3a02da1b4c2df042a0ef40da837b14760724183813502e603840914365836a0dec3c943318bba167c16e8c9481bf178406f949881f303e462942dd8b66586214aca6b08622db212dc2952a3107a6219862d0c56466400c801b1221078631a81e1077d078e0ea819106ca064a0dcc07106fa07520bbc003042e08cc0bf82b68007000c0bb81a6836f06dc1328142836f050c02883df1a66448c41081b706be11c20a1c3df02560144092810f028610ec77b41b7877a34420a1c143021e0f7c0e7812b024a01bc18581b11a6619d477387cd02a6071c3c3911b144a54a40ac4143a4221df202dc0b70bb658842f5805b157e2a7c23491db0f6a1f2454887a90f5613a4540849f15560dfc0e48067036e001202dc05b0776078c61191db06161f548918bf9104207dc1f28c4117860dd419840df8bc2522c0a187330b32071c0d8837b01be3e1c39f874511ea3e5c377958681bf17aca658599000a1ccc0e381b10af20ef41bd83df147631e4ac68ba50f9605b435793990ad6203c0f483e9024a02140dc873f07121da41cf9613093a037c14b41b99dd63ec42598fb282871ccc2cc878081bf09ac1b68319181e0c2c55540b7837217ac0a18add016e2dac1e182dd1706508c5c080df06320de412d870f10bd02de05b943316e90b7605b87f716e902de16e8a6f02862b740dc9145016e2d7a0a1c14303710b760dc84e5077a06e48a28b5f02862b742f58f3717020b745c194310b321cb42d985250a1d0b760d8837b18f228ec0e4857f05760c1c5b5958d062e2d445a0816d059b0f441f34143a28a2d7c08c8231224620843e687870f4e1f2442385eb28f629bc2d2962116fe544c6a386d716a247343b58b7507520c2c5a0814303ee02f48a58b6a842711a47a44209883e36f420e420184260b720ccc46928e233020c2c3c11e81018e0c282cd00c60664100820905aa0b7c2ec812508d204648ed87c90f521eac1b482390336063401484eb05810da6a1c82c10b4617c478080290a824422104c3910f6a1a941044201830a0b340cc82e529a60d7c0148369041106160c2843905c906160cc83c900c6061411c848305aa476c3e487a928720b0410081c90051120e1c887f70d4a00a410482a10b81061603180e7833600a468d87cb0f0a06f40c682c101ce04ea035d43922b60fd2031c19909060b342ed816f00c61fdca1980292c1a08e2031c5db02de018c17291db0f921ea46738ca5269e08e4160816d030a1c7485c806f0039018e0b782d529a6532c37388670dd600a40e3831f0b7216ec393806b067e0dec7c3960f00c60b0439f816d0c6d120e0cc816f090617c41e482c10fee0b546b7837b036208e425888a4890705bc014833f058205bc01481b318f2583c3e4816d0f5205bc2ec8ce7047232cc104871d2172061211dc23b04d111ee1de83c703f9007602882d502de0dec1de801c88f311e411383bb034d11e61db83c1037d103e18881d5031e0644038840f110511de129860d02e1033e09580ce859f089c0df9599056902d618c8393140a5254357805904d609143a8870d0e4602d41674471844e0c3412f408d811a01c2067c431019e081a237cd85062906868b3848c81c30e243578d830f8e068497180e11f0d10de3e487cb101e0db4a0d8778823f10dc08f440d877a0c1c9f342c98d860b22202c3190be21cb415a800128a605fc1b3960e87db1e6421b41c5838a10141f6840d1c8111b68ca919688cb3e2c0e88f4c8537097c0d38ee104a5033e06782cd01ae0662067c0cf019606a211bc465046d093e14d824f16d111962988053224d11469688604887705c4185822682ef05dc1164431819a033c01643098612070a216cc5b019a2de2211c2f70309104e0c28071032207540c982f72872103e3de87768383315c0e08b74881b10142238e5a880b07141f6845d088a390a1f6c46108be19ca0e2c7e521ba118c22690de802f0fb40e289ed002d10067c984011c050ec666483b0880307447aa43fb9f2207447a943f986f62eea1f6c1c507da115421e8e4287db38d422490ba87d332e497088f485db0b9c17643e7871251e21ecc71d224d0f5eae085d087ab3f7cab687c9010a1ea4760820a85e715fc1ea41c18366583a07fc4e5151d00b607f8b4f05e62b540e091450b4a17ac5a58c9b16a60f5c5a690a103362d540168b5687af07048a28b4b05e62b54a3d8a67061611ea176c1b105d90bce0e782f287ab0df40bc958c85e7070456a83d516ae50745aa83d714ce043c2cc8a6715aa2d44043858b1bfe0bcc78043d587ae299c29e83d487af0704272860907b20f5c5ab43d9a9c607021ebc1c1036631e43e587850b3e2d540738b5081ff1fdc07f944b15a903fe07f81c10b3e513c53383d5838217ac5ab91dd0f961e143e68787037a45145a5810f016e2d3c3bd87230aae2d4207fcb5528961fdc5ab80ff07aa2d2a07fcad5036607042f5877b0e4603fc8a043d5a28a07021e2c69901962d821dfc6351bbe077479a43b989be1bf21d8ccdd18fe074467a43aba44a0612052c5d301490e7608c81708737046416d439781760e521c3c65b0cc21bf21c1c3a11ac10dce219852d0801) (ReplayFast.packedGroup 6 0x402032c12b00c905de32d91fa82870f7419b413da3462baa09bc5e12376011445d4083810611fc2cc872d2862092489e850e810717c404181810e5a000409b801d027a17b419994cb060a0494087839f028612848c2918712063b9a0a1c1772226179c0a1806682ef068c0bb8ee4830304dc041801d027a17b43fb805d2996096c1888412826f1fdc09e8083003a04dc0328273044e0f0ca6985f102920ad43878182826f1fdc09e8227080a06fa041d4d30105047e11382730d6606fa05ac37b026d020e05a82650be2167409e872d0666207c12d8181144a0c1412c8749073e0ea408f92530da21bbc9a3808284cb09941de813d058205c416d837d0be20aa418c91dd0e1e55a2160c0b504ca04f42f6872d103e019c065825308ee0ace264805a84cb02d43fb81490fee04f411383c30be20c1415a839f07521c3c0c1827304b6286c1888807037d060e18c8379036205e4aa69442816b04f43fb8183016a05240fe822708f60a842f8825b056a09cc18c942b0e1e05e41bc93d2816b04f405a82650566097c06582ee856702d451286d71da909960c1825b87261ada05ac13d077a060c17181710be20c0c154870f04b602d416d425b863247740bc87c90fae1dd205ac59d0169060e0e68183027a289436b832f0386046420641838fee01c209ec5ed0fee471c09e825b06ea0e241c582650666532c2f88425144a0c143a386df073e0ea4013818308f60a940384183a88a02240c142a5852a0f94410912323b6477416d4295865a070a132c13d01bd09869d0801684b70c141cf83a7144a471c396825b0e960ccc40e425b8d06196431d42518b16016a127c393116d09262f48450810f021c02d4173878a10c45ed407f80fe05cc6da4239802e4f7437d421d84b60a5210dc30d2bad08665cc81cb861a2eea054c20b0396019a009c013003602a2030c0610c3d020e041805a842b4bb41b942018e1234620e2c39f20fd07060e3831f1f5906e633091fa8343109c02d419b80a206dc113922503a9065e0e7824e82e704fc09c8ec282df1e3c0d0955f032d03f638d871501f905160dc81da826f0ddc1194135838a016a094c387084103ee37880f98b1e016a00bc01700b5039e350805a81bf014400e40b7a10a018e205805a803b018c39180df0756219c17281250232039c16a80df02de00741bd842307123be2031c0fb016e00a40b780df01f2018a07dc72d000103e665d8ed90581037e1d582d500c6007c0b782390196099417240cb86320df41db82ec816f018c003802880d70e247d2405b80b601ac13080cb18ae5074035805b0196315c13085eb0b321cb451280b70baa16cc10e40b780b601ac62a80fb016e0f2c58f40cb80d6016c06f80fb016e11d407c80cb1569037e06f805b00d6314c13085df0439037e02d806b18a603ec05b85db079209842f58b1f1a361f243d49361043608641bf8c55017a05b461b859f0e3a3cdc29b84e1092a2ad468b8bef1a2a2ee2065c53d01f602dc2ed805b00d60984272947b163e0704b06833f02da30dc1988c5480d750cc03580df289603ec05b81290402167c45f80bd01962f9409b8d97188204d4a1980fb016e01ac6cb8c4109be037a09bd43301be513c55540cb80d6037c07d80b7019632cc55594b7188104a6094806b01f60dfc05b4129a866512c58b944b0252296c07d80b700d650e4595806701be137c45f8d17017a2bf409ac6d323ca3cda094d44b00ce092406f406b80d650cc9128bb080d704a406f87bf100a1eec891806b026a167ca2796211a662afa035c0df289603ec05b870f00d6123435e806715da137c9cc413581be319c02f8d1b18d504a6a25847500ce037c3dd880b1fb21c8c96640fbab1203ea083c4df29bd03ee02d8261294203ec02d958918a6041c60c8129156a133423485eb10fa0d5c3b54129a91a03ea083d14501f7016c13080dfa44a05ca02dc0fb0252041c06f80b7077604d409b806706f6016c2cf8599000a0d945608c25242a319a02dc10701f6037c02d4137820e169402dc12900b504d6a50810681bf041ca5081070e66037c03340fb820e50dc09a8129020e1394a3d948d016e0ef409b80fb1616019c19087d515f903ee1bd80fb147631aa09bc5eb0b320b7409b413b8d961b7c37c4135820e51ec09a81290bd6523479b80b7077a04ec5858c251ade0d94607813d184d04ee083948d077a02dc09a85eb1e6e51ec183813b15fa2fec6b7836517ca2ff409ec599084904ee083948d016e0ef42f58f3728f60c84033837b027a15e40d8813b178a08bc33a90eb0576310c0b68317059904f608385eb1e6e04a4a3182dd0b8e04dc09d8c6b178a583424f8c42827741c49b641378e5a14942b8413589ca041a094d145020d048e1ca8df6822f1b4c1dc410787be045c09d8051020e01940944107816e045c09d8123061a041c68b87a9104607da094c1b70429048e0918117020e0edc09d837706be0d3c094411784a204d408b819b0549045e09a8251028a346c3e487cf0f521fac159812902e6002ca4a8123048a045c33f82c7027a042c05e81368567532c0b4835f0b6204f40918cb3226a02da09ac17304a20e4c3578135077a04ac12c82a506ee17040e48069202a0acc9024251877a08541bd8251054a17c4a698a25058604a436b81b128863b541e591230246))) (q (ReplayFast.packedGroup 6 0x19c04383f9019a029c1ba80992baa03aa084c03b00ce0fe404380cd014e01b41ba80990b3e57545de810180c637e2075cbbd01bb094417b40d980be0372066c03b00da0c2c066914515cd03361f18099010e3822053c13d06f604f41bc8bae810308e437d838701010266095803b015501b60b382f8807701b401d80a702564544084406d814e357c01dc0cd0132059ca258101014e04fc14e812b09be03ac37886f3025a04cc0978139057e04946b182df007639047198e111cbe397403680d8807737e4161803b1c8a391c240928f0c9a1ac444d88a3114e20d433b84151c96141c39a8e48827345cc9bd83011b9e37146e182e9045504ce096826f26f6043c6d8412d827204cc096805b05124dec73c412d8272372c765937b04c103ae09f80eb02720c0c0c4812c8607016c12d8ecc81d704fc095840d228a049408780ea85ef018c71942898272016c1828ec884c30b34769418982720dcc765412d9dba04e472d40eb9b8a0da46e640cd8256454404c816728960404053813f019a567c07583ed025903360b384df0256454404c944b0202029c09f82890dde1bcc1308303021e03340c442618de604ac8a895bb021e0982144c12b22a2026416b95bb021e0e4209fc12b027e454417b413f89be04fc1ad84df02560b5c1449202860746b41cf918085ef04ac44e932d00e60d74075c12b2b3e0c0426f80eb01d90afe17b8133057d04b64b583aa819b04b41858ba7019a2cea15fcebd05ee0c1409c8e7a853b0afc14e810f01320e4217bcebd04de04bc6e382c31b890afe0b3834304cd0a760b3812b228a0492137cdb71b720b0c6dd413f827e04b659f812d177504fe186883d077a491c5cc40a782ce512c080812b014e0afc0b384df02ce026430440a782ce512c0808099025604fc02180a72c4243d2130c2611e3e3c941638f3084c3098478d83691e4d098616182ed1e4108ae2078063174d04fe087813e83570684002413f82ce512c08080990256370409f81ab09be43d4115826100b60c1412d8f1b23423c82130cf1f06e60b3479891a11e4908ae9c9888b0c42465c1158f31065a3c92115c30504b63c9a0d5cf2b00b60c1412d8f1d1e463cb402792fb00be58220c4ce791cfa0da473f4185861207320b3d44b011b023417b83930256037c046843b030a026417b816702da019418c8149021a11e410281ab04561f243e58779101e1abc17089c30ea1061604682f7061604ac06f8303072636a20b3c08d05ee04ac06f843b00ca0264130830b02a60c0c18c85db030a059c38682450d5e0e4c0c442618256037c032836f037d0236095826f06be023204cd44b0131095600380048133169404c41e3a07e0dcc80f41bb9c920b0472a417f8a5a098204cc17f03c602641c9953f0b3a168c0dd86af04aa14b4210829d1bf238041638dfa82ff04ac0f180df00ca026423883932a7e16742d1852d000a0a740bf8df68707014403241e38b4a04ac06f80650af216742d1800503c6064c38781d483c704ac06f81e2851355ec09840998b4a02620ffd02920720b1c82940478086011c1c14099813204ac0ff81f50512167400242898256037c18881bd1f0d05fe1bb82ce813304ac2ce8005013246640d0817e83f708b4275828882ff169409580df00ca07fc0fd8f4d201e168c81e83e3037e0ad40bf8226882710741d5440f977a0c2c5d4440d9bfe04e474e440b9bbe15346fd429d810a1abc14e93a10816408c166903288170cb41b9901c880b2ef41fac30d06162e6c9008ba887d30fa470e8305212d0fa616a83371c350f9e2f491b08487167412143d7801e10821e8d2ed1d3e05521e5c5fd0a2d0a1e19884eb037a068414382308793021c0ed43c58bc2001ca26800483f31d4c3a881f90df50efe3708d0287730f241e3802c824301c409081da876f561c7cb41219476076206bc0d70d8a121a015d315005604820fcc7050fbd00ae345802a83e70ea4a4080e8828f007c0f981ff03f2513cb10814687570edc81990470586408a0a3c3ab25da001469387390e7a19bc0a389f7076f0edc176836920390ede81882c720410eaea2685b30a1e504c50a43919e023bf41618efa8683043c197c1a11df909ee066810f099a05048c987a2828f0d047c840f78106036a00fc37507160e440ea832f00e203dc00e801f0322051c2dc9453032613cc00294cb05ee01a20a3c39100e20e2c07b801f03220cbc0ea81f303fe07e41ba94530326051c2f192ab09f61ce405380752672349c002414780e2064400e8491038607541db840f06be108a07bc39100e20e2c07b8083017503de1c5839100e207541db832f03f2292483981c3031e1b141d585b32226088c1cf83a3017a051c13d80f703990eae52481c303f241cc0c786c50bae0e2c0ea82990326018c1fa88c910920acca37405b88b2016a1b9c45b00b50da622b805a86cb135c02d435788aa016a19fc45300b50cde22f805a8667161402d43318afa016a196c44f00b50c16226805a85db112c02d42e78892016a172c44700b50b56222805a859b110c02d42c78882016a161c43f00b50b0621e805a84cb10a402d425b88c6016a12cc46100b5092622e805a82cf0f040b34173825605ca07fc0ff03f9065e0cb879c8307086cad84181a7660f5a05dc3df01750176095805c803f0f7c00f41018256) (q (ReplayFast.packedGroup 6 0x53c07542f782760bb620c852e81d70ad414280eb0291053e0c98063126503ee04180f1197a292419085b102ae053c74f818101f61dac3b280e90e4e1cac04442e982e20c1c12f42c3856a1b7414242af86f629fa151c2a3055d0336066802c84370c1417682c31bea400497e8ff8802b086c00a41018202433216ed095213a0b0c85142d1a10a421c161908a855f0abc86340b98172426215fd281118d0abe87082cd1ca50a8e15182c105ce38da151d0bd06ae391214ec0630566407a144c6af020d09be29a851d031318840c48019232d016e8248e0304b6016c182904f204a28c481a426189e617a411b85310c42062400c9197230a15ba125cdf9067e3802123cdd905ca375211cc24704720d5c19f8e2c848f429c7148373216108e67128259215108ae1ab902284433f1c1ab8fbc8433086472e421f8e8e198a10cc2e721d1085e10b82c105ce38f210bce4d06ae43020c8c19121c6395416690c883c743f41ab8e6683b70cfc1b98e5283974b84463876c837f06fc0e582ed065a39720e5ce4504b643a20dfce67220a0c1487641bb9c1240b4166903c835339bc87882cd21b5069e0d38e5d1c6e0da473341a7834e434412d90d4834f0dcc02d9104834b06947228e5d058638da0d2c1a521a20c1485e41a580b60b348744191832242fc1738e3883230d5c0dd41898c46105c239417583c637f20aed02d208a0b0481e4107820e057481182c12065057619f82e52039054e807900d058e405209fc2b500c609a209ec29500e104e677082e2819b05d40cd402d826a0334016835f0106054c1518119037a03740d4846903420ceca1e40dd81ba03d44e24135824600740288479034e033401681bf06ee0d7c1a7815282672814097d269026903360418123037e0a8c06681a706320ddc9cd87b90e46219c0a940cd854606f409181bf019a085c0e3837b1f0e0e240c840cd831a069415181bd019a21a43e88d1a819b13ac0664123824602b2096d0b1214e0b1c8564123871e064206bc5d7037e11a406b411784d206fc234835f03fa0acc088c5d91966505c06b40b5816a01fc1394109a12a42741668e22820f40bc80f82c7207d040672c82cd21c90396072806a81d7046414340e5a942019a035c0e505de03ac16d82a100d60f6c75a8101046501ae139806b04660b6c150810187360032035c2db060e0f1c1508083038e0c7c1cd94430cda01ac0ed40eb85de019c0b483dd003a03ac3758eb50dce4894119810f1ad60a7c00640eb803a020c110827301be0c34034823281cb0d7c067c0670106088416d80cf073e0ea41ed8273039208cca2280de819f019c06780dd86c20b4417e84e3024e11bc99e40cf85b60494067953703b5033e00e810d048e09ca066c3310342154205cce1f059a424204cc12b020a033c095810f299d01fe05a8379044d01b66ab801c80ab06c421b8d3280971d9c17e8727082100ee00e81251d6d00e601d809900da00e403380871bee012c1b280548097012c01d803900ce021c0368bbb00fe0ef45a18251055d015601d809900aa00e403380871bf901fe03f83f4809700ec1ca80b90132015438b803900ce021c6af80e5009606c46ef40b9807604ac05c407f807604ac03f80b98172037c1ca4081870e478203fc099007600e4033808700da048c2cf809900aa1c5c01d803900ce021c036812b0e3a020403f8e2b22f20ccc9e2800481031c74194859f0bba140402a803902560d3404086030009020602a803b0072019c04380990666393c1b281cb01b9015604c803b007202e404080cd0b3e0e5402a871d00ce04ac0028333010e04b40da9617240622c46f440558b3e0d3438e85dd02560f6427993c502ba08dc0f78349280e015410c86f5086203b206ece611c16194c12587d9234a22a444887110c2a1c0434e8e630e7a396a066c03b01720e54040803900ce021c0368099019a1014075830d061638241f082af0202041c06e95c108361c6cb0b4107a28a2e9a080c3290e8e1cfc3a285ff000238147008645061e22448d2824b1be20d1c8d3834b0202444c5a140eb880a00ec040803900ce021c04c812b01d6567c0c081070b3203745dd4107807204ac0758405019a00ec2638067000a2eec5d18469034206d408885c281d7451404040cd807600e4033812b0666020c00240b980da00ec01c8067010e02646fb4081807204ac273403980da026401d812b00720f2406f81228073026426f871700724f7402f821e8073041c095805f000a0264066959f09be1c5c040803900da036404c87170d7a015c095959f00da00ec1ca83230e2a03ac37d801701720bec6a78d5b252221741da8109177a2bac36e8b3e82130c341fa883d0dba2b92075c7470e7a0b7438540398132137c09587170dfa55ec01c8503020e574a066c09909be1c5c036803b019a0e5402f811702be0366807901105ce37da066c4df1142045c34180990e2e00ec16580cd010e036463f80ea81b304ac02f80050666021c04c84df0e2e01b406c81b51bc21d1c6f440eb85f60efa066caeb228a568a036c03b019a2bac04c806d007604ac0758599000a021c0e381b51bbd020611e8351010100e62ef803881d703acb10806c81d700ec053806d06ea026408480eb0e3a04b48d3835903de1d4a096c067010e04ac2988005066637fa075c1090076) (ReplayFast.packedGroup 6 0x3a627280c509ca00dc0a6814b010a02dc00584e305f2019c074808301fa0ccc0a840e98d360bc437786df0dc603a46c2802681c7139407140fd8362039e80291dc81c7566c00140dd831a03da062c18d000500de00584e5016e073406e81cf09c6063c26380032b3600b423485d703d604ac08c8f4923b61f243e687a90f561e1c9a788bf097e00dc0ad80c504ca0a0c26287e11bea49ac6f940dd89c6019c272800b031e11a405b81cd098e04640d8943d010606840ec40b78dce038a005c00b0de2138c27280b70142525450291a724d2039c2d18002816f002c37784e50006020c36f86e3014b023c025c31f038e0edc7cd400b80161abc025814d0236138c04e841f0562052c09580a51ff640cc74c90371dfa0bac654863d1fde0a047ed40a5814a0b1c8349026814b414425d8f028137071c18f80899f1601ae7c882c71f11012e35792250016138c27284c7023a000c041835f00961bd41d3839f07521b44365863f0116039ca4885a3011202d418f869700d601de1298229073a11a40d0943c80d709ac03383c306320db4406880300d6129401687f502dd01ae122827f29520cf2005c00b24d21abc6c186f5052e1274041832a80174bb4a098fbe800f00b43fc819a8007002c001801d0106001c0b385a700c70c7c3a740078106001c2d3944b0106000c00385a704aa00b406f800b000a01ac0b1806280d70ad4034822c800f000c06f8083000a001c03480638006037c0058083000a06840fd403f836e01aa003c00b0106000c002803f044e0ad41678007128a09ca01fc00b0106000c002817d0866068484c400b8106000c002801d014a0cc415b816701be08b4034944b0569000e041800b000600f42718169277e575407580770af202940bd80e500c6045c04d80b70d5e00fa05bc29502861b9c1568488813715e416882dd0436427a03bc083001600f427180eb000605a4aea93bf00ee026c05b80dd000605a49df8181010600f427195d5001603ac03b80b70142053c0c740b7850a04fc0d081bd1f6d026e041800b007a138c075800302d257549df809b050a04fc0d090a4813701dc0c581810106002c01e84e301d6000c0b495d5201e02dc37383dd0556532c43385b90e7605ac04d80f881d710cc9709609085d01de0c5800302d2060401e84e32baa002c04181f503e210d403b80dd201e02dc433873b01f102de0d082a7058a05441488307016d01de04183b3000605a49df803d09c60ad414280eb022e0a1c37383dd05561bac03b820d07a6042c07e820081bb03741f181ba81bb042406e908d059a37d20c5c00302d24efc0c0803d09c6018c08b90131ffe0f8c8264181800600f427181692baa4efc04185a7063e071c7d58fcf1f6a3eec1f1813e82d300f4271800301060e2c1c4806703b20bec0c940a584a20ccc1624063a88e0534af4403f81420854073403d8006002c01f803d06c61be437e86e3057900f601e800b00c60ee41ba8003010602941c58389054a03aa052c03f10dd018e01f886f2b12000c041838b07125564052403f807e000c005816922b20d8c0bc80fb03020e9c1f5818b2b82018a0c5c3150dc608f20c0c00302d2456401f800b06c605e407d82fd08de57040319447226a55542d894dd0ed61da438d83f280c7002c08b8295031e064c03182b3211d045e041811701d502e61f480b882d300fc001800b06c605e4a19816882f31abc3f686fb006226c420c41698106071c18f803f05f23e1a01fc0030016020c1ba838b070a0e24aac806b063e11ec01f802d05863e1414a80fb82861ad4282403f8006020caac8389070a0e2c35e805707a600fc05283dd240e1412052c00b01060c7c03882951f0900fe00183d300160e1423d838b01060c7c035955907120c5c1d383ad068a0bf40a1910d04ee03ec7c28f8305c2097201ed4330007000c01e95890016020c01f82b5050a089c0fe85d309d61c3c0cc82690fd201c201fc03f0106000c01e800b014903860d080dda10e427c84e40a5814a037415382290f72054206ec0dd09d60a1c2e9839d02321c3c171819902b103763fd810b050d02962e9816910ce1c8c05280dd054d0296070822906ee0292070c5d301b90296114829106320294122949503b1037627583310342153c43188690f56204c23484ed04a500fe04180030016562423d82c503da08b418c81bd033a0aa437383dd02d2219c15c872308d20acc0d08873101a20443bc8787053e47a425f403d8006562405a8083038e0c7c01e83951f0d00f603580032b1202d40058083007e038401e80dd02e1038631382b5128a089a06ec03d0ee6097a01fc6af01060d540b488672b82231c2d383aa807b032c0a882f30551000e041803d00d60c7c0e38002807b020c05d802d28960ad41429599044d007e050801e80170d7c0058083007e00f405a82f90b4e127a01ec18101060d7c06e800b00d600fc07d831f01c205e4142803d04d105e649e802d1efa05e40d1818b03b20bee5c9818e834708a45c9825281c300fc005806b06be020c18f82b50552064c06580e1045906061af803f001601ac06e8083063e189c07d862f01c2032c18940fb82a20aa45c981588007068c0018f34807f002c0358083063e0f6cac48eb5007e54dc01680030c5e43aa005c0fb2896020c1af80dd01b6002c1c5818f0302)))) (q (q (ReplayFast.packedGroup 6 0xbc3e487ab09d216940419315000a13ac551404b8f76448c017c0832b8d00ae00584c7005629a40588a8a8057002c010c4c7023211a48ed87cd0f0e008425f400d956e2a84538800d23b60eec3e4912315061ea4410802b03062a4c14683e480572adc45f80bd02360b648a586cb155a02bc0e480048053131c005800709be00a4015846901060014ae381a1052500ae00384c70016137c1098029954200348ed87cd0f0e130c010c1a10027020c01440098016001c09284df098e473436b8009015a5164a10810501da051c098802f1505002604180071fb20fbc00384df00ce002c00281b3066600244588f8e8013001c26f82670012473437884128013001c8e686df09be004c2ba8009009617747ec91cd0bd613cc30d859300421eb4015847304c2004438f819e8097043c003800b024a099c197800480270f6c75a84c70016001c26f91cd0dae004c025800d08d2084c08894591515012ea2c84c70016001c26f91cd0dae004c2ee86df0dc63f642f580ed043a0f040178aa111ee2a4c8ed8f490542176c13e80c301a21f34233846b04ba015c3c387ad01460c7418d84c3000a19041ff402f84261a62009ca71042629a2006c119154100262ee85a12931001e00580070012003429d806e801b002c27380130da6001c00483cf270635d41b893890dea1b5c0b68d39053e0dd400e810f00a2000c263800d0bca083400e81671e92119c3d68005018e0392006c00d02e1004e004800b00f2001a004c00b003a001c0b3800928b20242004c135003a059c0254007801600740288003098e00241ef8013026a11e400380e5003a020c2d18005005e0f541ba834e805f01a40b8401380120f7c005801d00a20174009810d005d004e0058eac8013002c00e8051098e0024ac4814900ca00dc13940098012000c005801d098e04d400994590132043c09280770bc63c4c662914309161eb40b081c303420e3410a8f148027002c09a801d00a2000c2638149023e00740b385a307aa0e4c03840098016002400e816700d90026004800b003a004c09a945900a202d40678087019a06c40f2402f805e0b6a025c04b061606dc16d404b86de0334139402f836e0522009c009001614ea004c00300160074263801308ea043c004809100f2012c01782db010e3212017c00b003a131c052822505420f1c028956d046209746bc899104661ec401787c9063a0c6c36d86d901821fac11a840305920ff2052c00b003a131c01b4079803a562403c409180160074263813500ee01e4912818480ef043c8a1804b85c600dc1774009803a043c204850102ce012c09a83b90bb6450c028828f05c6097c06480bf23b655b43e487b10f52230c004934f106e194420a864d0ebd012e6758254806f021cab6401389ce002e263800b09c6139401b802d01221024001801301060294075831f00ce026c33a86f300ee1c74025409189c6139401b87f5005a024400584c70006004c04180a5063e071c033960f045e3e147c486b302da1f248d380770f521c742b9835904760e2414a40a5806e024427280030026037201bc09109ca002c01b81fd0006004c65d8149033a089a01bc03709ca138c00584c7014a000c009808305c6056407581510bae11a436281a1213e02dc4228487017a4a4ca68816d00ce031e199958c816f448c40d8c7909d20a6403340a589ca029416f803709ca138c005808301d602dc153825f03423fec84f900f052a0e4c0658066816f002c27184e5010603ac1838ffb03421ee411440a59976000a048d44b09ca5624091801309c6002c263809105c602c40ac409189c6019c272800b098e024410384690232084c0d886d7287a52d4052409189ca562409184e300ce1fd400583b9098e0a84a198091016311a408840918f86094a01bc0b709ca002c27180370122004c171812b01fe11ec058802d0b6a235c14d90a100cd02c608c820708d2175c2638cbb04be031c03394d1029a02c415381a1097e21443d584e90531031e1be92a4816f1394048800b08f6004c01b850109c6131c05b826904da052423485d70d8a525c15088c11192448c42480d7090e32ec05e80d5018e089ca6880672886205c40d81b3035e06b427840b78026139401b84e3001608fc0ac81390bae1b14a4b802d1fda233465d825705d102960d082a68123562404884e50bae002c26381230772004c05282f505c611a408c81130f7623043ad91db04264d3c3e487cd0dae1eac3c394b50e06056c25f80d3054d02962eb846928190246ac484e509c6002c09180912842063a048c0670d6650cc14d403789ca000a009c0130d5e138c01b82ad09ca002c37383dd000655e43b580eb0dea16e42d885210daa168c330809a806f004c357801307ba1b9c17f827128ca11b415584e500060e040a59579006e093c0484037863e071c6ef8f91065a3e2a009c01310ca1bac00984e5006e0ab40018083014900de27282ad066a000a009c6e707ba1394001800b09c63644319876b0b7216c401b82ad1392197c3308539066a004a01bc3dd0dce35aa009c4e3280a0f74373800b09ca55e407586f30135002e1af84e30016004c934941904ea352c318800f240603e2009c0132866004c1e68037029a002c0f983f08027139407180b701d203dc01b800b01d213940a2801309c6019c1ca928d19c1) (q (ReplayFast.packedGroup 6 0x17142b2836b1bd9021600293fd0a9237b203fcd1f234e38341268501006a376c13c80510121012e01f808a807b0964812803d0096023413c8d1f00fe02142938f7b03a210d47e4408d807a096468f8561011a4e5c200404ba04a096c01e804b00a2347c934907d011e077c048c26f2389023e028825b04b2024487c404ba7fa06c47e6403d84b6012c01e852d20fa4ff4463808e812b0dac82d403d84b6096402590f91a3e014404a803d09e617142458189083e00440078a38812b0934934907d00a2024668f802b091617149408565011f416c1b58fcc8097096468f804b011b01fc045855f0ac2416c7e4926906d641e2045c01f010b4664219862107ad012e033804b048501fe017804d091601fc2e28559233210cc00d81868107091c6eb4081865a0b946eb407f807a0134644407d9ea63d341638f4a80df0684037407b9f1a3e2c1608f8880f30ec403340779bce378c19f8dea80e34bac0af815480df40d481e806d8eaa40e2034c0510a55000e1f3800280cb04dc001405f80be000a031c2090005018611b800280bb23d4001405993c2000a02bd423000501568dd800280a317a4001404d8bfa000a025c5a10005011e2cd8002807f1664001403d8bba000a01dc4df000500e63048002806f181c00140318c0a000a017c5ff000500b62f080028057177c00140298b4a000a013d24b0005007e2cf8002803b513c001400d801a007472b833f1cd100761b9835721fd003686b8e3b04b2432a004c00309be019a001c027003e000c00e800b001a055c07a806701e200b405e8029021622fc00487ba80530034001801d00160552013c083018a007c015802900060074005803701b50036017801f0056009c001801d001600f4041813b0596022c018871329220c941d083a7075a011c3b3800d009a0184252874b012a0e5c08f403185960bda017c01f00060074005803d02760b2c04584f505d9007e00f8027005600a409e8003003a002c01e8083031a0be423d8120803f009c0158071000611ec014813d003a002c01e808303b200bc2f280310b4632340ca8223003e0f440708081022a02e2018c02b004e0514090402f83aa000c00e802d0176176c12080e48057009ca25958907b603940168eb50d660752014c003003a002c4378003003a002c07d80278d5e000c00e80290016020c01786fb006200fc013838700561d843b181cb013500ae001801d005200ec1ef800b0d5e00c4017803f004e0e1c01c802b016a00f40478083063e1bec07287490af24b8400b808501cd00fe001801d001600e4014803b07be1abc018803d005e023c01f802b016a020c0e3831f0df603943f687270e92524419292e107420e9c1d687690b6216ec02581270c7e005c04b809d05160182025c57900060074319804b005a176c7c2870705d1012e07994e5221900fe35781790e4e1d2a015c02f0d5e1fb41c4802b06c605e201dc03900060074005803b071200f40bc872709e900ee91286af00060074014800b04e6089c05a81b10786020c3f683190df6071c0a4811928860aec7748fa9038201ec1728fa68073000c00e800b2731007e001801d040a007c101402f8d520c9a014c0a100521674017403781e229240ab4029801602843578a0500525252017c00b0d5e04ca015c389080d00a609785a302fd00560248014801b516ca4d86fc8007000ca25800d01ca066c01691b306fd0036001800d021e04ac092944b244a039400387172626152a006ce85000700340018070801b000c0958083000a00e41de8051062253241f240038256003406f80e5000601fc0148595063e071c01d8f870e7e219a014c12b001a039404180050666018a006c6af0006168c1c980590ea233dc386871d00ca00b423c80290d7a176c3af88cb222e4d3c0b6820b013e504c1d5841f092a0032014c0030b460e4c67b812b0006168c357839324ba01f40468d568043085c0804015809e055a009d11f2529003601881f88013448c69b4007800e4514001800b09ce0034009942f07460022009c007228a002c00e800d02ce131c009810f06be0e0c0fe91430269004e0039145001600740068167098e037c032813506be043c69991432246097c41081f6801b03940039145001a002c27380130b5611ec06f80b5003a1b9c1ee8015044e0c6402a4015800e002c8a281b70039004e0058007228a003406f801d007e047a006d145001600743738e8529a60fdc05680e5026a0c7c002872306ea066c19981e6801349dc19a40078016001c26f8009078a019c0e7800b000e020c00a800480130024005800d000e137c0338013002b14f40d981a104ce071c7c54009800e137c0068067010e002c09285eb098e043c7858dc1015600246998c850f9a0c2c1f187a71df2050414580bd02e60b5c37781c50ed50026006800b000e049400484df00ce021c0878dc1015632fc2f584c700422ddc60d803723b600543e487cd0f521e9c0a0837f194a4d3c05e842d187205b42ee914b1de2181433883ca8043021c0878dc108d209ec3ff8b5d04261b5c97282f0801b002c0038125001a020c13383410009003601580070bd600a436b87650ed60e7c00584df00120ea4010800c8057001c2f580290dae1d943b5839f0016137c00483a9001a00ac5348a9d0bb211a402588ff0f5e05b405e82d3234e) (ReplayFast.packedGroup 5 0xfe41b282ae8083018401f8029003e012400e80410076019c4fb81e0808300bc02688b108421074312848b00810126025801f274202b4014804902ee49e410f86af014e0362024c05f0052012c031804900a6013c0724063803e04a2030c01f274200fc0148d9b038e0e941d7835319ea3374686882f1a25003611c805906ce003201ac50d0069013e030804f1e7a07440ee82e71f61013e030804f1e7a074c6f582e51bc9018604180611eee0b9c7bc40618106020412c8f7480bf00fc01481c680b710d4083405980ee08841b982591f71015e0ba82590455014670082e51bf5013e7148e2705ca38b2018c0310259011e0058ffd1ff60b047fc402780ea009a018c03105820cfc857403da01a0b048074031a1520b94852402780164bac012d2630df5000e0138003004a0a8c01891bf0056574c027803c80630094018804705ce0c1400f90f8808f00c4001802521c20cdc00f82188063000c72280251ca60b5410c8027054600c4027801f2ba500c6018802b004a00f68f280368063000c01282a3004e391472982d50432007c8df4027804a000c0138e451ca60b947334027804e096417390ec804f43f419690e0804b000c013802500610076017804d272e014c29384970916124c2e28625003a059402384fe806340d4196904e804b000c01881a5005200c400181a50352009c01d8067010e002c01287470d5e293453f4031807a196c00f8030807b41240138305000640d2018c03b0835009e00580031c8a009c0d281bf1cba00c43a1873d1cda416c01e87010cfa15149d095d31c1a014c3298ddb0a160ce43888093115900f682d80590a8a0012018c027000606940df803b03de02a2013c00b0006391401f81aa803b014c0b288bb2bbd000e68f8003081200740d38027009a00bc01d803f00ae07a2013c01d0006076c0f1401dac12014400880310056016a008c03f2c11000e008803d004e017c00192692102007421a8cb9012a3f4200ed269210200ac68f801d220a0cdc87e848b0116416c03093fd000a15247e840619a3e01442e2856506d63f42001c05f0006004202fc011007a435402f96088023347c812827900a202440318011001e465c51c8621083614ac0304027807a38dc733865b0d0e000c077841e8007196c68f96092342003c21080030916009a01ecd1f007a38dc025801d1cba0924729807f1cda01a4015848b011649a4042905a80d319941cc841f0022003c13c8a3900d101fe0258e5d0492394c68f807f20b6158c0458691118e02448cb800f00c5022e015848b057d01fe0258e5d0492394c00e8d1f0e0201fc015848b24d20216709808500a2))) (q (ReplayFast.packedGroup 4 0x3402680190026000c0148067007e007c0f48d1303ae31fa006c0110032004c01f80030052019c02088c70c3a009c0064019886a000a00bc03f0006233c975802900ce02b400f802d005e447c038863500923cf2009c03f0026582400140118022000a009c003008200fc00f801300b201340178cf503d1004e001803f25d9000e0018017008201ec00c80130052019c020908d06f642aa00cc013000600a4033837b009e403a009c003008202b401f801f0026317414e8c60802700a40da80668007005c01480670082000c07c8153002601f40e980888027002c01480ab003e4a5400980450032006c03984a100620192001c00b007e001401480410e821bcc35780ab000606ec0d0806c802f010401f80170016001401080f90e821bcc03740319b06040a010c00b007e00ca00bc0290082005c01082890155008600b803f04c6005c0148067008202b400f804300624d7c010821f00aa011c0cb842b201e11f4846804f85824042023cf6d1ed20b047b54043802e010c7fe8041015a00a400f81071e9e4d7c010815d043e01540274043802e01040568029003e041c023935f0042057410f805507c6065c7a682c11e95008602186af24ad005e0108041002e1cec376805c8043010400b80210e8206443aa8002809f0f8c0cb40498d5e) (q (ReplayFast.packedGroup 3 0x3c0f48211041a083c03c911f0045000600580030e8e00a4000800501f2366c00e4005800600a400f80ab07120042000c0030e7e000400587450e8e00fc014801f00be0024055828b000a00ec4fb81ff00fa1c04006854d00d500367ed80352039002602f80030e7e00040058747007e00a4002840b0012119419683fa8007000c01d800c8023128494a400d8006003401f96090e761d040158041015a00a401b85b90a061abc0598d8d014e00f4808400d80820034014805b01ca004402c400d808200fc97681068007010401f802900ce000c00c8013001a00bc00b92ed002308e40eb824b1bf90036001803f25da) (ReplayFast.packedGroup 2 0x38039007e002c00080030e8e00140048075004900160018747000a002e00080030e8e007c006800b0096014417382592065002e014800b01c900360dc86fc8017000400187470dfa017c00f9473000200fc00a861d1f1900260ba8057049500160838001807e00a400f804d005e0004976803b2332)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40129 : (runProg 6 (evenMask 217) (s40129,get4 s40129 0) p40129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h27 h39 h62 h63 h79 h80 h88 h91 h100 h103 h120 h124 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u29 (R u27 (R u15 Z1565 15) 27) 29)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u127 (R u124 (R u120 Z3295 120) 124) 127)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s40129 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u1 Z3 1)⟩,⟨(R Z612 u80 80),Z4526,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5474,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2482 u128 128),(R (R Z6787 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z130 65),Z3759,Z7618,(R u65 Z130 65)⟩,⟨Z1018,(R (R Z4789 u20 20) u100 100),Z1018,Z1018⟩,⟨Z1943,Z5974,Z1943,Z1943⟩,⟨(R u49 Z2591 49),Z6896,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z295,Z4025,(R Z7814 u128 128),Z295⟩,⟨(R Z1197 u88 88),Z4959,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2136,Z6258,Z2136,Z2136⟩,⟨(R u49 Z2895 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z481,(R Z4262 u20 20),Z481,Z481⟩,⟨Z1450,(R Z5150 u100 100),Z1450,Z1450⟩,⟨Z2247,Z6562,Z2247,Z2247⟩,⟨Z3327,(R (R Z7293 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R (R Z7446 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z718 u80 80),(R Z4564 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1762 u100 100),Z5537,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2506 113),(R Z6823 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z184,Z3814,(R (R Z7666 u88 88) u128 128),Z184⟩,⟨(R u29 Z1044 29),Z4817,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1969,Z6046,Z1969,Z1969⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6941 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4068,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u93 Z1286 93),Z5003,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2174,(R (R Z6334 u16 16) u80 80),Z2174,Z2174⟩,⟨(R Z2997 u126 126),Z7131,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z507,Z4320,Z507,Z507⟩,⟨(R u93 Z1485 93),(R Z5327 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2281,Z6638,Z2281,Z2281⟩,⟨Z3375,Z7318,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R (R Z7463 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4651,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,(R Z5608 u100 100),Z1821,Z1821⟩,⟨Z2522,Z6849,Z2522,Z2522⟩⟩,⟨⟨Z250,Z3873,(R Z7740 u128 128),Z250⟩,⟨Z1108,(R Z4861 u100 100),Z1108,Z1108⟩,⟨(R (R u39 Z2001 39) u47 47),Z6114,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u62 Z2751 62),Z6983,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z375 u16 16),Z4102,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1332,(R (R Z5078 u20 20) u100 100),Z1332,Z1332⟩,⟨Z2192,Z6406,Z2192,Z2192⟩,⟨(R u124 Z3092 124),Z7186,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z547,Z4379,Z547,Z547⟩,⟨(R u29 Z1506 29),(R Z5368 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3455,Z7363,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R (R (R Z7485 u16 16) u80 80) u128 128),(R u1 Z92 1)⟩,⟨Z930,Z4745,Z930,Z930⟩,⟨Z1837,Z5732,Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6866,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z276,Z3994,Z7771,Z276⟩,⟨Z1149,Z4915,Z1149,Z1149⟩,⟨Z2071,Z6182,Z2071,Z2071⟩,⟨(R u120 Z2817 120),(R Z7021 u128 128),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4154,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1363 27),Z5106,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2224,(R Z6478 u88 88),Z2224,Z2224⟩,⟨(R u127 Z3254 127),Z7216,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z581,Z4434,Z581,Z581⟩,⟨Z1621,Z5426,Z1621,Z1621⟩,⟨(R u109 Z2359 109),Z6768,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3500,(R (R Z7405 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3570,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u1 Z14 1)⟩,⟨(R Z616 u80 80),Z4531,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1712,Z5489,Z1712,Z1712⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R (R Z6792 u16 16) u80 80) u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z162 u20 20),Z3765,(R Z7635 u88 88),(R Z162 u20 20)⟩,⟨Z1025,(R Z4794 u20 20),Z1025,Z1025⟩,⟨Z1949,Z5990,Z1949,Z1949⟩,⟨(R u113 Z2605 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z299,Z4030,(R Z7829 u128 128),Z299⟩,⟨Z1204,Z4968,Z1204,Z1204⟩,⟨Z2151,Z6278,Z2151,Z2151⟩,⟨(R u113 Z2934 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z489,(R (R Z4274 u20 20) u100 100),Z489,Z489⟩,⟨(R u124 Z1454 124),Z5159,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2255,Z6582,Z2255,Z2255⟩,⟨Z3337,(R (R Z7297 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R (R Z7450 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z722,(R Z4571 u100 100),Z722,Z722⟩,⟨(R u39 Z1772 39),(R Z5546 u100 100),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2510 113),Z6831,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3823,Z7691,(R Z191 u100 100)⟩,⟨(R u93 Z1077 93),Z4827,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1974,Z6062,Z1974,Z1974⟩,⟨(R u120 Z2661 120),Z6946,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4079,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1307,(R Z5012 u100 100),Z1307,Z1307⟩,⟨Z2178,(R Z6354 u88 88),Z2178,Z2178⟩,⟨(R u124 Z3028 124),(R Z7144 u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z511,(R Z4330 u100 100),Z511,Z511⟩,⟨(R u93 Z1490 93),(R Z5333 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2298 45),Z6666,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3397,(R Z7335 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R (R Z7469 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z904 u20 20),Z4656,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1825,Z5618,Z1825,Z1825⟩,⟨(R u49 Z2526 49),Z6853,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z258,Z3877,Z7745,Z258⟩,⟨Z1117,Z4870,Z1117,Z1117⟩,⟨(R u39 Z2031 39),Z6130,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2763 120),Z6992,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z383,(R Z4128 u20 20),Z383,Z383⟩,⟨Z1345,(R Z5083 u20 20),Z1345,Z1345⟩,⟨Z2199,Z6422,Z2199,Z2199⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7191 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z562 u91 91),Z4388,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5377 u20 20) u100 100),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2330 45),Z6740,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3462,Z7372,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3724,Z7498,(R u1 Z102 1)⟩,⟨Z934,Z4754,Z934,Z934⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5756 u100 100),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2558 113),Z6872,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z283,Z4006,Z7777,Z283⟩,⟨Z1155,(R Z4939 u20 20),Z1155,Z1155⟩,⟨Z2083,Z6202,Z2083,Z2083⟩,⟨(R u127 Z2828 127),(R Z7056 u88 88),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4163,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1374 27),Z5116,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2233,Z6498,Z2233,Z2233⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7238,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4447,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1630 u16 16) u31 31),Z5436,(R (R Z1630 u16 16) u31 31),(R (R Z1630 u16 16) u31 31)⟩,⟨(R u109 Z2409 109),Z6772,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3527,(R (R (R Z7410 u16 16) u80 80) u128 128),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3577,(R (R Z7436 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4535,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1735,Z5512,Z1735,Z1735⟩,⟨(R u49 Z2494 49),Z6811,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3794,(R Z7645 u88 88),(R Z166 u20 20)⟩,⟨Z1035,(R Z4803 u100 100),Z1035,Z1035⟩,⟨Z1957,Z6010,Z1957,Z1957⟩,⟨(R u113 Z2615 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4050,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R (R Z1224 u20 20) u56 56),Z4973,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2159,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2159,Z2159⟩,⟨(R Z2970 u60 60),(R Z7107 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z496,(R Z4292 u20 20),Z496,Z496⟩,⟨(R u124 Z1458 124),(R Z5313 u20 20),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2268 u60 60),(R Z6598 u128 128),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3352,(R (R Z7301 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R (R Z7454 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),Z4596,(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨Z1811,Z5566,Z1811,Z1811⟩,⟨(R u113 Z2514 113),Z6840,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3845,Z7706,(R u1 Z195 1)⟩,⟨Z1095,Z4832,Z1095,Z1095⟩,⟨(R u39 Z1983 39),Z6078,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2682 49),Z6961,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z357,Z4087,Z357,Z357⟩,⟨Z1317,Z5023,Z1317,Z1317⟩,⟨Z2183,Z6374,Z2183,Z2183⟩,⟨(R u127 Z3037 127),Z7152,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z4342,(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,⟨(R u93 Z1496 93),(R (R Z5342 u20 20) u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),Z6713,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3418,Z7344,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,(R (R Z7475 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z908,(R Z4735 u20 20),Z908,Z908⟩,⟨Z1829,Z5638,Z1829,Z1829⟩,⟨(R u49 Z2530 49),Z6857,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z264,Z3954,Z7749,Z264⟩,⟨Z1141,Z4889,Z1141,Z1141⟩,⟨(R u39 Z2037 39),Z6146,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2773 120),(R Z7000 u128 128),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z402 u88 88),Z4136,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1353,(R Z5092 u100 100),Z1353,Z1353⟩,⟨(R Z2211 u47 47),Z6438,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7195 u16 16) u80 80),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z567,Z4402,Z567,Z567⟩,⟨(R u93 Z1531 93),(R Z5398 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3467,Z7383,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R Z7538 u128 128),(R u65 Z116 65)⟩,⟨Z969,Z4759,Z969,Z969⟩,⟨(R u109 Z1906 109),Z5796,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2577 49),(R Z6880 u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z287,(R Z4010 u100 100),(R Z7790 u128 128),Z287⟩,⟨Z1167,(R Z4945 u20 20),Z1167,Z1167⟩,⟨Z2107,Z6218,Z2107,Z2107⟩,⟨(R u120 Z2872 120),(R Z7067 u128 128),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z465,Z4168,Z465,Z465⟩,⟨(R (R u27 Z1383 27) u31 31),Z5121,(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,⟨Z2238,Z6526,Z2238,Z2238⟩,⟨Z3317,Z7248,Z3317,Z3317⟩⟩,⟨⟨Z595,Z4452,Z595,Z595⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5455,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2452,(R (R Z6779 u16 16) u80 80),Z2452,Z2452⟩,⟨Z3536,(R (R Z7419 u16 16) u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R (R Z7442 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R (R Z694 u13 13) u16 16),(R Z4555 u100 100),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1756,(R Z5532 u100 100),Z1756,Z1756⟩,⟨(R u49 Z2500 49),(R Z6819 u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z175,Z3800,(R Z7653 u88 88),Z175⟩,⟨Z1039,Z4808,Z1039,Z1039⟩,⟨Z1965,Z6030,Z1965,Z1965⟩,⟨Z2628,(R (R Z6937 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z4060 u20 20),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z4982,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2166,(R (R Z6318 u16 16) u80 80),Z2166,Z2166⟩,⟨(R u124 Z2986 124),(R Z7111 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z501,Z4314,Z501,Z501⟩,⟨(R u29 Z1470 29),(R Z5318 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2274 124),Z6614,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3359,(R (R Z7305 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R (R Z7458 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4600,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1815 u100 100),Z5599,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2518 113),Z6845,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,Z7734,(R u65 Z232 65)⟩,⟨Z1102,Z4852,Z1102,Z1102⟩,⟨(R u39 Z1990 39),Z6094,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2720 113),(R Z6970 u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z365,Z4098,Z365,Z365⟩,⟨Z1327,(R Z5073 u20 20),Z1327,Z1327⟩,⟨Z2187,Z6390,Z2187,Z2187⟩,⟨(R u124 Z3082 124),Z7175,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u15 Z525 15),Z4351,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1502 29),(R (R Z5363 u20 20) u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z6722,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3437,Z7354,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3706,(R (R Z7480 u16 16) u80 80),Z88⟩,⟨Z923,Z4740,Z923,Z923⟩,⟨Z1833,(R Z5712 u100 100),Z1833,Z1833⟩,⟨(R u113 Z2550 113),(R Z6862 u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z268,(R Z3986 u20 20),(R Z7758 u128 128),Z268⟩,⟨(R Z1145 u88 88),Z4908,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2045,Z6162,Z2045,Z2045⟩,⟨(R u39 Z2803 39),Z7009,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u1 Z408 1),Z4148,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,Z5097,Z1357,Z1357⟩,⟨Z2217,(R Z6462 u88 88),Z2217,Z2217⟩,⟨(R u62 (R Z3179 u61 61) 62),(R (R Z7200 u16 16) u80 80),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z574,Z4427,Z574,Z574⟩,⟨(R u93 Z1581 93),(R Z5421 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2338 45),Z6758,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3493,(R (R Z7401 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,Z7607,(R u65 Z126 65)⟩,⟨Z985,(R Z4784 u20 20),Z985,Z985⟩,⟨Z1934,Z5954,Z1934,Z1934⟩,⟨(R u49 Z2587 49),Z6891,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z291,Z4014,Z7798,Z291⟩,⟨Z1193,Z4953,Z1193,Z1193⟩,⟨(R u109 Z2121 109),Z6242,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R Z7071 u16 16) u80 80),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z475,(R Z4254 u20 20),Z475,Z475⟩,⟨(R u27 Z1416 27),Z5141,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨Z2242,Z6546,Z2242,Z2242⟩,⟨Z3323,Z7266,Z3323,Z3323⟩⟩,⟨⟨Z605,Z4518,Z605,Z605⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5464 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2459 u16 16) u47 47),(R (R Z6783 u16 16) u80 80),(R (R Z2459 u16 16) u47 47),(R (R Z2459 u16 16) u47 47)⟩,⟨Z3545,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3564,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u1 Z7 1)⟩,⟨(R Z613 u80 80),Z4527,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5475,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2483 u80 80),(R (R Z6788 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z139,Z3762,(R Z7629 u128 128),Z139⟩,⟨Z1019,(R Z4790 u20 20),Z1019,Z1019⟩,⟨Z1945,Z5978,Z1945,Z1945⟩,⟨(R u113 Z2602 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z296,Z4026,(R Z7816 u128 128),Z296⟩,⟨(R Z1198 u88 88),Z4960,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2144,Z6262,Z2144,Z2144⟩,⟨(R u49 Z2901 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z483,(R Z4264 u20 20),Z483,Z483⟩,⟨Z1451,(R Z5151 u100 100),Z1451,Z1451⟩,⟨Z2249,Z6570,Z2249,Z2249⟩,⟨Z3328,(R (R Z7294 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R (R Z7447 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z719 u80 80),(R Z4567 u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1763,(R Z5542 u100 100),Z1763,Z1763⟩,⟨(R u113 Z2507 113),(R (R Z6828 u88 88) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z188,Z3816,(R (R Z7672 u88 88) u128 128),Z188⟩,⟨(R u29 Z1056 29),Z4819,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1971,Z6050,Z1971,Z1971⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z6943 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z349 u103 103),Z4070,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1287 93),Z5005,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2175,(R (R Z6342 u16 16) u80 80),Z2175,Z2175⟩,⟨Z2999,Z7137,Z2999,Z2999⟩⟩,⟨⟨Z508,Z4325,Z508,Z508⟩,⟨(R u93 Z1486 93),(R Z5329 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2284 124),Z6654,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3392,Z7321,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3652,(R (R Z7466 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4652,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,(R Z5610 u100 100),Z1822,Z1822⟩,⟨(R u49 Z2523 49),Z6850,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z255,Z3874,Z7741,Z255⟩,⟨Z1111,(R Z4862 u100 100),Z1111,Z1111⟩,⟨(R (R u39 Z2002 39) u47 47),Z6118,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u62 Z2752 62),Z6984,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z377 u16 16),Z4103,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1333,(R Z5079 u20 20),Z1333,Z1333⟩,⟨Z2193,Z6410,Z2193,Z2193⟩,⟨(R u124 Z3093 124),(R (R Z7188 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4380,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5373 u20 20) u100 100),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2326 109),Z6735,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,Z7367,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R (R Z7486 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z931,Z4746,Z931,Z931⟩,⟨Z1838,Z5733,Z1838,Z1838⟩,⟨(R u113 Z2555 113),Z6867,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z277,Z3995,Z7773,Z277⟩,⟨Z1151,Z4916,Z1151,Z1151⟩,⟨(R u120 Z2072 120),Z6190,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u127 (R u120 Z2818 120) 127),(R Z7030 u128 128),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4155,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1368 27),Z5108,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2229,(R Z6482 u88 88),Z2229,Z2229⟩,⟨(R u127 Z3255 127),Z7224,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z585,Z4442,Z585,Z585⟩,⟨Z1624,Z5432,Z1624,Z1624⟩,⟨(R u109 Z2360 109),Z6769,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3501,(R (R Z7406 u16 16) u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R u1 Z16 1)⟩,⟨(R Z617 u80 80),Z4532,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1723,Z5494,Z1723,Z1723⟩,⟨(R (R Z2487 u80 80) u128 128),Z6799,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z163,Z3773,(R Z7636 u88 88),Z163⟩,⟨Z1029,Z4799,Z1029,Z1029⟩,⟨Z1951,Z5994,Z1951,Z1951⟩,⟨(R u113 Z2612 113),Z6922,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z4031,(R Z7831 u128 128),Z300⟩,⟨Z1209,(R Z4969 u100 100),Z1209,Z1209⟩,⟨Z2152,Z6282,Z2152,Z2152⟩,⟨(R Z2942 u125 125),(R (R (R Z7081 u16 16) u80 80) u128 128),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z491,(R (R Z4276 u20 20) u100 100),Z491,Z491⟩,⟨(R u124 Z1455 124),Z5160,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2257,Z6586,Z2257,Z2257⟩,⟨Z3339,(R (R Z7298 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R (R Z7451 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),(R Z4572 u100 100),(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31)⟩,⟨(R u39 Z1782 39),Z5552,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2511 113),Z6832,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3830,(R Z7696 u128 128),(R Z192 u100 100)⟩,⟨(R u93 Z1082 93),(R Z4828 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1975,Z6066,Z1975,Z1975⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6950,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z353,(R Z4082 u100 100),Z353,Z353⟩,⟨Z1310,(R Z5014 u100 100),Z1310,Z1310⟩,⟨Z2179,Z6358,Z2179,Z2179⟩,⟨(R u127 (R u124 Z3030 124) 127),Z7145,(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩,⟨⟨Z512,(R Z4332 u100 100),Z512,Z512⟩,⟨(R u93 Z1491 93),(R Z5334 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2299 45),Z6678,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3410,(R Z7336 u88 88),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R (R Z7472 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z905 u20 20),Z4675,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1826,Z5619,Z1826,Z1826⟩,⟨(R u49 Z2527 49),Z6854,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z261,Z3878,Z7746,Z261⟩,⟨Z1119,Z4871,Z1119,Z1119⟩,⟨(R u39 Z2032 39),Z6134,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2764 120),Z6994,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z386,Z4130,Z386,Z386⟩,⟨Z1347,Z5088,Z1347,Z1347⟩,⟨Z2204,Z6426,Z2204,Z2204⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7192 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z4395,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,⟨(R u93 Z1527 93),(R Z5384 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z6741,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,(R Z7376 u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3725,Z7499,(R u1 Z103 1)⟩,⟨Z936,Z4755,Z936,Z936⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5768 u100 100),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2574,(R Z6873 u128 128),Z2574,Z2574⟩⟩,⟨⟨Z284,Z4007,(R Z7781 u128 128),Z284⟩,⟨Z1158,(R Z4941 u20 20),Z1158,Z1158⟩,⟨(R u45 Z2084 45),Z6206,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z2831 127),Z7057,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z455,Z4164,Z455,Z455⟩,⟨(R u27 Z1380 27),(R Z5117 u100 100),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨Z2235,Z6502,Z2235,Z2235⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7239,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),Z4449,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5437,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6773,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3528,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R (R Z7437 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z671,Z4536,Z671,Z671⟩,⟨Z1736,Z5514,Z1736,Z1736⟩,⟨(R u49 Z2495 49),Z6813,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3795,(R Z7646 u88 88),(R Z167 u20 20)⟩,⟨(R Z1036 u88 88),Z4804,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1961,Z6014,Z1961,Z1961⟩,⟨(R u113 Z2616 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4051,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1226 u20 20) u56 56),Z4974,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2161,(R (R Z6306 u16 16) u80 80),Z2161,Z2161⟩,⟨(R u124 Z2975 124),(R Z7108 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z497,(R Z4293 u20 20),Z497,Z497⟩,⟨(R u124 Z1459 124),(R Z5314 u20 20),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2269,Z6602,Z2269,Z2269⟩,⟨Z3353,(R (R Z7302 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R (R Z7455 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),Z4597,(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5567,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2515 113),Z6841,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3847,(R Z7711 u128 128),(R Z218 u13 13)⟩,⟨Z1096,Z4833,Z1096,Z1096⟩,⟨(R u39 Z1984 39),Z6082,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2708 113),Z6962,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z359,Z4088,Z359,Z359⟩,⟨Z1321,Z5024,Z1321,Z1321⟩,⟨Z2184,Z6378,Z2184,Z2184⟩,⟨(R u127 Z3042 127),(R Z7157 u128 128),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4346,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5345 u20 20),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2314 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3432,Z7345,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R (R Z7476 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z920,Z4736,Z920,Z920⟩,⟨Z1830,(R Z5708 u100 100),Z1830,Z1830⟩,⟨(R u49 Z2531 49),Z6858,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z265,Z3973,(R Z7753 u128 128),Z265⟩,⟨(R Z1142 u88 88),(R Z4905 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z2039 39),Z6150,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2776 120),Z7002,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4138,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1354,Z5093,Z1354,Z1354⟩,⟨(R Z2212 u47 47),Z6442,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7196 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z568,Z4403,Z568,Z568⟩,⟨(R u93 Z1532 93),(R Z5403 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6754,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3488,(R Z7394 u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R Z7551 u128 128),(R u65 Z117 65)⟩,⟨Z972,Z4761,Z972,Z972⟩,⟨(R Z1920 u103 103),Z5797,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2578 49),(R Z6882 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z288,(R Z4011 u100 100),(R Z7793 u128 128),Z288⟩,⟨(R Z1169 u31 31),(R Z4946 u20 20),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u109 Z2110 109),Z6222,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2878 120),(R (R Z7068 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z466,Z4170,Z466,Z466⟩,⟨(R (R u27 Z1386 27) u31 31),Z5122,(R (R u27 Z1386 27) u31 31),(R (R u27 Z1386 27) u31 31)⟩,⟨Z2239,Z6534,Z2239,Z2239⟩,⟨Z3318,Z7249,Z3318,Z3318⟩⟩,⟨⟨Z599,(R Z4514 u100 100),Z599,Z599⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5457,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R Z2456 u47 47),(R (R Z6780 u16 16) u80 80),(R Z2456 u47 47),(R Z2456 u47 47)⟩,⟨Z3540,(R (R Z7421 u16 16) u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R (R (R Z7443 u16 16) u80 80) u128 128),(R u65 Z25 65)⟩,⟨(R (R Z695 u13 13) u16 16),(R Z4556 u100 100),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R Z1759 u100 100),Z5533,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2502 49),(R Z6820 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z178,Z3810,(R Z7654 u88 88),Z178⟩,⟨(R Z1040 u88 88),Z4813,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1966,Z6034,Z1966,Z1966⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6938 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z329,Z4062,Z329,Z329⟩,⟨(R u29 Z1260 29),Z4985,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2170,(R (R Z6322 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u124 Z2987 124),Z7128,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z503,Z4316,Z503,Z503⟩,⟨(R u29 Z1477 29),(R Z5320 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2275,Z6618,Z2275,Z2275⟩,⟨Z3366,(R (R (R Z7306 u16 16) u80 80) u128 128),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R (R Z7459 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4602,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1817 u103 103),Z5601,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2519 113),Z6846,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z244,Z3861,Z7735,Z244⟩,⟨Z1105,Z4853,Z1105,Z1105⟩,⟨(R u39 Z1996 39),Z6102,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2731 u125 125),(R Z6971 u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z366,Z4099,Z366,Z366⟩,⟨Z1328,(R Z5074 u20 20),Z1328,Z1328⟩,⟨Z2188,Z6394,Z2188,Z2188⟩,⟨(R u124 Z3086 124),Z7177,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u27 Z528 27),Z4352,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u29 Z1503 29),(R Z5364 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2319 109),Z6724,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3451,Z7355,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R (R Z7481 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z924,(R Z4741 u100 100),Z924,Z924⟩,⟨Z1834,Z5718,Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z6863,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z270,Z3990,(R Z7762 u128 128),Z270⟩,⟨Z1146,Z4910,Z1146,Z1146⟩,⟨Z2048,Z6170,Z2048,Z2048⟩,⟨(R u39 Z2806 39),(R Z7015 u128 128),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4150 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1358,Z5102,Z1358,Z1358⟩,⟨Z2219,(R Z6466 u88 88),Z2219,Z2219⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z575,(R Z4430 u100 100),Z575,Z575⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5422,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6759,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3495,(R (R Z7402 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R Z7611 u128 128),(R u65 Z127 65)⟩,⟨(R Z986 u91 91),(R Z4785 u20 20),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1936,Z5958,Z1936,Z1936⟩,⟨(R u49 Z2588 49),Z6892,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z292,Z4015,(R Z7802 u128 128),Z292⟩,⟨Z1194,Z4955,Z1194,Z1194⟩,⟨(R u109 Z2122 109),(R Z6246 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z7072 u16 16) u80 80),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z476,(R Z4256 u20 20),Z476,Z476⟩,⟨(R u27 Z1419 27),Z5142,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨Z2243,Z6550,Z2243,Z2243⟩,⟨Z3324,Z7267,Z3324,Z3324⟩⟩,⟨⟨Z606,Z4519,Z606,Z606⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5466 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2460 u16 16) u47 47),(R (R Z6784 u16 16) u80 80),(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩,⟨Z3546,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u1 Z8 1)⟩,⟨(R Z614 u80 80),Z4528,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5476,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z6790 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z141,Z3763,(R Z7633 u88 88),Z141⟩,⟨Z1023,(R Z4792 u20 20),Z1023,Z1023⟩,⟨Z1946,(R Z5982 u88 88),Z1946,Z1946⟩,⟨(R u113 Z2603 113),Z6908,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z297,Z4027,Z7818,Z297⟩,⟨(R Z1199 u88 88),Z4961,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2146,Z6266,Z2146,Z2146⟩,⟨(R u113 Z2921 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z486,(R Z4270 u20 20),Z486,Z486⟩,⟨(R u124 Z1452 124),(R Z5152 u100 100),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2251,Z6574,Z2251,Z2251⟩,⟨Z3333,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R (R Z7448 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z720 u80 80),(R Z4568 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1765,(R Z5544 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z6829,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3817,Z7688,(R Z189 u100 100)⟩,⟨(R u93 Z1070 93),Z4820,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1972,(R Z6054 u88 88),Z1972,Z1972⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z6944 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4072,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u93 Z1299 93),Z5006,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2176,(R (R (R Z6346 u16 16) u80 80) u128 128),Z2176,Z2176⟩,⟨(R (R Z3020 u60 60) u63 63),Z7138,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z509,Z4326,Z509,Z509⟩,⟨(R u93 Z1487 93),(R (R Z5330 u20 20) u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2287 124),Z6658,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3393,(R Z7332 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,(R (R (R Z7467 u16 16) u80 80) u128 128),(R u65 Z63 65)⟩,⟨Z883,Z4654,Z883,Z883⟩,⟨Z1823,(R Z5611 u100 100),Z1823,Z1823⟩,⟨(R u49 Z2524 49),Z6851,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z256,Z3875,Z7742,Z256⟩,⟨Z1114,(R Z4863 u100 100),Z1114,Z1114⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z6122 u88 88),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u62 Z2754 62),Z6987,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z378 u16 16),Z4104,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1336,(R Z5081 u20 20),Z1336,Z1336⟩,⟨Z2197,Z6414,Z2197,Z2197⟩,⟨(R u124 Z3094 124),(R (R Z7189 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4382 u100 100),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1508 29),(R (R Z5375 u20 20) u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6738,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3458,(R Z7369 u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R (R (R Z7487 u16 16) u80 80) u128 128),(R u1 Z100 1)⟩,⟨Z932,(R Z4752 u20 20),Z932,Z932⟩,⟨Z1840,Z5738,Z1840,Z1840⟩,⟨(R u113 Z2556 113),(R Z6868 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z281,Z3996,(R Z7775 u128 128),Z281⟩,⟨Z1152,(R Z4937 u20 20),Z1152,Z1152⟩,⟨(R u120 Z2076 120),Z6194,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2820 120),(R (R Z7038 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4156,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1369 27),Z5109,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2230,(R Z6486 u88 88),Z2230,Z2230⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7225,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4443,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1627 u16 16) u31 31),(R Z5433 u100 100),(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u109 Z2362 109),Z6770,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3505,(R (R Z7408 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R (R Z7434 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4533,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1729,Z5510,Z1729,Z1729⟩,⟨(R u49 Z2490 49),Z6801,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3774,(R Z7643 u88 88),(R Z164 u20 20)⟩,⟨Z1030,Z4800,Z1030,Z1030⟩,⟨Z1954,Z5998,Z1954,Z1954⟩,⟨(R u113 Z2613 113),(R Z6931 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4032,(R Z7847 u128 128),(R u15 Z308 15)⟩,⟨Z1215,Z4970,Z1215,Z1215⟩,⟨Z2156,(R (R Z6294 u16 16) u80 80),Z2156,Z2156⟩,⟨Z2946,Z7099,Z2946,Z2946⟩⟩,⟨⟨Z492,(R Z4286 u20 20),Z492,Z492⟩,⟨Z1456,Z5173,Z1456,Z1456⟩,⟨Z2260,Z6590,Z2260,Z2260⟩,⟨Z3341,(R (R Z7299 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R (R (R Z7452 u16 16) u80 80) u128 128),Z35⟩,⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4594,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u39 Z1783 39),Z5553,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2512 113),Z6833,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3842,Z7697,(R Z193 u100 100)⟩,⟨(R u93 Z1083 93),Z4829,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1976,Z6070,Z1976,Z1976⟩,⟨(R u120 Z2667 120),Z6951,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z354,(R Z4084 u100 100),Z354,Z354⟩,⟨Z1311,(R Z5016 u100 100),Z1311,Z1311⟩,⟨Z2180,Z6362,Z2180,Z2180⟩,⟨(R u127 (R u124 Z3031 124) 127),Z7146,(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4334,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u93 Z1493 93),(R Z5335 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z6690,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3413,(R Z7337 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3679,(R (R (R Z7473 u16 16) u80 80) u128 128),(R u65 Z67 65)⟩,⟨(R Z906 u20 20),Z4676,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1827,Z5620,Z1827,Z1827⟩,⟨(R u49 Z2528 49),(R Z6855 u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z262,Z3879,(R Z7747 u128 128),Z262⟩,⟨Z1120,Z4883,Z1120,Z1120⟩,⟨(R u39 Z2034 39),Z6138,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2770,Z6995,Z2770,Z2770⟩⟩,⟨⟨Z392,Z4134,Z392,Z392⟩,⟨Z1348,Z5089,Z1348,Z1348⟩,⟨Z2209,Z6430,Z2209,Z2209⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7193 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4398,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,⟨(R u93 Z1528 93),(R Z5385 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6742,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3464,Z7378,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3726,(R Z7500 u128 128),(R u1 Z104 1)⟩,⟨(R Z959 u20 20),Z4757,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5769 u100 100),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2575,Z6875,Z2575,Z2575⟩⟩,⟨⟨Z285,Z4008,Z7782,Z285⟩,⟨Z1160,(R (R Z4942 u20 20) u100 100),Z1160,Z1160⟩,⟨(R u45 Z2090 45),Z6210,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2867 120),Z7059,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z459,Z4166,Z459,Z459⟩,⟨(R (R u27 Z1381 27) u31 31),Z5118,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨Z2236,Z6506,Z2236,Z2236⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7240,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z593,Z4450,Z593,Z593⟩,⟨(R (R Z1654 u88 88) u128 128),Z5438,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6774,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3531,(R (R Z7413 u16 16) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R (R Z7438 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R (R Z692 u13 13) u16 16),(R Z4553 u100 100),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1737,Z5515,Z1737,Z1737⟩,⟨(R u49 Z2496 49),(R Z6817 u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z172,Z3797,(R (R Z7651 u88 88) u128 128),Z172⟩,⟨(R Z1037 u88 88),Z4806,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1962,Z6018,Z1962,Z1962⟩,⟨(R u113 Z2617 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u39 Z316 39),Z4052,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R (R Z1227 u20 20) u56 56),Z4980,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2164,(R (R Z6310 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u124 Z2976 124),(R Z7109 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z498,(R Z4294 u20 20),Z498,Z498⟩,⟨(R Z1460 u91 91),(R Z5316 u20 20),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u124 Z2271 124),Z6606,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3355,(R (R Z7303 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R (R Z7456 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4598,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5572,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2516 113),Z6842,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3848,Z7718,(R u65 Z221 65)⟩,⟨Z1098,(R Z4849 u100 100),Z1098,Z1098⟩,⟨(R u39 Z1987 39),Z6086,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2714 113),Z6964,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z360,Z4094,Z360,Z360⟩,⟨Z1322,Z5037,Z1322,Z1322⟩,⟨Z2185,Z6382,Z2185,Z2185⟩,⟨(R u124 Z3080 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u27 Z522 27),Z4349,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1500,(R Z5346 u20 20),Z1500,Z1500⟩,⟨(R u109 Z2315 109),Z6720,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3433,Z7346,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3688,(R (R Z7477 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z921,Z4737,Z921,Z921⟩,⟨Z1831,(R Z5710 u100 100),Z1831,Z1831⟩,⟨(R u49 Z2532 49),Z6860,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z266,Z3974,Z7754,Z266⟩,⟨(R Z1143 u88 88),Z4906,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,Z6154,Z2041,Z2041⟩,⟨(R Z2785 u126 126),Z7004,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4146,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1355,Z5095,Z1355,Z1355⟩,⟨(R Z2214 u47 47),(R Z6454 u88 88),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u62 Z3169 62),(R (R Z7197 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z569,Z4404,Z569,Z569⟩,⟨(R u93 Z1534 93),Z5418,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),Z6755,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3489,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R Z7596 u128 128),(R u65 Z118 65)⟩,⟨(R Z983 u91 91),Z4762,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1924,Z5802,Z1924,Z1924⟩,⟨(R u49 Z2579 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z289,(R Z4012 u100 100),(R Z7795 u128 128),Z289⟩,⟨(R Z1172 u31 31),(R Z4947 u20 20),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u109 Z2115 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z7069 u16 16) u80 80),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z471,Z4171,Z471,Z471⟩,⟨Z1413,(R Z5138 u100 100),Z1413,Z1413⟩,⟨Z2240,Z6538,Z2240,Z2240⟩,⟨Z3319,Z7257,Z3319,Z3319⟩⟩,⟨⟨Z600,(R Z4515 u100 100),Z600,Z600⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5458,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3542,(R (R (R Z7422 u16 16) u80 80) u128 128),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R (R Z7444 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z696 u13 13),(R Z4562 u100 100),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R Z1760 u100 100),Z5535,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2504 49),(R Z6821 u88 88),(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z179,Z3811,(R (R Z7659 u88 88) u128 128),Z179⟩,⟨(R Z1041 u88 88),Z4815,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1967,Z6038,Z1967,Z1967⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z6939 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z332,Z4064,Z332,Z332⟩,⟨(R u29 Z1261 29),Z4986,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2171,(R (R Z6326 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u124 Z2988 124),Z7129,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z504,Z4318,Z504,Z504⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R Z5321 u20 20),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u124 Z2278 124),Z6622,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3372,Z7307,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,(R (R (R Z7460 u16 16) u80 80) u128 128),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4603,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1819,Z5602,Z1819,Z1819⟩,⟨(R u113 Z2520 113),(R Z6847 u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z247,Z3866,Z7736,Z247⟩,⟨Z1106,Z4854,Z1106,Z1106⟩,⟨(R (R u39 Z1998 39) u47 47),Z6106,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2734,(R Z6975 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z369,Z4100,Z369,Z369⟩,⟨Z1329,(R Z5075 u20 20),Z1329,Z1329⟩,⟨Z2189,(R Z6398 u128 128),Z2189,Z2189⟩,⟨(R u124 Z3087 124),Z7180,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z4369,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5366 u20 20),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2321 109),(R Z6730 u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3452,Z7356,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,(R (R (R Z7482 u16 16) u80 80) u128 128),(R u1 Z90 1)⟩,⟨Z926,Z4742,Z926,Z926⟩,⟨Z1835,Z5719,Z1835,Z1835⟩,⟨(R u113 Z2552 113),Z6864,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z273,Z3991,Z7769,Z273⟩,⟨(R Z1147 u88 88),(R Z4911 u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2056 u56 56),(R (R Z6174 u16 16) u80 80),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z2809 u56 56) u63 63),Z7016,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4151 u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1359,Z5104,Z1359,Z1359⟩,⟨Z2220,(R Z6470 u88 88),Z2220,Z2220⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7202,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z579,(R Z4431 u100 100),Z579,Z579⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5424,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2356 109),(R Z6763 u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3496,(R (R Z7403 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,Z7613,(R u65 Z128 65)⟩,⟨(R Z988 u91 91),(R Z4786 u20 20),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1937,Z5962,Z1937,Z1937⟩,⟨(R u49 Z2589 49),Z6894,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z293,Z4016,Z7803,Z293⟩,⟨(R Z1195 u88 88),(R Z4956 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2128 109),Z6250,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R Z7073 u16 16) u80 80),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z477,(R Z4258 u20 20),Z477,Z477⟩,⟨Z1425,Z5143,Z1425,Z1425⟩,⟨Z2244,Z6554,Z2244,Z2244⟩,⟨Z3325,(R Z7277 u128 128),Z3325,Z3325⟩⟩,⟨⟨Z607,Z4520,Z607,Z607⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5467 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2466,(R (R Z6785 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3547,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3569,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u1 Z12 1)⟩,⟨Z615,Z4530,Z615,Z615⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5488,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6791 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z159,Z3764,(R Z7634 u88 88),Z159⟩,⟨Z1024,(R Z4793 u20 20),Z1024,Z1024⟩,⟨Z1948,Z5986,Z1948,Z1948⟩,⟨(R u113 Z2604 113),(R Z6916 u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z298,Z4028,(R Z7826 u128 128),Z298⟩,⟨Z1203,Z4966,Z1203,Z1203⟩,⟨Z2150,Z6270,Z2150,Z2150⟩,⟨(R u113 Z2933 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z488,(R Z4272 u20 20),Z488,Z488⟩,⟨Z1453,Z5158,Z1453,Z1453⟩,⟨Z2253,Z6578,Z2253,Z2253⟩,⟨Z3335,(R (R Z7296 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R (R Z7449 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z721 u80 80),(R Z4569 u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u39 Z1770 39),(R Z5545 u100 100),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2509 113),Z6830,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3818,Z7689,(R Z190 u100 100)⟩,⟨(R u93 Z1076 93),Z4821,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1973,Z6058,Z1973,Z1973⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4078,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R Z1304 u91 91),Z5007,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2177,Z6350,Z2177,Z2177⟩,⟨(R u127 (R u124 Z3026 124) 127),Z7139,(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩,⟨⟨Z510,Z4327,Z510,Z510⟩,⟨(R u93 Z1489 93),(R Z5331 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2290 u100 100),Z6662,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3395,(R Z7334 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R (R Z7468 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z901,Z4655,Z901,Z901⟩,⟨Z1824,(R Z5612 u100 100),Z1824,Z1824⟩,⟨(R u49 Z2525 49),Z6852,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z257,Z3876,Z7743,Z257⟩,⟨Z1116,Z4869,Z1116,Z1116⟩,⟨Z2030,Z6126,Z2030,Z2030⟩,⟨(R Z2757 u56 56),(R Z6991 u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z380,(R Z4126 u20 20),Z380,Z380⟩,⟨Z1344,(R Z5082 u20 20),Z1344,Z1344⟩,⟨Z2198,Z6418,Z2198,Z2198⟩,⟨(R u124 Z3098 124),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z561 u79 79) u91 91),Z4386,(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5376 u20 20) u100 100),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2329,Z6739,Z2329,Z2329⟩,⟨Z3460,Z7371,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3721,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u1 Z101 1)⟩,⟨Z933,Z4753,Z933,Z933⟩,⟨Z1871,(R Z5754 u100 100),Z1871,Z1871⟩,⟨(R u113 Z2557 113),Z6869,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z282,Z3998,Z7776,Z282⟩,⟨Z1154,(R Z4938 u20 20),Z1154,Z1154⟩,⟨(R (R Z2078 u100 100) u103 103),Z6198,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7053 u16 16) u80 80),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4162,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1370 27),Z5110,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨Z2232,Z6494,Z2232,Z2232⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7235 u88 88),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4446,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1629 u16 16) u31 31),Z5434,(R (R Z1629 u16 16) u31 31),(R (R Z1629 u16 16) u31 31)⟩,⟨(R u109 Z2364 109),Z6771,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3506,(R (R Z7409 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R (R Z7435 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4534,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1734,(R Z5511 u100 100),Z1734,Z1734⟩,⟨(R u49 Z2493 49),(R Z6805 u128 128),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3793,(R Z7644 u88 88),(R Z165 u20 20)⟩,⟨Z1031,Z4802,Z1031,Z1031⟩,⟨Z1956,Z6006,Z1956,Z1956⟩,⟨(R u113 Z2614 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4049,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨(R (R Z1223 u20 20) u56 56),Z4972,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2158,(R (R Z6298 u16 16) u80 80),Z2158,Z2158⟩,⟨(R u62 Z2965 62),(R Z7106 u128 128),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z495,(R Z4290 u20 20),Z495,Z495⟩,⟨(R u124 Z1457 124),Z5178,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2266 u60 60),Z6594,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3351,(R (R Z7300 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R (R Z7453 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),Z4595,(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨Z1789,Z5554,Z1789,Z1789⟩,⟨(R u113 Z2513 113),Z6839,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z194,Z3843,Z7699,Z194⟩,⟨Z1091,Z4831,Z1091,Z1091⟩,⟨(R u39 Z1978 39),Z6074,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6954,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z356,Z4086,Z356,Z356⟩,⟨Z1316,Z5022,Z1316,Z1316⟩,⟨Z2182,Z6366,Z2182,Z2182⟩,⟨(R u124 Z3033 124),(R Z7151 u128 128),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u15 Z517 15),Z4336,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u93 Z1494 93),(R Z5341 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6694,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3417,(R (R Z7342 u88 88) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R (R Z7474 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z907 u20 20),Z4733,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1828,Z5633,Z1828,Z1828⟩,⟨(R u49 Z2529 49),Z6856,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z263,Z3881,Z7748,Z263⟩,⟨Z1140,Z4884,Z1140,Z1140⟩,⟨(R u39 Z2035 39),Z6142,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2772 120),Z6996,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4135,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1349,Z5091,Z1349,Z1349⟩,⟨(R Z2210 u47 47),Z6434,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3102 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z565,Z4399,Z565,Z565⟩,⟨(R u93 Z1529 93),(R Z5397 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),Z6744,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3465,(R Z7382 u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,(R Z7530 u128 128),(R u65 Z115 65)⟩,⟨Z968,(R Z4758 u100 100),Z968,Z968⟩,⟨(R u109 Z1905 109),(R Z5774 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),(R Z6877 u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z286,(R Z4009 u100 100),(R Z7786 u128 128),Z286⟩,⟨Z1161,(R Z4943 u20 20),Z1161,Z1161⟩,⟨(R u45 Z2096 45),Z6214,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2869 120),Z7060,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z460,Z4167,Z460,Z460⟩,⟨(R (R u27 Z1382 27) u31 31),Z5120,(R (R u27 Z1382 27) u31 31),(R (R u27 Z1382 27) u31 31)⟩,⟨Z2237,Z6522,Z2237,Z2237⟩,⟨(R u62 Z3280 62),Z7246,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z594,Z4451,Z594,Z594⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5454 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2435,(R Z6778 u128 128),Z2435,Z2435⟩,⟨Z3533,(R (R Z7414 u16 16) u80 80),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R (R Z7439 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R (R Z693 u13 13) u16 16),(R Z4554 u100 100),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1755,Z5516,Z1755,Z1755⟩,⟨(R u49 Z2497 49),(R Z6818 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z173,Z3799,(R Z7652 u88 88),Z173⟩,⟨(R Z1038 u88 88),Z4807,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1963,Z6022,Z1963,Z1963⟩,⟨Z2626,(R (R Z6936 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u15 Z317 15),(R Z4058 u20 20),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1254,(R Z4981 u100 100),Z1254,Z1254⟩,⟨Z2165,(R (R Z6314 u16 16) u80 80),Z2165,Z2165⟩,⟨Z2982,(R Z7110 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z500,(R Z4296 u20 20),Z500,Z500⟩,⟨(R u29 Z1469 29),(R (R Z5317 u20 20) u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2272,Z6610,Z2272,Z2272⟩,⟨Z3357,(R (R Z7304 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R (R Z7457 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4599,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5598 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2517 113),Z6843,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3850,Z7733,(R u65 Z227 65)⟩,⟨Z1099,Z4850,Z1099,Z1099⟩,⟨(R u39 Z1989 39),Z6090,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2719 113),Z6966,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z363,Z4095,Z363,Z363⟩,⟨Z1323,Z5042,Z1323,Z1323⟩,⟨Z2186,Z6386,Z2186,Z2186⟩,⟨(R u124 Z3081 124),Z7174,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z4350,(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,⟨(R u29 Z1501 29),(R Z5347 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),Z6721,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3434,Z7353,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z87,Z3691,(R (R (R Z7478 u16 16) u80 80) u128 128),Z87⟩,⟨Z922,Z4738,Z922,Z922⟩,⟨Z1832,(R Z5711 u100 100),Z1832,Z1832⟩,⟨(R u113 Z2549 113),Z6861,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z3978,Z7757,Z267⟩,⟨(R Z1144 u88 88),Z4907,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2043,Z6158,Z2043,Z2043⟩,⟨Z2787,(R Z7008 u128 128),Z2787,Z2787⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4147,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1356,Z5096,Z1356,Z1356⟩,⟨(R Z2215 u47 47),(R Z6458 u88 88),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u62 Z3170 62),(R (R Z7199 u16 16) u80 80),(R u62 Z3170 62),(R u62 Z3170 62)⟩⟩,⟨⟨Z573,Z4426,Z573,Z573⟩,⟨(R Z1552 u126 126),Z5420,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6756,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3491,(R (R Z7400 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3738,(R Z7604 u128 128),(R u65 Z125 65)⟩,⟨(R Z984 u91 91),Z4763,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1931,Z5838,Z1931,Z1931⟩,⟨(R u49 Z2586 49),Z6887,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z290,Z4013,Z7797,Z290⟩,⟨Z1190,Z4952,Z1190,Z1190⟩,⟨(R u109 Z2116 109),Z6238,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z472,Z4172,Z472,Z472⟩,⟨(R u27 Z1414 27),Z5139,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2241,Z6542,Z2241,Z2241⟩,⟨Z3320,Z7259,Z3320,Z3320⟩⟩,⟨⟨Z601,(R Z4516 u100 100),Z601,Z601⟩,⟨Z1659,Z5459,Z1659,Z1659⟩,⟨(R (R Z2458 u16 16) u47 47),(R (R Z6782 u16 16) u80 80),(R (R Z2458 u16 16) u47 47),(R (R Z2458 u16 16) u47 47)⟩,⟨Z3543,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R (R Z7445 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z714,(R Z4563 u100 100),Z714,Z714⟩,⟨(R Z1761 u100 100),Z5536,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2505 49),(R Z6822 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z181,Z3813,(R Z7660 u88 88),Z181⟩,⟨Z1042,(R Z4816 u100 100),Z1042,Z1042⟩,⟨Z1968,(R (R Z6042 u16 16) u80 80),Z1968,Z1968⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6940 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z347 u79 79),Z4066,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u29 (R u27 Z1266 27) 29),(R Z5002 u100 100),(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨Z2173,(R (R Z6330 u16 16) u80 80),Z2173,Z2173⟩,⟨Z2992,Z7130,Z2992,Z2992⟩⟩,⟨⟨Z506,Z4319,Z506,Z506⟩,⟨(R u93 Z1484 93),(R Z5322 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2280 124),Z6630,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3373,Z7317,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R (R Z7462 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4604,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1820,Z5603,Z1820,Z1820⟩,⟨(R u113 Z2521 113),Z6848,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z249,Z3868,Z7738,Z249⟩,⟨Z1107,(R Z4859 u100 100),Z1107,Z1107⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z6110 u16 16) u80 80),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u62 Z2742 62),Z6982,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z372,Z4101,Z372,Z372⟩,⟨Z1330,(R Z5077 u20 20),Z1330,Z1330⟩,⟨Z2191,(R Z6402 u88 88),Z2191,Z2191⟩,⟨(R u124 Z3088 124),Z7185,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z542,Z4378,Z542,Z542⟩,⟨(R u29 Z1505 29),(R Z5367 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z6732,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3454,(R Z7361 u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R (R Z7484 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z927,Z4744,Z927,Z927⟩,⟨Z1836,Z5720,Z1836,Z1836⟩,⟨(R u113 Z2553 113),Z6865,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z275,Z3993,Z7770,Z275⟩,⟨Z1148,Z4912,Z1148,Z1148⟩,⟨(R u120 Z2070 120),Z6178,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u127 (R u120 Z2815 120) 127),Z7017,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R Z429 u13 13),(R Z4152 u100 100),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u27 Z1362 27),(R Z5105 u100 100),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2223,(R Z6474 u88 88),Z2223,Z2223⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7208,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z580,(R Z4432 u100 100),Z580,Z580⟩,⟨Z1606,Z5425,Z1606,Z1606⟩,⟨(R u109 Z2357 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3498,(R (R Z7404 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R Z7617 u128 128),(R u65 Z129 65)⟩,⟨Z1017,(R Z4788 u20 20),Z1017,Z1017⟩,⟨Z1940,(R (R Z5970 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u49 Z2590 49),Z6895,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z294,Z4022,Z7806,Z294⟩,⟨(R Z1196 u88 88),Z4957,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2133,Z6254,Z2133,Z2133⟩,⟨Z2893,(R (R Z7074 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z478,(R Z4260 u20 20),Z478,Z478⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5148 u100 100),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2246,Z6558,Z2246,Z2246⟩,⟨Z3326,(R Z7291 u128 128),Z3326,Z3326⟩⟩,⟨⟨Z611,Z4525,Z611,Z611⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5468 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2472,(R (R Z6786 u16 16) u80 80),Z2472,Z2472⟩,⟨Z3550,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40129 ok40129)
