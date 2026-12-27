import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s35025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 1153035867104346182) (lf 57349)) (node (lf 131404458746023) (lf 9298059827641410191404) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929432590) (lf 140754334023716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856700463) (lf 8781695095570539806740) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9597722763) (lf 107214463942708) (lf 9597722763) (lf 9597722763)) (node (lf 135802505322663) (lf 8855256909476329340980) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748119) (lf 1108016358136594459) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 1098968476816801824) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 1135019269370642508) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 7896125303430559924288) (lf 12819292319) (lf 12819292319)) (node (lf 123160269340830) (lf 8560172030501967134728) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211535) (lf 7674593222366639472676) (lf 3211535) (lf 3211535))) (node (node (lf 3557138469) (lf 7896071241543333707806) (lf 3557138469) (lf 3557138469)) (node (lf 48933703852041) (lf 1130484879725854732) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 7231862345302922264590) (lf 7986798663) (lf 7986798663)) (node (lf 3244369) (lf 8707836071577133973542) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335443) (lf 963877533244899358) (lf 8707836094666878156880) (lf 1335443)) (node (lf 7583834157) (lf 7084360467899201519662) (lf 7583834157) (lf 7583834157)) (node (lf 12396716473473078771784) (lf 138004280049768) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1974385) (lf 7305649325995941199894) (lf 1974385) (lf 1974385))) (node (node (lf 13758472325) (lf 1008906378532118582) (lf 13758472325) (lf 13758472325)) (node (lf 516147) (lf 7896125296833490157620) (lf 516147) (lf 516147)) (node (lf 1777753) (lf 7969660047360073564168) (lf 1777753) (lf 1777753)) (node (lf 206716105719896) (lf 127555697704992) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 963857191810515078) (lf 1080987063388209219) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1614019) (lf 8855355999663247949896) (lf 1614019) (lf 1614019)) (node (lf 140752589668560) (lf 1153040260990173192) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211559) (lf 140749837729828) (lf 3211559) (lf 3211559))) (node (node (lf 1035927981531652258) (lf 1008893184392675358) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912455598217) (lf 1130494775464869902) (lf 114912455598217) (lf 114912455598217)) (node (lf 925801) (lf 1107986672933322766) (lf 925801) (lf 925801)) (node (lf 3375457) (lf 1062958376059502662) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074117765) (lf 918828892922937388) (lf 8781695132953935151192) (lf 11074117765)) (node (lf 11363716799950764785684) (lf 7527136368864564609070) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1990867) (lf 140754334285892) (lf 1990867) (lf 1990867)) (node (lf 132507192074449) (lf 1071957876451164182) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745222795) (lf 1008913531800387648) (lf 11745222795) (lf 11745222795)) (node (lf 1548349) (lf 7896071254737473241142) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 738665108095631368) (lf 778333) (lf 778333)) (node (lf 210014640652382) (lf 1044943972181000224) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1261056275651919880) (lf 8855211861385427648542) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 47834058006599) (lf 8855401037858544992332) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 1062926485121400844) (lf 1925315) (lf 1925315)) (node (lf 3391803) (lf 8781587017975575740452) (lf 3391803) (lf 3391803))) (node (node (lf 11745468587) (lf 8264925065921484406828) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 1130493676490096662) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 8707538824106122330132) (lf 16040943787) (lf 16040943787)) (node (lf 3244397) (lf 1062977067757174888) (lf 3244397) (lf 3244397)))) (node (node (node (lf 10134560903) (lf 864786796906020910) (lf 1153056760509939822) (lf 10134560903)) (node (lf 1499191) (lf 9298077843139431333934) (lf 1499191) (lf 1499191)) (node (lf 118761350267028) (lf 1130531064315183192) (lf 118761350267028) (lf 118761350267028)) (node (lf 9224480056519836713138) (lf 8781695096670051434518) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13959790728) (lf 1080973869248479299) (lf 13959790728) (lf 13959790728)) (node (lf 2072765) (lf 1008906378532208694) (lf 2072765) (lf 2072765)) (node (lf 8389402717) (lf 7305649318299359805448) (lf 8389402717) (lf 8389402717)) (node (lf 3187075) (lf 1108004263508508704) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572064459407374) (lf 810734799580200990) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 48933166964805) (lf 1130481580922486792) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 6051198666989325418510) (lf 15638241477) (lf 15638241477)) (node (lf 3227975) (lf 9076870031144286797860) (lf 3227975) (lf 3227975))) (node (node (lf 130304812884133) (lf 7896026213243641315372) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 138004547862560) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 936849887495585812) (lf 132507057823949) (lf 132507057823949)) (node (lf 3506553) (lf 8560262135479863541828) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1106053) (lf 878296495940796446) (lf 9076770970644182138950) (lf 1106053)) (node (lf 1071952929991475342) (lf 8855355984270085161004) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412365) (lf 1130517866820010022) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927759) (lf 882787994900365334) (lf 7449927759) (lf 7449927759))) (node (node (lf 909820592747806859) (lf 1008905283517022260) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 9076653869361651925142) (lf 864790089736650804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 1130538762775740532) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805189939383) (lf 891803990382395424) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5838725143) (lf 123158389325902) (lf 5838725143) (lf 5838725143)) (node (lf 141300197744825) (lf 963875879145553984) (lf 141300197744825) (lf 141300197744825)) (node (lf 12986944728738600517712) (lf 7969885227341442498568) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375385) (lf 8781397866791225835556) (lf 3375385) (lf 3375385))) (node (node (lf 88255274414894044026257412) (lf 7527172388865490616350) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135164195684672269221896) (lf 1130511268005314572) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 8560027918612425900046) (lf 16577798375) (lf 16577798375)) (node (lf 3342675) (lf 8707908129171172032550) (lf 3342675) (lf 3342675)))) (node (node (node (lf 872488965) (lf 1134993975838007326) (lf 1153040265822011472) (lf 872488965)) (node (lf 3691421747) (lf 8264952088618760306734) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 138005219573878) (lf 14027432137) (lf 14027432137)) (node (lf 62129856913489) (lf 8707601875600417259542) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11610988677) (lf 1080963973643788342) (lf 11610988677) (lf 11610988677)) (node (lf 11584834534455200006170) (lf 963869282075787316) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 5973401673) (lf 1153002877594271752) (lf 5973401673) (lf 5973401673)) (node (lf 2056427) (lf 135252279214112) (lf 2056427) (lf 2056427))) (node (node (lf 2214780949) (lf 1135030264486920288) (lf 2214780949) (lf 2214780949)) (node (lf 1613893) (lf 1080973869248528456) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 8781713103371979554824) (lf 876647) (lf 876647)) (node (lf 3457325) (lf 8560172045895129923620) (lf 3457325) (lf 3457325))) (node (node (lf 319525) (lf 8855401012569777553438) (lf 319525) (lf 319525)) (node (lf 128107668971721) (lf 1130517865209397262) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080992019110461640) (lf 7969930266636251168782) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490145) (lf 140750777417798) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221798021) (lf 963864884029186092) (lf 9076861052532334362712) (lf 13221798021)) (node (lf 103916265447589) (lf 8855301942174068244526) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 1130533262130511942) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347153) (lf 7674737329858134196246) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 96217938911371) (lf 1135014321366990912) (lf 96217938911371) (lf 96217938911371)) (node (lf 4094074925) (lf 7527172402059630149686) (lf 4094074925) (lf 4094074925)) (node (lf 778323) (lf 891787497707929608) (lf 778323) (lf 778323)) (node (lf 1720439936224313406) (lf 1107994367903711264) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 12684796045) (lf 7084333437505344225310) (lf 12684796045) (lf 12684796045)) (node (lf 98531217821732469624815622) (lf 9298239989218691383372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 7305649320498383061004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408193) (lf 8560262117887677497380) (lf 3408193) (lf 3408193))) (node (node (lf 15772016811) (lf 7084360466799689891884) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 1130512368188047382) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 101165002129428) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244399) (lf 140753461772398) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11208351879) (lf 107214061289518) (lf 11208351879) (lf 11208351879)) (node (lf 11437512784544503578646) (lf 1135002771931119662) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65426915254343) (lf 1130538760896692312) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549875) (lf 1153051257046138902) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161191059) (lf 112155421147171) (lf 14161191059) (lf 14161191059)) (node (lf 4362592287) (lf 8855401025763917086774) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 828753600028393480) (lf 6510338127) (lf 6510338127)) (node (lf 3293443) (lf 1099005860212703264) (lf 3293443) (lf 3293443))) (node (node (lf 122058542669966) (lf 9297969747952281223198) (lf 122058542669966) (lf 122058542669966)) (node (lf 57729796874311) (lf 138001058430984) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 101164599476238) (lf 15906676901) (lf 15906676901)) (node (lf 3457353) (lf 1044936279760633894) (lf 3457353) (lf 3457353))) (node (node (lf 1062944631225090188) (lf 7379562415175108132908) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 17181925408) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 8560172037099036901396) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375485) (lf 8781695121958818873412) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597573) (lf 878307491057238046) (lf 9076843028238220197958) (lf 1597573)) (node (lf 385069) (lf 1080958476085739564) (lf 385069) (lf 385069)) (node (lf 62128917192783) (lf 1130534359494672422) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090799) (lf 1044917583901622294) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9887797121270128132100) (lf 1135006070465912884) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 106115288719541) (lf 9298023803242437673012) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976533143) (lf 5534689829625983565832) (lf 122609976533143) (lf 122609976533143)) (node (lf 1112522164304265398) (lf 1062940778772611104) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985488019) (lf 138546787237955) (lf 100615985488019) (lf 100615985488019)) (node (lf 140750441922748) (lf 8265105220901695832128) (lf 140750441922748) (lf 140750441922748)) (node (lf 12986944728738332016672) (lf 7969930263337716285448) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3359007) (lf 891813892295540772) (lf 3359007) (lf 3359007))) (node (node (lf 1026919682161262724) (lf 8855337962174994251806) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 110514274869385) (lf 1130533258238197772) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 9076536752677232869390) (lf 16040911047) (lf 16040911047)) (node (lf 3490135) (lf 936856486981271620) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483200005) (lf 810742501865848876) (lf 8781713142954398154832) (lf 2483200005)) (node (lf 12148170899) (lf 7379517380278345973806) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353737) (lf 972885277557686299) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194665) (lf 7674593214670058078230) (lf 7584194665) (lf 7584194665))) (node (node (lf 43432789794827) (lf 918839882200670272) (lf 43432789794827) (lf 43432789794827)) (node (lf 2056381) (lf 8855401024664405458996) (lf 2056381) (lf 2056381)) (node (lf 6510288969) (lf 7231799291609604079624) (lf 6510288969) (lf 6510288969)) (node (lf 1711436585662906428) (lf 972885277557686304) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 5972959255) (lf 6641602572536254922782) (lf 5972959255) (lf 5972959255)) (node (lf 11953940559313576148996) (lf 9298122893429356281928) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990885) (lf 1153052355618258952) (lf 1990885) (lf 1990885)) (node (lf 3424565) (lf 8707755005684329529380) (lf 3424565) (lf 3424565))) (node (node (lf 860199) (lf 9298239963929923944478) (lf 860199) (lf 860199)) (node (lf 8560262142083443769540) (lf 1130537656418992142) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131957033582792) (lf 8781695092272004923406) (lf 131957033582792) (lf 131957033582792)) (node (lf 3195235) (lf 1071971072872398928) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4764803079) (lf 1008913530458210348) (lf 9003074085033454960744) (lf 4764803079)) (node (lf 134702591025317) (lf 7896107279136445759534) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443400389) (lf 140754334302278) (lf 16443400389) (lf 16443400389)) (node (lf 1153054011731837136) (lf 8560226081394077073430) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14026924173) (lf 109962102161480) (lf 14026924173) (lf 14026924173)) (node (lf 12953559213) (lf 8855337975369133785142) (lf 12953559213) (lf 12953559213)) (node (lf 1827027) (lf 1062924286098145288) (lf 1827027) (lf 1827027)) (node (lf 141303419248833) (lf 1062963868517138464) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1540236) (lf 7895990176750040891422) (lf 1540236) (lf 1540236)) (node (lf 127008023044231) (lf 1080987063388209230) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258181) (lf 7969876222341210996748) (lf 7047258181) (lf 7047258181)) (node (lf 3522881) (lf 9076770951952484466724) (lf 3522881) (lf 3522881))) (node (node (lf 59926403964965) (lf 7896017206044386557996) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947140) (lf 1130534358420930582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 1044916484389994516) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457393) (lf 7969885260326791331908) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13356032135) (lf 1080959575597105187) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669491) (lf 8855446057362144362542) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 1130537662458789992) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549813) (lf 101166075904032) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220629) (lf 963882483530252364) (lf 1220629) (lf 1220629)) (node (lf 516151) (lf 9298239977124063477814) (lf 516151) (lf 516151)) (node (lf 778327) (lf 882806691161735176) (lf 778327) (lf 778327)) (node (lf 3482023) (lf 1108015258624950304) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293663) (lf 819741998834958366) (lf 53330676293663) (lf 53330676293663)) (node (lf 57729259986953) (lf 1130522262853320712) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 972855590743441422) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440973) (lf 7674737338654227218470) (lf 3440973) (lf 3440973))) (node (node (lf 3154436111) (lf 8265006130714777223212) (lf 3154436111) (lf 3154436111)) (node (lf 1062963875027648652) (lf 1130512369127571492) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9298240007368016167084) (lf 7969930269934786052116) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3473789) (lf 1153051260133146692) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1597575) (lf 918841536971112478) (lf 1153051260267364422) (lf 1597575)) (node (lf 925743) (lf 9298122878036193493036) (lf 925743) (lf 925743)) (node (lf 62128917192777) (lf 138001864130628) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796782) (lf 140747554947094) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13758472331) (lf 963870381587218467) (lf 13758472331) (lf 13758472331)) (node (lf 12886417590) (lf 8265042163909842763828) (lf 12886417590) (lf 12886417590)) (node (lf 9076798002144061571222) (lf 828743704423596040) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913369) (lf 107764488110112) (lf 7986913369) (lf 7986913369))) (node (node (lf 118208171532423) (lf 1008923977362178134) (lf 118208171532423) (lf 118208171532423)) (node (lf 565315) (lf 9298167925027583557696) (lf 565315) (lf 565315)) (node (lf 141302345490641) (lf 8560262102494514708488) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490079) (lf 1062950678135930916) (lf 3490079) (lf 3490079))) (node (node (lf 88859811120685952352403462) (lf 8265060166213724373022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125705) (lf 140754333827084) (lf 119310502125705) (lf 119310502125705)) (node (lf 15503777959) (lf 891813890819145742) (lf 15503777959) (lf 15503777959)) (node (lf 3473755) (lf 1107993272821661764) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000343173) (lf 864785690951942188) (lf 1153052360450097232) (lf 10000343173)) (node (lf 1482805) (lf 8264961095818015064110) (lf 1482805) (lf 1482805)) (node (lf 1080987069898653896) (lf 1130534361507938372) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107241) (lf 936849887629803542) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961593105863866925062) (lf 963875884313002048) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466539) (lf 9298239976024551850036) (lf 1466539) (lf 1466539)) (node (lf 14564384969) (lf 8559964864919107715080) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606975724) (lf 1107993268392067104) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5972860937) (lf 7527046288075924013086) (lf 5972860937) (lf 5972860937)) (node (lf 15369609413) (lf 963882476215320652) (lf 15369609413) (lf 15369609413)) (node (lf 1990887) (lf 882782497342226444) (lf 1990887) (lf 1990887)) (node (lf 3408183) (lf 1153030367264423972) (lf 3408183) (lf 3408183))) (node (node (lf 7046733833) (lf 7379481350381815316524) (lf 7046733833) (lf 7046733833)) (node (lf 8560262142083443769480) (lf 1130512368053829652) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 675621310113693716) (lf 16040960235) (lf 16040960235)) (node (lf 3342691) (lf 1062968271664152664) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2617434119) (lf 1135014320024813612) (lf 1153052362060709992) (lf 2617434119)) (node (lf 6936804533563976614036) (lf 918829986730311726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564237461) (lf 1130534362313244752) (lf 14564237461) (lf 14564237461)) (node (lf 7986896979) (lf 8560262110191096102934) (lf 7986896979) (lf 7986896979))) (node (node (lf 114358739894408) (lf 963880277192015939) (lf 114358739894408) (lf 114358739894408)) (node (lf 1548469) (lf 8265060179407863906358) (lf 1548469) (lf 1548469)) (node (lf 2056403) (lf 140746615422984) (lf 2056403) (lf 2056403)) (node (lf 1157563658807279808) (lf 1044953867785797664) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 86440483642843358226989070) (lf 6715425577628246376478) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8486466154191170060422) (lf 9298167937122211463254) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 1153040261258608652) (lf 7852564517) (lf 7852564517)) (node (lf 3227973) (lf 9003056033251550101540) (lf 3227973) (lf 3227973))) (node (node (lf 59926403915789) (lf 7084369473998944649260) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 138001863180320) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057873101) (lf 7305649324896429572116) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375481) (lf 7969930296323065118788) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13490004103) (lf 900827139937992756) (lf 13490004103) (lf 13490004103)) (node (lf 135802102669479) (lf 7379517383576880857140) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511405016791359471638) (lf 1130537662727225452) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974951) (lf 972867685371379744) (lf 974951) (lf 974951))) (node (node (lf 12147925139) (lf 1080976068271767619) (lf 12147925139) (lf 12147925139)) (node (lf 12953575607) (lf 8265042170506912530496) (lf 12953575607) (lf 12953575607)) (node (lf 778271) (lf 1044936277747367944) (lf 778271) (lf 778271)) (node (lf 3195149) (lf 1108019656671526944) (lf 3195149) (lf 3195149))) (node (node (lf 1351843) (lf 9297978755151535980574) (lf 1351843) (lf 1351843)) (node (lf 57730333745221) (lf 1130537656016338952) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 1098956382188863502) (lf 7047274535) (lf 7047274535)) (node (lf 3408207) (lf 8560226090190170095654) (lf 3408207) (lf 3408207))) (node (node (lf 61026049777679) (lf 900814488709169196) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 1130533259848810532) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007367613317292) (lf 9076734914359372414996) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3383707) (lf 8707800060372300988486) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90117) (lf 3539327) (lf 8560262136579375169606) (lf 90117)) (node (lf 131403384938639) (lf 918828887218683948) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644899552838074382) (lf 138001058676774) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960527) (lf 9076861015148939018260) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476770955) (lf 963869287243235380) (lf 11476770955) (lf 11476770955)) (node (lf 135801968320663) (lf 9297978767246163886132) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881991) (lf 1130538762373087342) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986896983) (lf 1107975676205760544) (lf 7986896983) (lf 7986896983))) (node (node (lf 2080563219) (lf 117653516173379) (lf 2080563219) (lf 2080563219)) (node (lf 12819226783) (lf 8265060184905422045248) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 8707745983091911983112) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 7969741127546529169444) (lf 3244303) (lf 3244303))) (node (node (lf 29140078338053) (lf 8265006123018195828766) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874249) (lf 1130493675819008012) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 7305649321597894688782) (lf 7986798631) (lf 7986798631)) (node (lf 3342673) (lf 8781623047872106397734) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597587) (lf 1008893184392585246) (lf 8781623070961850581072) (lf 1597587)) (node (lf 925761) (lf 7379508373079091216430) (lf 925761) (lf 925761)) (node (lf 12396716473473078755400) (lf 138004548485228) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946281) (lf 7674584207470803320854) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1417357) (lf 1008913531129298998) (lf 1417357) (lf 1417357)) (node (lf 516123) (lf 8265060178308352278580) (lf 516123) (lf 516123)) (node (lf 53332287348809) (lf 8559955857719852957704) (lf 53332287348809) (lf 53332287348809)) (node (lf 206715971502168) (lf 129754720993312) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 963870386419851410) (lf 1080987068958376032) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1630403) (lf 9298077857433082495048) (lf 1630403) (lf 1630403)) (node (lf 140752589619408) (lf 8707908112678497615880) (lf 140752589619408) (lf 140752589619408)) (node (lf 3227943) (lf 7305793448880598712356) (lf 3227943) (lf 3227943))) (node (node (lf 1035923583015338118) (lf 1080950779504345118) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906181) (lf 138001058480142) (lf 128107668906181) (lf 128107668906181)) (node (lf 860233) (lf 7969885230639977381902) (lf 860233) (lf 860233)) (node (lf 3408225) (lf 1071965575314260038) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 918841537910636588) (lf 9076843038133824847960) (lf 13221601413)) (node (lf 11363716799950764670996) (lf 864786791201767470) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1728659) (lf 1130517868967493702) (lf 1728659) (lf 1728659)) (node (lf 141303419363537) (lf 1107986673470193686) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671480967) (lf 1080969471201927232) (lf 10671480967) (lf 10671480967)) (node (lf 4362575925) (lf 8265006136212335362102) (lf 4362575925) (lf 4362575925)) (node (lf 761939) (lf 747672307484590088) (lf 761939) (lf 761939)) (node (lf 210014640652350) (lf 1062958370958917664) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1261056276323024904) (lf 9297933719155262193694) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 98531217821735768226848834) (lf 9298122895628379537484) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925283) (lf 1071933684510359564) (lf 1925283) (lf 1925283)) (node (lf 3522875) (lf 9002947946860493013028) (lf 3522875) (lf 3522875))) (node (node (lf 11611234443) (lf 8855220876281263800364) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 1130494776001740822) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1153003977911222292) (lf 1941613) (lf 1941613)) (node (lf 3309933) (lf 1071984267011932264) (lf 3309933) (lf 3309933)))) (node (node (node (lf 11208302727) (lf 900815587817930787) (lf 1153056760912593012) (lf 11208302727)) (node (lf 65424633159703) (lf 963865983540903982) (lf 65424633159703) (lf 65424633159703)) (node (lf 134154915823764) (lf 1130533263338471512) (lf 134154915823764) (lf 134154915823764)) (node (lf 2007157) (lf 9076843001849941131286) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 1080973874818842696) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 1080963973643878454) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 7674584199774221926408) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 140751984590880) (lf 3195139) (lf 3195139))) (node (node (lf 104464276177038) (lf 7896017198347805163550) (lf 104464276177038) (lf 104464276177038)) (node (lf 57729259987013) (lf 1130485978969063432) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 6051207674188580175886) (lf 15638241445) (lf 15638241445)) (node (lf 3293511) (lf 1153055656032239652) (lf 3293511) (lf 3293511))) (node (node (lf 130303739076749) (lf 8264961094718503436332) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 138004682096672) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823917) (lf 972878684514615316) (lf 132507057823917) (lf 132507057823917)) (node (lf 3539321) (lf 8707836088069808390212) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138821) (lf 783715955963707422) (lf 1153040265150922822) (lf 1138821)) (node (lf 1071961176664260750) (lf 9298077842039919706156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843434573) (lf 1130522264866586662) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927727) (lf 891795194289324054) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 1008905279020490804) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 7896071253637961613364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 140754334679156) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805928259798) (lf 936839987327189024) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 5838659591) (lf 131948912164931) (lf 5838659591) (lf 5838659591)) (node (lf 141300197728441) (lf 1008911876090347584) (lf 141300197728441) (lf 141300197728441)) (node (lf 106389051217826615441096736) (lf 8560181037701221892104) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3424537) (lf 9002758795676143108132) (lf 3424537) (lf 3424537))) (node (node (lf 810742502000967812) (lf 900806792127774750) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99135754527523827993837576) (lf 1130517865075179532) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257863) (lf 8707601871202370748430) (lf 15638257863) (lf 15638257863)) (node (lf 3359063) (lf 9076861025044543668262) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 1135014319085289502) (lf 8707908152260916215888) (lf 4630585349)) (node (lf 3557187603) (lf 8855247898978539700270) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353741) (lf 17181925560) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211049) (lf 8781388851895389683734) (lf 7584211049) (lf 7584211049))) (node (node (lf 13758734477) (lf 900825483422728227) (lf 13758734477) (lf 13758734477)) (node (lf 1564861) (lf 1008905279020580916) (lf 1564861) (lf 1564861)) (node (lf 5973401673) (lf 675614713043927048) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 17181376544) (lf 2072701) (lf 2072701))) (node (node (lf 1543675913) (lf 1135039055815114819) (lf 1543675913) (lf 1543675913)) (node (lf 55530505150469) (lf 1135017065582280776) (lf 55530505150469) (lf 55530505150469)) (node (lf 106994141370981130044981282) (lf 9003074032256896827400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309873) (lf 7674737337554715590692) (lf 3309873) (lf 3309873))) (node (node (lf 2617548809) (lf 9298122870339612098590) (lf 2617548809) (lf 2617548809)) (node (lf 119311039013001) (lf 1130531059349127182) (lf 119311039013001) (lf 119311039013001)) (node (lf 131957033582820) (lf 8781623034677966864398) (lf 131957033582820) (lf 131957033582820)) (node (lf 3514795) (lf 972891881070067792) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 963877534184423468) (lf 1153051261475323992) (lf 1105927)) (node (lf 103916265447573) (lf 9298023799943902789678) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564352197) (lf 1130534361642156102) (lf 14564352197) (lf 14564352197)) (node (lf 141303419314385) (lf 7969885235038023893014) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 96217938911367) (lf 918844286085726280) (lf 96217938911367) (lf 96217938911367)) (node (lf 8389107765) (lf 900819986267308086) (lf 8389107765) (lf 8389107765)) (node (lf 778267) (lf 936823494652723208) (lf 778267) (lf 778267)) (node (lf 141304224686305) (lf 140750776483872) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12617678988) (lf 7379481342685233922078) (lf 12617678988) (lf 12617678988)) (node (lf 98531217821735768159698950) (lf 1008923970718318670) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 7674584201973245181964) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 8707836070477622345764) (lf 3440961) (lf 3440961))) (node (node (lf 8633859947400709554314) (lf 7379508371979579588652) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 1130517865746268182) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 891794094777696276) (lf 68727060930605) (lf 68727060930605)) (node (lf 3285391) (lf 140753864425588) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 963865983540813870) (lf 13355835527) (lf 13355835527)) (node (lf 11437512780695877238806) (lf 8265105211006091182126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106488855) (lf 140754334449752) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576181) (lf 1153052356557783062) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013723795) (lf 112155421147203) (lf 12013723795) (lf 12013723795)) (node (lf 532543) (lf 9298122883533751631926) (lf 532543) (lf 532543)) (node (lf 794719) (lf 7231871349203642138632) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 1108013059601661984) (lf 3326211) (lf 3326211))) (node (node (lf 999903581552427150) (lf 7084369466302363254814) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 44535120453641) (lf 1130511267736879112) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 882783596853854222) (lf 16443547845) (lf 16443547845)) (node (lf 3490121) (lf 140749837746214) (lf 3490121) (lf 3490121))) (node (node (lf 1062952877763674252) (lf 7527136367765052981292) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062963875027697860) (lf 1130494776941264932) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104127590605) (lf 8707745989688981749780) (lf 139104127590605) (lf 139104127590605)) (node (lf 3391869) (lf 1153049061109858372) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138823) (lf 900806791725080606) (lf 1153049061244076102) (lf 1138823)) (node (lf 4362461229) (lf 1135001672419491884) (lf 4362461229) (lf 4362461229)) (node (lf 53331750395977) (lf 1130537658029604902) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 1062931982679539734) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1207006484530044932) (lf 864791188510081078) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 105565532897460) (lf 7527172400960118521908) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116066455) (lf 666607513789169672) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805122822326) (lf 1071947978161569824) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118208171532435) (lf 138551552344142) (lf 118208171532435) (lf 118208171532435)) (node (lf 140750441922744) (lf 8855401031261475225664) (lf 140750441922744) (lf 140750441922744)) (node (lf 12986944727638820388896) (lf 8560226073697495678984) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3408159) (lf 936849888569327652) (lf 3408159) (lf 3408159))) (node (node (lf 8412526040113556504708) (lf 9298059819944828796958) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013063) (lf 1130534357749841932) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911015) (lf 1153011674090078222) (lf 16040911015) (lf 16040911015)) (node (lf 3539287) (lf 1044942878038360132) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630683653) (lf 878300894926897196) (lf 9003074071839315427408) (lf 4630683653)) (node (lf 16308936883) (lf 7527091332868290822190) (lf 16308936883) (lf 16308936883)) (node (lf 15101206729) (lf 1130522266879852612) (lf 15101206729) (lf 15101206729)) (node (lf 7584194641) (lf 9076545764274534137878) (lf 7584194641) (lf 7584194641))) (node (node (lf 43433863667727) (lf 918841539252813888) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564851) (lf 9298122882434240004148) (lf 1564851) (lf 1564851)) (node (lf 794713) (lf 7305586267904576503816) (lf 794713) (lf 794713)) (node (lf 1711436585126035516) (lf 1044942872669356064) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 5972877321) (lf 6715389548831227346974) (lf 5972877321) (lf 5972877321)) (node (lf 11953940561512599404548) (lf 8855446071655795523656) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876163) (lf 738667307118886924) (lf 1876163) (lf 1876163)) (node (lf 3473717) (lf 8781541981979301953572) (lf 3473717) (lf 3473717))) (node (node (lf 7046750217) (lf 6641611587432091074604) (lf 7046750217) (lf 7046750217)) (node (lf 7969930299079227113608) (lf 1130538755930636302) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131957033566408) (lf 1153049057485979662) (lf 131957033566408) (lf 131957033566408)) (node (lf 3228003) (lf 1107999869891428432) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1543626759) (lf 1080971124496269356) (lf 9076861061328427384936) (lf 1543626759)) (node (lf 134702591025301) (lf 8265042160611307880494) (lf 134702591025301) (lf 134702591025301)) (node (lf 14161584277) (lf 1130522267685158992) (lf 14161584277) (lf 14161584277)) (node (lf 1153054011731804368) (lf 8707800033984021921814) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14026924169) (lf 109956397858883) (lf 14026924169) (lf 14026924169)) (node (lf 1581245) (lf 9298059833138968330294) (lf 1581245) (lf 1581245)) (node (lf 1827019) (lf 1071931485487104008) (lf 1827019) (lf 1827019)) (node (lf 141304157569248) (lf 1071971067906097184) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 12617678988) (lf 8264925058224903012382) (lf 12617678988) (lf 12617678988)) (node (lf 1035945575462789314) (lf 1135030259721961550) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852630117) (lf 8707754992490189996044) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 1153040262869221412) (lf 3547567) (lf 3547567))) (node (node (lf 3020201997) (lf 8264952087519248678956) (lf 3020201997) (lf 3020201997)) (node (lf 100344237589254090412032012) (lf 140754333909014) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824881924623630630988) (lf 1062930883167911956) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3482023) (lf 8560181070686570725444) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 1080959575597277230) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015777091751) (lf 9298167915131978907694) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 1130538761970434152) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980596) (lf 882795691481792544) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3556941829) (lf 1008918477656555596) (lf 3556941829) (lf 3556941829)) (node (lf 4228243487) (lf 7527172407557188288576) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 891813890416492552) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 140753326932000) (lf 3547567) (lf 3547567))) (node (node (lf 6510092321) (lf 7896026205547059920926) (lf 6510092321) (lf 6510092321)) (node (lf 48933703852101) (lf 1130531058946473992) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 1044913185855111182) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 7969885243834116915238) (lf 3457357) (lf 3457357))) (node (node (lf 7449468967) (lf 8855301941074556616748) (lf 7449468967) (lf 7449468967)) (node (lf 61028331806791) (lf 1130517866685792292) (lf 61028331806791) (lf 61028331806791)) (node (lf 8855504637150434525356) (lf 8560226080294565445652) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3506557) (lf 1153055658179723332) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204363) (lf 86866653634590) (lf 9076870049835984470086) (lf 1204363)) (node (lf 7583834159) (lf 8855446056262632734764) (lf 7583834159) (lf 7583834159)) (node (lf 101553901350691461298487368) (lf 138001998348358) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 131957436268718) (lf 6125057705276382412822) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 13758472331) (lf 963870381587324982) (lf 13758472331) (lf 13758472331)) (node (lf 12886417588) (lf 8855337974269622157364) (lf 12886417588) (lf 12886417588)) (node (lf 9076770979996205891734) (lf 7231790284410349322248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986815065) (lf 108863999754272) (lf 7986815065) (lf 7986815065))) (node (node (lf 118209782210711) (lf 1080981565829988419) (lf 118209782210711) (lf 118209782210711)) (node (lf 581699) (lf 9298239982621621616704) (lf 581699) (lf 581699)) (node (lf 141302345441489) (lf 8707836055084459556872) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522847) (lf 1071957877390688292) (lf 3522847) (lf 3522847))) (node (node (lf 100617059360903) (lf 8855355976573503766558) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147913) (lf 1130485979371716622) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 936849887092932622) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490139) (lf 936857586492899398) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074084997) (lf 878307491996762156) (lf 1153055658985029712) (lf 11074084997)) (node (lf 64324987297813) (lf 8855256906177794457646) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 1130537660042870852) (lf 1728595) (lf 1728595)) (node (lf 141303419363565) (lf 972878684648833046) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9961593105864873598986) (lf 963875879145463872) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 2056371) (lf 7379562420672666271798) (lf 2056371) (lf 2056371)) (node (lf 123709622509769) (lf 8707538817509052563464) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153060609606975676) (lf 140750642249760) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5972959241) (lf 774706002561171486) (lf 5972959241) (lf 5972959241)) (node (lf 13758931077) (lf 1080976068271784012) (lf 13758931077) (lf 13758931077)) (node (lf 1892547) (lf 891789696731185164) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 7969930278730879074340) (lf 3424567) (lf 3424567))) (node (node (lf 860169) (lf 7527055302971760164908) (lf 860169) (lf 860169)) (node (lf 8560262142083443753096) (lf 1130531059751780372) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 828744804740546580) (lf 15906726091) (lf 15906726091)) (node (lf 3391851) (lf 1071975470918910040) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4764917767) (lf 810743601377476654) (lf 9076870070726705397868) (lf 4764917767)) (node (lf 9002857885867424759972) (lf 7896125293534955274286) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443449493) (lf 1130537660848177232) (lf 16443449493) (lf 16443449493)) (node (lf 16577896691) (lf 8781623039076013375510) (lf 16577896691) (lf 16577896691))) (node (node (lf 114358739894408) (lf 963880284506996808) (lf 114358739894408) (lf 114358739894408)) (node (lf 16980091061) (lf 8855355989767643299894) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 6125057697579801018376) (lf 2056395) (lf 2056395)) (node (lf 141303352131776) (lf 1062968266563715104) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 86441664234464075638292494) (lf 7084360459103108497438) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1035945575395639430) (lf 9298239994716249522262) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 8707908114877520871436) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 9076843009546522525732) (lf 3293509) (lf 3293509))) (node (node (lf 90673421238057828838834188) (lf 7379517379178834346028) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114897932) (lf 138001997414432) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 7674584206371291693076) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408249) (lf 8560226106682844512324) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13490004101) (lf 918833290969448500) (lf 13490004101) (lf 13490004101)) (node (lf 135802102669463) (lf 7527091336166825705524) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215052822) (lf 1130538762238869612) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974935) (lf 1044925280483049504) (lf 974935) (lf 974935))) (node (node (lf 12147925125) (lf 1080976073842098252) (lf 12147925125) (lf 12147925125)) (node (lf 12953575599) (lf 8855337980866691924032) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 7305793433487435923464) (lf 15101321431) (lf 15101321431)) (node (lf 3244301) (lf 828753601907441700) (lf 3244301) (lf 3244301))) (node (node (lf 1368227) (lf 7379562407478526738462) (lf 1368227) (lf 1368227)) (node (lf 48933166948361) (lf 1130538755527983112) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986864231) (lf 1107963581577822222) (lf 7986864231) (lf 7986864231)) (node (lf 3457359) (lf 8707800042780114944038) (lf 3457359) (lf 3457359))) (node (node (lf 96218744414351) (lf 7896107278036934131756) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465414) (lf 1130534359360454692) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 8560262109091584475156) (lf 1957999) (lf 1957999)) (node (lf 3408255) (lf 8781587036667273412678) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 90119) (lf 774708756708950046) (lf 8707836089169320017990) (lf 90119)) (node (lf 855780147877691534) (lf 7896125292435443646508) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712209) (lf 1130511269750145062) (lf 1712209) (lf 1712209)) (node (lf 7449960495) (lf 738672804677025814) (lf 7449960495) (lf 7449960495))) (node (node (lf 13624254603) (lf 963869282075697204) (lf 13624254603) (lf 13624254603)) (node (lf 7010591510958326464662) (lf 7379562419573154644020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881943) (lf 140753461166107) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 140748494503968) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080563207) (lf 117660831105102) (lf 2080563207) (lf 2080563207)) (node (lf 1581121) (lf 8855355995265201438784) (lf 1581121) (lf 1581121)) (node (lf 53332555735073) (lf 1153029265873731592) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293455) (lf 8560036937906308562980) (lf 3293455) (lf 3293455))) (node (node (lf 55528894341157) (lf 8855301933377975222302) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745161) (lf 1130494775330652172) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 7674584203072756809742) (lf 6912794663) (lf 6912794663)) (node (lf 3277139) (lf 9002983976757023670310) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7158066364012550996100) (lf 1008913529518686238) (lf 9002983999846767853648) (lf 7158066364012550996100)) (node (lf 1369155863667130412) (lf 7527082325669036064814) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 123709085556937) (lf 138004682702958) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946257) (lf 7969732112650693017622) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1679501) (lf 1080963973643681827) (lf 1679501) (lf 1679501)) (node (lf 417835) (lf 8855355988668131672116) (lf 417835) (lf 417835)) (node (lf 6510288983) (lf 8707529810309797806088) (lf 6510288983) (lf 6510288983)) (node (lf 2072827) (lf 130854232637472) (lf 2072827) (lf 2072827))) (node (node (lf 963870385950048390) (lf 1135030262339436640) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1663171) (lf 963880277192065096) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 8781695088973470040072) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 7674728330355460833316) (lf 3309863) (lf 3309863))) (node (node (lf 1035927981061849222) (lf 1134993975838097438) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 1130511268139532302) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404873) (lf 8560181040999756775438) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440993) (lf 1098987173078532166) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 94563235029036) (lf 1153049062452035672) (lf 11074183301)) (node (lf 134702591025331) (lf 7896071250339426730030) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309215443) (lf 1130522267014070342) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347177) (lf 8707745990788493377558) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745222791) (lf 1080971125838446656) (lf 11745222791) (lf 11745222791)) (node (lf 4362575917) (lf 8855301946572114755638) (lf 4362575917) (lf 4362575917)) (node (lf 761931) (lf 101164196823048) (lf 761931) (lf 761931)) (node (lf 210014640521278) (lf 1071965570347876384) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1261056276323008520) (lf 6641611579735509680158) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 98530627489893313900199942) (lf 8855446073854818779212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990851) (lf 1107962482066194444) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 9076734923155465437220) (lf 3350935) (lf 3350935))) (node (node (lf 15772000427) (lf 9297942734051098345516) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 138001058545686) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478797) (lf 738671705165398036) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162479) (lf 140753059119208) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13355786375) (lf 900827139535339566) (lf 13355786375) (lf 13355786375)) (node (lf 11437260579116744491030) (lf 1008901980485697582) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 134154513055892) (lf 1130537661385048152) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389566517) (lf 8781713111068560949270) (lf 8389566517) (lf 8389566517))) (node (node (lf 10134659219) (lf 1135017065582231619) (lf 10134659219) (lf 10134659219)) (node (lf 4362592311) (lf 1135007169977630774) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 7969732104954111623176) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 1062977062656868384) (lf 3219847) (lf 3219847))) (node (node (lf 122056462221454) (lf 8264952079822667284510) (lf 122056462221454) (lf 122056462221454)) (node (lf 40136939708425) (lf 1130493675550572552) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 738668406630514702) (lf 16443613413) (lf 16443613413)) (node (lf 3342663) (lf 882806693175001126) (lf 3342663) (lf 3342663))) (node (node (lf 846771849111306380) (lf 8855256905078282829868) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323589) (lf 138005084799008) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091597) (lf 7305793440084505690132) (lf 139104396091597) (lf 139104396091597)) (node (lf 3187075) (lf 1153040265016705092) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 810734798842003486) (lf 8707908146763358076998) (lf 1204357)) (node (lf 1071961176664227982) (lf 963864884029276204) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412361) (lf 1130531060959739942) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449731119) (lf 936831191234117654) (lf 7449731119) (lf 7449731119))) (node (node (lf 1206988890263601156) (lf 1008913530995081268) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9076653869361651826838) (lf 8265006135112823734324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 140754334695542) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928259766) (lf 972868784883023904) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5838921751) (lf 131954482479182) (lf 5838921751) (lf 5838921751)) (node (lf 106115624304824) (lf 1080969471202017344) (lf 106115624304824) (lf 106115624304824)) (node (lf 12986944728738600517664) (lf 8707754990291166740488) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3490073) (lf 9076545771971115532324) (lf 3490073) (lf 3490073))) (node (node (lf 1026919682631049378) (lf 7896107270340352737310) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912455614661) (lf 1130522263121756172) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 8781388847497343172622) (lf 15638257831) (lf 15638257831)) (node (lf 3408215) (lf 1153052357631524902) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 783720904101576748) (lf 8781695128555888640080) (lf 1409392645)) (node (lf 7717953587) (lf 9297969756748374245422) (lf 7717953587) (lf 7717953587)) (node (lf 15101206733) (lf 1130512371275055172) (lf 15101206733) (lf 15101206733)) (node (lf 7584211025) (lf 9076536757075279380502) (lf 7584211025) (lf 7584211025))) (node (node (lf 1171471) (lf 900825483422752832) (lf 1171471) (lf 1171471)) (node (lf 1548467) (lf 1080962874132250676) (lf 1548467) (lf 1548467)) (node (lf 729175) (lf 6051207670890045292552) (lf 729175) (lf 729175)) (node (lf 1711436585663037532) (lf 891820483057057824) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 5972877333) (lf 1135039060579942512) (lf 5972877333) (lf 5972877333)) (node (lf 11953940561512800755778) (lf 8265105225299742343240) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892581) (lf 9076861008551869251592) (lf 1892581) (lf 1892581)) (node (lf 3375413) (lf 7969885242734605287460) (lf 3375413) (lf 3375413))) (node (node (lf 7046750245) (lf 8855446048566051340318) (lf 7046750245) (lf 7046750245)) (node (lf 128107132035209) (lf 1130533258372415502) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992019110461640) (lf 1153040261392826382) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3539297) (lf 1044949475108126800) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1543577607) (lf 1008900885470511148) (lf 1153052360986968152) (lf 1543577607)) (node (lf 134702859493557) (lf 7527172397661583638574) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443449555) (lf 1130537660177088582) (lf 16443449555) (lf 16443449555)) (node (lf 9445818464107210014928) (lf 8560181045397803286550) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 783713206178758790) (lf 918844280247222339) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8389107757) (lf 7896107283534492270646) (lf 8389107757) (lf 8389107757)) (node (lf 680011) (lf 972852292208558088) (lf 680011) (lf 680011)) (node (lf 141304224686273) (lf 972891874627551264) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1212556) (lf 7527055295275178770462) (lf 1212556) (lf 1212556)) (node (lf 127008023060679) (lf 1080981565829988430) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315726437) (lf 7969732107153134878732) (lf 7315726437) (lf 7315726437)) (node (lf 3473729) (lf 8781623046772594769956) (lf 3473729) (lf 3473729))) (node (node (lf 1417261) (lf 7527082324569524437036) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 1130531059885998102) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 936830091722489876) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309935) (lf 140753998643318) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11208417415) (lf 1008901980485607470) (lf 11208417415) (lf 11208417415)) (node (lf 11437512784544503480342) (lf 8855401021365870575662) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 65426915254295) (lf 1130533264412213352) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549861) (lf 1153056754604359702) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161207443) (lf 112163272900684) (lf 14161207443) (lf 14161207443)) (node (lf 4228309039) (lf 8855446061760190873654) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 7674593206973476683784) (lf 6510338079) (lf 6510338079)) (node (lf 3416479) (lf 140753058463776) (lf 3416479) (lf 3416479))) (node (node (lf 4362346527) (lf 7379517371482252951582) (lf 4362346527) (lf 4362346527)) (node (lf 57730333745223) (lf 1130512367248523272) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 891790796242812942) (lf 16443547813) (lf 16443547813)) (node (lf 3375437) (lf 7969876236634862157862) (lf 3375437) (lf 3375437))) (node (node (lf 1062952877763625100) (lf 864785691690139692) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 936861435992506508) (lf 138001058660388) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139104127393965) (lf 7674737328758622568468) (lf 139104127393965) (lf 139104127393965)) (node (lf 3416479) (lf 8781713136357328388164) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 900827138461597726) (lf 8781713137456840015942) (lf 1204359)) (node (lf 7583686701) (lf 8265105209906579554348) (lf 7583686701) (lf 7583686701)) (node (lf 62127843418185) (lf 1130538757541249062) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957436268774) (lf 1071939182068498454) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1155211) (lf 900827140072210486) (lf 1155211) (lf 1155211)) (node (lf 105565532897460) (lf 900818886755680308) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798002144061571270) (lf 6051198663690790535176) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1112522164304265398) (lf 1107976775717404704) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782145171) (lf 1008923975214694486) (lf 118209782145171) (lf 118209782145171)) (node (lf 140750441906360) (lf 9298122889031309770816) (lf 140750441906360) (lf 140750441906360)) (node (lf 123710025179345) (lf 8707800026287440527368) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440927) (lf 972878685588357156) (lf 3440927) (lf 3440927))) (node (node (lf 1368103) (lf 918821190637289502) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 1130537656284774412) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 7969741115451901263886) (lf 16577781959) (lf 16577781959)) (node (lf 3359067) (lf 1062957276547874884) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630814725) (lf 819749701120606252) (lf 9076861048134287851600) (lf 4630814725)) (node (lf 12282388627) (lf 819750794927980590) (lf 12282388627) (lf 12282388627)) (node (lf 16174948553) (lf 1130531062973005892) (lf 16174948553) (lf 16174948553)) (node (lf 7584161873) (lf 882806692101259286) (lf 7584161873) (lf 7584161873))) (node (node (lf 9961448981879698046982) (lf 105558351306816) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564843) (lf 8855446060660679245876) (lf 1564843) (lf 1564843)) (node (lf 729161) (lf 7674521149379438624776) (lf 729161) (lf 729161)) (node (lf 14020088509751603462204) (lf 1062957271447273504) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 2214764553) (lf 7084324430306089467934) (lf 2214764553) (lf 2214764553)) (node (lf 13758963909) (lf 9298167929425630068808) (lf 13758963909) (lf 13758963909)) (node (lf 1876131) (lf 747674506507845644) (lf 1876131) (lf 1876131)) (node (lf 3522869) (lf 9002902910864219226148) (lf 3522869) (lf 3522869))) (node (node (lf 303113) (lf 6715398563727063498796) (lf 303113) (lf 303113)) (node (lf 8560226109437932765320) (lf 140754333843470) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 9076861011850404134926) (lf 7449976939) (lf 7449976939)) (node (lf 3260771) (lf 140751448506448) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2617368583) (lf 1135001675037114412) (lf 1153051262549065832) (lf 2617368583)) (node (lf 103915996881045) (lf 8855337970971087274030) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443400341) (lf 1130531063778312272) (lf 16443400341) (lf 16443400341)) (node (lf 1153054011597586640) (lf 8781587010278994346006) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14026907785) (lf 109964249645128) (lf 14026907785) (lf 14026907785)) (node (lf 16980123837) (lf 918834384776822838) (lf 16980123837) (lf 16980123837)) (node (lf 2056415) (lf 1098953083653980168) (lf 2056415) (lf 2056415)) (node (lf 141304157569216) (lf 1107999865461932064) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1302559) (lf 8855220868584682405918) (lf 1302559) (lf 1302559)) (node (lf 963880284776317062) (lf 1135039055815114830) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693637) (lf 7969930265536739541004) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 8707908128071660404772) (lf 3178821) (lf 3178821))) (node (node (lf 7315234853) (lf 8855247897879028072492) (lf 7315234853) (lf 7315234853)) (node (lf 100344827885064449117683724) (lf 137999715434528) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016382146554406048989228) (lf 1107966880112705556) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3506545) (lf 8707755023276515573828) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1122313) (lf 864790088998453300) (lf 1122313) (lf 1122313)) (node (lf 105015777091735) (lf 9298239972726016966702) (lf 105015777091735) (lf 105015777091735)) (node (lf 103366625961301253300994070) (lf 140754334580840) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 891802890870751264) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 1008918473160097859) (lf 12147925139) (lf 12147925139)) (node (lf 516143) (lf 900825483825446976) (lf 516143) (lf 516143)) (node (lf 778319) (lf 936849886690279432) (lf 778319) (lf 778319)) (node (lf 3383707) (lf 1108016358136594464) (lf 3383707) (lf 3383707))) (node (node (lf 303139) (lf 8264961087021922041886) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 1130533257969762312) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1062927584633028622) (lf 7449944167) (lf 7449944167)) (node (lf 3490125) (lf 8707755006783841157158) (lf 3490125) (lf 3490125))) (node (node (lf 7449468943) (lf 9298023798844391161900) (lf 7449468943) (lf 7449468943)) (node (lf 44535523106831) (lf 1130522264732368932) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007368015970476) (lf 8707800032884510294036) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3539325) (lf 7969930297422576746566) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335435) (lf 107212987547678) (lf 1153056757825585222) (lf 1335435)) (node (lf 532525) (lf 9298167914032467279916) (lf 532525) (lf 532525)) (node (lf 12396716465226540220488) (lf 138002669437008) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 131957436235950) (lf 828752501456273430) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1155205) (lf 963877534855512118) (lf 1155205) (lf 1155205)) (node (lf 516157) (lf 9298059832039456702516) (lf 516157) (lf 516157)) (node (lf 9076798002144061472918) (lf 7305577260705321746440) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852597337) (lf 114361557975072) (lf 7852597337) (lf 7852597337))) (node (node (lf 118209782145159) (lf 1135024762163740739) (lf 118209782145159) (lf 118209782145159)) (node (lf 614467) (lf 918844280381472840) (lf 614467) (lf 614467)) (node (lf 123709958062288) (lf 8781623031379431981064) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309861) (lf 1098979475154960420) (lf 3309861) (lf 3309861))) (node (node (lf 127005875364007) (lf 9298077834343338311710) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013061) (lf 137998239006734) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 972878684111962126) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 972886383511928902) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221568645) (lf 900814488306475052) (lf 1153056758496673872) (lf 13221568645)) (node (lf 11363464594523139899412) (lf 9297978763947629002798) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12470512451469747699730) (lf 1130538759554515012) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 132507192107217) (lf 1044936278686892054) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9961593105864873598982) (lf 963877535526600768) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 2056363) (lf 7527136373262611120182) (lf 2056363) (lf 2056363)) (node (lf 15101272265) (lf 8781325793804024987656) (lf 15101272265) (lf 15101272265)) (node (lf 1153060609606910140) (lf 936857579513495584) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10330573015638220111880) (lf 7895981169550786134046) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 8412634141899923931268) (lf 1135019264605536332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 936825693675978764) (lf 1892515) (lf 1892515)) (node (lf 3506487) (lf 8560226089090658467876) (lf 3506487) (lf 3506487))) (node (node (lf 1400875) (lf 783720898397323308) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 1130534358286712852) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 7674521155976508391444) (lf 15906726059) (lf 15906726059)) (node (lf 3178861) (lf 1108004267937939544) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4765048839) (lf 819750800632234030) (lf 1153052362329145452) (lf 4765048839)) (node (lf 9002857885867424759956) (lf 8265060175009817395246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443285653) (lf 1130538760359821392) (lf 16443285653) (lf 16443285653)) (node (lf 16443662515) (lf 9076770944255903072278) (lf 16443662515) (lf 16443662515))) (node (node (lf 13959807116) (lf 1008916274136809539) (lf 13959807116) (lf 13959807116)) (node (lf 1548461) (lf 9298077847537477845046) (lf 1548461) (lf 1548461)) (node (lf 137453853360330) (lf 828752500516749320) (lf 137453853360330) (lf 137453853360330)) (node (lf 1157563658807279808) (lf 1071975465952673824) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 86441664369572614550798358) (lf 7379508364282998194206) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1646665) (lf 9298240000213807661152) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 1153049057351761932) (lf 15906709733) (lf 15906709733)) (node (lf 3162439) (lf 1153049058962374692) (lf 3162439) (lf 3162439))) (node (node (lf 130303739125925) (lf 7527091331768779194412) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 138002668584992) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 8560027921910960783380) (lf 139104127639757) (lf 139104127639757)) (node (lf 3424633) (lf 8707800059272789360708) (lf 3424633) (lf 3424633)))) (node (node (node (lf 109960357789828) (lf 918833285130903604) (lf 109960357789828) (lf 109960357789828)) (node (lf 100617327796375) (lf 819754093462863924) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038389123694614) (lf 140754334613612) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974903) (lf 1062939679260966944) (lf 974903) (lf 974903))) (node (node (lf 1220741) (lf 1135019267223158860) (lf 1220741) (lf 1220741)) (node (lf 12953575583) (lf 9298059838636526469184) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 7674728314962298044424) (lf 15101321375) (lf 15101321375)) (node (lf 3293453) (lf 7231871364596804927524) (lf 3293453) (lf 3293453))) (node (node (lf 1400995) (lf 7527136360068471586846) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 140754333794312) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 6125057700878335901710) (lf 7449927751) (lf 7449927751)) (node (lf 3178833) (lf 9076734924254977064998) (lf 3178833) (lf 3178833))) (node (node (lf 131403384971431) (lf 8265042159511796252716) (lf 131403384971431) (lf 131403384971431)) (node (lf 100948774286038799349235726) (lf 1130537657895387172) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211023) (lf 8781623037976501747732) (lf 7584211023) (lf 7584211023)) (node (lf 3441023) (lf 9002947965552190685254) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 774706001822973982) (lf 8781623065464292442182) (lf 77978150488493595035746308)) (node (lf 1071961176664260774) (lf 8265060173910305767468) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523156041) (lf 1130512369261789222) (lf 44535523156041) (lf 44535523156041)) (node (lf 61030076637231) (lf 101165136347158) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 13624270987) (lf 963877534721294388) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925158) (lf 7527136372163099492404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 140754334629998) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805995245751) (lf 882796790993436704) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3691241495) (lf 123151745400899) (lf 3691241495) (lf 3691241495)) (node (lf 1441187619047702560) (lf 9298077853035035983936) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332287299617) (lf 7674737322161552801800) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326223) (lf 8707610890496253411364) (lf 3326223) (lf 3326223))) (node (node (lf 55528894275589) (lf 9298023791147809767454) (lf 55528894275589) (lf 55528894275589)) (node (lf 99135754527527676485877828) (lf 138001058463756) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 7969732108252646506510) (lf 16040927463) (lf 16040927463)) (node (lf 3293523) (lf 1153040263003439142) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1089541) (lf 1080950779504255006) (lf 9076770976141740277840) (lf 1089541)) (node (lf 1466419) (lf 7896017207143898185774) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 138005085356148) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211053) (lf 8560027923010472411158) (lf 7584211053) (lf 7584211053))) (node (node (lf 13758734477) (lf 1080963977066709046) (lf 13758734477) (lf 13758734477)) (node (lf 417819) (lf 9298077846437966217268) (lf 417819) (lf 417819)) (node (lf 6510288983) (lf 8781316786604770230280) (lf 6510288983) (lf 6510288983)) (node (lf 2056435) (lf 134152767569952) (lf 2056435) (lf 2056435))) (node (node (lf 963870386419851398) (lf 1135030259721961539) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1728707) (lf 1008916274136858696) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 1153049057083326472) (lf 876645) (lf 876645)) (node (lf 3326247) (lf 7969876235535350530084) (lf 3326247) (lf 3326247))) (node (node (lf 8486322024707295297670) (lf 8265105202209998159902) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 1130512367651176462) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 8707754993589701623822) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473761) (lf 1107994372333289542) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221666949) (lf 107213927071788) (lf 8781713147352444665944) (lf 13221666949)) (node (lf 99517816152213) (lf 8265006131814288850990) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 1130531063107223622) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856721) (lf 9076680872263355498518) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11745353871) (lf 1135012667535679552) (lf 11745353871) (lf 11745353871)) (node (lf 8389140541) (lf 9298023804341949300790) (lf 8389140541) (lf 8389140541)) (node (lf 761883) (lf 882780298318970888) (lf 761883) (lf 761883)) (node (lf 210014103650366) (lf 1098987168514752544) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 253979) (lf 6715398556030482104350) (lf 253979) (lf 253979)) (node (lf 98531217785703672605851654) (lf 9298167931624653324364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 6125057699778824273932) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 1153035864822644772) (lf 3375425) (lf 3375425))) (node (node (lf 11745452171) (lf 6715425585324827770924) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 1130511268676403222) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 747678904554356756) (lf 68726792478765) (lf 68726792478765)) (node (lf 3211631) (lf 1108015263054217324) (lf 3211631) (lf 3211631)))) (node (node (node (lf 10134610055) (lf 95662746656814) (lf 10134610055) (lf 10134610055)) (node (lf 11437512784544503578662) (lf 1080959575597367342) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761367) (lf 1108004263508508699) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 9076861016248450646038) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013707411) (lf 1135017070347386952) (lf 12013707411) (lf 12013707411)) (node (lf 4362592303) (lf 8265105215404137693238) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 8707601867903835865096) (lf 6510338135) (lf 6510338135)) (node (lf 3227907) (lf 1071984262045827104) (lf 3227907) (lf 3227907))) (node (node (lf 122058542669974) (lf 8855247890182446678046) (lf 122058542669974) (lf 122058542669974)) (node (lf 48933703852103) (lf 1130494775062216712) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676933) (lf 747675606019473422) (lf 15906676933) (lf 15906676933)) (node (lf 3424585) (lf 936849888703545382) (lf 3424585) (lf 3424585))) (node (node (lf 1062952877763674276) (lf 9297978762848117375020) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724033677) (lf 138005219033120) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091565) (lf 7674728321559367811092) (lf 139104396091565) (lf 139104396091565)) (node (lf 3219847) (lf 8707908145663846449220) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 864777994370547742) (lf 8781695123058330501190) (lf 1335429)) (node (lf 8781505959233624260750) (lf 1008900880974069804) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434569) (lf 1130533259983028262) (lf 62127843434569) (lf 62127843434569)) (node (lf 110620845065368920025317422) (lf 972859988789952534) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1207006482449645572) (lf 1080962874132160564) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9076653868811560468630) (lf 8855301945472603127860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 7674485120582419595272) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805928128694) (lf 1044926379994693664) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 47832447049751) (lf 138549404860494) (lf 47832447049751) (lf 47832447049751)) (node (lf 1153027620231151800) (lf 1135012667535769664) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944728738600452128) (lf 1153030365385375752) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522841) (lf 882806693040783396) (lf 3522841) (lf 3522841))) (node (node (lf 1026915284114751620) (lf 8265042151815214858270) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 1130531059214909452) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 9002749776382260445198) (lf 16577847527) (lf 16577847527)) (node (lf 3424599) (lf 891820490707484740) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630618117) (lf 878297596391964716) (lf 1153049061915164752) (lf 4630618117)) (node (lf 12282405043) (lf 7084369475098456277038) (lf 12282405043) (lf 12282405043)) (node (lf 16174948557) (lf 1130517868833275972) (lf 16174948557) (lf 16174948557)) (node (lf 62129722695761) (lf 7305658333195195957270) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 25840603750411) (lf 900827140743299136) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548459) (lf 1135006070466002996) (lf 1548459) (lf 1548459)) (node (lf 6510288969) (lf 828744803935240200) (lf 6510288969) (lf 6510288969)) (node (lf 1711436585663037500) (lf 936856480001851424) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2214780937) (lf 6420241643651337650206) (lf 2214780937) (lf 2214780937)) (node (lf 97926681079912863791333380) (lf 8855401035659521736776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 1153051256106614792) (lf 1925349) (lf 1925349)) (node (lf 3391797) (lf 8560181053094384680996) (lf 3391797) (lf 3391797))) (node (node (lf 319497) (lf 9298167906335885885470) (lf 319497) (lf 319497)) (node (lf 128107668906121) (lf 1130534357884059662) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108541542600) (lf 8707908115977032499214) (lf 128108541542600) (lf 128108541542600)) (node (lf 3162467) (lf 1062963873617641552) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2617319431) (lf 1008900880973979692) (lf 8781713156148537688168) (lf 2617319431)) (node (lf 101716973625493) (lf 900815588220796974) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564352149) (lf 1130538759688732742) (lf 14564352149) (lf 14564352149)) (node (lf 1085498367919587536) (lf 7969930271034297679894) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9597722761) (lf 918844288233209928) (lf 9597722761) (lf 9597722761)) (node (lf 12953559221) (lf 8265042165009354391606) (lf 12953559221) (lf 12953559221)) (node (lf 12765570287955020955674) (lf 1044909887320227848) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304224555201) (lf 1044949469739221024) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1540244) (lf 783713201815928862) (lf 1540244) (lf 1540244)) (node (lf 118210990497927) (lf 1135024762163740750) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852597349) (lf 882806691430170636) (lf 7852597349) (lf 7852597349)) (node (lf 3506497) (lf 9002983975657512042532) (lf 3506497) (lf 3506497))) (node (node (lf 3020251173) (lf 810742496161595436) (lf 3020251173) (lf 3020251173)) (node (lf 59928551661581) (lf 1130533258909286422) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429613) (lf 972858889278324756) (lf 68726792429613) (lf 68726792429613)) (node (lf 3342703) (lf 7674737355146901635140) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13355901063) (lf 1008913530592428078) (lf 13355901063) (lf 13355901063)) (node (lf 101717107957927) (lf 9298122879135705120814) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 1130534363923857512) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461493) (lf 747687700647411744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 945853788350218387) (lf 963882476215304259) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4228309023) (lf 9298167919530025418806) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 7969741112153366380552) (lf 6376054863) (lf 6376054863)) (node (lf 3449251) (lf 1071986461069115424) (lf 3449251) (lf 3449251))) (node (node (lf 6509830175) (lf 7527091324072197799966) (lf 6509830175) (lf 6509830175)) (node (lf 48933166964745) (lf 1130517864806744072) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 936826793187606542) (lf 15369543845) (lf 15369543845)) (node (lf 3391821) (lf 8707745999584586399782) (lf 3391821) (lf 3391821))) (node (node (lf 1433647) (lf 7896071249239915102252) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697804) (lf 1130511269615927332) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9298240007368016167116) (lf 7969885233938512265236) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3441021) (lf 9076861041537218084932) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335431) (lf 918821190502998046) (lf 9076861042636729712710) (lf 1335431)) (node (lf 532527) (lf 8855401020266358947884) (lf 532527) (lf 532527)) (node (lf 62128917192781) (lf 140754334040102) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 1107967979624333334) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11610988683) (lf 918834384642531382) (lf 11610988683) (lf 11610988683)) (node (lf 12416630964) (lf 7896107282434980642868) (lf 12416630964) (lf 12416630964)) (node (lf 8191327264458147414166) (lf 6124985639985762959368) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913385) (lf 140748628738080) (lf 7986913385) (lf 7986913385))) (node (node (lf 100615985488007) (lf 1008923970718318659) (lf 100615985488007) (lf 100615985488007)) (node (lf 1597507) (lf 8855446067257749012544) (lf 1597507) (lf 1597507)) (node (lf 141302345490649) (lf 8781587002582412951560) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473695) (lf 1044936279626416164) (lf 3473695) (lf 3473695))) (node (node (lf 3691372583) (lf 7896125284738862252062) (lf 3691372583) (lf 3691372583)) (node (lf 128107668906183) (lf 1130538755796418572) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781927) (lf 1153012773601722382) (lf 16577781927) (lf 16577781927)) (node (lf 3391835) (lf 1071964475802632260) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9463472261) (lf 864785697394393132) (lf 1153051260938453072) (lf 9463472261)) (node (lf 16308953267) (lf 7896026214343152943150) (lf 16308953267) (lf 16308953267)) (node (lf 16175079633) (lf 1130533261996294212) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510992464) (lf 891813891356016662) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9961593097067773902854) (lf 107215269249088) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 2056383) (lf 9298167918430513791028) (lf 2056383) (lf 2056383)) (node (lf 15101272279) (lf 7969669054559328321544) (lf 15101272279) (lf 15101272279)) (node (lf 141304224719085) (lf 1071964470836232224) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5972959253) (lf 7379472335485979164702) (lf 5972959253) (lf 5972959253)) (node (lf 13490495621) (lf 9298239987019668127816) (lf 13490495621) (lf 13490495621)) (node (lf 1925351) (lf 101164465258508) (lf 1925351) (lf 1925351)) (node (lf 3359031) (lf 9076689887159191650340) (lf 3359031) (lf 3359031))) (node (node (lf 860197) (lf 7084333445201925619756) (lf 860197) (lf 860197)) (node (lf 8560262138234951729288) (lf 1130494775867523092) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13355938164705535279146) (lf 1153052356020912142) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3309923) (lf 1044953873154637912) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764852231) (lf 1135001672419401772) (lf 9076870068527682142312) (lf 4764852231)) (node (lf 134702322458773) (lf 9298059828740921819182) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443449541) (lf 1130533262801600592) (lf 16443449541) (lf 16443449541)) (node (lf 7986913395) (lf 9076734915458884042774) (lf 7986913395) (lf 7986913395))) (node (node (lf 9530605704) (lf 963880282359513160) (lf 9530605704) (lf 9530605704)) (node (lf 12685058221) (lf 7896125297933001785398) (lf 12685058221) (lf 12685058221)) (node (lf 1728715) (lf 1107960283042938888) (lf 1728715) (lf 1728715)) (node (lf 141304157438144) (lf 140751447654432) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 18144022421519) (lf 9297942726354516951070) (lf 18144022421519) (lf 18144022421519)) (node (lf 1035937878814244998) (lf 8855446079352376918102) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 8707836057283482812428) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 8781695104366632828964) (lf 3195205) (lf 3195205))) (node (node (lf 7315234829) (lf 9297969755648862617644) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947084) (lf 137999849668640) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091627) (lf 6125057704176870785044) (lf 139104396091627) (lf 139104396091627)) (node (lf 3252619) (lf 1153030369411907652) (lf 3252619) (lf 3252619)))) (node (node (node (lf 598025) (lf 878307492533633076) (lf 598025) (lf 598025)) (node (lf 101717107859607) (lf 7084369478396991160372) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 1130534364192292972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974963) (lf 936838887815544864) (lf 974963) (lf 974963))) (node (node (lf 1220755) (lf 1008918479804039244) (lf 1220755) (lf 1220755)) (node (lf 516127) (lf 7896107289032050409536) (lf 516127) (lf 516127)) (node (lf 6375989279) (lf 972878683709308936) (lf 6375989279) (lf 6375989279)) (node (lf 3178765) (lf 140753461166112) (lf 3178765) (lf 3178765))) (node (node (lf 319523) (lf 8855256897381701435422) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 1130534357481406472) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 1071934784021987342) (lf 7047274567) (lf 7047274567)) (node (lf 3359055) (lf 7969930279830390702118) (lf 3359055) (lf 3359055))) (node (node (lf 61026049810471) (lf 7527172396562072010796) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806735) (lf 1130531060825522212) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298226494919463764140) (lf 9002947938064399990804) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3359103) (lf 8560226107782356140102) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597579) (lf 963857187447791646) (lf 8560262142076933308496) (lf 1597579)) (node (lf 925741) (lf 9298239971626505338924) (lf 925741) (lf 925741)) (node (lf 12396716473473078771788) (lf 138003206307928) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 131407344877742) (lf 7231862349700968775702) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11610988677) (lf 1008906378532012067) (lf 11610988677) (lf 11610988677)) (node (lf 499739) (lf 918833285265195060) (lf 499739) (lf 499739)) (node (lf 9076798001593970114710) (lf 7674512142180183867400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 206716105818200) (lf 118759604551712) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 819742003734659206) (lf 1080987066810892384) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 680003) (lf 8265060189303468556360) (lf 680003) (lf 680003)) (node (lf 140752589668568) (lf 9002983960264349253640) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162407) (lf 1107986674409717796) (lf 3162407) (lf 3162407))) (node (node (lf 819750800901554310) (lf 963857187447881758) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035269) (lf 1130493675953225742) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584161865) (lf 1071957875914293262) (lf 7584161865) (lf 7584161865)) (node (lf 3318163) (lf 1044943977549987910) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 900827139401121836) (lf 8707908156658962727000) (lf 10000375941)) (node (lf 11363716799950764785700) (lf 7379562416274619760686) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1761491) (lf 140750642249755) (lf 1761491) (lf 1761491)) (node (lf 141303419363561) (lf 1062950677196406806) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671480971) (lf 1008911876090257472) (lf 10671480971) (lf 10671480971)) (node (lf 1126004373065187498) (lf 864791189248278582) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 123159866687688) (lf 1153003977105915912) (lf 123159866687688) (lf 123159866687688)) (node (lf 1139548161054703804) (lf 972886377069330464) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1261056276323024916) (lf 8264916051025648255006) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1630279) (lf 8265105227498765598796) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1044912086343483404) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 8707800041680603316260) (lf 3359035) (lf 3359035))) (node (node (lf 3154485291) (lf 7895990184446622285868) (lf 3154485291) (lf 3154485291)) (node (lf 5167996939) (lf 140754333892628) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 7969669061156398088212) (lf 16040943819) (lf 16040943819)) (node (lf 3195245) (lf 140751985377368) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9597689991) (lf 864786790262095907) (lf 9076897092324469669996) (lf 9597689991)) (node (lf 9002857884217955877012) (lf 8855355985369596788782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134154915823812) (lf 140754334384208) (lf 134154915823812) (lf 134154915823812)) (node (lf 16577880275) (lf 8707908120375079010326) (lf 16577880275) (lf 16577880275))) (node (node (lf 13959807112) (lf 1008916280780783688) (lf 13959807112) (lf 13959807112)) (node (lf 16980091053) (lf 963870381587415094) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 7231862342004387381256) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 1098997064119549984) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614550798350) (lf 7527082316872943042590) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 44535120453701) (lf 1130480481410842632) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 9076861010750892507148) (lf 16443580645) (lf 16443580645)) (node (lf 3211591) (lf 9076861023945032040484) (lf 3211591) (lf 3211591))) (node (node (lf 103915460010125) (lf 819749695416352812) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 138004279394336) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091621) (lf 7674593213570546450452) (lf 139104396091621) (lf 139104396091621)) (node (lf 3449251) (lf 1153035866970128452) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006739467) (lf 918841538447507508) (lf 1006739467) (lf 1006739467)) (node (lf 135801968418983) (lf 8264961099116549947444) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748167) (lf 1130537662861443182) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 1071946878649925664) (lf 7986798679) (lf 7986798679))) (node (node (lf 1482901) (lf 1135019264605519939) (lf 1482901) (lf 1482901)) (node (lf 12819292335) (lf 918839882334961728) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 7969876220142187741192) (lf 14967038111) (lf 14967038111)) (node (lf 3162383) (lf 7305658340891777351716) (lf 3162383) (lf 3162383))) (node (node (lf 1466531) (lf 864777995108745246) (lf 1466531) (lf 1466531)) (node (lf 57730333810761) (lf 1130481581190922252) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 828752500919402510) (lf 7449927719) (lf 7449927719)) (node (lf 3211601) (lf 8560262118987189125158) (lf 3211601) (lf 3211601))) (node (node (lf 105015105872015) (lf 8855337969871575646252) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 1130538757407031332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 8707908119275567382548) (lf 7584210991) (lf 7584210991)) (node (lf 3473791) (lf 9076734941847163109446) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p35025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ae26b84d3092947a6169814aa3cf0ae41025119a2321d7a8f2c5af0a621a2a8f1c2f9050a0ab418651e18b1a477e1d391caa3a70c8402191d28503116422d82811e494776125829aa3b709ec09151d984a60a6a8ebc5b50ba946762c58323072e46728eac44309b912162428762a3a70fa419e43e187c213728e8c48d09b93d1e7a38f3e8503155c7a1427f84fe0a0415f51a5a34a3cf28e7c17b034947362c5838f239715842d751198fce44628d2cf13234a47260d78f00a38f020c01251a58b1a44948d28e22a38b16e42f951c383e6183a8e0c2790349186631c85870c3146fe31c90fe9e8f19147a351bd863200ac19851bb83920afa8dcc65b0d1546de2c69124a36b11641988f24a367122c34751b19e8218fc7a351af863616042348348a35b436c3af51ab8e8a1d92242c79f0e491206242848109b946a613d8f44893b0c642ab83308937126c268849ca1fb01c487e51a7887e12628d2c12f1ced468e2c0847106910ace030807c851b1654032835885170a2c159828ca343157c2d7519f8fae1c0a8cec48906b1466e0068009023d4666004812086a70c8c1a9519780d60d5a8cac4fb0a39436603890d8a327121c1a95191873e15842d4518f9b922a4416689c89b930b1c16182c513ad049e6e481391d3d048e0938015024546360bc80410315462e74f8dc9025a381a2fcc4bd0a3917d62fc852f0be9462636585208e531f4c39451878daa148a8c2c56f0325460e0778024a303114c26e517f8cb615ac339517d855645ee27e8168834f0c0418181a6a2f30bfc142517781ca04823bcc76f0fda1de28bac1371bc11a4e35286d68d1f1a3c29c8692a127424c26e517381ee053a3a1c80305521d4c3a1517184d21ff439dc7df0e75112622480f708c545be22e814ea2db1a343458283092d45ae27e851c8883110433041c382fa070c01251698b0e18528b3c2fb0619459600b8548a2c716141a3c31b068d458618d805d0691457e11782bea2bb05ec2c98548a2b7164c03181a2a2b301f402f80dca2af1d743be4be58d2e2f928aacc5b22a71a5c62e514387060da45b6465f8a921a9c32f84dc848b159431d86b70bde09141f491430be145462c385aa8fd705d486881888ddb1fac37687a30a191f763f7869f0ddf1bbc3ee514f858e1aba197c319065d0d0e18d83428ebb1f943ae514da29a3a3c0d48e7aa29b06dc0d88e6ea2972bec0b68990a293081430c514785961aba83cc5870b51091631d85650d6e17c42f786b70c761b541688565014e0fb426d861b216641e485481c10ce6091415f5145863215441ba832ea2871b54168861b216641e485481c10ce609440f251418ce21aea89fc3bd09be0f4a89ec33507d944ee0a382ef020e057289cc14705e602cc0af51378cda19a42a451358cf61b02899c2cd0ba21aca1edc7a90f561d3a1eac3d5098a0f6a898c477225f1e3c38a46e5882217f481c431582f200ec2b6825103210c4e18a82ab06251b8e00386e50dc516fe2df83c4a25b143c895c6c7225341ac3d0470b8fbe1c2a893c5630b5944960bd82770349114622884dca247157c2d551218b2a196c13d8690a23f08dc15f511d845e0a1a88dc01b024144663ab8330a22f039409251098646442288ac43f09b9444e1c79106a22307040f247c58fca1f12887c56f00920cf2886c79f0eb5442e32d8690a21312241c98354a20f162c880510581ce0afa881c32306a944061918356a1fb0c8c87e50f189da13dc5074711a1e21c42840c5fb04151c5e37887168ef742043bd50ff8b72185287ec59906ad43ee2cb81a4a1f305ec0d350f781d6047a87ac0e5023d43ce212851ca1e31fe43d050ef81fa03dc01250ed8a7e19ca875c1c1041543a62ca835b86460d6a873d0d50a1d4396191859906b5438e0bd8599034d43861698310a1bf10941f650dd8eb21bee3eb86fa8f830b5418847778ff21dda39ac7d70f811bce37987348d7b1a9435e50db8fce1d5a86cc5990349435e3e087d70eb11e2e3fc878a8de31bc43bd50d5a0e61e8a3c8c7ab0f211e3e377878ea1a70b4c0a850d18eb61e7c38e50cf85c20542866c2eb05ea28fa865c66505961ac2864c2cf216d431e169830ca18b16e42f850c3a0d61b12860c7310fbe1fba85fc58f0c2942f60e08206a17716242d450b98a5a1a3285bc0ff029d16ce750869d1d3d16c62d8852d0b6542d60c08e70a16714e429f8614a16314b429786148fef13d483d46f58dea1fdc36347d18de21f42857c6c5215b41ac3f450ab89ea17f436050a985a20c32853c28f0572083a852c17d02fe0afa851c4f505d617f484fd09f060d42860e081eaa13f419c363471f8e3e1f943aa509d8d323a7a84dc6990d2e3b6284cc2e52109425e8448306a12b0b1c1628a00a12703b40b3472f8fda1cba848c325064e1372847c22f211b070416b82bea11703c409f5089a0e61d22843c2d703d542161148268a107157c2d4461d8fca1c7a30dc61b0a6e18723a8c6f30ea11ebe2fe84f50cfa1b02370c6e10f5e14aa840c7d30ffd41fe2ff907d89f21b1a83dc5fd0d8d41e617d86d4a0ef03940125075887e118a839c7ed0fd541c63a3906f8ff21c42836c8010e331eac38c506b8ff21fda834c2cf0619419e3fb87f90e8d02ae055906585ba0542289c41109d2143a1e0c3c107d5144628984c10a21) (ReplayFast.packedGroup 6 0xd2a38dc7530e351c3e3a9870e8f0f1eac3c347758f561ea23b5c7ab0ee91d163d5876a8e1b1eac38646eb8e8a1baa383c7450e0d1d063cf87408dd31e7c37447638f3e1d8a382c79f0e091bf63cf86fc8ee71f4c3b947698fa61da23b3c7df0ecd1cc63ef87308b6f1fb42db47858fda1e12154c7ed05511dbe3f6876e8f131fe43c447378ff21cda373c7cb0dcd1e063eb87808df31f9c37c46df8fca1b7a2dbc7bb0b6d14ae3dc852a8f371edc29547998f6a14aa3cbc7b30a55133e3ce84ce8f2b1e6426747898f2a133a3c3c79b099d1e163cb84ce887b1e2421e47418f0e10f2373c78508790aa63a082a8800f1b9c00346df8dbe001a374c6e9000d1bae3758006a273161402e83f5068d449e2c88352a233015c8ff510f896e4652146c323051944261919196834f05ec0d350f782f24612871c17b22b511063538440a15301748b145bf864a16fa795c4f722713c4e17d90a89e0301bc8844e238b1a449a330c6a70cc1072e0be81ca834705ec0d141a182f606821e2c3250789064e0bc8192832305e40c8418d82f206320c7c179031d067e0bd819e8d771a9435d46b98d4a1ae21acc32306b1062e0bc818a8d7f1a9435f433d86420cf2141c06d0505361603691b697e701c487143e78642443a1abc3e70679069615c82b5050d009e0138f2b034a0174780817b00ae36141ab8e2300c22fcc7898277033e031c0ff81fb21ee0afc7a2c297059e0a6279dc17b0246031c0cf4355887e1252013c3571c46018419180271e760e6424483549e8702fc01241ed82aa02f2013ce23004e1a6c34e8f131e8a3d0c249912083d307a415781ec9e7b01941ad4f2580ca376e2c89100834b009c7958e23034a0db41b18f3b1e4a115c7a18697240e3c4a0d2c357004e3c4c0d28f3b0d3648520d2c0271e7a3d140d281b11e0106967118f132422376c01386971e86115c7928033242e3cac18d911903493cf67898f3d1c47388c902920906ae009c78992131e8a1a5c34d8f4308b63cea847c56723a5080617f908e83fb018c0bd915b0b2607f4100920e9e830c2c8ee41a586ae484c7a2806302f6009c795857706360d248d184671c4609dc0d2819f0b2647447a05217804e153c2a88f4308ae3c9290acf452412484e03187ce8e4f1d14393521186ae009c030845b1e861a5c7a2827b0916445a907c1a5241b09bc15f5209a4123c02905c58f0d1548260d88026a40f3cf47a25201807a0e9415951d183de048c0aa80c71b0a47fc1fc912d8ec2467c05e50fb89d644b2141c17b050643ea8e5c17b04f2165c0d047cf82f61f3a8c9c59523250cc618c85510661470603890e4a36b0c6419851b382f646ca86cc17b04f243628d9c27721b1338e035835a86af0d5c6714f3d84f646ca3e7c59723811cfe2cb868a86af06ec013cf3d0e7e162c191802706ba1f3c1ab8ce28f9f06bc3e7448f891e47428d8c7270a561d143dc519d80de467279fc44f09b91f3e79e873f0b160c8c013835d0f9e3c023e3c60f0f6314ac3e387e70f6139de2c5832306af01941ab47cf80e20d5a39fc73f00963cac18d8f3d1cee338c030806300be388c7808d8502ee16143e785870b123d047a281f907f211c413191b48f9f39dc6718f3d004e3cac1ae85af0aba3cfc2d8873f00be36140318f0100c2388c02591b10f9307c42c2817706360fe48e487c90f9e1f5c3a287610e461c1c1a58199021e02f28e4c3f90b6a189c3074e779e7a472473b8f2a8f7f1f9c3df51b5833212141a5473f8e7e3caa7a3c03d00f91bfe3f286fe9a971f5c3e4473f8636009c1ae8f3d236a16c43ab807d0c42376c01e80371e4a352c39f85730b1a161c2c48f011e823d140bb81f300ba19f40cc87210fce1efc7a3875b83ae15541e791d68e7f009c1ae8f3d0b6218842d7854b0aba3cfc0eb83cf0e7e1d6c3cf87c30baa16d48d851b59e7a338c8da91c98b1a47228dacce31cef3cf4013835d06ca472c7924757807201f239fc5611e4a152c01983328127075c04947038ff21cfc1544281888603ba013c02705020194671807123910a060138f3d1e5646d40318f0100be0184711804b1cee0a040988f3a8503361473b8e2302ae07c42c28177075e04a46ed8281033209841318f450b1216bc298868c85030c6c39087230fce1f5c3ab8703016a000c14051b5804e46d478081af19c546d603480de85030a048da51ff8afa0fe41a351f585fa058a8d2c65b0d19009e8d28ce31e7a009c8d5c3230b160e6c1ab51a982f64362013cf2b234a338c79e8f13240e388c8db8f01004e0ebc1d38f3b1e4a161402e831b1cee04dc6ed80e523520d243af87e70eae46ac6a5802f093a48047a151ab80ba033c6c281f123560a648ff811e804f481c71191b71e0216c403e80371a9600e401e8f25004e00342c2805d063648241a4875f0ec61f9c3cf86f90e4a47d4130829705320b3c0a551f58b0a01740bb819903e608447a091f501254826233812504f619ec7a25207a40e0ebc79d81311ced481e03e8039240b376c0948e76a353119c23491a90249480e2af863f22a1480612990d3053547fe09291fd89fe0bf40b451fb8b12442a8d5c58502ee098413d81991e8a1c9c8d591aea3f300e401b814ca3ef01f401c814ca3eb0f3c31c8f3ea3e745dc09291f1860245ea8f7c0b9233e1d828f6c5890b55)) (q (ReplayFast.packedGroup 6 0xf2c05c87010dfe1be43be8091043e107213ac28d06ba009c13a8e6f1dfe48542838399073601946b08f050c6a10843be86ff1df61a6c34e8e1b1e1a3c2c029815706b202f40fa8f0884eb0a342c183af07363cb48ff828d0b060ebc1cd8f1103e23cb473a802724620e9c03084ad026e376401c82750ff245dc0728915123229ac1818b4aa32f1554211877f21b60cb25a5d1c704091f4e85891508b070a342c19217073206c47a445838b0645340d881311c4d160e91f921700aa009c146835d0fa6453428381b103e2160c091829905fa05a427e84ad1695160e013826104f63d6c2c1869903323d647ae87230f0210848cb824523a11f2e0aa87cb033146fe2c391be9e67055c05e4f239e66364259fce8323f63a0213ac0271e4635241e591770ff2445c13a827b02d23cdc26983ed0cf62cfa3e9c0650fa545161e49144a42b3bfc1cc8f029e7348541cc8f38a42b3cb41c88f268fa70fdc3e9835b0d3616542c88f60a42315742d552058f02108a8ffc4a11cea497471051e5855e05428e4c06122ed455e1fb835b0b223d32896c2fb061d44862c8835a9e730e947914e1b9c363c0c34d869d1e1a44847854f3386b2363a6b0c3f706b6164478447d387ee0d6c2c88f56851b3ce41464783a2ae107207cc0f901dd107e01791c886b3196c905428d851a4854013841f24561e0c6c183590fce35f42c28d6300b2009c6b28f33069204a409887611ac2361c3c084590fa636042d886210c72108c1e48d8a9e67161c23891e51b210d663c1841f2456360c6be92151ac60a3485487610f023594013813106b2361a3c1c28d242a009c79983f5225a1e0c70d512d9e66009c90a828d083e44b401383f50f0544b689c87610f020fd490883598b6212fc31083589e67009c20f922b1e66107c9159215051a1e0c71047d78fae26340838acc8faf0434084896c8f072c940868109159649444c5441f883e35f4383c1b11b11107e0139215051a48bc9298053242e45341fa81570262107c78287d71e05107e1fa805322590d662818420851b009c383828d1afa018c1ac8f4724310a3690a87071ac61e0c0138059051a48ac6c192190b0a158491183c70f7612fc2d891df1b22140c310858708e21f9c1a59157083d0a369028d8923fe0a3422b8d910d2e363a383c7071e73018c03e803701b91f26155828e8e0f1f249178783242a009c25f85030e0e0d7c79c80dd2492490c77e524981ba009c92f924923be423c2c38e7d0f6639fa92fc58500ae009c91ec3f502ae07c405e919f0ec21c8c1a5810d0331488e01e91d38ac20cf279cc05707ea16c4310923d1c3600f42b091df0b0a0cf43dd8587078e38b4715841f03f21df430e875d03321a141a547078f061f2490a922f004e388477f8e7503e21c1c799cf3322b63ce2383c15700a616c431084bf0a06009c38381291bb2116479183c91e62191479c51b78c661c1a8b6c45902991f269178027242a1e0c91187c922d91f7e26985208f9346dc22c81290f911e0e01387df0f06474c6c3922b06ce360a3efc7df245300f48b1c06300f91eee2c485ae8f07009c90a922f0f761f7c01e8561067a0f1c914916301ba423c92f83671e063d2c3d987831e99497e0ab8053004e3bfc9188f3103e218cc3838f330f07161c2d74707817a107c3838782a4bb04c4796525b82c60c04181819ea4b30b4c0a7525780661272896d13903e244b2908c3f51c0a389470d8507242244e292ace2508d238b2929ce1b0362389a928c30102c5493e2c491e4a49b0aac0a7524b8c7e16a2924ce7306be39d2923ca63021e28d2922c5892371490e2b08037014a0cf2920c17b0b26473c012823501dd48fe78b81b11df548f6710835f1c3d48ee8d68348a4730fb491bc4d30a393ca63c087588fbf1f7c03287b91e523c9c1ba8f48a46b0cf42b58462a46713f40b252319e5a141c73a4f3387ee0fd4799522f80ca440a916cf1f0d363c5a915c0650f7148a671283671c41489e1e18088a44b2fc426e52239c4e0da471050a785fe429a910ce2702ae39ea90fce1b02ae39ba90ece1d02ae39c290dc32f0a4a0d1a90ccd8306be360290bcf2f03623bfa90ad1f9056546de8db8f2f06ea3c8a794c37f06e63ca2908c5b10ec2481e3109206a41f477485452098aee0d1a903c781084148166c483691b0547fe6c483751b0147ce2bb8635068e47768ab8420a3a7361c1bf8d88a3a318d43168f56a3930f2c8a251b786d20d7c79451a38ace0cf23ebc5770c6a1f5a8cbc6350c663d528c2c2ff050d45b673d83691ce9458e73c83671ce9456e31f85b0a2830bec863513f812a009283cd0b120f144d6859920a9e771b441894ddd8a2e13723fcc0e523e51fb616c81508fcf0fd41f98d8c8f771eec79683691e911f962c981a28fbf1f7c796835f1e4d1f7e1b983671e451f5e1a387610f0210843e9c503097d1f2e13081228f9337741b48dd88f770dfc1b38f2e86b316641ac47b98b160d623dbc59722d91ed60368f3a8f6701543e447ab8afa4722122c5b9048916ce2d98ea686af0c841ab475b8c4e1d6a3d4c31b23451e7e35291408f3b13c489a4753881244fa0acc14702b1057e0a3815e831305d40c4432d86320cb2199c319066505860a3816082bb051c0ae415b828e056a0ccc17703310d2618d8348868b0c6c1a2434b8636) (q (ReplayFast.packedGroup 6 0xb5c8504efd9aca023670d8f5f007602348248ef102620acc7334e278076018c6c749158ac6063a046ce1b1ebe00ec824835d122a389c81a80d301aa0eb46da8d5f20a601fc0468e2b831e1f9e2b687e6811b3fbc6af802f1c363d7c01d81cd1c5606442b6905f093a02343ac4e2b9c363d7c16b8fc7049e052a713d017122a01e470d8f5f007631ec20283b11b1e158c7c58191031e0b5c7e389151fde0d7470d8f5f062a093c82f8e030aae00cc8da87550eba44e46da8e25819e052a48ac3a720a6386c7af89152091387e1fa91f29c373714733904902623bc26ebc4d10a39023637d808c9b8b06dc0d490531f1636147e341df83be062a6c9c5872495364601d81e89b1f16342b18d8da39e068c0c88201031d36262b781909b0f13fc8d34d8385a20c3415a81ea9b0315bc0c74d7f8076062a6b2c0652355358e16c814e967f2cfc8244b4b806a46d259fc1ad1ebe24567e383150fcf1a7482f47e585521ce413447078406164c87c428d81ca3d0c8bb41ed84061f9205bc1ed167e358c05b8d870262359205bc027051a02dc0f687071b062cfc6b18b9f00c60d741d78d890aee35fc9098d9108e2359492d86971b1e364c12681fd0fce24540b7899e967f07b405b80631afe09dc88b8d80922b36343f3862923ba0d0a3e5c46b1c391eae01783cb088119fe28687850f45110620e877f0efa436c3ae921a8663015c88c81f523dd09d62cb81a2848b08dc22040bd8392152205dc0bd000a02ea0f6c0b700c60a341ae80270f960fd402b8245242607b45ea8e830b020d1c3b08d4b04ea0ebc2c68d851cf2068c702869903de04b47408e851b8a157c7a085ab03fa191473f87ab1cf909d61fa805706ba484c7418581068e1d7c86d8e7b04ea1a5c73c8e81074a39cc2a8845b236a00cc6e241ed816e091490987cb00ae009c1fa828d06ba07b41d78d8506621d841a383450cfe49542358f508663018c2c681a303de36148cf87811c3602f42838b4b084107b601380b7048a484c3e5805707ea018c146835d167e0e940f6859321c6473c0f7827706620d1c1a285770cfe3d6a198c05707ea1d7c3b090db233e245405c8e271c3e000c19841ed804e015c1fa8dd71ec244640fa8761233e07b448a8e2c9baf015c1fa8581068e1d848cf81ed24b6375c71581f5017a389c0b791f283db09dc0cf812303de07b259fc027048a1f2c02b83f5016e0a341ae8b3f1e9215dc1a38761233e386c0f781f521c63d3270dc915017a38940aa827702452cfe01380b7048a484c3e5805707ea0a341ae850723e62fdc7ad8b3f0d3207f47ac824d1eb9375e0ab8471133d091673880270f960fd405b8063051a0d7412283af0b1a0e9c0d181ef1dfa0a0c6eb91bf1c363c9c7128f4b122a0f2431986ff0efa107270dc05707ea141c7878f19243a0f248db4dd783de009c78a83f50a0e386c6eb855d0ec2481c2d54efd851a0d743e58245075e0e9c013805707ea3bf48df8eff1e4e3d447a58581079218cc3c183469dff46fc2838f1f1e1e3c648d783c90c6648143b04efd851a1f2c12283af004e015c1fa8f1506ba141c78f8f1b235e18b48ee4e1b87ea141c6eb8761233e1e0448a84211c5618947144dd780ae44641a2846b1c55091678b828d016e018c3e58dd7074a009c02b83f506ba15dc1a387610f023bf431a841d1e3e3c3c79083c90d2e3c6478e82451c353bf61fa80570aee0d1c3b0919f0b2e0a0c0d181ef243a02f270dc3f500ae15dc1a38761233e47cc78d81f502de02f26ebcf15245a0a0c0988e1c9b1746b488c4b3f87ea3d5c8e891dd223129ae29b85ee849b0934185829a8f9729ac1468f390f962cfc05b8f1124263cdc34b8f35065216741d88e7508b637646c081291c41360613b8d619e8a053a041c08303952cfe0138635016e018c146835d073216648ab8e791e2a46cc9098e252352068c7a8827303de1a5c48a8f4f1ea61bfc3be841d078e0f247a582450aca1adc10581c9038217da535c0b7167e1c1c7978f111cea36145354b3f816e1c1c788869b24263cda535c1311c4124560298f328f971f2c79783af1e591f2e1cc839b1e9109d613a8e7a8e0f02dc03190e484eb39c434d92131d0502de05b8d7d051a09d46c383af0e0d149617e831084eb009c146835d016e35f413a8d830a4a3594283920f0fce1f2c6c483a71b0246fc6c583c9232d1f2e34d869d1e45149631a86330c5a36246c591bf1b1909d61cd8706816f09d402b802707ea0a341ae87cb1cde02dc78283af074e3c0c77e8507122a10843bf877d21b61d741a391190a4a3c248df832d07923c1a48ac0270c6618b478391bf1e1102de737805707ea0d742bb8635068e1d7c3b090db233e1e0421085071e060e9477e8551236a000c01980b71bae05548e4921e8f97009c13a805707ea0a341ae858522721d843b2919f0e4e24541d783a703e202f43e58a6b167e39e40ab8e24967f015c89c87650e4e16140f8819904c20fd43b0919f0f9602f405c80030f021d7c86d849d169610842838b3f1c092d2e319862d169635848df81571cf92cfe1318b3e9ac346fc7144b4b9cfe055c7154a6b9ce6055c70f4915851a0d7413a802722721d943938761233e161402b83f503e202f43e581b124411f2e3e580bc8ff3155403f802f03ae024486e832e8b0707c402a807f005e) (ReplayFast.packedGroup 6 0x498e7ae8476a4c31e8492fd06b24bb13ac81a525b95ee13cc835925585ee4852928c42d0a39490e04f9242a49741ac83dc4f705ee41ea924c5ff0d8d490e04b8024a47b134c1f752318f0e1fca84cc681213148b627c9034a4573cd41e85221877a0f4290fc22923ff0b2c8ff521d83360314102521b81aa07aa90cc6cb086e148a90bd0730d61485633d86c4a41f1fa4865520789ee02cc0b052058ad206428ffc2410e621fbc35851fb85a240228f9c43f092d47be05190cea3a3065c13351c78146052a8dfc437203546de33d867d159946be1de83fea35b48dc1f751978bfe17f452751578fe61dd42844f4f85ba3d3a89cc5e9224b029c0f551138e2e0ffa87cc2d520113f1e1818fc6a1cb0bdc36290e3a0da057a86ec59506a543263bd83faa0ef13d41de8feea0d31834363505f8cf642ba82dc7fb20a741cc865501b83a20b447a74fef8d8e1dec1ff41d1a192074278fc69f19031bbc3fe4c67a266287e856903483a33c7c216843303a21b3c16a86bb0d7a15942f9853f0a6e16ec2dc9009143e2b8c56886a50d1a3e2c1a98ae90cf6319a50fc1d10d9e3e2c78f81d105aa1b3c35d86bd0aca10b42f985370a7e1a3417890090b7210cc1a98a1f14da285c5a68ab10c1a06fc27a82c9045219f46404a1f9e3e074416a86cf0d761af42b2842d0be614dc29f868d05e240242dc85bb0cc61a9421984f10d0a287c396901b18ce2a6c4ff8a5520a60b2411481bf190332043a186c898cf3fbc633501b94222ab41648229048203c40a74fef8c1a0d0480d4a1f8d0a13c478f81d105aa1b3c35d86bd0aca10b42f985370a7e1a341789009086616ec352906b0d92414c50f8c679fde299a50fc68509e20bc483586c90c1a284455681bf059208a4254870318ce145450f50539652183452a500985f60c427f7c341143e145425490089ea30bec1054a1f8a3e113426e41d19e3e10b450f8f5115b62cec5528b4909ea0742263c0f124b1074617882c90452199481a87fb0e5e41cc11f86b10d5e131c0e882a89ea33c7c7f78f5115e22ae411484f505e20b4c0a880d1206a1ff433e873b04d2040491981071361412634286c49ea3287c7f785d109c60ef420282d31ea2054281ac2f10cfa1b1280bc4d108bd3fbe78f8ae3143e2d54556822905a6053c07884e3059244cc3f786650e6209027c5c4fb1f153f1e063917a9f1712dc28f4a1f9e3e10b450489e51422287c4ea84e309ea0bc433e90af21953d8637787ee9e3f0be478f851b21c13d7e01d807c9e3f0be478f90c69ebb1e444004f1f886610b47ac86cf080a0c2c78f8f4f096a2c8459489ff166e054427185d1077a3d460458f5122653cd63b587f29e4715b40c64f1f9eb20c2c7a78433085a3cd47ac830b0d9e3ce42fa815101aa46347ae8f1f1e463d7c2d18b369ebf17440dd8d1a9ebb34640da8f489eb30be48704f57878a13727a8c7f10ee60f5a7a7c0a302a13d160f281c50bdd3d0e231845f1e83011c8d14f3985f20a448344f37808a062a79ac4330b613cce17b81610d8a3c9e080867505113c8e2d18b209e3f168c4ff4e2f8ac60632027c06f22050136026804f00a238ba78ec5631e3700ec0c74f17873648aa787c06720ed34b61ae8d2c9e17190c30a4ddb80d6376a784c6410b593bf62b7839d06ad07b603481ec9de301040c74c7b808a31ea733c4ff02d138ae2b780491b19386e03691249c0701142b6825703211246248835a8b7f02142df4dc583960afa241c48308fe13726dac561073e0d5a6afc0491b1d0d5e02183569a5b156c8da4c7b8ac61cae12781908e4b01c4889470780de441a2c1c55b065d08961178288817715841d185ae811b08942c19053011a34b40d781b51f163f1c7af8d85008a02ec7334705875216c21cbc58b072e16ba36fc58d0b5d160e04681bb1a5909262cc81a2844b02346968225036a3d7a112c08d1a5a3f1c11281af1f1508960468d2d0376414c2b18d850322399c12780bb8256380a046cc7b011a3f1c11280370b060ebc82981b703623d7c7c581df03fa02ea0efc24903bd02ee04685830732405c1ae8225075e414c0678db500ae15dc1d5903507ea0d1c3b0919f1c3e3bc482d81f502de02ea2c1c225006e01f4159804b00ca018c02f80d51cce405c7c58db5206a3bc42c2923c844b1c1c7338d5f011a3f1c2c190350756034c6da8ef100fe014c0ab86df0012019403190171f1607c42c280b50e0a06a40d887250e563d7c82981990ac616c4130818f0c420a640e6830504491b7e2c19035011a0eac77887071cce1d5c70d4583880a02342c1803d074a45622c1cd5f0e0e399c7f78319005e0f2c6e28e2b1b6a01fc02986df00ca018c80b8f8b06be0fd42c146df8e0e399c6af875700fa380c01d80e31ebe05d40e986df0dee0242715c7071cce017c3ab8ef11c3704a47014dc5811a0d741cc83af202e414c02d8635036211047c583f307ea018c82d81ed1b691c1e6af8fc7011a01849008fef1b8a0d741cc83ab075e405c81a90530796107c31a87590f0206c420e8f8b07e60fd413b905b0e0e36d26e2c2b3007637147af4b3f875e00ec15947e78ada0642046cc7b2092386c7af803b011a019477e9053167e3e2c8d487e70b32068c1008e2a8fcf3bf48298e1b1ebe00ec82487e703212cfe77e8b3f20a53c1629691009dff)))) (q (q (ReplayFast.packedGroup 6 0x2943eb41db88b20fb20e7c1cf03a2131c7a789e902de4a7417b84f903b616dc57e84e31f161f8c57b41db898e074427c82f71e9e27a40b7929d03b610dc3658afd09c644cc3f4906b0d8a19ec8878af683b7131c0e884f905ee073c7a789e9229622ac17090cf0d7e022c84790b715ea0ef420581db0fee17f426187fd0ffe1e3c378845f07fe10fc0ab905f15ed42de0e884c702de4a747a789e9229622ac8678095039e0b8435f92910d4a0f1c28b8f3f1e4716ec1e248ab85ee2bf427191330fd241ac3fb8af48b6f0b8435d41cf839e08b616c90b683b70ef426381d102de4a74365914b0816173494741cf83a23d3c4f48a850592198c263816f253a076c0528af3252e073c57e927f221e496c3f441cfa52e074426381db014a2bcc5428f4f02de4a747918663115622b44f4929101e249bc365914b15ea173427c82c9077a41ec20585fd0ff61ffc013872f0de21f440e78183030a09041fd83ff0c6e16dc116822b00ae15dc058926ca52f07442638f4f02de4a744f48437043e452a0edc1d1150a3d3c4f482c90cc6131c0b7929d219e2bf43eb81db252d1f5e57a84f701ba443c0568af70212495417b87d6a53b05b457c420d8ada064a104c20d056a082294dc4df22ae44ca94cc5e507d549562799254a52f1abc93f85cb15e610ac57d41a5834a081a267c751099d4a5628e851f086e1b52949c0a5219d4a46170814ea51f0f5c11fd24b0ed9076e0c08665059a1fbc3f887310e52234411f80f1054a053404581db0ba20294579528d814a0532945c5fb032a0bec10341a18b2e0682943c4e1219549e622380eea32f0b5435e50b385aa1b3c188507f830208f23f2c4f905ee1a143f2507d80d2067a831c5a120b14146332869e9ccb397c0ab8dae9b270bdc83e4d318c421b4a50fc2f320fd23461648181048507462638f4f03a205bc169927921a623442e19269143e27dc2e48a011a531b3c35e4a1f85a6172c2e68a1f0d9e2c8a468c2d31e9e131c0e8816f24f2053c86984f905ee18849348d310d9e17d446884a10a3639946c986c70ffa1bbc2d086a10d4619f46948f39043e280433289ca9b2718b431085f51b25399631087e920d61b1c3168d938c5616c48154d2995a6276c56482cd179f138c35948d1a4d23d3c0e88621098e05bc93c82d321a6053c69886cf0bea00fc9438131027612b446891970c3639941598d2891a31b3c169814f21a613e417b862105f60c3446886c710021c640b080ad251642cc8588d93179e08140e486150b1e023434c869b20a2094c3394bcfa0c62f3c0fe8cbaa5173994831820c91a302540a7803f0bf617f446888d5164a45cc85b910f004a499c94552878c424a1c823862b0b6240fa945c0d104194a1e31090b11b26168481f4d318c4240248cb861b20ba17d435d926f01aa34c422d813b209949e610f89fca4cf066c14b50c18cca47fa831c27700da43d282fc4ad203719ec23b4b338d3e320436247e5821e1b243ebd06d02c107467a784c70fca0b4c0a787d70d9e1aec937843703a11f5e93487d713fe406c5908b370ba2138c59b82cd05ee13e435987e920d61b1433d8a79a21e2cba3ebc2d3029e1b4421b83110a46148417c84fb02461a3c3eb80ff08b629e4566c67d1cd929e65698acd14f219ec33290628fcb05bc59989fd05a649a458f84f90fca2cd416685d109c61acc3f487ef0fe241ac3988729206a2b3c79c905f15311f9616982f7028e1b3435d900906260c440a78a5304a60be40df8a99159e0b2433e810704521f9282fc6650302090c11f80f1054a052c7b1c08b03b5319e0569080943f170c2e585cd0d7a0294591495d80da067a0c6c56903191bce860823e898f4a2c4c8905f12f6131c3798f3b131d1bce7a7893724ce264c166905f12f6138493c898905a6174418682f909d61acc50f896c898f4a2c4c88f4f126e499c4c982cd20be25ec263896d05224a1c947895d0e6219943f786b124fe13844c4898f0856434c16986d10a4646340a7845b1ec5131e82f897b251626449468f4f126e499c4c982cd0cfa131c4ae82cf0de61b444c784e124f213ac63389888de74024108894a898f131c33282290de54a3e1668291250e2574263866504854a3625984ad131e26343688f8aa5173d3c10f8936a51303c40a55287852206044ae52858cca451a933d05f12f63d3c49b82d524ce0b2485b895ca4cf49e493352838ada15a435f5279a0be25ec934c0a521a5499e82f898924d21fec93c898f12f61b3c16a926712da0bc433e831105f6252c361860d131549e693487a320be25ec16a8f4f219e42dc0a7803f09be0b5427592791296402436689910966105c284527992ba0b5449b81ef24f21af435d856508b6064c25981811ea549e64a586cd042a2642934cf4f126e4a0482f897b0ede49a436786cd131e264426f85cd082e49e2934d05f12f60b5435d905f12f60b5493452818116433a934c6630e5e417c4bd8313029e03c4129895d048208a4934527f8ba2138c35a527d85c21af293dc4e32265073e15281cf047d49e61eb83bd131549de1508240a4eb0ef41eb527389f61482938c565238949be22d8522a0bf3d3c10e89368fc7417c89946f384821a7c37987e2a4db1ba43cd45db8bc6176c2a4521589e24852935c2eb0d8949a64b6926785f20c42932c665243d) (ReplayFast.packedGroup 6 0x4f6617e87c082b30bbc39b906f04ca05640ca80ad040945c6178868522e24122876c56521d94f5e11a82bea7ab17ec3ce53d380824f462b18190a79f41bc96c53cda0de41ac79382b918cd4f2e2af85ab0a7219ca99ac42726694f26172830698cf0bdc633426984521fec3fe872f0e761bbc1208269025a1a7a9e3c52d0ce54f1682d922ca78701246c453c18abe19ca9dfc0410fcd4ef6193832108bd2b9e33e8ae6a7770bec3e053b985d61fda9dbc4f905ee05729dac2db0ce21afa96cc2f725b14ece49185fd1211160e1ae8582a7630c1c8388bf2a75f17445a24477898611da04dc1c70136489a9d6c5fb275702b410453a9866a11829d3c06d04114e960be817b040d438e6c982f709f2438a9d1d2cf13c546ee35491baa2f307ec8bc53a1887e12e419a845ea73f15742d5939d8a6e17c208bc117022200929cdd39900da08129ccc20b040a4e5e2c991cea72b333c66181ad19814dde9bb85b6a7273ca420d5391887e119423184b9211d3d767ae8472a71f1c54385813e91e723cc47b8024a71b42b49ae4f2789f20bdc837906b1e4d4e2e33a849ea71301bc092538781e24a429c2c8010d914e0e2f286bea703200438c92f8a6ff019c08f533b85da41ac39b933b0e054df62668476a6f70f242c1537989b211829bbc253252144c627991308d7b1b6c35e53758b4a193a7f7c4f51fdd4dce16b81e904ae054a0f1c1e302a54dc629d85410c290c3e17e830ea6df1b342f3927ca6db06ec0d78f688287050c38a533f85ee13e499f8d92a6d717f477b53279c364c9c0b14ae78cf62b9a9b4c3631a0d050e3858142a6cf06a4660536582ce019c0b453638fd241ac824536180c2047a9afc5890d194d7617a92148d23162434885310b554d6e3068b50848f091c15f535980c204929abc73b04d54d560318274a6a7018c8e7535189e249229a7c10704d12fce27c913a834306845f9819f00da126a9a6c11902c94d2e16386b0a693132c362534783820b6c2f386bf04a2079a99dd33b0d854d1627a86c4a68717a40f4506989ea41a29a0d31b10054cfe836815c9e4f4c04793815ca67b067485e4c679b26319c96c41c58d52071415f533b854a07dc133508da0e61aca065c2312119032606580c8a53b0cd494e50d7a1ae175299cc0f501f6009299bc2e925a24be299ac33507e14cce94f81668cc30ae415780bc81930324012423384661982426c84d10a21522386c70d0e9d247e48f89230a914cc62e58a06a65f08c40125317866a4c5c22f532da5be097a05ed0a5017a0afa995c04112294ca603487cea64f01a48e7532586420c8c1d84d739ae635ec34d8d70a6474b4489d4f3d87763cf41d8532180c6067a98fc33507d54c7612781e8a6371d44183531985d2057a892c2dd22494c5e26b83ea979f17245e753159b02063c01d83baa62707040f353118c22184c2a447ab86be1eaa84bc2c7212d492617a92488cdf1024337415b89e6056a872c4f921c91d0618f87408dcf0c7c373443d863e10f2980c4f92601412617890488b0700d42c144918b22124293fc2cd24fd077e02081dea3270c8c8c947a980b61ea2987c2fd22f54c361fc86270afa07d42da860e84db15a41364d8180923602694c2d51a51488e1d39222a1ef012487b530b85ee41bc83584f92602057433a810109314c2626f84170a1d4c1e0a78151010243ba982c0fd02a54c0e0fa8d92a6030bdc362504989e2412297fc4eb0a194bf63d0850ca38f0b5c8e35131a262057297dc2ab03cd4be6279810902b91f0636687c0a5ef13f43688520a5eb1434979d1290d894bc626184c105d619ec93186c4a5df05a40e745ed8bda1af2976c46f0f0909b602081e3032509ae13682a104d54bae1d38e76a5d3018488b52e78a361b4a972c3e50bdd4b8e03380cca2cb00648b2438d871a4b82873d0e70d654b861f283e6a5bf010496f46f98aba1be296fc56903c6063a96ec1f907f2491e923894ea5b70ebc24a52d989f2057a96bcf29065d4b5603480cca5a73cac968d071060d092603882489c3f0da470f52cf89f248b4836913aa59b18ac47152bb8ace00f41d092baa5973ce48e752c9875a16c2963c3f3000b0f2c00246f98c8a16aa30cc5b90c3100161af802f083a1eac3bf80050df20242962c62d07e61072925c58d0b5543b687685f08a27144c92587a08a7f14fc2fb433180fe0fe419852c38c76163c87f434980a20d22960c5b922b94afe1908323076d4af613c868c873b159c1ce92bb87ca0cf295cc6470e094ade29b85f6a56b01fc04847f9879e1fe2959c7c3221a0cba8cdc27723354ac6276905ea55f16340d152ad8352009a955c2e9060d056e084815a8f3f0b6c3cf4e2b8b3201c471552a981fe0a4a2f0c5d90bc2152284bc4e1212e1aca953c17d02f60812952c08701021374951c2b102a14a86867803f25214a7e089811900494a7621f84b908c14a5e0e3820aa51f0c8419283ea8cdf137c93a45d78bbe175c2a4466b8cd619bc2a4526f89d64974894850ca4b70c0427f811b02cd47161dd83b30b160d6a8a5c301022e058a899c7110a2142de26b84d30931417e0af88ab8e2214323f1cfdb1a260d947fb47d78c7a4712263c53b0a7a45cc01243ff87e20fbc22c9236839f131c0b681ce83a314b429b85f70c9d073e0e884c702de4a740e78af3085a)) (q (ReplayFast.packedGroup 6 0xd742b685690a5a154418c91091e0a012c037807100ca2d8c5b38b7116ea2de45b085791dfa2ddc2da81f90a56534c5bd452b82ee195c131852b0e4f1c9c0cc54dda9c253745b9835d29c701947af54e182f2158c9ed54dd86f60ddc1ae8c5518c23c04a6e91a929bf06bc60654dda9a60adc15d90fd051d309e613869d183d512e35486a70646512aa6dc5930d520fd430f820316c1513e22c944ea9b30ac415b94d78a36535618686928e7f1a9c39f54d38d4e533aa68c36324ad4b9635486a50c4218d43188b6f25ca2dd2a67c595090e1a2a622c69d1889533634b808ca997313434b8c4e873b012415e82b10739532686d91bca2171a9c35282512215531e2c88c469dfb1aa415e82b70b22376c102861e873b3bf41ce81eaa98b19ec64654c389161a2a9edc6a90d4e0c8c9ed54c18d52136c26a8c3d185a0c8c32f54bf8d2e527422b8c26a97b1a94973949ca97717f452a54b9879e0cbaa5bc37106fa30b2a5acc6106e22dc2a59c67b146d52c6620836516f9227633d889ca95f52bc5b88c4506ca30caa57d4af16d60dbc61654af86c20dec5b6535f8d4e4d7aa56c489009d52ae6148c1ea95352a41b48375185952a66218363185d529ea53836306da30caa53cc4506f230b2a52c35703d5528e1fb8a34a9431364a4b549fa5de2f5aa4ec69b183d526e296868aa9331aa43538179064215bc2a454978ada117a614c69b1851446688c949583622e8288cc75d0362304488c8c06a927311c61a836516e5153e2a8854f18754b5e1e4855525ae108a9c9d37b07924e4aa3bc2d528ed35360ea8d4ca92315ac83a400186be0f242aa834700020cba737d395037206cc737538589f20bd4795860d0e324e12a47cf4f212951ce17584e128e552362ff90faa91717a43285489859a172c87347eb82ce073a2acc4fd05fa059a0c4c55b0fd500c6018855903114efe12893bea90f521ca448d0e8e471bec39154899fae0dec8055487a90e34841b28fe4a90f0d841b78d04a90b02941f8547fa8fe1f0a8b0c58522c14ace1e7802f25661d6a38fc3330e3e0662a41ccf7195f04c46575481806a0622a03d407156951fe8868332a5e713ac97947eb8fd60ccaa3ec063034551ee2598510a60b0bf49825479820e0bbc45554778d9e1aea83ac4b720e951d611493e4a8e70b1c97f9471a6361eb2a37c7dd26950f6e18383db0a2151b62c58352a8d714441ed93e0a8d344a428845eb8bd619b435f546785860c1a3a1c1bf0e864922a32c4e7094a1432a31c069255d518617b8160a8bf19ec23d545d85ea3c0a70fc0571c3d51360b6944c861f0b4c187506985ea41a2248c06f09213cce27c8f3288830d7c220428d80ce0a32873c4e121cd516e1278d62866f0cdca1e8024a8b30bc45175457836e06a47bc512b89d644ac286545582de20427c1ccff06ea34626cacf831b2a07cc6d55453859a1ac2a28d04912d54236163908ca89f115c12e544d85d24be2a25c5990a915126021833c85070a0c24a41e385ae093c0f15447a85e50c667f94311a31135e26b8462a88b0b6c35f52f3a5e6143aa21c4eb24d551061e78d3c99db06a40da8ceca86b05e4a1a543f85d643eaa1ec44301f150ee1be8fd8a873179c9da543796d206ec610542fa85e3f841b29002a86b05f40f35433a85e33fca18c3631a1150be1b8837d1fa150b62b485f6a8570bdc958536da1aa1ac297ac2db0cd61afa781c4eb25e933e69b68cf9036233a267cd36d19f114fe298853e99df3c0c67781a919c93c0e0da81af1e05509e34984dc8463093c11840a181420092118c3e7284d03e611880f8a85314d42a185f69e3715a478d52b78a5a4adaa13c25108c950967fa901f06e23442388c71102b922ae27688ab02b93dfe7bf9425035a06e4677542599ca06cc7814f7f9e9234640d58f7ea847138426f899ca843138426f8b06a65f0b64852932f057d507e03280dea83b07d40f88e929f0707d40f88f82a83702940a85419a0e649eaa0bc50f0e22057aa0ac2e928274b440af54119032202493d882aa3a30bb48e8505f89da0ba482f540f89661a82633d06b20de070417f8c66a76305b49d8447788ee432a938c5b724e249f2a06c1eb008a481289bd1370d75502e21f930aa80342b435953f58cc64fd29fec22927f94cce8c68f37029509be15f826f0409056e0ad84ad0212050a885c56d0ce5196e32d86730a5a442a8b8d401241d320664086a0821f043c8b8530589fe4cca0acc10702b102a616e80a92609502617f93cca80f060450d54059a6e463473853f78b964fda9c3d38704814cee83593492675500e16386b2a8030b2c9f1d06b27c6132c81a53ff9f9a3f2c8d2865b278d197e2ca865ea7f72fcc38a873b27f54ff60df82c905514fee33e934ea7f3138c86553f78cca1aba892c5e922494d3e114934e8d6b0b2c35a53f581e209029c0c2f7270248529d7c2d30a494cc69988b47143a17345ae5331a75e172499853afa75e286a2f6c2df0bd94fce2b485eea7e311848bf84628cbb19743395067a0ce48b29f7c0f104794ec617b93b0a7db0bfc85e509f85d6427a9f5d06f20d6319a8fdc6d323f54fa616193e0a7c708a49f153e785962f3a9add35b14e217f4532535b8bfe4d6a9f2c10d22e14f8e33e933aa7c30bac18353df8e8e41ac90a53dd88d605729edc58b0a91) (q (ReplayFast.packedGroup 6 0x30ac1a894d88a9f0ac415b94d489171364232435197ca2e6c885835118e2322430b81b118250d466308be517360d44639848b03762dea245c18b09aa0adc1d594d10fd62f9a1a8cb9b0316122c30b854f181a1c845dd872b049e3cdc2b48351035e2dca390cf051869153e30b910b067e062c2a781b1180a1c845db92570eaa305c3248643181e3044959911901a22e12390c1b10c2e1cac1278f370ad20d440dd8b668c2f1a9c2cb92bc891731845cd818b0d521a9c96e924727a215dca4e868b0d1a119c245826104f22f0c02e872122c2185c3b281ef0e4d2f0e6028bb71786495c02d923aa93b318496e8597182e163c2cb8c612216062c5cd92dd248e4f4439082610d1e119ca5191608e43318488592dd0e425272a51d4a30ebd1c86a518720a93b0174630857725ba062ca4e8198a947436ca57549da96e0eac5ce8c86a7a330d45dd8f05a4ae1d5430e875d27a215cc2cb858f181a31bc02e91612152119c782868ea7a31a9c345868d08ce09e48b08c0ca48f2e6c395824f1e6e15a414b827906a252dca6f8b7298c32f945cd833f18c231a2782c2610c1a0662630cc610d4e135426c81b10f6e302a5f2cb9b067e52745f28f0518c2491c1db4f0597ca52745cd910b07563c142bc8b729e0b5274a518b9b1e0a06ec395854b03164f445e687a929921d7a9e8c72b0a5a386ca6f5379801a002413b812497cb52749bc8b9b296a4f44a6e8b9b17ca534488584d929d61cac23254eb8a5a386c34b8b790366304aa6ecb9b17ca53448858581063613646388b730aae195ca6e875508ca1cac29685691c3631b460681770dc216d4637864325cd53762ab818b23792f960c584d5056e1fac5ef84d5056e062c3f5910b17c952d65cd949318c152765cd94b5293a3182a5ed2b3171d52d6a5a8b9b29b231d2a5ad4a326f22e6ca5a8551031619243218c23286e309495980d5170d528e5cd93d1987630d29bcd3d1297a4de434b92dd29454de69bc93d0a48f0c5492354d180760eac15954bd973652d2a5bcb7d0366305aa5ad2e7221630aaa57cc8b188253445df472b808a1caaa51d10b18c9524e34b921b18c94f465cd8c6125ba31d29bcd4bd18554b9e63a869719154b7635292e6a48f1a5c6324b9b97360ea426c845f2437380c9bc4f09835e305a5cdc2b1173603440a84b9d8c1a17fc5944b9b89aa158c5e582b703164bbc15e820b17c62e740fa83f9149d1c1678e8351857a0ac490d418b86ba0d440c58b9b0e0a0f9ca578f0922862f1ca5851b18d521a9432385eea287450c1b58365185d450e5b7835f16d53c260c5835d0e0a0f9c1a88b9b295e2db4616837718862f1c628470597360d7415e82b10e0a360477ed1390b611c165cd818b06a20ac415b94af17921c1477e8311178f146c5e34efd8d4a314432586d48e0b2e6c5e4818b06a252bc77e842b0e093bf60c58b9b17922f1ca584bcb8b0e3c225e3c6a5178d2f2626d83ed25be0faa5e3c64b0da52e6e5cd818b06a2524c5b98c4706de52d422c8ba1977604d45ef4b9b86a2062c5d0835d17360f9a5d0d4b716da0d8c5b54b9b81560ac40a780ff266508c68a18b6f06e2310a0c5c351057a0ac401d823127a2062c9e181910ad22e6c623921b29512e6e11893c300764f441a88b9b01aa30ca5cdd4a9236108c6a6e805f06a24a8c030806300320d7435482bd0d4e0adc15d8179040a2e84a54823118862e9c6038bc9188e07c42b187bb0a920a3c627858704c6528c6254231a9ba0d449518ba129520184031805f00320d7435486a709b205e48d88f1d0ac615245cd82310a5a52a415b82bd040a13540b5835d057613641428c1d06be30d45e387bb0b0e127c96e4ba1a54653741a8835d1b0215bca4c83e717370adc15e805f00c6081403082b12272186c5cd8c43174e301c62583f7248d2e6e15b82bd040a186c1ae8efd17422f0c5e58b9b17a20fd4923c62d03e2299a5d0c2b7057a081430d924718122e8460883f50c5a07d4533524789aa186c15b816b248e2ea45d7862d03e60fcc53352478c36135415b82bb09b207c4a748c6f18b216241fa828f093e491aa74c1f109aa13641fc894f14ce04243168a6318aa1eec24f4efd86d23bf2a73c39d1b014a8e06a92a2978b0adc15d828f09aa05ac5e292dd9746300c96e8c24a9bb00eca67c35d00f916b632385aca97f311c8d8cc3506be3152782c2b1029d0e3606a80d301110d461ae835129c60e32619c2bd0562062c0c8856903d50d461a894e1186630d463fd4e102f215bca2594de98670d441c183851866360463f8697297e442c62d839d18c931fe26a832302f21aa426d856f0cbe3604634839d18b930ce3538c331876533c61e4c3b8d2e30648858c3a96c7320c34b8c7e8d0716d431185d4871b05e41a88b6b0ade135419186a909b6197c5bd835d29c22dcc341838d16dd1a0e1bf8b7108ae15e634b8b78871b36042b782bd05620e34a52435186461aa415e84db0d4e135415b82bb02f20c64a6e855106fa15e4a25865f0a9215cc2c88f05009601bc035806506a22d8c147820f16c22d9c5bd8b7704c607e40bb8a37146a0664301868323613c16a6e837d02f215e4a25835d06ea3c14a72c1b116cd3c160bc832328960af426d82bb09b200ec0c782b30eae03bc01292430112034c77ec1b1181115e6a6e837906fa) (ReplayFast.packedGroup 6 0x30340d78b730a4f00ec032839500f90d460bc8351289615a487e839517850d460c584d5056e06c40dd8b67072a034ca4f433f98765302001c0011886538462a800322163072002c6a90d4a50b2001cc5b0d2e1a7462e94d318a500060008351000631540028c5b037606c45b78c1d1812484c8a9400583762dbc18a8c1c80070d440008bc90ac631842b1800106a21aa435384d902f2000c2a4858d181206bc5b78c1d062a31ec2324003802224540008351057a0ac426c81eb183a31ec3e640018b8a0d445e4818b0d521a9c0bc80050006158c2c385490022245419f8615057a0ac4310863f03d6149c1e48001176a07b478480cf16f9149e31f8c7c867f1aa435286390bdd000e2e2800307920f2c19f8c6d25be2e3a19fc0050b8a000c1e483cb067e149c96f863b1731149e2e2800307922f0c0d88c23181e484c18a808d0d2e31e219fc35117921d8c636873f0125000e00285c506a22f2419f818b00061d8c2938c6d012602b43198b21076a033c3908b8e8a4f0d445e480030ec6001419f818b057a0ac4049873f011607ac293803b2162063a293cbc3076a18bc59040938d520af415b86150c36164c1024003800a062c310809300064b7c5c785270e7e2dfa001c0930c4200142e2818b0f0631b45c78001175607b460681af019e2dca000c55500ae0fd420e84410efe1df400187bf21b61d7437f8001017214a410885d48f070014049862103161cfc293834903762d845d19213062a2ecc34b8bb08e7f07b439f81b10376033c5b3473f83622e12293c3f50f0648ea0d9c5930c3d024e0d985c50c42149c017808b000a0d440c586550e4206ec20f81b10eb21bec3c0841d0846140c349809303da164ca6d8ba326a600ec1488c328127024c60747218d4e31b45d585551e0a07b43aa8c0d0eba4584233867b241631ca0d9c0050c760d445e48569000a06cc60b81af182e06c45b9818b0362308418a872b18e24b9c5dd872118e5149e02b83f50f550d26a4a8baa83671a9c0f692c111da0fd45da40058b8a0d445e486a90d4a05e4293873f0c4206cc63b92df0ad217dc5c981cd079600141fa8baf06922ddc5c38c6f03623094608831524262d8a5c3c645190d0d2619f86a709aa13640dd81af18de30946088d850b1a4ca424f8bd10bb6320c23888f08367149c2e2818b0aaa0f245c38b7700560cbc3aa875d036606bc6128c1118f636145de812b17a106ce5bb8c6f0aee06cc1a48c25182219ec30b8c82970f17141e485c30e7e149c1a88bc90c9e18840c586a9057a1a9c15881790ac63c7461e83f5170e2eba39fc527067e0d442e28bc903161aa435384d509b205e43b18c7707921cfc63785630c6623ec59085490b1216346418c11035e19ec5bb92db16811cfe2e2852706a22f243b18c7707920cfc0c5859d0c5e2cec59083f5076a2ebc01d873f0a5a063c15e82b1170f033c0f5473f8b3a0d4419f818b17922c841da84d509b206c46128c111c36484c24f8bd1190611c45a0452786a217145e483f30a4e1cfc5f2876318da18a459d83511792171419f852707e61cfc0c58be50ec631b43148b29076a0f2c5c88b870a5a0af415b8ba500c6068c067820a970f17141e5835117921d8c5c884d918461cac3e6d3bf08c91d8e35486a527e51cfe1a88bc90b8a0cfc29383f303161aa435386a509b205e4310873f25be15a42fb87630bb6235447683b507962e1c395831508c91d8e2e283f325be0d445e486a90d4a15a42fb81cd18721d8c1e581bb03622e1c5af8b85062a165c5ca8697172d1d8e2e283f325be0d445e486a90d4a15a42fb81cd187215440c587cd065e436c3b14c39800a2e3a3e6c56925be00cc0178b810e562e1a3b1c3f303161dfc20e473f86a22f242e2864f0a4f0fcc2be818b0d520af435382b702f2158c3e6854922ca23b41e483cb183218843b18c39034607bc10585270686119c33d873f0119149e3af876121b6352c307852707920f2c5c8818b237a033c5ba4c39857a0adc607820703e621a260cc62d12191f362b183f30d521a942c687cd0bde2f945d2c2bd056e081c5d24be58792189459d4ba5981e18b40f98a668f9b16342b1818b0d520af435382b702f218842d28c3d07920f2c3b18c0f040e07cc5274763a5be2f922e2c35117921aa43528c19186a158c2e28c370bde191462045c5983230d41a88c2f0d521714310862522d230e22e2c351185e470c61c83f3238630e42be8351174a306461a8563185e2f240c586a90d4e05e461e85c5079a1f345c48763068e014488c51c3974a170c60c8c350ac61aa415e86a7056205e42c385490022063c0f581ed180a06bc88cc0cf16d5171660c8c350ac60d445e4818b0d521a9c0bc8c3d0b8a15cc2c3858d187230142da91c28b8b1aa435386a50a924594489890d0b8a310431f8c390afa183c0f781f3255e301261ecb3b163a23b42d28548974b306461a8351185e062c5d283f5187a44643b04c3d80ae1a9c1a383450ae61604233868b187944663548d4b261a30e42c386150c7e310260cc1bb036230645b58c0500c61f3c88c523b80ae0fd49045119987630f2630c6a90d4a31842f74f05805e52e2630c64518bd2f963228b98978706ec5ba435186a2128490d83510942136422f4b9b81aa05423b2c06304ee034c393d39926410d461a88c1f06a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c72293c4130832103459d44af895e4a6a1d0c3a11d9e0db475e43a186fe0d9c760439d86260c3416a86d2872706dc7504093836e2f7a002ce2b0007024c002800318a60004a4c93c3183a094462d869d0d3231742c48c54800700042b78d81057a0ac41c98001073e0e849e1800304a250da001c093000215bc26c8003012600041ce839f184e30821cec001056215bc6c082bd07274b84a524093812600049e182b10576513a049c005000252649e182510126165c1c9915529ce00021c9c0012932024c2c680051b020e7462a4093800a00046c082bd05620e740498c5507463bf41f34093812600140008d81073a31749e182510d2e316a049c001293216240028d81073a30240d88c54800b00046c08049080a001404983a507ce01f402f80a701b9024e049800129320e4c293859702d5153662483f318ed149e04983931852307c1c9c005000215bc26c839283170e44917416b8362300a049c0050a4e00049e18d8101260e9c63681e3000a000404983a71841024e29380011b020f9c0498c210b6217a46114093880a00041f38005031615bc6c08049057a0ac426a82b709b20c543958463240201f402f8063227208140b580930b6230346238bcd175653a4637418b80020e44a714005800200140c5854d18fe0004a4c8c470b1a06bc603456d84ee41f2002c001293200142c69437000215bc395818b000a52642c68ba10a9b06ec0c5c4050a4e2dd496f80e0800b0004a4c856f03160014972862d16e6161c5bb4005831618d43168005000215e4a4c45298a061b4a0c5c18b00025264294854d0ada15e62c394de8adb014400094990ae6062c0d78c0d18220fcc1a38c030ec231ec3c08bb7258a04e41e38c0b07460f9a2a6c2bd056e2d9c5b98587040e2ddc1f981f3149e1694533452983765392293c0011b02170c15e82b103d600040518d8087270c54001432f865e360219fc3f507e62eba197c0a707cd00160d78c1080071cac231400180020cbc038859929c2001403a8003080a0cfc87e835b077612245e6812f17bd0d26259817328e50cbe002800129c206eca6f400180020cbc623833f83760012197c005000230b40158003080a2f240c581790ac60d24624855507920cbc3ac8735067e07342938c4b072618848a845278c4a475a19fc001185a000c1a48c4907920014015818b0aaa0cbc3aa856306321aa435381791c5e245400885490c8e31341288c1a800b000c2028bc90002062c35482bd0d4e0ac40bc80050ac653846168b6d1e3a0cfc1a48c4903d60f241c98c4b187a033c1a843938d521a9c2c3854911f618fc628434980025384001840517921d8c3228c50867f000400294e1000610145e486210c661d8c6244005800200145b68001188e0d2419f435187ee2e9a1a4c001188e306c00085d4867f06c4603400582f20cfc1a4800516ea15a4a2594e4800b0d441918003080a2f24353817924360e4c34e869b18f232243b180050b2a176a1c9c3230d52136c26a817918c631942b486970cbe31a21a8c03b07250d2619f8323000610145e4818b0d520af435382b709b205e46368c3516e64b7c2b48b8f289615241e58c0d0b2231bc10381f3149a0e64610910b08bd0cfe191818b0d521a9c26c8179067e0d241a88c6f0b2215242b6845f09aa0adc1cc8ddb25de2f7a1a8c03b06a20e4e032839900f90d460bc83512942512a1a8c3230d521a9c0bc83510b2215242b681b118260e4c34e8c0a8727019426c83990eae11921a8c1b118210d2619f83230d521a9c0bc8b7316ee16442a4856d16f21a5c34e8b7b29a62dc219fc003067e2dac1e48b730c4a17ec2e1840517920af415b85c50c9e297c1a48207286e01ac3e7910b0af22dea19fc0030c4a17ec2e184051792062c1a8854d0c9e0e4c1e492b316420e641a480cf067e2e342b6869d17290d262fd82bd056e082c1248a5f03ea0d221c9c6250bf60af415b8393019e082c12481b118090e4e2e182bd056207ac5c483cd03ae282219fc00102f20cfc01d818f039a135419181790d52136c32f854d00ca000c1e486830f86443420f9145172e00cc34d949317020e643ab4351800618942e18c35079217ec00184051792062c26c864f16420e64a4b818b000610145e48b210bf60adc0bc944b262a303485e81f314bd000e000818b00060d442e18527072614a46238c3516e6155406a94bd0c5d14a6a70870516d90e4e293800306a200040c58393185a311c18c85550ac614a463d910b1772313492b87550c8e314432585aa8c8f15cc2c385890b1a312c6278c070b6a195c0bb86e08a53000460d43938006149ca708075286e06bc1c98c0c8a4f149c00181bb000214a460d86a90c8d14a635485290c8f18bc5bb85910c2a190c5be462f8316135415b83951e4a034c9778be28a53442c0008b6d189a31140c584d5056e53441d587eb17b5149e00185290a4e18bc0dd8b6a8727135426c8599235201c48d9827922020d6c1c984988c5f000c29483510a9a062c959862f03762d7c9df8b790d2e2dec0d890d916cd18be2ce94368b8b07bc0f9824916cd14a600081b10376306c60385d516d90d460008351189214a462385c516da06c460d8c070bab484c18a94ca8b8b14a40dd8c468a5315a48d8864725922db40d78c070852388a1a8c17929c20d4463685692896) (ReplayFast.packedGroup 6 0x3bbc2e68850983f2fa42a0853b0a66151416291ef10992e662a0853324d22e625f4c92300460064008801f17d249a44798c1b12522ddc5e787f10ee624a4271892321a624240458c1d881649d260dc92323de087c4284c03814a1fb25f4c923044623025f2c6d306212f8e052815297a303c4193832108ca14cc2a2822d17a12ef61758bbc97a34a443394bcd85c2054a12ec2cf04b92f2633d913097870d946674bbd85864f7c9f04b4b8d4a424212ec22f0522097243cc9290ba221423d4c409253518761918ecb17020d8c77646078b42503a18bd091277a0c84193846501fe0c5c30384b9173621e2303c53b0a8a1a2ca628886862f000c6008175064231042ab832318a2150429d8317004600642a28c2b177a0d7425c8b4b0d161d548868c8d0c3a1d742c086570f521e6c5e9812504ee098460b805d033242a40f786070c3e321a5dec6a5173619944734b9b864631441908c4105620d7ca588b9b18bd2ee61928327191613725d9d1290a112d8620488b6912b0c94190929890432ee45d984310a462254368859d0a3a45ac27d8b61104220441758bbb8cf648543fe86ef095a1a825b0cbb9176610c4291916b0a3a13ec5b0800117721b44011801902422e5c33d8109095a39725d9c485176610dc5dcc895176f14ec29985aa9763000c5fc81b718d92e1e27d8494912b2e1c44a832306422ec421983b097631214432c8af11c600040e78fc7043621925c3c485170e000421b8bb0970f0c8c19084310761225644a8b8706252ed65da88fb0ba2214a5dac5c90b96210a5c3c895176a2edc18682b7170d2ede1588b86976b12141918321176922562428323064222545dac3b1176700045d8d16b039d22562198894975f1754707410f8452043a5d2c4fb092d22565d291bf21a60344987889491b70bbc9fd4895890a073c29d85330646006400888950322453437f8e1b0f9e175424d88da912b073c40a802300323ce444a811f020e16847084ba581aa434a5d1c325064e13745d0c6a50da92e668f785f2972f22f40b68820890b004400c94cf09092e560db8f2c8e7f074c6ab448586420c8c2428b8506ba14ec29985a906420c8c242873f170a192ca434b85a85e0dbc1c2837b1fa5121639f8485170a192c5cb832306422e545b1c36106da340239fc73f16c5062601a8188972f0c8c190943096ef150429d85330a8a247c47b85c912511216190832306ba14ec2998485286616a468c44858a6614ec1ae8323172e0d845bb434b890a0d2a5cbc5330a760d741908cff064633ec1b685a91a012e5667d8b8f86f2342a5c2c3230642521a5bbc3790b52342a12bc25703d12d8e191832116c633fc684835f1a212d8e191832116c60dac1bb8fd096c70c8c1908fd906ca3fd23b1c30302d100065c280010ec612f45c280010ec6147427d8b628ec70e842a0853b11c62ddc3b1861511aa17f47694b7791c6150429d83230c2a23542fe8ec48ec70e844718325064e1d8c5bb84dc8ec713f45c74001970a1d8c2918ed706463b2c00083a1064a0c9c26e84fd097a2e3e46a881507ea1e0e1f990e28ec700045c283a106460c9419083270da21d8c3c184dd09f6236c5b0867b1d723b545c78ec88ec72e14000876316be0c8c19083b307622e367a78f1c8ec72d7c36886210742140c19183210ec61e0c1d886450c7e3b4c75b8eef1cfe00d496b478396be0e841918325064e22bc8b582eb09ba205427284fb1b26236c5b088010cf61c6477093dd1d911d8e5af83a106460c843b18ebd1d5a39d43c183f71d7e2e349928ec10d3645ac8728814971b156c31086451d8607541e4937b0b6a435a3c1c6210a0623549c98b8c8ec70c9419083270f061d8c1f984dd09f62d84482867b1d711e0e1d08325064e2e3c3c18ecd004e2e5446a916b07f2137440a84fb21ca11a446d4b958ab60c8c19083b30762191476892b303aa34f45c983f9019e35ba5c9c0a3108d2e3e192832107e623545c685c307920fac4764b8d86460c94190832709ba145c27d83b116c224143228b898cf60232000cb8507420c8c19084d500022fa45ed8bd517ba2e245f183f30bf223525c4c63f01252e1621b84330742150429d88e3170a2e1c46a861526d52e1621983a111c62dde46a85410a7618542fe8be287432e141d0832317b60d8c5c08bde87432ddc1928327170e37741918b8107412e1e19283270a3213725bbcb8506463b2c5bb83610f063b8a5c2c76306460c845ec8ebb1d5a0d9c5af8eb097030d745bfc53b0a6616ba5bdc32306422dec75683691d652dee1af83751d812dde19183211d760d7c765473f8e7e0c8c1908b7696f30df49b44b7796ee33ec1b38cfc96ef0dcc1b08d068e7f0dec39f4b6ba0d641a23c1c78317ba2d7c76b4b638a7614cc19085ab1e791d8e5b18763064214645ec909096c70c847574b618a7615143454b5f8a2e424248ac3cd1d691f363e688ed082e24323e6c409082223ea3dfc4e911a91e0e28d851517d242423b1c3211d751cfe191832107020dbc7e7427384e64832390c52d0a6e17ca382c0630ead1bfe73c81b519991bee16990088d070b342e584e10d65197e16993068c8f193c0f489fe8c5f1bec3ac833287430e8476c8ecd06d23afa2eac5d51c1611b476445d588d611a470b45c59d9a1a6c76a4599a46a11822bcc4170822)) (q (ReplayFast.packedGroup 6 0x21bc6368c7920d61a5c3614877827a00043fa46f5827a1fd4410851709fa13ec0118019024221dc29d85450d16232400084e50bf622f43f482eb0de9232640881090cf639b245ec13d0fea13f4410851507421aac0b68f4f17a2504243bc13d0fea13f427d8b97000120ae09e87f5086e4dc21d0c13d0fea20841d0882b097a239a415c13d0fea20844159370874304f43fa882126e20e84415c2e10d96053c22d86ba874304f43fa88c9074205b430f882a862f0c5c5dc484b856e0ac4188461f827a1fd42a0853b1f8e187a3ced09105620af400181e482833bec0d78cdc827b04f463285fb11e2228c0a08c7f0f3a0c0c45e8c688f3b308ca1f90fb05ee20420a0c5410a76187c9b88c6511e2228c09e84eb10ee17ec29982fb0df618fc31d8c4f0282031c3ce414191460c8c1908c290a12321c0a0479d85a6459c17d84eb0a66008c00c816323fa049425992591e72142439587a1004e41ac3ce884a91e331949b88b4b104a23c444388bd896604f42758c650bf614243d088bd20d613fc6118c3291e304f42fd84eb05d61b1c400877502e651ea443c8a3104a23da0a0c50f0a12073c2508484827b04f4632817310f24dc429d854110ee30ac30f80c701be01d400c80230bf60c0c2598e6702c60494080853300221514190832727763ce40c88673016e11940788f4f10961e743fe870b0281212e4438181109504f66328877185617ec29d854126e2187c18180c70966399c2758533004600642a28321064e058c06f8101024a01d4478887927763ce445186730a1a1e94385846501e204f2478c2eb2256137c97888f0985734f4204881d02de30aa69ecc2b18ca05bc40c4c2b98ca30ac645cc8b11da104c46a4c8b881210344674c2b89d621dc63293710a0617ec1918321096632246c982f7100244ac38c84df1856057c476850107ea12e41d8863f2015322640e84091031321e25083b084b3116c12c4877845a21da45ec5fb0f421e8c83587770d8e1b0415182eb116622f445b83bd25da0fea43bc5fb18ca101443b93710c86322431e8c8721f60b8c8704c87a4fa228a43bcc8926e218f4321840518ca12cc28887a320e621dc93e8c8690ef22cc43b84df219649f44644c89a6e218f4321840518ca322493e8173096622cc46484eb1e9e4a6c41d4c8985a64dc432185410a76402430f4c8782e6101463285fb114650fa641c2f121f531fe2a0853b0c3d31f637d861e98e702b48714763818e1d8a634c0c702d1319660f937098c750046c94c61818e4e625f4c3cb079235025e8c32506422fa25bbcb7709c214243d1907317a2504494d81711075314e7e58fc50d2e3f325dad037125b2ed449688590b9a2402627c2dd0146052c0f4872b218d31362db845b2521311675794411da1227633e889c987b000c0f34c3b86460c847ef900106c640ba619d12b1b2630ca61cc45b0d7d2f6e191832117be2f641b18bda98670bac4084c2ba1221a944514c298f421e8c83590731b265042613c003057a0ac40f34b7b96f60c8c1908eaf184b3af41b18ece984705cca2a4c1b864a0c8420283eb0f991876190861d1d752f46459817110312dde415817111912d861b88cfc92531dcc3d3491f86820fea48cc1091209223622d8ee2902b432c43f44af911a205440c8809095e20aa484c1b71f5923de27084df1192225445948f3a0a61e8a46fc7a10a2123062f2927c9147138426f8900911b13a4276881c90f32d8445948258d9a1f0418982f926ee0a5a3fac7f511822094494822d111a21e43f790cb09c649a447b4879904a24a4116888d0cca21bc9de84a10dde1a8c34f867b123212e42d188de90df14cc2a2822d0ce5209641287f511821b3460d48258fea2304169853b004600642a293af0622209417c868d1146047c33e81071cd921460018d8c909b028c85047f598461fd47a78851109a05b441282eb16ee139427f8919121251d4451830110f2054415788f320d21b1c43780c7210123ce42689290a8214ec29985450ff641cc93d88f70442307c48f487990a224a42a085330646008c00c8011003e022c05288f30bee138c1de887924f61fa43f8906b0ee641a436383d710de0fcc1fb80c71b4d2dde7a7885121220adc0b480c7042621ba491c6450d7d21368f78c248feb2ddc46087f51246213493e85e718492dde5bb888d109a1fd449187c1275e0b8c17c882527f6228a5bbc7f50f3e21363fa8b4b12461b344608b77109a1d1c5e8890916d621bc9a38c25843a2142426c7f516962ddc49186cd11820bac17085410a7614cc2a28307058a213405185e726e61afa5e8c2eb09ca41ac93592150cfa246445184ff045e24244128f2716d60bfc4374b7792461fd436688c105d6139444682c3177a4f8448c89090e8e13fc5b5906f104a21bc0ae810711460bfc14d93cc912b10bc44a47f596ee2304494892317a2008c00c8011003e307c47984e30fea308e116888c8feb199416390cb23fe1fd4150931a983f0c94190842f17d302941f64b778a8214ec299854516ee3d3c4264b77845a22342a0853300460064008801f039a064c0c0926911e617dc43c8e7c92472f442a0853b0a6615145f4892312520b1c16582cd118222344269269014617bc5bb8dd317334c746c14923983e230449180230032004400f9371276649a45cc88f323de) (q (ReplayFast.packedGroup 6 0x433c8f7890109fe033c0c784b3016e11041d7822d05362422220c01f027a0c8c8118ff51b520fe45c9821d116d008e3fa8051088210d40118c1f120220441d784b32051204609e8652804710d400f813d06463bdc7658ed707e622dc2598eab28e6008c14d44418fea014409e853b0a660c8c2d584411dee3b2c776862b09663b8c1d588b31dad110629d85330b56007c09e8173118a24348314051827a23dc40887f500a211044828fc902e6243600f88c50bfa22da482c435183e3ed4480c01f02e621e2220c811003e0c8c19086db0dae10d41709291076a0ecc22d892280a3204447b801f027a0c8c1908e991d3633147558ea50056014436d8621086a0ed474e864507e63a8c1e48440902312f44104019803e14ec2a284fd0d160064408867b172d210e26a8520903b007c48088b680474ddc4894019804600640908ed71c32210c48c881c920305b440e48f7803e2326116829a91670fcc48648a389fa1482443c517174521be36d801f9e9e007a434c2f725f2129c899422585f2089242cc291223920ce2759248905f0bd4a4648158146079234acbb324b912be2598508844b0a44112401f910e0c84193801f10de117a00fc82f212249a4443822d003e12bc434892d002214cc0c985410bee1a543fa88a309ca101425083a90a121e8c839881502de504436993ae902b3b940db8e7c895f007c869808b045a49a429988870d2a1fd4451882f212213942028545086a19cc9de84a1097e142427f87a3185212bc839816f285620cc40a8900906714243d1876f002214cc0c9832310662164489866f07f2075473a48338a121e8c839929b1065227617b92f8910f007c93482d30a8214cc41285f30d7e221c29d929108b6434c06a85ab257d221e34a8825087120ce8658832910348fc0db81a91ed11d0e17a874290ff455c3414869803e1a5421c4351827a0d441f983f51aed210e09e83231d960fcc77b46ed9dae009c32281d51da1193637686b2803f49a400f41fb8966143200fc6950fea007c645801f0a7614cc2d785410a6607ec43485f283f707ec00f813d06460c847fc90311fba40ac1b18869259907ee43f813d0b86221c32688430a66004444081fa8c9b1b34326488790fe21a4496487f803e2dfa421c869027a210c8164853907e233c2e688e2908724b42e185330022189c42981d503f7009c9da8192803f14cc008801f03f6063c01341fb90fe07ec00f813d1086221c81681d510a617f44234887908607ec440c1d50c62214a421c3210a8214cc0fd85f3003e21fc8158323076a2204819884310fe0b5419083230762116c0a748818d2e3ebc046921303623dea43fc1fb176d210e0fd88430d2a1b4a421c5410a6607ec2f9801f176a150429985f3232d1f362aa92b283f72094169886910de07ec1d793bc83f7007c0088533031e009c417853b0032037c67681a3239e459c0e5c1fb04e5007e34a87f50f9a04f42a08533003e194441285f6803f1a543fa87cd10d219143668843075e037c1828887105e150400f82d310de220417e80c703960afc11384b90d2a1fd429d854506420c9c345822d08ca03c443f840911922e24482487f9202430443f4881815a1a543fa87cd060a221c2508c8902de50aa434c13d0a8214cc329864f0d9a17da421c6950fea210c41287cc9087150429985f706420c8c1d983b11e3a1a543fa813d096621a44648409108622041f981d51e5922060ea8f4c90d304f429d83230032411c8028f4b07e6211c0c081a911024b2c7c0482f905e1a9443793bc905f227441780d121a5212e467883f0ba2239a417c6a51166150429985f7113a000c417884b178e21a446488f707f22e7c0db8baa91ef000c09e8bfb036e31ba434c13d057a0adc1058c77175a0fe40fa8868905f0c8c624832300062fc45d3813d18960af415b820b03aa07d441748b3913a0ac415b842f25ba0c4244ec6a50a8214cc1908325113a0fac60f85f0913b1a543fa889d0a821a9429985f71166232447b88431752075400184d5027a0c8c192832717f60fcc9124ba98006075401348f7800604f419183210812009c62c8c2f18860fe41e78ba911e32e2c06781b516dd232648988ed0ba2211a459c13d0c9e000c5fc8c5719160ebc0da8b74913b150435285330bee306c4968c568d2b04f42a085330646208434a86d10d9e145c28d889d0be24a3c4969091189231dc62b83f31831227616888210d2a145c36786d10a8214cc44e80ab0bdd227684882bd187921de1b4838319f520ee17c90b2905714548484811827a0c8c81e906107e640721a8c13d06463af46b683f71d890cfe1a8833f18b20fe45d44351827a0c8c6258351188520268a18c4316da0ddc61646f5814e0fb234ac6f524d23d3c2a085330be634a4496853b0a8a438415b82f9212213ec34a889d01191bd6410813d0a8214cc412884b212214547a78bd10c3f17dc32843a199da009a09ec5410a764dc409e87f507421b4463e43a19056202437a909100060af415883a126e217ec43b863b0c3e079c9478811107622cc6c988bda15a49ea43bc82b101204f43fa86f52122208419183211882314462f835f097a22ba404c61f101120664378316901304f43fa86f521220e8435593710bf6150429982eb10ee05b421b8f4f17a2148440485f71032504431f85d10fd2) (ReplayFast.packedGroup 6 0x15c600181b1036e2faa077c001006e0aec26c817b0e0a018c15980ef2485152e00181b717dd02ee02c800301762fbc0db8c348177136c1f5805900062ec405d85710a962044000854b0c62000c35486a707920dd459081b71196193c5fe85490b1e1a5c5ff454b8002000c15e82b103ce1aa43538bf718aa07541e4863313ee2824420835f0c9e531c2a440bb80b22ec426d83eb0176198c00182bd0562079c02c84d5056e2fdc62a81d5079218cc4fb8a0906be0dcc32786a3188e17ec6ed87d902d241ac6c989388177136c1f58003057a0ac40f380bb06ea204205dc003036e009c1e489f703ae2e0c0dd81b116ca2fac031803700f90166000853b00061aa415e84db0d4e0ac426a82b700b205ec2c68d850a9216c437c91a10ac218fc32581e707d602ec2a587eb17b22f840018bd503aa27dc0da83c9079e2dbc0678b8a8a9701a42a58579228643f4616454b80021a9c354817b0a92152c30b857f18ae316c62e865718b2000c0138175063216d42bd86e10f7a1d6c478457f86be0ddc034857921fa2db22bcc2b10eae3892295c1d7170502ee02c853b0b620af431f82b704164abc031864b01bd016629d86a9057a0adc26c80bb0b1614ac02c864b178e4644841845e8a57162c6ed863f229101662c584d900b247348d0845e80b3534c8ce858b00060af415891cd0df246842d781e70a9615045fd8beb17f22ffc5e08bef17fa07cc2bf85b500b20c64295454189b60fac15d82b7051e06a46048c15181e30140ea83c90cfa277205dc53b00060af415880bb092e15045e385b10c4218fc32281e70af2162415b82bb0352302460a8c11181e0fcc0ea89f906be19f460289df24020a3a2c4c003057a0ac40f382b7040e0c6c3528bfb004e2fac5fc8bff0afa0fcc0bb81f30b6a26f4534860f0cee173c3d84579800615e45f581af16c915e60d481b516cd150629d80bb0a82125a2a6c54d0c1a17f4536454d94c617fc5a64545973a52ec527454189b2135424a8003057a0ac415b85b10c7e1914325820703ce15046048c0b182a30441b383f308d22c922a0c541000606a41088bf5004e2ffc234836714a1150600181a917ea2fec5ff846903e626fa24bcc07000606a45f840bb8006135426c935f0c3a09ec24b80bb17e206a460340bba6be09ec2c48541178e02ec2a281a918120d7c60245458006009c1af8bee8a83000c26a82b70fd62f540d48bd68a7715e463a85410a76000c60084d90352305c2c6854c8a8315e463a80031802150405d858d0c3d1506000854518a215e463a85610f76323429d8bbf0006300435486a709aa1364635849508d2150446b85490b1a305c0d58b7d007a0acc0968bd28a8331ac2a28c51000630042a0861f8352305a30ec6a70b121a2a2bcc003036e30022a2c003180215e463a81ad0a8915e629d84d90b16468423284d90176118a2a6d1a108c9151687e8c16850b1a9c15b82bb050e0a142c494c284b3000c35382b10d4a0aec12c93c08a8300040bd86a90d4e0db41b08c75188216342b085488a77000c60081b503522df43828c1681d303a492690928a6710fc25b845e814301246c08eff1b11026600080990141149e000809d227d1216000856925811106006919886a3149c2bc8b20867f0f1c20984090af22ca2193c327067e35541e48d50867f0f341e78fd8864f40846ab83cb1fc50c961918ccf035e3a3a191c1bb0362330a190d06920da3caa18bc2c328d504f62528f0280a311c475f4023818e0c0c875401f858a4aaa00cd05f03ea44aa008c4ff0ec5000600f80110002008c3fa886500461fd4410853b002214cc00085a900322f6c4158b7a8033008c3fa882100a21a945af801880a3008c3fa88210a76004429980010b52007c36a88190a2a13f461d881d081e2f4420388fa804700442998001003e15142818023090a12fc0288c2309fe08b44378b4b0ce60c5a028c01f0db61872011c01f0002004445787bf02e612cc01188e3003e22bc281853b0a6616a409e86dd11ce3bdc77682c70c52188c87340238a8214cc86782e1252247bc05288530be630e476d40018022007c00087f5004622bc0b984b328e60bac4738895119e137c97f87ad0ea20c1c16291ef107d008e00087f50022121425a84bf0046121400f8c1f1e9e31345cd90911916139427f8b770c39008e0088001090a12fc3fa801f064a0c9c36b942705c24a4427f845b18461afc5c0864916f5000600880230d96208428b813d086e3d3c60f8b5f056e0ac40008151064201440678169067d0c862a085330bee04f419188d51096153462b405186460c844044023827a10dc41085410a663d3c60f8c4d0c3d0066626882080230064028801110420ebc219813d0ca610cc09e882116be0adc000802322f60cfe19f881c80471b2c4108517075e10cc09e85410a660c9419080cf0c9e1e7486f85f68033006400080108033004421988210976008c42188a3103a006484840239042007c4434011803e008c36d80510046110400f87f50dae225421a813d0a660c8c0088321219e47bc067818f108e0ec432283511da63af46b786ed07f22e4a1a8c43506420d4425988ed1d620f2476d4847802214cc0c7801f075e22cc1a88879043a211a459cecf102306dc01344418046007c3fa86d7112a10d4028853300220c941938c23284e)))) (q (q (ReplayFast.packedGroup 6 0x222629a85470d4a19cc0bc8889112a06045fe48a9890a016426a88a6906305e411685350a8e1214352867310622ff40bd81a9182515c60bd8179182e06a4600456d82f605e42b8856d17ed229e21985f8914b031c1024895911219944924887910e04dc09d8c98910f33dc09a8de290f321e4443812f026a36fa443c879194204a465b4879826e04ec0988c9090df04bc71d41ab9cde4e5474781ab1cf505fe0bd817f23092196844946690ab13cc08487b690a7214c42a8ded06ee379242ac36506d6379a429cc9d19360d7c64f48478d4a211a418c8310cca2152425c1d703a639f2423c2e12149121616990a4846f0bfc0e0820b05ba0afc11a8237056e1212421c40b235d21062c58ce2907f2d8c67d482ba5a20572410cea91d3e1a6c75044018682100240ec109094e22aa40cc303018e058a272cf4f09ca2b1410e89e4901341c479544e589ca25dc16990d3029e022c078880915da49a456d84b309be05bc27688a9114a14343d087a30f4a41bc835876f0e1604fc0a2810502064b649808d930cee19e457180b10ea619bc301802b0aaa49b2404c4e512ee202417b86cf15e249a47a791bf15b6279493d87e920d648548878ae8901313944bb82d3101205bc57691bf2012148451d861b09f62b8c57481230c1a0424735480989ca25dc169900915c60c8451d47eb85a605443f5814e89cb229c1699173029e03f417e880b15c613f457684e50f4241ac8348a3b019247d427f812500da2ba43dfd3d50411139617e82d3114e202c27284ff15d21efc57184a724d22024284480b82d24d942a7480988122b6a3fac1811cf11fae2ac8697261d1efe26f926915b51ef6940866e890b070424247bb838243ac242c205214212140f2470d828a1c34183400189fa45ec00081668f6f05b417487b1a71e05723cec4fb0a3d1d968378f2a8eaf0bac78147278cca51ba388c4330a45078613b932083bb07740f082be8ddb075c0484697810200fc000469382d20aac0a8468b89fa0b840a78151254245ec0b38081000119ae0e092fb2179198603591028cbf0fc487b80268c9b05b499b435589f60d52285c4ed0e22142a2d6c55d0b59191e32585b08c4716ec30fc085078900060008f0e8c3b000432f461780024c1219bc001066d178600092f48bb7000499745d7800244da2c4c0012671045e00081168193000406440bd800202f22bcc0010cc1153e00093068a9700042ed454980024c422a0c001253d14ee00085d6892f00042f0448b800219aa15dc00121dd0ade0009242851b00041464289800249020e1c00103850a16000915c84eb00042a440258002009212cd1010a6e0f12118c36923ba48ea0d9c1b31b560fd480341b387e60fdc6d1416b80760642077c6cb189a486205dc4e109d63c0c286829d26d9024e27084eb0c99016602c80bb02d6122c03182310512016405d8259056e0aec13a81b300c616740d182b3240200dc07780d3012503be15e82b1000607942ce84db0d4a0fb495b8bb101de18c432342318a76016405d825905620adc11894d7050906ce35481b2846302ec87e82310a76096428d80590a9d0a26144848b8176167402c9436851314ec02c825901760ac415b94d9050a0c3434980031f8e073c0db8bd4850b167487e92290a9509d613a8289033d096e5b587e884b3096405d805904b61a9c26a84d90f6e52aa12dd0fd04b302ec02c816a83cf079c12c89cd0b92275212cc5d10b962a920f3caa713ae173455c40bb80b202ec5b48003036a2fb205dc0bb00b214ec00182b1056e0aec18681e704b609642bc41e781760ac40f380610eae053a0f3c53b00b20adc158830d0af20adc35286a70a764f0402c82b1061a1b5c0f38285007a478483a8ba10c7e3c5c30e82bd056e081c03e849700be2f12142c53b00b2079c35286a72782122a0f3c2b705620c345d084590e0a0a149af8e770c7e2f1c15e8003056219140f38621092e15042c445cf80c2039488781248af3135435286d50d26192c28e438d8aba0e3224fc58d26a50e3632285f08177308402cc05901760e3424f92a316e5127e00181b517ed0e362b8853b00b202ec2bc84d90b9e0e3430b86a9057a135415b80d30c3e188c124849f0126529c28d84be8127135415b92ef0125188e105819d1e15187e03182bd056e1c9a2e7c063057a0adc13b82b323363184990438d80021c14031817b057a136c15b82bb09b200f43b2838d230515fea0c87488a9752a4a5f40938006024c5ea40bb8176152c01e807d00b202ec2a5857f00c615b60db856c8b1f202c10888048aff00f400184db09aa13640138bf70b1e48942bf837f17ea534c22b8bff0d2e2ff22bfc00309aa0adc2bf458f8006009c26a82b706d215fe15987eb17a9152e02c854b0afe06dc2a5c00317ee06ec5b2452b9752315a077c00301de14ac5fc40ef83aa074c5c840bb80b2000c2a58bf7017603bc2bfc1b516e503be15e82b1000607945fb80ef0adb06a460640bb80b2152c61a8c55017615b41af8377188e2dcc03282b10d4a4404a0d92b68adb0164001854b17ee135415b81a9181a2f7c0e792ef0fd61d8c2b6454b8006204405d854b0af20dd400182bd09b60ac426a82b70d4a06dc0d88beb0afe2f541f681e5039e1fac95b8277264d15fe00184d5056e2f5406792ee8af306ec00181b716c9) (ReplayFast.packedGroup 6 0x6ec0d881b719ae3a547418ea9009235143fc87cd065e35ea024c3151df207640188eeb17ce077c0fe8ef5027a3b241cc8048827b00c477581d9027a3b541d58048827b00c47758005027a3ae20ecc1d919ae01a6018806883b300c477580a103b20a1474a427d836e01f401d8e8284a708d493c41d9806206c4775403180623a54196825303b2335c0028eb90ac600ec6b28ec904fa3b841d783311baa3aa418a807d0b5e3be402f858724ae35ec6c58ef484fb076466b8d651d92094c0188e95000a3ae47548c7b062a375477c92570eaa1d74256916084a7076466b80051d720d741298ee106c239dc764425380623a5419681d919ae0d740188e95000a3ae42b1803b167e0e5c2d7807d1c2e3b242c3805f06be3bd46bd8ed50f664ae404641d98aea00c60188cd704a637540958ea91b0a385a018c2531baa16343118e8304fa351416b8d7b01ba0eb42d6808d03b2001475c83cf00664ad437e871d234200c477c42d784fa35140028eb90c463a0c2ad80630b1a094c6ea81ed1dea0b5c76a83ad0b5a02341e7875b0f86443419942d783a6001475c862d258e0e7a13ec03704fa0b5a1cfd1ab1d910b5e70b806304a637540968ee1075e01f213ecd851d51094e2c6817b17ce094c23383a319ae2d94031935300723c5c77092af05fe175407291c904fa00941468169038e134c15f81490111094e7548c7b1d06094c0da8cd7075a1c12129cea918f63a0c12992af00c6106a129ced5000a3ae47548c7b1d0600d46c28e170b1a0e8c66b870506ba0e6c764805b05ae35ec1fa83450ebe436c9bd849d011a3be437c82530df60a6a16bc0051d7207b40678ef51a8a18b41f987aa800b0e9466b82d71dd600148f08e94800b001416b8eeb03520e7a1d2c00505ae3bac1d1c1b5073f3a0c198cc7b1d510cb60d48e8285af001422c800508ba3be4024c69d1dc100b62b7872a800b0cb4741804905ae00146bd805f005a0e9403e402d805a3bac16b8ee1065a3a0c75483150d3a3be216bc2d719ad0cbe0f68ef4865b00b41964005805a3bac00280a1836e3a0a002c56f009202b40168eeb05ae335c1cf8063000a2144764859300ae3bd41fc862b03ea02841ae920906621d846a28d4b25be4c3404640a187ce0cbc06e92bb085e0284533439f805a3bac0d88e9485af00b4034c1bb1dd500b60168ec925d6335c3928574805b01a46bd8dd505ae3b546da839f1a8a00b41d1922307ce335c0da8e82874736d46a2807f073e15841e383e5011a1bb437b87c517964c3477a42d79baa0b5c1d383a319ae04e477042d780d2101416b85610dbd0b5e74a81a91d06037c06e83a7065d01a616b805f00d215d466b42d78aa23a0c16b8cd716ce15d60d78e9485af012478e83a7244605ac16b82b3287a16c40e191388aa306a474a91e1083706d466b432d836e3baa09ec3c90c5215d41ba8551065a0fcc2da87550eb21d743e287350f020d0c30785d308360bd4270813c96fb138433287dd2195244e17086be824b00340048124850b00ec8b1423785fe4a9c0e0820503360a1411b46a992264aaa2f1d3c307e10a1617f81c1040a43ac35386a9184e0a142f190b08f770bfc0e0820503361a9416f87bb27ae0ada3ddc2df0d4a0bfc0e0911f0f752dee2f2842f29092de6278945e83bb000c0ee4b77858619321a8c33f06a10cce019833296c70dbc5b14b6986ea2de25b3c0031abd211e0018d8e86ab12dc1aa468b908e1a2a42cc2f910b12d961d7870496bf156ca404031847600c25a5c4f928c115e615a85788c47000c71343e387c6188a0b5c56302d50e561ca8f2484df0bfc1374af185924fda4f2c2ef269d15e615e8578925b1034492c4b10a21248e206851092330be43e04913a8121d1a487c44308c124360e09124921351c428647658eca1e82467c0a72685150e2a18db703e23e3241bc4b3012520b6416883182fa05e440ac2dd102920b62138837042e20b44188804906b233c9554805884e20dc402817b02fa05b441a82ff040e08142fd8c72920b4c0c96c49018cfa4cea47eced31d6e0f2477748f1a83a23c247dc17b02f223de0a081a9036a33a2478cd6703e635da476c2530529239e17f828e91c718f4104456da86a1be42b648d7a4be1d1a118c3f50461235621691ac919f1d1c837906b1129232e86a9464918b405c28e48b7909635040eb81d51a6522be276913a9153502c3a348a5896649ba44ad2d9275a364a41ac835259e2012444c10108e9220e20280da90f741cc943485d89da12cc42dc4e10a1921562568854906305ec0be83031149163e27586c6884f151c21382f90a7a1a3441882fb05fa005c010811f0b1e05ec0bc867d020e38b40d48e329063109c17c883505f20bec108885c8fcb183405987e48a8707d40f98d968a57112c1f044db82de4b3a213c4850d4a0ac426d822d106222a418886d300b2222442d8543084e23f421a852b0812243a2a1c4850d4a0ac41888543071a15b242dc485045a14d42a386a50ce620c4158831111521b4c44a866511121384166805909b613640bc885b110621ec5fc485ba852192442d913c9107199402c84db110621ee2e8887b084f109c98f488382f606a4607485b82f605f42e194290c761acc1f482070fd2117c42d906b09724d7444148958d4a150c0bc8bfd03aa31e41c681b718e1)) (q (ReplayFast.packedGroup 6 0x23e447f82eb0f2a1b2c35290cf252249f447783e31e8213ec26e8fd708fe20b242bc42d221d214605f817b25191b7e2128415119a1b7c92884a10f9a12dc46c46df884a13f427d88130dbe2362426c4a90f99028627d80a0908b2394488871d881e1c72418c415080a10b421b88f90e3a23aa3acc05909b91c7627a831b063a1d6237ec353220614b4004833c8c530cf429945db80de440220ac415084a0bac31485db11c21e54887891a8bb718a442285db0e3918a64188415086e209c3148415108a1e7c4478f8b16ee246a314c519086e105441382eb108a176c94886fd02da519c4548628908b10544268851086e2112428c82702da2142422c5db221e10943f588d9103e240c25a816d080e3b3241ed10f123a1e5625487c28f0f138c2128319063e0c740a384f90f0e1e543f9877324f60f4c41e840710892146413892b09f2133a426c5db09fa1474418c415080a0c6c18e8fc7086e21cc48590690c1a13d4864482d8d96147a2edc4b709421f342ed816d0e4a3f1c7a7886b04262122405c3e301d120160a387d589f21e222edc4a10bb612dc392880506021f52402c7eb05d61a2c116891d110a138c43290ca865f098419747f98d1e00123eac68f000a1f3433e889a8e4b1f3440f45db89f2128420a84b70bb6246c26780ef1239133e0a3831f063a138c26786ec882b105417487251e9e088442246978b86198c48945db89e6176c897944c882b1a5c20a868b06060b8c392821b10cd1c9618d831d081613d439287f68d2f1a5c7a7822110ad1a5e2128319063a172427182c7179e1fc43b9869707a1105640d84251026105418c831b0b3e12d49dc83870e8a20023b5c76b0fa91a5e20a840b11a510963d5869708661094024881f0fd712b43e6c2eb0f850cbe347832e8f870c7c18d867b242a13c47ae47b388163fba2b8c5710f1a11d234bc7b3084a1f0c24288290d9e1a5a3e1c4250f660c6418e87c31e9e434c93488070116205c27187c5a4f617443f8877307b11f0e24287b3884a203c3d5c43309fa17e23bcc6630d66170c98b475b86320c6c18e8829104e138c2e485fd09ea0f443bc83fa88fb055c201442588fa1d6c212929311d511f621984250eb613e418d831d0f6617f483d87fd0ffe1e3c37884030f56055c024847d0f774a4c477447d863e0c6c33d847c8f57109421980490f6641ec3ad88010e320bdc94987aa8f67109434b86cb0eb64a4c47c47aba5f223ba3adc4bd0e22109436586cf08660124314816d116a1d5446146298d9618a42b6891b0eab13e418d831d0ea918a631489028eb31c949dc4755881641ec392c5fd21911c7636585228c5313e417b862925f1109634b84250bc215b448e46f78862012236fc4f3289a18a625687150f1e176a212c4f90c521b442f0856d097a051c481891b20f61fec212857109c623ba2b6c31b095a15b436f46298c520b1c25e81470dee15c4271871d02121c942f088ee8e4b43cc19a84d3014a437a38ec2e902da20aa37ec0ff111d1bde0b687490dd918a625e82f708663d3c28e80491072134c45d86290ff64852314d07324f618a445846ed858e4aaa36fc147063e0c7427984ad0f0a1e342ed4425815643cc2698425045a0cd498f90ed11891a5e25e87108cd7051c18f831d0f121e143f487fb26961a649804629814a44f2311c0c1018a05ea30ec80124a9178627d88a68adb17842b645d78f0a175a30bc67b0bc211ca307d293116117863c787fd24a9176e18f831b021211d22ebc78d0aa116be27f91f28b5b198c3514589a76a19c4996425f845e3bc412f4575a0de41ac4824571863a0c7c3c2456d898613042a8c67b08e5153e16e884c83fb01ac3dc4089884e479404441df83be07f22a5c4fd022e059a2a4c4e120b649722a3c2eb058e0c1a074c0e909b9150609282b28a7b11b42348e368a7747bc949872124f914d606382088a4f17f4565449d9c6e390c2348e3a893315942dd8024801f003c3dd4497801e1a5a000c00f0001122e007880a890b003c3f54427801e149a04cc00f0131106e007861c87cb003c30b43ad801e4f6a19bc00f066d0e9600785e08747003c2eb439f801e162208bc00f022d032600780c88577003c2a742b7801e152a146c00f0a910a0e007854084eb003c29d417f801e125a0bec00f091505ee00782ba82f3003c15b411f801e0a32012c00f04e900860078024803b05bca3c401783ba063a007c00f02fa2322007c28302f605e4440859d001e14f429a8017004216ac2d7801d0c8a18fc0bf93a50cd60b8c17d8303023e201447d821d07360ebc24d839e850705ec0bc8881001e14f429a85470b5618fc00e93a505fe1a3200ec82d003a0734213401d803a2184108882c82fb003c29e842705a215b400783090909007610e882c801f0a0c007817b02f23c840d48f6a801f20b42b8821d04222184007817d002e007414c829b05fe176a1cfcbbb11710e5e11682948663029421480e0865f1a04002432d89fa0b5e21b9188850720c4213427d82da44ea0fecbe91a71077e6228be91229076633e8004827b19ec00240a1887e12dc24c4069a3520a0a024c4bb232900c67c286b71f0d00160188eeb000a3ae4024837d19ae0d8c764806506ba09f2024c06919ae00c477580a1009202342b4803b1e3606440f18ea8809300c477580051d72) (q (ReplayFast.packedGroup 6 0x249c37682c7099e1d1c3a6909f11ea41bc835876925b21f1448380ad0bf60e1c18c831b1e560fdc436842f014a026c10480db00ea018c1c4817b253a23723e2c3870f53248483d89068e130e1c34688bf0892208c27c846511160b0c384909f124217f44834709870e1a3445f844910461c243a5870b0e8e41bc96c80ad0f520c64948842b88b610aa3d4c7c5122616dc0788649028a01d406f4465887e1ea433893b501fe1fb484784648e130e1c95593e9058a222ca1c884e8d1b49641c38449104613e40a3831f063a03fc445868d0f121c243e684591e9e213c87b87f48f9b03c40a283191d620e1c25c807711b91a361c380f706320c6c93490d30eb6109c49386a5090e3ac4756845b09060f8c489448788b2117475f8913069e423a224c38709fe1f5422490cf05d60c143e680f109fe0e1c49382c7060e1d1c3a5906b0e1603fc445813f02021a348d38675090e1b12346c387124e0c6422d84590dae19947f9448789ea241a224c3870f9a496c45083190636121c75f8eb1070e496c450803f09fe19f4002859508ba124c346816508921542243c45906320c6c756848703b11f3627f83870f9a1f5624588be8f9b0c141c392910dae0c14755925b1ac60a523e2cbcd2722244a3e1c4ff23fa0bf48679291092e059a3d4c43f0ce203fc3cec4b908c51e5604a82828f2713a43d4478d863e0c740a384ed02de19fa223c4ff091503e6223811301f11dae20885088eb70e1c27084e311e91c6e3c4876d07b1175e40387c5102d154606180bf00410226282830102c605a408884d3084e022430b45058186452a23ac0c30575109618f831d0a1a175c3d0829f0f11105620a810d0212154427385050f9a040440788930602058c23a88c71e9e030c05f8745107205ec4588425253511d6170929108ea0aea387c4e11196432a307c2c30baf0c7c18e8909054619fa282c2d3029e04242738319063a49a4282881709be434c04585d707a70f4c2844505820214148fa43d392520f4a282c41b08eb01ac02f83190636141409784748a0b0c6418d8cfb08b2342223acead08b23afa215c45d1d6110562a8871b06360c7c27384750f1e1e943c690730ede1c3c0b985050856183c26f8414885749a418d831f09ce11d43c787fd0856205c8679291012a05ec061914b0eb510ae867808b25220b8418d831f09ce11d43c6876f06320c7426f83d90b861afc8b7845b186210aa282c319063a1414414880f09c249a47a790d3102e201c04585d107b114162738505118e08b42708f4f10ea142441c82cb080a49ec35988b10b86506c0528745055648f40b4450589ce1dac28285088ed7137c27085708a0b141420a475ba092225a387c55106360c7c27384750f1e1e9428684df09c21d6c38788ff24d2231a387c4e706360c7c23a87930e1e1daa3c3c6630ee319ec34f476ba1164a423adc55109ce0c6c18f84750f1e1e94978850c8e370c6c18f84e708ea1e4c38d816f276d185e0bd814c8aa30e1c278831f0636185c49389070eb61ff43c785508eb713c433d83870d8a0bac17a88bf10da4eec85589208e8b030c4284617870e08b444586170fb219ec828461789e20c7c18d861689170b4c17e848a8c2f1e2c2a845d7870e208c204881a884b22d4204928d1161065e0cb826a882b175c15187c28717183c4634387870e109418c84150c2e236411684b5110a1d6c48e866506320c6c03b85a307161d14351475ba1a61b3c6948c4d211e3f9230bc4150c2e1d6c212822d0ed61dc4254831f063619ec3ca847305ee1e2c40687d920a11dc60e7938110251dae869842506321dac3678d29189a423c7f28ebb0952073a3b5c8e510520bdc3ca4617890a10561c38415084a0c7c18d88ad117612a4278867b08e61e2c3ec8617101e08b443a876b05c61a2c82888c68ed710541c388bb084a1e544564617870e105445d84f1063e0c6c21288ad0952185a3b3c7fd26011d6e1c384f109f2121440f4725885a45aa2ebc31f06360c7427885d68e3b0c7c18e87d48ae349a447f4387896e0e1a23fcd9307ee4b621c3c71d090a13ec28f851d0dbe46fc20286d121a6022c1c38f4f08fe1d6c40d447f8eaa1e1c48843878f3a13ec368838724a223e21c3c4fb0a3a434c1c3842508fe233418c859f096a15c223fc4fb08fe14722b8ceb11b6a3b621c3c4fb084a0c6418d85710a3e1474202871d090a1b7c36881cf0e4a23fc47c859f045a21f433284b50d460e1c3a2c7450fc11c96869808b0da212142028319063e0c7439284e307a61db43b38805104d1d9e18e831909c60f4c3b88767084a073c18d859f096a0e1a392c485125620a43aa89108e3b13ec28e84050ae210542128319115a22c47a784371072230c45a85cd0e3a231c867808b0b3e17f41ea876b0c6d1c7618c831d09c648ac93d46df8d9e147a2b8c4fb24a111fe212805909f6434c1ef911488570c7c18d8570882b1fac20a86df0e3a10ac481441588fe1aac4168415085720c488744158fd61054477842b01e24a32215c4150fd623bc21582eb0dbe12d4163941b014a0aac41e870d02da1c9427e917b26ca214241ec07501c1076e94680a503b520b618286d50fd63e2c48d447f88fe20b4949892a905b1b7c215882d0d960bac41e482d88561b7c29084fb1182213448e447f8dbe105421283190636) (ReplayFast.packedGroup 6 0x16dc48985e70db5032627f830302d2059c08980c88f8f03c486047c589662eca3ddc34f07651ea6894947a8f4f09cc353828d040d1e7e14682088f3b006c0738dc48f370674473468b86021a2a3ccc5f90ff11ba6181868a8307060c0c286e88637110c18d47978cfa2ba234ac4eb0d291e569ab87fc8eb707043ad8ac08f1b1fa483590691611046e08d8a6c8e6b1cd48eb46e98dd21d523bcc4e10a1e435493d476d8cfa27823b4c67d296517e633e8ad6886310c42fc476789ea427a353c6a7223d1d6e17f93ea8e6b1cd43ad411ba0d22d32003c11b000d1bae08d86ea8eb7046c3cb475582361e6a38ec11b0f311b8608d86e08dd3046c37446e382361b8a38dc67d15bd1c5e4df90691419077e0ef8c448e13146c758456d85b215b22c0c6090d8216041fd466b81e22342307c5fb1905175e79c926f15ad07660ec8aea8b8f1de4358455382360b343d087a320d641cc6c9930128a61acc32b857b0aa6171c3e345af85a60bec5f2457989664bf22b8c67d12e515b60a8814f007e152e180854b010245ea2afd291092e433a24cc60d081241da245c4f70c0202cc7958717108511262758409077a3cac059860d22251096204860d287d100e313943e871710442fe943e870f1044a44434d8e8e0c1a18fd3eb0e8d0c7636886fa863703dc9d441d98d1e0762107c579041d0c662a88168853f02b420141498d321ac208dc38b070e0a7c250831b02920c64411831d0d4a16dc93e879f0cd212b425a891711ba10fc27f87c309ba12641a685af1f52046c14a431d87160e1c14f831d095a245a18ec38b070e0c644118149053e12842eb84b511ba13fc245843f045a0c7492d831f08c20a548bf8fcc86330bdc27c814907160e1c14f84a1095a12d448b88dd084a22fc0b68319124e16dc93e879f0cd2222c1618697213e20ac3a3810120d64c0433a8907093617f41a6827512410c661c58387084a22fc0b6829f096a237427c8149063219ac3ad83351d7510961c3838b05a610942af8926884b0e1c1c582d3053e12d446e84ad122e052418d879f1116433c8b984270d1a0d3c03c88a1023a11220a4c38b070e10940a48916884b0e1c1c5860f0ada208a0a4c387071615c449384651116183c41190cf0292200c3a88697117e1b344908425120d1a5e0b693e882930e2c1c3829f0ae2249c170831b2522433c0a491730c1e208c9808d930cfa17ec450890720d221b4104819b084d183e1c3838b0ae2249c14f84a1095a12d448b83d911b9175e1c58387053e128433a867d1b0e046c450457187160e1c14f86ab0dae12b448b876d070e1aac36b82d30abf0e1c1c5822d02a2222c052875b241e051c38e448781e22f320a4c149092e0aec035805f08931124098813319911126705813b196510961c3838b0eaa029447a441587ca16aa1fec427219d0f962af855d12250f6618e9290871712cc14f431d89fe10fc07b80fd054e4a941418021069e16ba153c4ff06390a7e20a83d9053e0a9a1c4c4ff0aa20c760b287950d250a7e1c4831d053d0c7e21f879c863b13843c684e106320c74934838b23d2022c051809d063d0e2e93484e106320c74869808b007e028c18fc09507ca175a14fc4e10f1a0e2414f8173045a203c43a925b0a92224a14fc4e10f1a0e24275831f063a19fc14f809328e6203c27f838b116202943a28692871717447a78838871313ac1c4838b11dd0f46479850c871711247a7929b10910e262709269283622ec16c81730c1e2212153c41507b20e2448e87bb09d6112494880f101fe0a9c442438987b20e241e8838a87a751a483d43d18f860f4435282d306320c6c21f9259219e4a848b9842b012a0084489848708be3ab41f1848287a305bc867808b09d60c6418e9269102e137c1e886cd104e105c1e943d1a19e022c9488319063e0c742db927d08ba170c61f871a87170e2422388290ae20f6426f878c87130f64275838b118e05cc1c488ff09be10921c4c17305d613ac1c480f101fe03dc07e88910586519c3a3874b0e9e427c837870b0eea04fc288810107a24b641fb891087a320a427f855102c90e260b9831906360c7494e88e512222114206892b0a221e843d387770ed20ff41c480ad00ea029421780da87170f64948838b25260bac2758319063e0c7434b870909be14243d087a30f121dbc1e885c31226117422d8c308e1305cc28887ad08ca1d44a33887c8d2f0bac07884eb0d2e05cc232887d0586519c84f87470e9641bc835870b288604fc33a810111d60fdc20692d9119a205c25c8d868d2f137c275817308490e2e94880f107b213ac1c588b10d2e119415388748d2f102445a42a789be0c6418f831d0a121e843d187890e5e1dbc14f82a707a21a5c120438b878e0e2a224c40912050f6620a8387122e11241c38709124e1d9c45f8f4f109e0f643b6c44710450f661c38319063e0c740a384f924d223d43ad85d10f121db41ec808b21a51d9e1c3816d104613fc3b1886d04263d3c4274709870e4a4486792a10e1222fc0b68823012a13fc141816501ee1542384c3870f86208c7a79269109e23d4232888b0e121cc43b386cd12421d544834767a52203c42db874d8cc62342384c3870ffa1c2487c821110d91c261c386cd0f511a3633e84cf93ca1cec3b34449870e245c1c38449104613e434688bf0e12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126617a849887b312e41ec449b85b6162200bc569002d068624d81a084ab18cc4264127910e049a123c255048d0e1e2748386865f119c197455782de2172199c17327d105a616f816885a3155c19941e59e26070416881e486570bb448042a985d220aa0fac16f103902be154817303ea02bc1548a5905ce1d944ca84ed083a2cf42328a9f28ce15d43a340af855207d4057832b081a293417384e9083a2c8c45083211311061e27688e50a1902be1548173015e07d445882a9030e29644ca8b3d05ce13b420ec4e11025061e05781f511620aa4274818705d21074379881314c110761748f2b20de1d1ca33821325560b1c55388cb1415061e4a69423133a0b9c409411389d210444cd8b4909660ba4079c4e1106d02be0fa88b10226265427682a914b20b9c474835d0656086c2328a9f0586519c415909f0e8e1d2420e81050206182c302906f20d61cbc3bf877d02be510c05786770dc61b8407981870cce090a089c4e9065607d415485e705d220c40898465064226ec51282c5100a519a418c2e90822297c795906f0e8e1194a338aa48bcf0cac20881f511620aa44a6899b0426044c49c41f586560aa4458840909be05cc2f3885f05d220c416381f514d120c617484ed1061217e204894f134a0b9c10982c712760c1c3a49073250e028c3f68960906f0b1c48445e789be0cac20b840911620aa417585e7129e299c2768779058a044c4de45e785520cac20488b105d6137c2f38113106e0b140fa893a906f13ac418c4df0ef1208e16287788bcf137c20b840903ea268a089c5030bce028c0898bcd1c0607a2409c2c70ef312cc48447659142208a154c32b05521fac3bc832b24b61d942048b07157a03e42a48a868ecb2c3c55f85491175143e16685d1106d0aa63bc832b0a1e1d920a5c2f3028e2fcc08382290e261c5499f82a90e76052a3b2c813148225f45838aff0eca2172409c409161e25fc42e87a320e64a1c93d8a89119627b2287c32b0ef250842878a4115fe13a425988308a1f10242874779865622843bc87eb82de25f4204897e8ef322843bc8aff12fa0c84520477986561024450897f14861d4e17b84df03eb12cc38e81f525611c76259912a8dcf0b6c0be86ba8a1f496c448443d887a2c142048b0c887b104420b8afe86571fac470832b087a22e437986e705d213b428787ad0ea2519c38e854714591c76276850f0f5a1d4417488cb0a8e231c4e246eb8b92500a373c6f312ae0bac27582c728e2143a21ec32b11c21fac21e84df08ca12cc18b8a24887b0cac21e82e909da23843f585030a1e1e943d6870b0dde1d44a33846509660f6c16289b30146044c5e6866301e21a8c0dd814484af028c08985e704ad10f619588e111721fac4a684df05d613ac28787ad0ea2519c2328944865723843f584eb1482137c28787a320e60cac5258779136e292c94388cb14410cae47088b912920bdc3f584eb1482137c28787a120de057408181050f4a1c2c3d192f321f615ec409885f08ce12cc33b84651442290c014c76f028e137c1de80b10c061e1421e86e70dd61c74079832b028a00a43a948df8aea237a470c21711721fac47084df12fa0c8457f48e18fd62384275850f11cb15d43d0425784ae2f32470c7eb117213ac28787a1090f41ac834897e827f040408a813f084e121a46ec253084d230e46189b091b32b1c93d89d891a744ec55e48cda8f61e8c839880d1197028c3f648c7858a0f6a461c2c707b712cc1ed48bf858a4f82212c4df084922ee07c8a88917322843f588238a061b5c07c8822916b1d043aa48b189fe03ec06180bf0576185c155809d0506059a3f5c1730fd522b627f843f01f64a9406180d10c2d228628188a101d10a9e857927a81f713fc153809d0d2503e627f80f901f6027404a85510506059207dc4ff01f203ec454c5510d251fae3f5925b02de25fc4a4897d09d212cc26f81f785ea18345d986c6829707dc13240fb85b203ec0a547eb8a0605bc3f58abd12fa12cc450869501d250823f5c4eb09be1f143f0c4eb0fc21faa074c4ff0d4a49f486792a107c603a41c448a18dae0b8495091730711226e4b5889789661a52449c5ff161922464528abe83270e7c5e64045832601140208bcc893709248e582770935223ea2b802687cb0f942d4488b89723b323fcc7f9051d0796a2d81e4910b06c4350487d852e0c3243ac531217121ce3158ed290db49bc51a486b9d1606c476746bfa346117435f486792ae4a1c4a24253822a094a432c4e5003a259a430ced903623a32093c127198921462968a6a909f2134815862b206121363138631205921267a281e8908b37c4688812b1c9d210e0f5856903c91bce27084df14c11ad637986b4907b0e141bc8cfc904f209c7764839882e20ba418c50d16d61e82416c3b1007a0ee224ac43f092a01bc8d348298a8e25a2413c3631d95208e92d82951d55207e01e91a29037206c40f83631785207e760837d1991206e7568eb306e2331a40bc2e928cd06e67748e8103723352409c4ed282d203e04383c4901b256c8658986900f047408a8020900b1d1c84f83f7279d200e117828e8ff31a243439164848f000c12347eb8d8e1f34306925d145d1f8e3f18b6916c23f3a3f3c2eb0fc30bd4a2c47d5a7861f9c22f47cda4ba2afa181d25d15c905a62f390a08227) (ReplayFast.packedGroup 6 0x31410282090572072414786890c2902be01486f32776137c05786950dc20bec87082d31e72192c0cd80c50826082431f8580815f02bc39646e18382079429240af85f6431c1698f39015e1b8449884b30ea71e4c4b046e185f6438437084130c970b4c8699173084d104e26f819b023a03141028209057217ec321828f01be19d403c81cf0966104c32546e189be1b8492c82a10f8d1bce014872d0de600a2399c2f70dc1079605181e48e5b0bec29490c68dff190c10446f385ee05bc37040af814602ba370c2d309be434c8b984270336031410485fb0e39111e26f89b10dc225e2195d25d12b1092626f81fa8483105c4d140af8382444442180030f4d00a601480af049209040b78447129909061208447015d0906124802902de09044cd88330ff641cc19591ef042a24e2195c99b133a1a0c7a7893884830924014816f015e1bcc366936f25221f042db8313127203c417c866326ee25bc4af822905920904195872c8de70924014816f132a05bc4ce942320d21fec83990cb0cff08b44af4249815e111c05780290cfe092437f841709d6137c0b786f3219e47bc045892f0b9a253c337876f0f4612ba379c0af049200a40b7867f0dfe255c2e48f4f125e1a0c3f8877321a6022c37946ff82de111c4aa4249815e111c27584df0492105c3e28832849300a40b7867f09be092420489a2849312cc27585090f4241ac12446e1882e225a33fc029015e19fc37090cf01164a4407886cd0b6e198c93e85c326de1f0c0b7892f21c20c4c17c9377128e2514164822904821ccc3b986f38cde253a370c0af088e00a40b7867f12ae12cc7a7892f0f26253a35fc409112d19fe0578825015e111c33f80291e9e05bc26f86bf0d2b25e425986950d8310244d246bf82de1afa2a4c9330a9208b449846bf85ea13ac35f927b0fd241ac83486c50cfa25c235fc4df127612cc49984090d2919fe014816f1e9e02bc92d867f096619644d2467fa4b606e425986588373137c10881b88ccf01e40e7465989be13a40fbc40903ed192e2758bb30d81179e08090848a4b0b4c0518815281a47a2287c2f527f90f6687082f9052e0c4a12ed26f250e25bc4af80ff04b906864cd8411132900a60d0861b00520f6452c8a5f082251ec3d0906b20f649744a6925b14650f66287852520d20c84400877528f61384208835113360f645a44525967620cc2ff84b310023b743ba84b906a251ea287c2f50a1e0bd459d85ff0e3908963d19073250e3ce44af41a1805202bc0d0822514c24f644a686cd259e3d645194225834200a40578447044a1b341d4c4b3189a3b8a112cb3d064226720d0c029015e068452c84e909c21aac259850d24de1e843d18a3320de41ac83983a9276e4c0494381010cea089451241a18052068492d82f509c2143c4528ad4834302bc01482f509c206844ca850f8c1a1c720d0c2f509c20c8425992cf0aae51744558ad50f4619d40809073044a4a1c54f40298bce14940d084090052143c534460589721fd22f3c0af0a4a0684014844708121d4c28789a48a4b068401480af081214947a78a128a4b3d3c20484df088e06e649d855709661e8c29290731e7206e219fc69512650686259833f034200a428186d309723b8a2b4c01d15c9149600e89de875341cc92d8f3910cd0cfe25981a1086a222a181c4b11295092683489a283430684057856903423d6405741a189660684057802904920c0c19f84df01f21a544a3433f8a221e8c839844710cd0c0e0578029067e068412485110f4241ac26f82f5225641a42fd830305fa13fc8fe9365033e149432580d306490c0e34a89708493092426f83a90a221e8c8398f4f06050ea600e8a3c8607137c93d801d1369092626f85110f4241bc79587a320e641ac181801d219608b453e41a1896602bc01484df03423ce446f85110f4641cc3d0906b24b641a44b090cb134906e694389ce834302bc19f80290a221e8c839925b1e72219c3d0906f25b202b40d080dd01be0274051918d22c6009c0d48e8a834314443d1907324b63ce443387a120de4edc080906b260219d417c90c705a6137c23386490c96179c12481a11e9e4964999845908b61c1440d81b910c6293c51183bd0cce0ea22f3c28f0572160405181ea8b034ccc8a64569862614a61168296867f0cfc01485288a4b3b4c0f98e8a8a1717242e68942805312cc01480af07571b342db888d24b10ea628887a10eee41ac2758581028e0bdc6c993010a1619fc3018659020622d219fc50308723b5a014c4b3005202bc16a86a50a060cfc21c861b1e9e49642b490cf1d9a3b4c757845b0a8a244c39083e307ca120c6124029815e00a41d48825075508ce0be82328757105c20484df14ce268c0c3c4b3030d0ea620b840909be4f64259925b24de2b8a014c0af075200a421a8ed680530b5429280291dad0ea605786cd0d7e1b84014c3ab096614443d2870b0f4241ac83787a30c36137c23383a90bce3ce4302895510e2299c51584ed276e4b64304930100a6040c33b80288c0b12cc28887a120d618122f3d06b0bce1816834857513450eae259861b09be0ea43028f391e9e433c8c680d509721bfa1d4cedd07560ea466981bb1dcd1b863e180ae8d7f12cc445460b8bfa253a302c82f0bfa21b22f3c955003a28ea2c4c2c5058e282a2b4c0470d7d)) (q (ReplayFast.packedGroup 6 0x49f42b285f3039204fc0e282c507b64f8430281a0838b05cc5048a03139a12cc2088316822700a41298071853a003c30984eb05d601c42c481c502e6044c20e8b3c838b154c14e4071844a140c36e802905fe070416e80a303ba0cac03881eb000607142dc82010cba42f413f82732496314a309c29d02e6003c01481fb0b1215e49f094230c0b054c3a3455385d605cc1ed429d844a003c014829d02de18121a7c22d150d0a760148011044a003c2a9897d09da184c1a7829d087a51ea1a7c2250c2612cc014843d069d184e112800f0c264b3c55e46138052089400781530f42155c1298b068aa7089400780290aa61816008897c8aa7028c16e8225001e12cc2768553157a041c17792890f61154e112802923de08dca1080ad28550a763d0906f11a644ec309822115b5089614e816f005200440078503044a1bcc49c821f13350a76014801105390d4686a8682853b00a4112800f0a060a740d092cf0de60d4420dc4e508222b521a8c2d309660d4479c93330836104450486051549106e59d821f14050a762758029044a0bec007850321c21bcc369929101e2106c4cd8995127251ec2fe87a10f4641ac39787af0d8e25bc14e82a11e7241fc4af441b8a06089401482fb21c21b4c3d384b3069f064c288422580520bec11284ff23fa4d9420d4225869e00a49dd8225080a188400781ef0dc2192c062855301be1034333434f80520044014872d00520bec87086cd218e1b841128621001e07bc79c8553081a1b9c270834f16451b9e25984eb0dce14344af899d0dd721ec3d1434f8c96031403c834f24ce047403946a785ee1a9a373c2f709661a9e38e83f725611a1e452896e8c2724e489d89dc844b089437d802884bb198c12e422580520044366800f0d0e05bca11899d09d612cc30982250a111a1e014947b0e5a3ce400786cd0f421e8c8398687133a4a1c4af468782a600a22a9cb3d132a23a450184e10aa6155a309c89712dd17de2e68b1a8bbf0b142bc400f801e13fc3b180288af313ac1758778888f225c4ec4253a19e0254948817b04a603142db89130c761e7a222c0fd0af21e7a1d2c9410ba226c21c5c943219624c209fc2ff22bd02be32886530aba17da054c2af27d5003e054800f02e60e2a038c2dd0146428419585ee801f02bc3d687510f4641cc3d0906b0152003c038813e86570b740e080a3108504fe120817305d604fca33832a84831024120413f88ca04fa0eec1c1102904fe175817309be230c3758446815f02a4007807100521e8483587ad0ea205cc1759467065602bc23284eb05d605cc26f81dc815f1eb43a8817305d6519c05181690fda20a2054c0af00e2003c054926112d5003e09f8173001e0e2e26f82b789664bfa13ac4b328e504fe00780af0153137c25984eb0a1a1fac284400f801e04fc3d1907309be1bac0388029015247bc110817309be0e2c49d4233854208f2054c0a90442250a0fdc2ff05ba070405190a110861a9c15b828d267904fe00781730f5a1d443d2870b00e200a40fd88bf23de05cc4a084b3027e0ccc49841fb82e6137c05484eb05d607764118173083a250a054c2ff05ba07040518815214208dc0ee80c1018a08d40548020801f1e8c03880af001e41cc3b781fb130e47bc867893512fe022c3bf41fba4f63d3c49a400f846601c405780290fd626144bf84eb0f4641cc3b784df001e12cc49a81fb012d08ce01480af00e208cc3d1907304ea47bc10f893484eb105c26f8987119a49ec49a42338bbe25fa09fc2e105fe08bc0be91bb027e0e9413a84450d0e08ca09fc2ff0c261a241048803018a04fa2efc9850f4641cc26f800f126a49ec4c3876f03f707ec3de457981ee097e06080c5004107ee3d1907324f6261c4c285c3122619a4336828d25221e7c0608252801f0bfc0e0854f001e20540ee822f101901c626f84ed02de07ec038825f0bbe15e22d6c5ad1225177e0b784ed0f4241bc89d822309c915e612f80af02de13b43d0906f227601c427284df0a262afa16fc16f09da137c16f425f82de13b412f82488ad31b6c15fd27d0e421b9a12fc02902de064a038c02900e215a40b4816f09da137c2bc81fb05d205bc27687a10f5a41bc3a8913b28ce119400f89c68327054c3d0417d8d4a0b8417f822f057e071c8dd819d03360e940be8193073e177c12f4569805202bc038816f09da137c0fd85790a061b5c174816f09da137c3d0906f227615a425994730ef20b144f3456982de1e84837906b112a364c96c87a320e6153c2e1940309660a648d4856907f23ea22bcc16f09da137c0a9857885bf1e843d182df20de41cc3f6913b01462362038c0af00e11e7e17f8209252e1d960cd817a848f471c123881482d3028c0b4415385fe41bc83593eb112a0abc0e3819b02f623740a942df8f421e8c837907322762b1c8658a7680e301c4014425382f619b433480c503361e7a038c16f0a06094c36b90cf012a4a4427684df08ca05ec2bc906f20d64b646c9889524ce066c03887cd07f23a6a129c16f013f08b42094097930e4a6c49a400f8d4a0bfc0e082df02d2003c04f8097018a0084882825288270a6c75540af805202bc20987a70ec90cfe10f833e8f4f0bec8638465052d1dfe2e6866e8ecb140c01480af0b5d1bce17d8695a1c247bc369441380520bec325819b023a) (q (ReplayFast.packedGroup 6 0xeda09fc113082e13ac26f87c503d5044e27584df09ca044c253904928ea20043ba8509081208b455640b989d6137c0078503027e105c05c84a70a121e8483588332092251c379833e8173003c26f813f082e02e209fc4e51352129ca3a822d10c9027e00e816f012e003c112850303ea13ac26f809f082e092425385090f4a04f6377827e813f140c0fa82d309d6137c4d48941094e027c8048f390da6259c94882c9030219ec078813d0482142209ec7a10f4641ac39782330d89027e4d484a709d625540ee89a2803b13ac04b84df001e0074112813d082e4c2441787a10f461e9483587770e16027c25381a1209228d440c81012116496204fc4eb26121e8c3b787a120d6105c26f882f013e206409f814924b2434c2e69117011601b433785350c1e2b7a09ec22509be13941788187044a044e27284df0d7e2d32029c0c701110076275800f0226007498487a10f461e94837876f0e1604f420b84df105e13ac0078503047a1bcc02980b9912e25ca029c41709be20bc275851322764b649db889913c2014c08185cd29122bac8679291011603c41eb83d509660efc0a280b900561b8c380423d946e44ec4a8401d89be1394178801d030f129c3428f02803b137c4d484b30039044e275800f0a0607d408993090f421e94837906b0dde08f40c3824904ff19ec3034249843e24f211ec41709be20bc28181f5047a071410f892e847b105c26f882f12a2144c53141138a0607d416984eb09be003c08990091e7212cc369850d25221e843d180f120de41ac3978249038a25044b38181059208f41509214849326a40c3c8950336192a089c4df001e061c25381c5022625520c3c9a9030e29b20fac2f90d2906861de85fd21561fdc1fd846f05461e120a4c9e10f5e283209fc2fd0382068204fc1490f5e298a04bc00f013e04fc0b781f5012e13ac7a782491032031c044827f219e4a4407292e9084e037c14ec06d0a6a238c321927c84ff129c26f827f0812142422387a10f2641ac8248ac684ff1f3485681688493129c13f8273049109fe25384df0fc220043ba850908122afca3a822d151109261248a43271a05a2124c1dd14961e4c4db42018cf62df204bc00f013e05bc09f81f509d608040b784a709be1fac44d81fb04a6025a100c16f094e25240ee897e83eb07d44c041f796121264056808883eb137c0fa80c7161202242048897158107d625984eb148a2c240eec4df03ed04fe04f800f027e07640ee872d094e0764169900927761b840b785031e724ccc0fa89691286060410086c1004d080621a8647039e12fc2d18f4883eb3ce4253867b0dc22df43a9893083b30b4c80480c71032022492c92e903b2445a0eed3bb0dc205bc49e89ab09661e4c4cf413f82de077409f81b9844a08b417e8297218d04fe0dc882502de04fc4bc9475045a25a209fc16f027e1fec839927b1e9e152209fd049027d06e617c87c1094e139c0b78f4f0372250c108895683733d3c79c84df0372142494d87a320e60e2a0dccf4f081206e44a741dd83ba4f647a7822509be13ac0f587fb100241cc3ba81f5081212ba0faca0d24f62d3a0f5d25d0291077625989510cb2267a0d0c0c7273620620b4cb0f24f627b204fc4df001e027c0d084eb096614343d087a320d641cc0b480c710323d3c0ee904903d6433c9508095022e04f20f5cf4f011223620eec4df161227bc937879315822c54282811107f905a626f800f013e068427584b30a1a07740b484df096614343d190730f4241ac82481c5126a25ac93d8253130d05a63d0906b03f605a416f945083bb137c275850d0f4641cc3d0906b20de26040ee926f112a073493d8ac1162a50240be829a83430bec87081a1018e206492c90d301ca109c03081d980da1bfc06f41a185f6431c3e086e109be13ac0d084a70a1a1e843d187a520d641cc37784df209207140ec897924f624ca0ecc2d31e7219eca0780050b3a09e42c041a189d609243d1907305f61f0437081d905f61f043708f3903ea1ccc4d5409f8a06003c0f584b30402137c0d0809f04e7433c04a92910a0a05ea04fc6d7013d080626f800f03d613ac259850d0f4241ac1008981148a11245844201838a4d744a441eb801e07ac9ec8f4f0402129c26f800f044a068634781a0844b1414325420189d609243d087a320d641cc38b927b14de41a45a741eb83d6137c27584a70a1a1e8c83987a120d6071409e82f91e721f049ae886683d713ac7a782490f4208043e082f903d508063d190730402076634781d9000a49ec3b642018f4641cc3d08f3903ea29bc2ba89aa83eb49ec94389d083d71a3c00287690aea15c209ec68f027907764c089ef24de1d6a0e2c2f703e90686275926f0a1a1e84835813d029328dc8348ade827f4d744a341138cf65172038c2c705d651cc2a3834d0e9241ac8398149288500a62fe933e801f00a4008829d001e01c408981c523de04fc16282c308ca273209fc13f02e60c1c1ed874720de06840b984ed2276106a0e2c11300e200a40b4800f053a04fc0b981c5127225bc16288d727910716275800f053a05cc96789dd058a427c9f083db0e8e41bc96c83f715a9044e007829d00e2044a09fc2e505d225ba089c17309d60bac20e8add259e2672038c50300520894038811323de0b84352829d02e6003c17586db0b6e) (ReplayFast.packedGroup 6 0x17e444b84c51fde08b40568aa10bce47d209ec17d0177007400780bb027a00740a4816f027d052625384eb03ba130c9c0809712dd04f64cb84db15ad02ee0388113017600740a4813d02de47bc10f8938827b00740a49259219e02540bd8169027a1ff20b4c83302d2188c0cd87be82d34e044a64149933605bc9c040bb80e2044c00e800f168247bc10f8a0480e30074007807102e605bc05d8b0112fa05f455e9475069d02ee00e8113001e02ec0a58169094e052456e9475045a2a9a0a4c4e109d63d3c0a4904915aa2774208887e82d32d0c56b8f4f05e22ce450287f7215a1a0a0a5cb4115b651d41168aa4829313843fd880120e61dd434185090822280a05dc17d00e205bc00e8113001e265c05d813f92de51d433f40bb933a266c28181f512721a0c3f4906b106616bc4a64071801e007403884e1168602ec11681d880e30074089800f027e052c00e80710292088c5834149803a519425387a320e601c40a4822d003a1c3c5434071960a01c45a4414b801e0074089813f28ca1e8483590490f4641cc281814b09ca2b744198683146647ec4ee414b81760074089800f027e51943d0906b02962d244198232829702ec00e8113001e04fca3287a320e61e848358503029620cc34181f500a626ea0a5c5030e1e2a9414886d3061d04fe5a18b4116720e1c7a78a0481770074089800f01761384a118b491686042499f85fd167902ee00e8113027e129c0e29465133626743d19073017625f40a4c2eb2806189c89540bb838a0074a3287a320e6129c05d413f801e0074089899705ee2d0428182250da62c0438e86fb0bfe296a089c169029205a408993d9003a003c09f814b094e080411e822d177a4bc40868a7a847b130c2608097157908060be8112829705f43cc411382d204fc007801d0296129c1d58201047a044c9c092f1021a25ba11ed381177a257a100d38112f9057e36683d8829713044cb92cf05ee2b5c0898aa102960ccc1618747213e41bc2fd815f015a08042ba8a5a84031e7c94841f78b3a19142d64169827e138400e800f168605a40b7822d133a0766553817d28ea2b7204bd049021a025a0b4c13f09c200742618169133a003c5a1832f02fa2b720b4c00f003a2d0c253810905ee2f2209fc1d9027e0526116800f003a05cc0b7814902d24f64543827328ea2af20b4c16f02e600744be895f28ea1f0417c896e829309244cb413f83b207dc0a481d9027e07dc00e800f0af20b140b48a04827f07dc00e800f029204fc55041f785c20074007820103ee51943d0906b209208f49ec8113157908f6a3287a120d607144be86870d9a0a449ae912d1299080600e800f047a0924a3287a120d6412410093d91579080600e93d9040109269ec8b00847b0b840a584a7038a51944be87a50d9a1bbc3c386ba82970b845808aa1132e1b349b793bb0622281452d82f90592052c56b41d983b200740078173029208960388b4283b308b40ec420180a6089205dc99d0cf6097405d41f7960212cc2eb41d983ee05bc00e81d904022a1c4af82fd218e05f414b4201894e05bc00e9475047a05f41008adc8483129c100423d894e08044ce41d9801e2c045a18aa1132e07649438b3904b6296a112ca4120d22bfa0fbc00f003a07dca3287a120d641240e2822512be29ec9ae805314490896007801d03ee51943d0906b209208943878adc844b007400781f7038a0894a3287a120d61c3c9ae823380a62982112c70f133907de2758b43154207ae25983d083bb071434341a1884e05420bec505011202fc15d861702f60ab404e8427022e0a020a2c21d1281044e11780ff09361fb200ec01d02e6137c0a48f4f003a003c089817309be05140b984df117e05cc3b684b30ead044e089801d001e05f4089801d001e12cc11782d902e607740f582ff23760c14281856903ed05f60d084b305d605cc26f8757225619d42fd81f7044a05f417f82090abe200a112c1730bbe26fa0fbc4df043a0bac2758173106e28620f5c9bf044229b20eec4df042620e450b41a182e610940c3c213141905a6182850304ad05163a78775056d044e00e817309be003c0898149028a137c0b98579058a47bc4e84113803a05cc26f800f02260526253867b0ead044e17584eb02e6044c0a2c17309be04fe161857882271074559409f85f209bc1ce40978d0a498a00ec09709be003c275801d013e044c20b813f094e14243d087a320d61ddc0d09049157d04fe5608b090f5e3d3c3fd89ef0ede41cc2e6927b0cde4a0458a411389ca2c4ca3a822d151d027e00e84eb012e137c007809f0a0a10f4089813f094e14243d087a320d61ddc83988330342290c0638819046e04441fe8168827f07dc0298a44822714142758b13161a129c0ee8a49018e206411b811113e6109c94d90cf1635027e27584df013e105c08984a7038a14243d087a320d61ddc0d0897e8227105c27584df130205bc984882f0f42291463380b9843e27ba04fc985038a2c4a00ec4eb012e137c007801d02de027c05c8113082e3d3c09f84a70a121e843d1906b0eee1e2c3b788330342412451a89df1032173408090d301160f5c33d937c827f003c04f8097003a05bc05c8f4f05fa0b4c281813f018e2064804925925d2445c06f806d00de10e429a82050b8242c43eb86150b0e1b4c489916f08b6)))) (q (q (ReplayFast.packedGroup 6 0x49a411682d506922a3c41987fb20e6003c1c48a910d0602ac4e44389a526003a1c3d269001d0d26007842f06920d3ea0d928d014a0aac0be874501ee058c9ac80d88693083c007433f8bfe2ab219dc8811afe33e218bc60d11250bf6601800e85ab0bf41168173001e4a4c16a42fd845a003c18b9293015605cc27482e7083a0bf218bd29306922aba17ec21313ad0b96347876900090b7e347800505bb19ec3cb42d584ea28b215bc4a528e50a8e2da8734814f10bc05385e90bc6233a14ec42f04e7029406e42538cca1a7c3ec87db0f1641cc23b422f85e6481a10cc52f23d90636013818d0cbd0306060809a841f1d1407d4141837e05020eec2ad0f9106fe0df883d022506fe1b9837f070234020c1c06722364b8a0b4cdcf1b7204cc649415f9a2650941b68d0682833e0c6884105808e0cf2081c93f03022592064c07b00f2008205ec2df148e086458b4071a3de08b403840b181824a5a04fc1bf0e0501c6038815f0162274c04f89e304520b8405e92a127ca45cc1c48a14817b278c4e989f1127e05b40b440b1813e01c494890cf2542025405880bd0192031c40c92e901be0a740bd40bd843a02f2058c0b12522027c14a8045020a040c0b68ac3020e060470e90f501ca4d840368140820b2a340b68964820708744c140b1813e0a54022820f01622a3453f8965058a4ec2058c071013e011414a81dd041e0b24058897513060b949e4867d0e8e41ac9a289a081630b2446d82f709f22b0c44f909f05520c1c41a810502061d1c570906f20d6180c30492d9260202c41fc83f70cee060c0138f11086a43f20eec09f008a0a5410781dd056e2a32107c6a5219e4a84738833f03aa13fc1c4880b1d450776164809f041e25d44c1895303ba4f22107c09f11b60c5c1098ac2813f01c448c809f04a601c204fc09f13e202f61088a46813f027c139821d13a6270449f82c30545026604c822e813f09cc0b68953042624fa038c22d00e2286c55a80bd162e0b5404f8aed052e19f4178822922ce29c48e887390e76143c3fe9348813f01c4a0380bd162e0b5416e9167013e26b492d80c710322d5c119827704f6083c33d8f0d03623d6a04fc071017a2c5c50d8ab505ba0b5435292692522433c078833b013e0bf40e485fb2162364c2f987fb12261cbc3a6433b8c464a4217ec0950eca082216ec071143608445384233a31a35fc06b420f8fa6361429a4071845a083c9348233043e274c03889e328ea19f450a8011099e24fa038c233043e16840388011142a283c256867b190242aa038c20f04660bec10f82d50b42281c352893f05ee4a448678bbb012a285450785fd081641ec03887ff015a1f4404f8637057207242e1817b1226066c08e866d0ff108ce119817d041e08cc17e82d510f908ce119833b127d08ce10f8a0713820bcc1198a0e857f09a4362420f817a0b84a0d820f069e0afc3908ac305c21b6c33e86bb26ee0b721a7cac305c21b6c14a867d0d7614ec16ed1a51f99083e16e82ff219e0254170941b25221b6c93886bb0a76188c0bd866d0cd2066c10742dd817a0b744f8434d82fa0a52187c4ad061d0cfe3478ae700090cee10a8952862f28e446d8a2881d30b940b69322817b03a405e929316890a8e1518a0e85b7072485f42bf85b61af213ec40f080108be1f883ef06760f0c01042278d322342074c0bd05c20884a0d8a06817b0c1405e8227045e2bb407489ac845f0c1411380bd0442278c49f80e98db619f42db80e925221a3c4768fcc844f02f4113822102fa26b2113c0bd02fa24fa05ec16d017a089c9678aec844f05b405e8221274502f605e8305078e1b6c1118a1b156a084c16d822f14e20bfc8dd82be817b02f416182e902da0c1c3a3906f044e08845f984e4844f43c413e89e2817b0c5c17f82c3060a0f1c174816d0d4a1b6c18387490e5e0b8493e85b70cd21c843318565017a089c9c3432ba3ce0a3a022c2e12506011218bc2c305d205b4183874720d60c5c53893b914c90c5e0aa82a304362d42189c77b04490a8e40482a2861f19ec78f935c85bf088c5388f4f0426286a16ec215148d0ade1098a2885474aac18382e712a508063068200853f0c4c870822d05230be414b427fa37e443a12ec2f704b722f490a4257868218345bc84730202133414f923282f305e46c880e08493096c93d423da6c649ea119c5ff077a102c100422589de0ef4203891e840302cc7f741f589c6499204bc09706a503d616c8d6301ea06820eed3e30e8d076645e922c82d3419c9f4414ba68249aa0a4c6cf21f104fe002909b1dbe1a6c774413d8c5a3b9a089cfdb203e0dec68940ffa2024424a0f40978cc2025a05dd447170a20fa04bc59121fa0822038c3bd0f65003e089801d001e01c405d813d012e05cc5808abd28ea4a4407f8a86812f0074007813f012e2b6c55e822d09d629ec161909f0bfa2b5204bc4a709d60bc4342809709863c0a09fcb41160247bc1108a04827b007405d813d02e605bc0be897c827b02ec08980710a061b6c1d440bb80e2044c00e800f017604f409f82fd094e0b54275801d001e052c0a487fd0f1e05a4261901b020211d40b14169803a08b40b441498cf605220b4c4a709d619ec0a488010eea14242088ad528ea2a7a0a4d04921562b5209fcb4115ae2ce420885fd0f5e1ff439d8ad705e2) (ReplayFast.packedGroup 6 0x170c06c842f053a4cd4545923d12b610fc0a9804a8137129c2588a8b06362a1200ec00f0032063414e818d01360074161800f014a036421784eb05d60ccc84f87470e9217ec835907324d619d406d84e101e6425c25084b10b86171c1f7923d0c9e26348f58495220d036e007818d003a0ccc3a7877501b2036c04d89a513560c6c496899281b712cc00e83330e9e1dd42888405031a003c275874b0dde0b0c84f85fb0bca23040fb864e815305f494692a91d55026e00e82c3001e006427682e9255605c43a380ad01360634052842f01b620d4031817b17c60aac054418d803a0c1411685030db60c14209401d870e0072047d29d27ea4e82025c01909be4edc44a93011582040487e938a803b07ac00e404595762b1423289d8806311244f7401d8032003c018829d003a12cc0078513162a2c3c025831b0f42248c57e401d8032003c018890d0c4208b400e82e10bca4e0c02285eb0cd20a34259929108b610ac73c8edb07fa3b72025d06b20de00640078031121a27d411680a5085e0a744c392d91b262c3c1fb818c8063003c00c82d5009600c40478b1b158e261c083933f0bfa2c3a047c22d001e02945e685030db60a5425985b708b63efa025d293009500c60be80308097004458a403185aa007400780190a061b6c25980311636261c58a831b07b211dc5874031814a030413081ef074616dc93e8bcd0ae60674331845d08b6188c0bd804b1fca35640188dad00fe00bc047819885ab003ca3a82d525262b1a16ac17d28ea129c116801d001e00640f785030db6144c2db927d0bda0e8c17080450cc615cc0ce80c1014a2f8c0bd845b08ba012c6ac8f5300623f94017855b0e3d00661c3800f0032029c00780190a06186c16a92930db23bdc107854c85ab186c00782d500320d2428184e7094e51d494986d91dee0bcc17580f302fa28f2179ca490bfa290a16ac2d5001e029c00c42d5870e186c0078503252602ac36c8ef70bfe183418b821314210716107834e814f083c217834e8033006405384eb05aa003c1c3894905d60b0c84f83d501b214144a8895706360c0c07940a7803208b41c380a712b609d41c3822d0032029c4ad800f0986086c4b340a783d613ac00c800f014e0e1c007898712fe141483483ab10021dd428884a70962260418d897a814f0b0c84f83d50c1a14144d240198032029c2a982d4814f006416a84ed001e0e1c05381c506360bcc16193e90e8e1d3c84f906f0eea0bf42828a6914ae103449242fd8a8a12c428884110832299a179c00f09da0e1c05381c50636292c5218a3f0a0a104425883d3149107161c382d5001e29bc52285050586153484f40a785aa03645bb82fd10d1006611680a709c20714190800f070e0bcc5548a89063600642588a9485e7154c053c22d001e0e1c19082f30a0a2c3c053833f8426284a053c0a7001d0bce190822d001e0f6c19f855f063615a4179821b16a915a65568a95106612c420c946885e7003c0528bcd01e20bcc27682c3043623940b88499015a12c4386851100ea220a2afc21b16990cfe190822d16ee042419f933e87b70c841c3800f0abe15a418d831707b62bd46c984b128d115a61c38b088abf0e1c0848317267d0c6e0528429063507ae27084eb03d5155e055800e87fb00d41fe44b99002485223bc7a920f50d461a88476863710941e1831a881b103452b8f2b13250c6e94e84b9066a0c6c06487bb02f5154e37585568a9301840904547a31a3cdc0a64163a206013c035816282ff05fc328453fa45e440c15bc06b01ad090626683fa81b3090406c8507001e14fc934822d056e4e044ad453f801e090406c8507045a4e04261c0a5098625a2283c00f02de05cc9348c0312b5090612085068a6b05bc0b989868a0f003c93485070472140c1c486d70825144e5de9381130d141e007926902e605bc1c4898728ea05f45634505814a130e2f28b7b122611745e640d9801e10bc06c429d818e0a7208bc0a5085e0a7402f80e081b3003ca0d82af05564a3405284670e8a489c0b180d925d200e408b443d8cca10f224dc06101bd0f561ea84c312a90f6e24d83da882310342088a5489d340e477b85072099100e30d8a430dca29220b8c17128250ea616384e109da0ea420190e6888f1a14223416990f205a20d2c2ff034909f6277827c837f12840df44df82de22ba1e3c2d5145100761e3801c89b702b4799446589ce1192262c2af1ea1130e1ea860a897f12fc0eb8d4c897f1cfc7a544af8a7e159433944a58ba217da1d4c4e107510e8e170927d0bba0e8a251c7190c39126e20c841115e91266594832114a911de274876a88eb13ac1d58508831b06040c6446f9cae409c2358ffe88cb128c1ce4449962a1a0c58944478f2a412221ec7dd28a510e617482c509da2422123c067274d070617f81c1048d023e391808e884b10a489e441d8b92307205dd44701762e145b18b8e88370fa406e441786d6400a204ce4f08e23fd2200c4010c4e18ac81f4401a08e18c482043fd8aaa16d4a3f85d287b72bec2068b0c87b32bf420c8b1a87ab18342ff89a287a3456407043bf80be01f200cc2f300310eae4c2841112fd0ea6316863318c50e7627086830832455a16ac2d5001d0bf6524841114850b5616a82fd24d228821a4c38706920b5417e8a20871714e49e34349801e)) (q (ReplayFast.packedGroup 6 0x3f1c1758a6302ba293a055c0a70a161eac7e385fd09ea4ee43fe87ff0f1e1bc4110816301563d3c4df41639e9e26e2055c40f09560d0413e83fb015a13344449232814f3f1c3d58a3f0a16291433d80a71482290c2fe83132155029e7e387ab147e142c5228621085a186c0498a43014e02ac17181628a1722b4887450980e20c5a283c43713e5094e278867b095a094a0aec59f177502ae33d80aa828713e417b814302b9044e17481128a0b12b43b845038a5a4e72277c4ef1386174452f44ef8b9617244dd44ed8a1624e42e5899c874b0e944cd44eb821204344bb44e98982485a059c1bf07b602cc1e3417f885e05fa242c2d917c50d3e2b085670ca9095612a884f0c5a18d4827428384823cac141410386ee13a2079c34f0206259c24280f2813310b404c400f801e4d6a05ec00f017901c600780708463003c11844e9801e4b5a273c00f280d1386007933089bf003c70f44c3801e227a25cc00f138112ce00789528963003c53944a7801e2d72243c00f168d108e00784228843003c2104477801e29fa23ac00f15b111960078ace8893003c5614439801e2bba215c00f142910960078b2c8833003c4d34413801e2c42208c00f16ad10360078b588807003c4c743fd801e26621f7c00f12e90f6e007896487b3003c4c143d3801e26b21d5c00f16310ea60078b028747003c57c439d801e2c5a1c4c00f13a50e1e0078aa286a3003c546434f801e2ad21a4c00f156d0cce00789e2862f003c50e4303801e24fa17ec00f141d0bce0078a0685ab003c4f8429d801e286a146c00f16a50a0e0078b5084eb003c5704257801e2972120c00f14e108960078a64841f003c52341f7801e2d120f7c00f15d907ae00789a0837f003c5554193801e26ba0c6c00f166905ce0078b2682e3003c58f416f801e2a620b3c00f14a5050600789fc8207003c0b38ab502062a3c8df93810281059e0078ab502da2a3c16991bf02ce14848048aad09f628ac55887e51eb22a020b3c00f156a05b454782f724d22a948df8f4f13aa1b3c55c825b0283443c5584103860a2a3c17580f312ce040c5588113a42a200438c944c8207003c0798967156a443c25b843315362a3c0b684b505363a7a079ca8f001e2ad47e38a2b04263d3c4ea40ab8bfa0d04254840f0155036e78a87cb1e21036625e83b88153496436a409b801e2c64054809b096e2c52053c341081e3fea04dc00f1632029c4c38fc7149602a4250809b15fa13c433d935d0ffa1ffc587878f0de2095a063c7150f1e2de2055c4ef0d921ff43ff878f0de2090423940a98156261c0548b15014f2c3c04d8afd06820bdc25480a7242902ae0078b1909fa49445838fc7149602a458a809b15fa2c3c28e84371636180411286f10ffe4d42054c00f163213ec94a409b801e2c64219809b0002261a04dc09b001e178458c40a78ffa1e3c0848b7881372c5417b809b0971000600080a7013a0532053c0fd0003003c58c8001221e2c52000c00f014e2c648b5822d089e2a44000830128ea2b1a000c4fd22f64a9400040a7801e2c6427e814d1ac6053c2a58a91055645f4563816701020a0ca3a8b1481371e4438c8109169608b40078b19086612f458784ad16f20fd414d8faa811f01ac89040518baa0144002408989f24c62022c141037e011408983771fc101161c1943a8063003c081401d8b9617244f540199616003e00c8173070e00c4047800f053a003c0558031011e00743558011018e01144f7844916122c4c3f4906b0f5e02245604045801e02ac116801d09c2129c0228a8f13920d445444045803a003c05580a5011e00c43b184d328ea05f42128044811f00c400780a50182026c00c800f015605bc49a8c0312b6506c160801d09c2261434187e90fde1fcc83587310eea029c4c0897f08ea1fdc25882a1011d029e00e801902de261434187f30eea138425384748137045c30b4031870e026c00780a7001e026c27580ab003a1aac28186d90062292420189b7085228fc258839c8063003c30d85030d561b6494683490596138417a83170b1e1fec83986b30b8600c420284e908b25212018c2f5001e0c5c2c787fb20e620043ba861b0a061aac36c84eb0156138481c8509115a129c018409b8032141c04d801d00324a1c3f4816f090d026e00c816f1291023e04781ce81270c5c179401d803a0e1c1c48019001e036429a820f1629012e3b887d90fb641ac39792770d8900761c3838909d6006428186d91636003ca0d8c030a6a02ac1608a9113ea2c3c2fe801d158e51d41148b150022292c30d8c850e85007600c817d0a690066259800f070e00642818389003a0a7436c80a8803b012c00e822d001e026c04982750985024e00780a5085e0e1c116801d0712155c8c7804b2762036c0798a7d1506138404986a70b86075432f40f380960bac27580f30032003c06c8389003a08b45598aaf0636054c54e87a11245036e1c3822d003a0e242ab918f00964ec406c801909d6275c4e889c70326216a04dc5570096007411680db013624c206dc04b07120074116817101b613841108ab882e3155c1c4804b003a08b44ea83a913ad036e025801d045a10e404dc22112cd012e1c3801d045a003c04d8387003a08b41c48a9109c213ac00780a5003214343d087a320de41ac83985571392463c3418093151e) (q (ReplayFast.packedGroup 6 0x12ca0dec67d05e208a4835873727c61c0c3618267096606f494541bf837e060417e41f58cfa11220cbc2c7059a0b5207dc07101f610e4116834928ea103207dc1f5032e064c11783ab01f602fc30b80110962028c1098316845f13fc061934c83eb065c03881b90325065e1178241028e01c421c82ef020e065c1a482290df6438425882b503ea099439c850f0a4a0c5a0fac4f9096210e408382ef0cfa421439e873b0e321ff40b081f90d91065e03882cf0872041c80484b10cfa065c39e871903e90906038809b02da4b3c21c422f80e21b5c0f786cd087219f4267822d069107d6117828c83df14d4288828303de090493482d3029e07dc07881f482b30bbc0a38703037a0562120c511050607bc14e8241061a51d40088410861b14d4288839d050607bc1e9816d09d10a767a7829d04260e7216dc0871e7d0a0e16d8283061a0e72141c2db073a14d416383d302da1934376841105061d1a16dc07105b50a0e837815305050c3692d839708210b6e3698f5885730ae48bc42bb889251d4209415f82be15d420b85791a1109e613c80a905f60abc294830c854310b41ff42798c960bec0628205045a499c863410d821204344b84271825e3292123c531293504fe1c591b8822b081416d82088153045417d80a905a6431c92c827904e246ec31190bf0411045618e8031827e045405486751e720bec93490e1218e1b8413c81b905a6091c1ed803106060ff40f582cb0cca138c93d85d109ea1ad43f482a12185091e27c82f726021fec397907302ae4fe417986651666234409b824682af0e2493d8386827f01c42d741159e7201c41a480a90cea0bec16981b921c2431c3709333032609e413d83170302045498087fd0dde091c0ab813f25860aec10442478b02439431f93aa82af02a433a82fb00e206e40c98f3906921b84169933326021ff437783170302431c13d8279048e1674929815708a90aee06282ba88ab075c0dd81b11a8e336c0678d7c848f01c435084b5026204ec325818d00f232b209fce7d1c523c1c0988884822b0c5c10f84a68153045403880a90b823ce41a482d303721b849998193062e060409f840d0b8e0474325413f85ee042433d8bbb1c5a06c413b8f0c822b04fc8df8114827f04fc2198115822a192a09fc6210b4217042d880a905f642cc79c90d30c9649a487092590c4600fc9338247022a0824030806f0a361464858813f25de0cf405d413f827e3b641c584ad096a2cc41aa85db014109be079818112810456062849b048d02a613781150df61b4435580a91f8e192c8878623048e472406f426f8b82045421686fb0866016436885b10a32146c1858fc70d56434c054809501a2035413781c9078a137421f80972302115405d81cf027d0a961c591a0822b1bec3558d310d563ce408a80f30dc249a433282cb09ce0a7427081f7228e138c3f886b50e52434c1528f62822b045408085c6822b17040298115015a171c13b82090c86037c030864a822b170408a85c78c96091e2e08f3924ce03141954115a4d21b841858f39048e0f6c18183fd0cca094c93f84190fde047408a8731084e4a24468424796961c644008d930bf6091c32545c185fe431a2dbcfc1036e3c621c9c3931ce1107e17f921c86570bfc19543cb8796107c794842283a3162c0e845338a6618a22dac135025e370a2d6cca9025232fa2c7cb230b9a2802299c533008e41d22bfc16f0cca0632162c2c50afe0c1a10dc1b90b1e3d3c10d458f8446163c0dc8f4f05a9163e0dc80110442104c2c780530891163e2c781b9047a51d41d4859f98060d422c7c1b900e20eac1108f4f062d162693989968af315d41b48d188aeb057c20b837f06ce342a20bc3830702105a0afc15f284a0e141b78ff68ae710b437a45699dba334c0998e1481270f540b680928abf3eec0988e40835706ac0d6c1ad1efd14f629e8fa68ab311a42358e6289cb13943f18b6910ed155e7098cd10256374a2a9cc9b193e0dd46514521879a0f246a741ad826e04ec64b8ca3035a32520b4c87902d2148409581391c1d1486666812d1955144e2458af489cb1f8c272837706be342a272cd0106d63f4a251c551246509fe4be8a4116022bfc3f28abc83ef08b42518145160a07dc08085591336042413f44a3828a2c1407984a303ee1b3c5a4825304ff09fc5a044a389ca266c0a28b0503ee46fc2908b3b09f62d0437d8a5f094608ba272c14503722c120a2cf4f043a2822089c3971e9e044c94880f110aa0512089c4ad022626c417584f10cf62ccc3328510872f144c1cb868b0a260e5c272810d095a1a0417092a108ce1a3c182822d22e603cc14a855121323ef47218da10e6e313428d93890fb23ecc7d382310d410e5e18286d5060a154c0be84e50d020e5c7e6455388ce05f4347451388ce0c1403886dd045a05f425380f309ca0a5433285128a6b01c4253414b85d6052a289c6811f9a196c7e544e9820e19942744511845a03ca274c2c70dda0aa427487488a1b088c10f82d48a170e2421594750665086e28584b904360b52285c2150442083a255d0150c62403a189c9f916562bc454a40a78626029c10d83130372029c10a82e286270c4c207cf4f02810c4e0dc822107450b8e7a789e884fb19ec38d415d80860382053c1b9014d02ae21681c4814f029c05587ab0a16) (ReplayFast.packedGroup 6 0x3f1c00881591f8e00447a7821d0a15056615d8350828b0ed42728000828302ec000411588f6132423c40f989e219ec2568b32806303e401884b281f3084418140a7896a0002025c2f1057d007e256867b09e2012a000c00124d203e400f897b039e029c9c08af6814f03e400088570745007e07c800101560e8a000c0f9003e073c0dc8115014e2bec5798af51e9e3f1c21b832d13d228fc1248000803f050407c8af50282007c07c80a715f604548668f4f13d228fc579814515ee13ec16b824915f9051607c825b0cf62bf49c2832d12f5007e07c814115e604547e3897b1e9e007c4f44141814e3d3c0a089ff0372264400f8b208283029c08a91bf0da2438493982f9032904560b88f4f01f20e8c0dc840d0805029e053817101f20e8c0dc8403039e051405380f9074604540f2821f028105160b3848b02e50456053816f01f20e8c0dc8403039e05c40a281150fd201c40c682cb02c600c417d81e1045205620b1c0f9074641ac0dc8403143e059a0a2c5c907a50456053928507a5029e0a28115045a029c0b1927b27ce3d3c4e540a78fe21dcc3f48115014e434c04581b9028a08342718c1d131641ac83780a70372073c92a93b72602040433a821a841b41ac05381b9131241ec58e4115814e06e408a899316463d3c00f8a0082c708b49428a92814f029c07c8af3022a2bf40a286211e9e17d457a80f91e9e27a493d87f10ee61fa4310822112f6051c0b184e309ee102c1de841d24421e24768808b065210ec28d814d02a20b6407e845f041a212a110c0f9072d058e31080f902c50456053862101f21b3c08a8163872e073a08ac0f9014e1b3c5798621022a28fc1cb851312f5045605380f90d9e2bcc374811512f5051605381450d9e03e457985cd05c505167a7814482a718c477640a78c423d3c0a99271014e073c31080f91dee17f42a286fb15e9054e05381cf1e9e18842fa8ef3028b163c2e485cb13ed03e60a280f90442054c9498f4f01f2029c49b811513ed051607c8621060a1b547a78145212a03e41758267060e1d1c3a4906b20e61fdc1168312828b3d3c07c862104ce4a4c29d927107ca3bdc3158eec81f3054c07c80ef02c6054c16280f981f2264459484f504ce051459b82c7043a03a424c89ff03c2319c3a386ec828b03e44c88153073a10b41ff814481f3103c0a98267060a3f1c92d85450c363a9407c8294881f044c59743ff822a054a1cec153022629e2133c1cf073a0ffa0a9c26700e20634163840302a61934212415380e206341638403276207840e782eb060e1d1c0a98167064205ca133c07107fe0c141168266881b007c0a043ff839e0ffc0be81e087ff10341ff81cf1f8e3d3c1348a5704262802134c2c30cfa0bac3328269206a13043938137243d103633e8261060a1b5c11682950afe4ffa1ffc1cf045a3d3c7e38a230426272a1cec0a700e23d3c374832d13fe084c52a4115803e05540e78417073a0ffc11c811487ff007c1ff439d873a0ffe7a7822d13950e760aa81cf096e10fc27d930b0e8e205c17141159e9e27a44e58bbd13f5007e08a801f0e9205540e78071031a0b3493d87ef0e620e7495583a2873b01c4116925902de15fc3354115803e05540e78713276e04043fd84f905ee08b408a839d04b60874362867501422bdc13c821114a10e763a4871302aa073c54e93e907fe3cac5954115873a103a00fc155039e41cc93d811520de1c643a388010822007c9c0807101de103457a907b15f510360388155039e1b3c2068f8b06422c9220bc6cf1f1620ec0ca401f82aa073c00f4413887e1d62208c155039e08b454e93e904220ffa08ad07324f605540e782f7022a104459b818d086e443c97c8b3088230454207c155039e4edc08084f900e203bc11680f30592227459784fb096e028436f867502962bea08ad07324f60f4c839927b044208543108155039e4edc08092d9015a0ffc9c08bf303c20b848679173084e103457b8a3f01420bfc0cd8114881b09e43678f8b14a10ffe52b827915f90f4e038818c873b05540e793b702020bdc83d9301242a19d40b9821b81422c920b1c30502c60e7410d8f4f045a2a5c2a3829b21690e760b18425039e3f1c10b8a5082c70874207867b09e2058c0e7948f0295058e10e8fc7042e058a1cbc0a715f50d362a9834d1bce0e0c6f4434d86fa0ddc6f9430d89a6147a15ac4f10cf6052a10dcf4f13f5078615a8abb0436078423282c5886e443a0f0c195056a2aec23281cf1f8e28c410981e0856b06e40e78465058a1b4421b82b4858b49a4564846515a2029c0e7896d058a1b3c56984e30b923d3c4ed82cd0a4e318a162c6fb146249a456480a705890b3e24f8208858b25b42458aca856b49cc0ca421b95a208840f0cf4f13b501b617582c480d3524419e4023804609dc03681e100d213fc87a8d6083c310fc011d1c10045065634791b70009008e6c2802307720ad413b81950202086c0f08424843709dc34782b51b0a008c1dc91b722d6073c00241e1888e1192011cd8504ee01b49a981e102464e5c2a087b500463f1c1d8821b00e207bc327841b256d0ad66c2827706ba15040af429d877a48c493f428385d6096a133c6d7069a3aaa132c2650cca49a412b84e321961fbc3988f4f24b219ac25c426584ca3d3c25c4265843a083a120c1eb20d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3be111806d845a03240368f4f01fa046c4f78a8b059203bc04d86650f1a3d3c4f7927b0d5e0a84580411b9e761b441698291062103f6064806d086e03f452286d125ee0b4c188895105f2079c51b40fd80da03240778f4f04f2004406089ef1516026c4c08b01039a174493d84e318c61fa49e285fb20de41ac560844505fe053c15682af04160a6c26d40c9819201b67a78a17045a03f4045806d16b6046c5898187038a26a20c3c011030d071658980f3142e05b4293411b8d9e46fc27f406d81fa02940fb8f4f142e49ec03687e9162641ac13c811a81fb08b407990d302a2053458982ab055e03dc07e8269135207140b6831f0d2d09a627e88a880db02940fb821300da29b40b68011135107167a78a17030f084c53640c9869e061c7a786cb045a372427c80c9015a05b4a0a40c9886e037404a80df00ea13e4174816d2556052c154909f0e8e19d408085fb20de4b640e280f101ee1c3406480a6838b053c15682ab055e0a04105842700c6507414782e4830f3d3c21b81870182071449e821312a1061e1168f4f0d96061c27a852904d241a43fd90730426286450293f913a109a61758f4f095e0a9c00882e5144e09a451b42a7927a265c2b882a68a533d3c0be821d1279061e0c3899f0022298a257c9ab002229ba0c3cf4f030d0d3e07784371e9e228c11685230fbe12f40ed84af02da100c1a7916c895f26ac4cf893d12c619942c485d1077240ec25790368a4f060414d94048a4b04148c0852d0672004c8804513a19e17d2287c3652025141e19a84bd074913fe62685228543170c05282a1251913de68d836b200913b60a091a309a513a686e9127009e429a273d02b06ee348a272c37506fa345226fc6b71e85134e26984df06da0dc468d44df9a1a0e0c80244d39a4640fc1b7900c899734bc80c83651fe1132625a8d1b1a060de469144b5896a3f8c1c18fe6896b0df4000903e8843108452c44a589323f9a19cc52f06720f1200ec09b003a12944f942718aae09c409a8129197509c61388dc0894b172c25281f68953146c68c8137199d129e666836d19911196667846519990cb6067832c893b04dc0948e3a8917122c24e8eb306be3b0224ec37506d23ab215dc20f04220b520e1c2bb0385007e1298129003d126e05386a289330de41b0900c809719f433282cb009506f616983ef201206f424ac22d07b510e60c981070871122e75e8eaf06c63b3a23dc1b91eb2048a060c0c1022f4a3408b817a839b0734164918e88df0fcc1fa8d9e8837106c1d4446d8ece07aa015c6330055108e2be83f30c5a108a204c46f081211b42348e48869f0d3ca2444799a4e0de4682446586f2331a22fd09d1d4d11569e2838887bf02141ef43c788aa331c66783631991059e0b383c688ab115475983651d8111561b8837d1d590f7e1ef83c4888f13ec88a4423868e108c3b0443ba1b60dea212d28d2445108e3c083ba8843084c20b441da45e198406f44039dae3aec1ba835f08063bb220dcf4f082f0bcc11181f7086e0bac077822d221e282c4e68a0501f3199407c4411897a09ac5dd40c787ee0fcc0638b4a881f12742078f9d08e23ef2207c46b0a79103624a910088173314203ce9f0266381a201d46d1d950ffe83482fc87cb47bc36a43d587aa3b0476c83611d650f561ea836d06f23ab21eacebf06c63ac2087cb1301e626140878ac487a7109c0a643cb8dae150a1aec35d08450eee1ae842086f70d748da434786ba0d1a1a1c35d06850d161ae834480030dec000437d86fa00021bcc37900010ee6203800086ef0ddc000437586ea00021c0c38100010e16254800086e30dc4000436f86de00021b6c36d00010dae1b5800086d30da4000436786ce00021b2c36500010d8e1b1800086c30d84000435f86be00021c1c38500010dfe1c18000869b0dfc000426b8b460002110c34d04d5079611081e4876b16d42d643a5885a48e216cc2d90ad10e8e28382d4833316140cc437386ea0f2a081c4e3083900ae015810285af0b5c03840ef81de01c21a5d21900e105260a48070833301741a58198808b48bca36804486570dcc000411d823a03140cd832a84cb09941e3439d843a085c25c439789ea07aa0dec67d0d56199416586d70097012c26084cb0d6206f43f4434d8ab23964238904280a301445d7426b9c9a400c236901083cf098434781b90246041c56692691e9e098434781b90246496436786d10bea041c33e84cf2602023472187fd03ce1cec127826b035238b21a0c4ed07490cb624b8126862701849ac91f1024102ee00085a906a602ea178c135026e3472171ca6d02262922043c3e3078a021c06b42d985b204ec0988cbc85b3396c0978d1c802b003400a807c83cb3f0c3168fac827b079409e42c5810e0372133c84504ce04b409c8cb4857f0f54084854c8577006c00a80cc852b01c4367871084cf37c46de8133193d011602283bb0001088631a862b1f61086e4c28109162508361d785b083cb18d443941e19da218d477241cf8c660f240fb41959d3635a426f8e9c827b04f4767418d80020d343dc885282e718b431a8fc282e300044138eba82df0d04000416784ca12c20afc15f2205058e31f912100a5057e890937506b505660ac8d4903aa354a0acc1d303ae3cc203bc0770001014e1dc815f000100460dc822d00a6) (ReplayFast.packedGroup 6 0x3a62ce83050052003c0a580e90bf605b41828029058e0bac02a81eb09ea1b1c3fd87fd20e61bbc35886a309c6029c18d83fc81d30c1403886d7001e015405f80310ca2170c0bf87e920d6066c12081fb01d1066e0b6800e82ff0c14014914f029705b4044c0550295003e1828029058e01c436b82eb006201540078307015a1d1c3a4906f20e6022423685fb0ca2170c8a7814b8cca125208ec0f5053502be2c580fe801f00a41638055015e003c0f584b30c1a11b2007c4f9015e00a416382eb017e01c436b8307213e052c3a485fb001e19d483986510ca6170ca01914f09c6198c122811d04ae084c20d411d80e21b5c0bf8c030b1a0712057c029058e0bac05f807105fe08dc08e84f90d520c1c84f88350e8e17ec0cd93eb0162072436b829b073e12140578290823b02fc11b805501d3087418140bf80aa03a41ec84491e9e07d405f84cf0b3d03a608e84f51e9e00a4163821d00aa0c0c0748332823b006401482c700aa04720c9c33324f611d205fc02900aa11241ec83a903b20b52014c07100aa064c04d828d02da02fc07d8439005102fe038809b051a02fc02a819302da0c8425881c1037902fe03880550326026c0b680be837b087428440bf80e20d2405f828d013606f485180fa837b01c41468055032606f40388349017e01540c9809b05361aa20dec3210961057601e815c837309ec1aa41a1880e04ec437411585ee13cc36487fd0ffe1e3c3788473022a133423e4197897e0c9c08d4161870600047f5415588f23482059c38106ce0cac67d4073867a0ce48c04031886e01c421784050c4201cc018828d090e12c407d817d03e100c60398437085e3d3c01880b302fa08b4456850a816710140f3409f85ce0682018c437006201cc217809f00320ea4124820e813f01cc21b8213045a0992039c43700623d3c310807301f6065c008842f080a027c05983a9276211d2059c4370c4201cc07d8f4f02aa09d419985d124f63cd40594155886e188403980fb09c610147a7842f0062004404f822d08aa10147a7842f086e00c400880730c4203ec0ec809e816710dc310807301f6138c20283bd24420f5c194808b029a054431182ab055e035c105863d000d027e0cb83ef07fa0c0c0f584e30ba249ec1de822d0fde1fc41ed87310ee608a41eb808b03a64fbc0a64031886e1884018826101f6027c0598011037902ce04f8031040210dc7a78435080a02cc17e830309720ef4176906909ea18343ff8fef0de202b41fd91fd02de10aa059c09f086e00c4100862104c203ec93d87e920d606e4120409f840210dc310803104c203ec271842f1e9e10140aa814705de434c11684f90116071c0f38107059a174493d87e90fe241bc3b9816107ae02cc1de8229013e0892018c4371e9e08b40e381bf037200c41f741c780e60a5c8a041bf885e434c06a82d3029e06e41168201086e01c47a7840503ce06fc0e38166837f10dc0388f4f086a09d414682f90ba2438479b81bf0c9201dc6734201886e10bc7a782f3045a0e1c10084750152084412b420183721a341fe41f1838e064a0f3c2f305fa0c0c25c81c785ee079a08ec01904ea4ec40f5407380e6034404ec623029901ce039843505fe107c102820b0c22071c08e843f01ae027404a880702f60a220e3c0d523ed047600884370a02015c06b82b107be47542134073802210bc21a8437055e0af40e381c9078a479406a80d1013a053c02b84450336190403984e90a023cfc8c0814080e70474403848f00e5079e1de8200838b0f2c0b341a384463f940f38d20834305b49694177811e074467140fd8abe3a92071c2690a360a02061cfeb0a1e349a05ec22d017902fe16182cb075502f602a84fd017a053434980c3017e05ea05ec055013a152c05e80cf01aa45f491985cf029d02f602a809d0372152c14980111e9e151c05e907d11ed02f60dc8055052600447a785472466257447b40b581fa071202acf4f00aa00441ce4057a2e6068202acf4f0372004415d4007800e1904964400781aa0154003805705420e5405a80611ebe06c40d48f54816b3e241b18f7480af001c2c982851c3616da003c395000e015c05a80e3017a397c09487051bfd02f61b180bc81c7391409487051bd502f614281b71e6102d675a8ee506c63b0a02bc59300c610d42199353034602a405e400781aa034c0038055886a10cc86980bc800f0a8402a8007054e3e240d48fc11eaa093c832823280ab01541b180571b5d01566d380551ee9001e15082a71ab636bc7c48e5f1bfe00bc03f81f102ee038c003919f1dca399405a42a786c606c47ba42a19ede06c47f340bd8522153c05e42918a1a07ba140c281052240341af902a85230dd41b18ff885033f9c7ea83691fb909a61348499094a0db47ea42699fc640fc1b19004847f3e447cd836519e9088e111836f00023f5a111cd0f06c234120f3c365201507360e68fd919fa0dbc7e741cd839a00041b28ff4839b341c1b08d10838b3f747fc83651a29061e663836b1d59046e20b89ea81fb03f41af836b1a0503f67ea83771a1903be245851b07a902ee7a7806d0c4203f405c90d30372022c05d811b141a281449e8a19047e040a05dd0d324b21b3c69494770a76159422e845b052a148c06a80ba817303bc05c411b843e01b207ec0ef24d202e60368f4f0171)) (q (ReplayFast.packedGroup 6 0x3a142c3948b1e3903e60e9841d056e03e476b84031d960dac1b48cd91dda076c91140f982da074c13a82b71e9e08b462680bb03b6017c07c89a5050624ea07cc305083a0ee408c405f82da0c14175805f01f2257a0d6c1d3056e3d3c1168c4d0176076c0bc816d134a094c4b0417992fe27b404d825d15fd0466800816f01710446006817881ff0b542a88548807347249748039008b0c04088831880030004051804480bf26740b6809a808b03fc02286450002070402f841d0289017e02c8001041601140e081ef0c8a0464067805f029a0b6c30b411980b203741f184dd1e7e110c08c8d6304da0a6c440411980c6109a07fc00108b2423c0a6404580020704022820b00b23cfc007404587c60b14791400f9e9e4a442fa4001800207bc0f58f4f0be9000600780010c8a07d401881cd01fe3d3c95b4001801e06f41778001008a0f9406a8512808b03fc0e6400185de0004022400f87ce159c847881f001e04640dc8001035906e60f5830b109217d20d6c81f023208ac15884de823319243228044801f3d0440f812680030d3c0e081b9001e00041a785b103824b847a0812702d206f41468e1b0359003e2d8808b037a44241a991010232089a000c34f0b620704000835d1a32003c0988ca306aa32e21aec001025e04ec09a80e91bf60d567a0808b00de06f48804001999e3b6409c80011e8237421a8c44102d10a360e0834f066616c40de910901ae423c053828d08c906e61a785b1038206fc2e181bd010e06e43ac8353091a10321a7c0d5069b3d3c2894045808a014a1a4c46500020e0c146c37d0519000676c80011d650cce253838306e23afa178c2f11dce3b741c18cd285e30bc47008dfd0706329a177c6450b6106ce1c281b305dd0c7610781c485df0e140b78ff4839b0c7417740b3839a02cc195c1cd065633fc1af8d0883fb3c5c0fe80de808b088c37e8044803b0d040b6801c865707341b583771fa10c86255862b0c4e403218fc3790c563fb20fccf891b5e07e4827419783d2065a18ec31f069a0c7218fc31f06ce0cac7e9431f9fb60d847fb431d85de0db41bc8fce862f0d747948582862706d40d481d519d60f2408d430d83d2077c45b811a860f13bc53a430389a610043188627201e0dbc69242fd898a459a179cf511b2a299a177c2ef1fb23f441b48fe085df0bbc7fa8363203d0bbe1af83752005003e254800e81c7038c00742ed8a0e003a064c0c9001d01b6036800e817302e400740ab8156003a077c0ef001d0ba6208800e85cf2e9400742e5888e003a16ac313001d0b36186800e80d301a400742c98a66003a161c56d001d0af6251800e85770e9400742b78fbe003a04cc099001d0ac66eb800e855f48dc00742ad914e003a154c7ab001d036606c800e854f1c9400742a18ae6003a14ec431001d0a4637b800e851b1c240074289863a003a13ac8a3001d0286050800e809301240074265a35a003a130c8d5001d095e939800e84932314007424586aa003a121d30f001d0906694800e846f45ec00742339f16003a115d187001d08a68df800e844f48cc00742259e76003a111d10f001d087e8be800e842b45ac0074211a1be003a107c4fb001d082e28b800e840b14540074201897a003a0fdc4bb001d07d6365800e83e313f400741ef8da2003a0f5c6cf001d079e219800e83b310b400741d38a46003a0e3c51f001d071628e800e8383146c00741bf8a32003a0dcc00f085a10cc04584ed1e82423c0068169024e035c22081b926fd06f639091ef10a1021e2dd8086811f023c06f40bb8176003a0cdc29b03c9064e67191c104110616008861a82ff08240b3c55d2495055e007842d01c20ebc1d383a482972e1c007414782ba05120a0cee51a7e0f3c7594103801e125c0728049062503ee00784bd00b103a672c813b1c2102fe0329120814712dc007408b876e0502044d0d106f500d601a8d2c80e3102c0d09482801f3d3c00740298b2200668808065056d003e038800f005216bc00c4055a382051200cc019001e087c0f74019897201c418b805505aa49a417984e3045a0e24332801880ab0c14014404b8b7a081a014c00f05210066007926900e2138435687f10ee607bc869808b042a040c17e400f801e02fc31080fb00aa49a4014804b01120ff400c84e324f61ab418185c301462e648f4404b801e188407d80bf0052012c934867d045a3d3c2678156809749a47a78192805308b400787ef0fd241ac05f862101f600640a384f91b264c0491692550cee11dc3328f4f066600a4934847509c6496413a80f1053a47fc11587408053188400780fb0cca0b2c05f84c30cee19e4398925904ea03c43018243030a1d5200cc05507de012c1ed400f801e3ce4038800f0152059c7a7926900321fa4835821107fd006600c815727f20844179401984221422007cf4f001e00c4038809b0dae0b5400c87d90fd249ec1d480a518060d4433291470b86195499a859d0935006601880710dae003c02a83d920d6364c2fd86510ca616742e193011e9e0b5404d8019005208b41a88665228e1fbc37787310d4604dc1134029a0d641bc23f8ed6801f0c14018805500e20bac01486d7001e194c32a85fb0b8603a40bf87e920d6364c1cb86c681d30b1c1758307213e1d24260908c801f003c074859d05d601540b68bbb0831) (q (ReplayFast.packedGroup 6 0x22a04bc0b10142010c869408780860764018834c810b079c0438097000e13240e080290109025e3188012810f004c318801303ce01dc0e0831f080101de315905c809f415401cc6310c4e416200ec40101c6189c318832106c23fa2009c01d002600c40f390790026079c018804303b207dc03b804f038200a404380b1000e025c0a0803906c606c47438285036e39ca058c0310309025e009807703ce00c40ec804f038200a4043800704520a0c8f79270810f41e4042404f8026021c04b8011009e027e01881e720f1025e00980310c35021e014801280ef004c0ec803100e706f487f40298086079c014401d8026006e0ec803103ce006c85881048037010c0a64013803a006c0618019002601cc05e80310186006c00c81d903ce0f9c11480431e9e05341a690cf02a211640bd8283055602c426980d300ee0e8c0b6894080ef134c0ac84bf06da1c140fc904f01f636ba039c01d008601cc023814c80e7010c061801d0036006400981d903ce0f9c018833d234614bc0f488b700e625040f88011138601dc407855108861d6203bc09711e101ce01881d903ce00741f38043234607a445b8a1104520e8c061801b0032004c0a8861705560b04058809f1385004e021801308a60532009c07703ce07640048013067a0ce42b591a308c601cc3ac81bf04da415480c836d209501ce1f38059010e06fc03940879dda06dc742407783ce07640048013067a0ce4037c20508961d6200ec01b0186079c00c806f038205c4061801b003201bc0e082290086076401881e700ee3d3c1a690cf003a415480c83631fe101de0f380c30036006403781c1010a034c10280430d2501be06180430116034c037804f80620764021834d010d006602181e7003100e669d83cf1d59006e0f3803103b200e4102804f038206f429b80c3014602740698077078a006c16a82270086079c29f822903b200c40fb80d11e9e433c05d801d0226086c734407780ee00e2068c1411d960d8c75d4077840a010c03b844f0299027602181e7014614fc022c1c1010900e6022859703ce43f401881d9037a14b40618039010e041419e8245007a0d42043c1e70452010c1ea80a104d100e602280c30b2e14b401c406f843e054201cc1e721fa076412280390116041419e816926f2049a01cc1f103b2079c069816500720b54006833d121d01160f38045010e034c037408783b214dc02180d7101e030c29681e7010e166c0458105067a06e40b4812704f60492043c1d90a6e010c06b880f03ce06e429f40458186010c022809d010d02868678282810f034c01881d9037a14b402181e7010e13247a790cf060d021e06981d903ce04141f381aa808b082402181e7010e14fc296859501a200c45338229149214dc0ec81e7041e0b2421f80a10cc6040402c84dd078a002c2cc80f105d613d459987b70cfa25540228a3a81a3079c053408783ce029c061859b0062082453381e7010e29b40b7900303623dca043c6750062299c114852d03b2079c34487e709ea2ccc33182c880df029c6ca404f8a6e14b419e844b001601647ab404383ce013c102804301aa083c037946d037e068a037c04f037e081402180d503ce05540b0904506fa3f92027c1e7009e0f7c29b806f010e3c048c980a106a5021e027806f0382035402181e7018602160a790131fae0df4687406f81aa010c01881e700de16c4045406f859a0f7c29b852f03b216fc06a8087010a010c068803103ce096487e835300de082485b822f217613241a480d500620b643138229012503ee1fc8a66809f013c061c0310419025e0d38236809f03ec03b84d900860354068803103ce013c0e080c3078e3c0424190fd224e025c4788f3f04e2054c11482e28187013c0e080fb00ee136402180d503ce045424184810186132a08ac04f038203ec03b8253089a1ae423d823b0506113c08a428383b200c412e423b81aa013c0e080fb008608ec0f384ca84a708ec02781c101f601dc06a80c3089e09c2061c1e701aa010c068822703b200c406182291e9e49f400e40c38c62030a11dc04f038201dc26c80d51e023cfc1da404f806203ec03b804301aa03440f384c9038e022c21f804f224e025c11382d90c4e08a40498348829f053c1b183711a0908360f385b081f73d3c0f381d90002071c0188c4d0be9010e0f383570a5e0f7c0218205089603ec26e407783ce1d62021cdb503ce076410683570a5e0f7c84780430ad603542768077066618c4136823b00b20e0c1b88135230237ba11dc1e706ae15ac84781d9006236d410680d5008613b403b83330a5e0f7c318826d07ce094c68f8b7119ca4604650823b0a2109b611481d9006207c40df86b904bb3d3c00e425383ce0db41c2813716da094c64e407781aa079c6da83570a5e0f7c03b8ccf1a322dcc1c281371946094e8c0820f017508361ab852f07be1bf40dcc20f082506b62fd8302829f349c1b28fea82333d3c49d411584ea05340a780d1043d03e614f80c784ae074c10080f904ea031c4c0811512fd031e12b81d3040203e413a841d023206e40d6816f018d046612b80ba818f031c08c411582de03e40e98275083a0adc80083b903b625f2063c1d30942042433d80c7022906b60d6810912fd06e620e81d31dae100c765836b06d23364776820d23c23a5c91181a923be) (ReplayFast.packedGroup 6 0x8040e9406387ee3662030c3f307f2366a02ccd371d423a741b98e98809f156c0448b5e808b07bc3294041867e29a201dc011007628d452c89bd047a22c4064403b80221084271821313be45c411689ce807307bc12b4037934a2ef41978aaf05862b9200ac4eb15d2041c4d4400b9c8e0f2472b4009837a16aa000c001000e09cc000800704020164004800b0b6201fc01c8007019e14ac0a2400b80d20002004c0070402028c20e4001800e028c100841d000208040038009001616c40a291f900fa018c1358f79035208b47a78547004d002e100800700fe001c07c81ef001208040058145006e01f4031822d00273d3c14d833a8017080400380f9000200240f7822d000e01dc9e9829b006e458c01381a91ecd0026100800702ba01bc02c803908960022000c201000e016401c80830002112c0ae8009867a14bc30f84dc8003080400380a3083a080400380f9001207bc2d881450106033c12180010502090405180bb1e9e0d0417b82e88013020c100800701f200e405180090016005406782b300fa0af403180130b62456c16b8209249e02ec1168f4f053600ec0bc828b077209fa009c07d00ca08b414d804e8017080400380a3083a001c0a2822d04020a6c03040098106080400380f90002028c0048111006e00fc020818d001602140fe8087026a04a4022829b0472004c6588cdf1b0a0c4a009c00b06be0f24009818919c1021e0c3835f06ee3322042c0070402028c20e814681070804003807f81c247e40374077853608fa037c00707a100e60038038809f013c1af83751f3d01a600381db0786045a01dc007007611640ae928d23a500ee182829b0b621884003806102d6028c07c81fd0c8a456c0fa924f00760d7c1528068807700ec7cc40699f1e3e9c7d18f111f4a3e842bd81750ab6195c1e481d5054501860038045014607f2028c3f1061900ee33a8305000e07f407c915b0076232400380f922b616c4322800703fa011400a805116ca018c1e940519f2e3e5400381fd1f1e0fcc0228015051606947b2806101fe07cc04c80370a42296201dc3050532011424f801526b238d47c78f971eca085c13184710075013e7c983691f1d0116022835f06ee33ca022ccf106d63e3a01ecde1026a3a7200ec3c9062d002e0058007016a00f400e804f18920112027c03d003a002c00380b5009e0dac62b8044809f00f40058007016a34345ba8d1506ce13dc022c0f9041603840ae844b07c2474a01ec007001600f46868d1506d2348a01ec03d06fe0dac806403da0560dc47fc400b80160ca401e84c9008a0704697837d03824152022c03d00161394273403d8b16442406f8647046651b2005c045009e43f400581af1f11002e01e800b008a0144a3682e507ba088a01ec0450079002e0228051001600f67f387070079002e37e820f0a4a01a40058009220209642968451059101466368c370ac20eb2027c0451a0647346914045808a340c006845700a234aa022c37f008a003403786fd009e11646fa812b295a394a037c48908b209c2028d1932999013e1ee806e808b0dfc2ce84b51fba07047f8403d9c8a3ad40978d028073082c07c402f800e03e2009cd0d03aa3382006c0a7001a004c01e8039067a14bc003881f003248bc00e81d31e9e02ec01781ef21a6192c13c90b1019e020c031825503660bca017c00d002600f401c833d003202ec0038215056216648e4922f003a00bc0228369048e1022022c247044100be0068013007a00e440f801901763d3c00382b10b3203c4053821507ce48bc7fa90051e5a00bc0ea810902360ee408c4039814a004c006803d000e4562017cdef2392392a00ec02f20f2001c00e402f8026003401e9163244616c401c8209006200bc07882a700323c5c0038043070a06cc6ca894f10aa290a021c019017500ee1f981988073001c06781d30c8a0982018c00703de074a017c013084a003200ec63f03a5006600382228027001c070800d02ba004c02980a523a5003600680188037001c06f400d8b62006400381d30c8a029c00680af0655006600381cd0027001c0e2820f0839003600382af07d6074c0f782b11aca00340cb80dd00760efa006cb8d019e00dc003807d0566018c17380b703523ddc7b6835f1ee5001e009804303b200c40f3800d000e359400c853f072a06f4051801c800f003400981d90062079c0039223007a4aec19e801b2162013a00dc00d03b2001c91192bb03ce004c0e0801b003b029c200401b8036001e009804303b2079c00381c10002030c134801d012e03ba014c0510a99001e009803103ce001c0438076800f00a400681d9006201cc0034029801a034c017809f005100be2e18043010a35746d98feb00fe075c1e7802f0aaa18bc0484029802600c40f385b1007100360f3800d006216c2006c04301ae011400680290115011602181d903ce006429f8537101e06e2014c09d001b00a400981e7001a14b42b0856700320c0c0e0804e801b00a402180d70026076401881e7020a0cf40058009001a203c12c8f230a6e01140e080778b62013e027803900ed011626b9083060500360f381d9067a00240068105006206e437e806f0b6207640b480290026079c09081f1038e00040d682f08053010c0ec81e700520114082814c808b00c48584029806200a40f385b1008a)))) (q (q (ReplayFast.packedGroup 6 0x3040198cb505ce393c70681371b7a029c63d8027035238c490980ca814f030401980070002393c70681371b7a01b41d88e51013b00b440840338002001c01180b51eee00cc0d8901e806702d4003800100da00f4688807b003203fc0728df10086013c0118f7700ba16141a3875f21b60e9c7ec8033013a033c06180a7004d030e7ec8315013e05ac0f19025064e0b4204ec00701ba027495640b5816a04dc000806d007a001c665802301e20ac443583a708c102d601e8007016a037c0708497193d02d6000800700da01ec05a80e5063a03fa05ac0b5000e00040118ddf035206c40138df30ac60c548f68df70d3237e2060c007000200f471c80c319e9010e0038043018238e40608001000e0ac41738043009e02ec2358faa8183010c00080070182030e0618fab22ea3a72061c007042a01b403c8007063a45da060c03d00860302058c0070161027e78e8d810071010e03682a90002030c00382b1029603240138043013e034430d9457004610242a680c7204503460008043000e030c158814b00da001c000805300f20004003811d0152048c065c4090175032603680070002010c02983b1005a0c5400382b108c5030e00380010086014c06180070002010c029921300da20b415880c910ea091c13d82e68193001c111868f1e72064444740c79caa04c476940c380da028e03c811c810b033c869404380da028c03d80070086009c2b18f4f031d010e0d48085013e000402780071eee030c021846708d23df413d86908187001c71881311d1502c6158814a810b027c03680a3005e01e424f858d255e484405480850da9028e000803d000e34440518cb50262332a051c0070002028c01c409f800200f40278007016a014c01c81d30182001c31f8d1707f2323c0038031053202c45b780a304ce093c125809f074103060038cf4816b01b403c800101ea01b4018800705363eac74e801d22ea040c03b40b3814a01da058c007053633d2057c06d015701e407a40a78ab610ea04ed45b27a500f6000809d000e00f4727813b1c1900f6003803d00ea00e403a80a3800e008c1d0945b278502860008052807b001c04e8e3900ea001c06f80e1092e00f204fc1cb28c50276003812f02660004766404f800e013c68380df1d7a038409781351c92125c6f6404f80da0804003804f1fee3fd404e869b1ffd0276003804f00da01e404f8ffd013a1f3c18a888e813f001c0278ff70d3a3fd2027c0071fea00bc04e80a11bda013c04f80270ac605ac1288ffd025a392434c8fff23da09ec0f78298809f001c03683a71f9e02846f68033013a01ec03c802f255e127c2c6884701521be40138ff903aa013a050c06d013a001c7fa807918f6009c04f9213255e127c7ff80a923b21a647fe409f800e06a47b8409d800e3e6a04dc07d00a50266003822a8113433c1708095098d021e36a802e80c7001c0f780f880c300440318f9b00c23ec2031c46f00c63e8a032c49323b5013e02782390535017e24790e8808318c43198ece803f080c96a400d869600c4003800d008200c4006809b003e25f4271805f045a256a02fc66521963d84282401f8062003400f82f50182252200fc031001a001c00f8041863a260200fc031001a026c7a7893504b601044be400d801a3d3c10e8942801b0b1c175800d000e3d3c02480bb008208b415a801f00be096c498402580da0cc40368335010e001c036802500ca022a012c00701120092043c06d00ca001c0438001066a0ec204bcd9d1f6e3e741188faa810f16c40448007075e029404340258b4a169c0124091841e001c0e2400380064f0c0658d80811700041d84089874e01b2043c2af07d90196036808700ca0cc2043c06d014a10a410882af08520e640704025804a0f042ec85aa808b001c022406d80020032032c06500d30e447a3403b82ee014a01cc3b3016500de33d854c802300440038275006e00e4169831105f2048c347827d0176043473640378022001c063401f8cca0b2c00f401183de00dc008806d045a12b433d84f10c423d3c020803b15fe2a244f684e3087900ee0b682eb166619944b0817d0075010603480a505da003201dc0ab1e9e00ea008c03703ea07bc587816d134a00447a78040806f07d4043801901122d3c9c080368113021c16382b500db0064310806c810f07bc0fa8b0f000e08b4544866504462c24043830f0022290a043d38112fd00760d08087014e001c03c81d3044602248c58e071d3a022c00e90e91d36016c2118ea50c7e0d642d9401d8c420014410845f074e19147018e991d460074738408b814e068404380070446022474e8e0700f2085404580911d36359405f91c102e60a2c00a409180b6108c75290b122a22082045ce9d21d23a6c02d8423226a3a92044c0a7000e088c0d0808700f20854044849d026236ec045809101ee015c21382e1069a097471f4091800e088c13c861b01fa12b42a6408b844a12b405c4089814e0c6c25680ba810f32bc2054083800e020c31f80f8810b090489194450535020e2c3841480ff3ee409884691c7e12447d0407d8402423a03bd0cf052201dc05c843501ba038403d829b040201f409f838b19c6103c08f814c80fb0804070807b055a13443ea80b908c609248e483a70722036c03e81b71f6d01f609881b71c7901de0f8829c80df) (q (ReplayFast.packedGroup 6 0x18ec00690fe804b001c070809b0289000e010801b00da01ec01480ad04be0094015802d036e39d400181ff03623a22016c021003a18d400c8005017a01b41f984230022268c02d8b4d21ca11a40a1402b80da00a4012807b0036097c0db8e7f000607fc0d88e9280530064000800701ba4b7c0db80b6804b01b400380210b3a022a010c0190046008200fc18b003d008e00380bf011d008600c91c100da00841c88322804300648e08323003f006c00c91c10412064c000806d000e00bc1cc80cf057606f40fa8f4f02ed006e000806d003600bc01186450aba47b403c92af003e006405e80212392048c0908235249a0a1a010c00100da006c01780230c8a0e6c2ae91ed075e008400f8019005203f2011c06d0036007c00c80bd004600ac1c8801d004a060c74d8e0700b6108a015c0070002006c010813d003e00940678058804b001c000801f01ba4b7c1c94023803e00047528021804200ba00fc00100da007c01781ef003601ec00686f928fa453478d81e32409008631d861a803f01b414d80ab0037001400080bd000e037c070808125be4b549b38cc2801b14e401281bc800b01b40038049003e001c000800d003e001c03a80df0042031400d800510820134011801f000e01d406f80010042031430c801b035e3a4a011c01d017a01b415f84231c15008600f800700ea037c000801b000a038404080bd019a0084011802b0c4605a2015c00701be02f40708081019a00b400380e100fa15741f185b9010600aa016c2ff0aba4fb410381c9014a17ca011c00700ea037c05e80e10102033417f80010036007c01180050c72081c08e82b8804300140368201004100ae2f782a10be1008e2ae86fb051205247a782fb218a012c1c64021800e01d406f80bd01c20204066806d238a09e419b82930341007e03a83250037001c03a80e1000201b400d801f03f601f402a401f800e014c11191c08037006c0b3800080370004003800d80da1914037400580ea00040368201000e01b402480070562074c06f80e1010202f49718067092e01b48e2812307d202a417f812708c6008c35b86d502c642f4322803a8003001c0028001005a00346668edb00563ac407080df010202f40da8e790446006c03392e30246048417f8002803700340008169000a0004016800d199a3b6c0158eb10ade1cac0d04005801a0004003800502d2006c09981a1003e014c63d81b51c09007e002801b026600b4709802b1c120004036838f037603a200dc007001a0384000800502d200fc01680df010202f46688cab0c66006c03580cd0042039c18e806b017a001c0af8ce321d21e6c00a401b801a00040028cab198a00b46688633000e03840b480df01020ac40e980bd00da014c66482e718f6016c2358cc10846075416c863f226a007c30d8015142e07749894005801a00b400380df0002074c0138067006204e401980050036014c66483f30446334c0b187d280670034000800701be019c036831d238900160068001004e00c409c80bd00ca0014036838f0d36333a018c007001a037c07080010046125c64981af1b8d00b6003800d01c2037c0008ecd199604cc09c8e0d092e3732006c00700020abc0368079001a00745ee839b1d9e017c2e2400d800e01b403c8001001a00b418e815e805b001c000806d001a0e6c018802d0122470401c8860805b00d40368079001a01a40038001055e0fac016839b006207dc1fb88fd009202fa016cd75039e35aa006c033001a006401683f707ea3b147618633006a01b4003800103a61f4c30d82df07623b0405481b70daa02dc8f78d80805b006400680bd005a268c9c08b4c805b001c0168030801b00cc00883f707ea001c00081d31d8a18fc7608ebf017a003401a933f03de001c0968dcb032a476434e8ec6806700d400080bd1aea35b431980331ada001c0e980191ae200e41f98d77226a00146b98699240635e201cc4ad169900d600380cf015a01b403a80bd006a00c4020803d03be0e4400e80390086011c2bb804f07e60eec3be875d0686056c4d1404f9dde0f346a140479d860f3469d4043803a07b40d880428073000400380ad017a00e2021cd35079a3a4201ec0cf006a001c018800104ca02b405e803c8083001c018800104ca02b405e8d3f1d9e3b941e6803d83ee00e6327800d0bf6438a01ac001000e033c132806d074e0e6c0ef801d006a07dc016c7d3005900d6036839b074e033c03d8079000e00040e980bd03de01440b5809f1dfe070c843403380221e0c006403180820782016c62d0c663bba005c68f03ee005416e800b0119009e00380df065a038200dc00701be001c01c8027024e001c01c80bd0066019c09080ed004e118c00380530046006c05e802d00da00d414a803110b24f2a01ac29b0ce2004404c40338162006e00d801900ce001c02980bd024245dc076924508c500b6091937f01da052a013c007008e0c7408f401d800201b400380330202009c1d88035026200740968dcd005a22ca01ac06d000e000401383b100663b3480f81291f5602746f84027800e0004158803302020b9c01e80351a223b340948fab1be231ec01380bb0812484c0d48f76806b013c019805b0202010c000803d00da001c098846b003a04b46658dcd068a0e9c63d875f1d5e009c86d80348067001c00082b1007a) (ReplayFast.packedGroup 5 0x37c0708081017a0014066806b0142001c00180df017a0014070808125c601b40058011001e01b400480070006037c0708081017a001496a9259009231ec2a684ad040233ba008c063001f2324004400b84020b62004c0070006037c0708081017a001496a8f4f265623da002c06d040200240018004801309e414d80070006037c06280f4800b009c03840038006002486980cf000a02a41674005800e01b400183af038a135405e8049001249648e4807921a6109c16980f5074e0abc7a78005005e07ac9cf83eb07360074957800f23c603f4347800b0c4a00dc046400f81ce0c2414b879d04320a3a004c00500da000c03d8079005e1b540448414800b01b4001839b005e01e400081ef01ea0012001c06d00f200bc00080070006003c1ad800903ea07bc7a780f501660742004c009000601b403c800f06b601ec04440098012000c0368007073208aa007c00700da000c1cc831c800701b400380490012000c00e806d00f2000407a800500da01e407a80b9000e066c043829b0226433c58680cf08dd001603680070009000e001806d00f2000405e8f4f01ea151c00782011729003e09b8131036e38848e48dd8801b0804115400580ee0a6c06780608007007403680790002000c807862d001a003c00883f7000a3692007c06d00f2000405e8f4f01ea151c0798f2f04de06040b689f2801b0074001900f0c5a02f4022800d01520afc0078e4c801b048c00a8e4c8007000c004c06d00f2192a001c003015e004a001c01d00da01e40178001000600440f78008800701b40019355001a005c10082210175005e05e800fa3924962006c06d00f2067c9aa8001017a02e4049905708e2398413b8fc28007007405e800326a6165c006800f0532048c00381491e9e140c12a801505ba398a007c00f010a0bf2007c0bd00da01e400380b901ea0794089810e801b00bc00881ef05320fcc7e14003803a01b403c80010152000c008800987e60fd46d88005819e03d403b4003833a02a400e806d0172000c10080052426386c110400580da001c12a82011f863edc1f98038800702a400e800300da02a40514003817a02e40368003239238f47e1810b0845000e946800e800302f403680070002006400d80030042001403c807b00123b3c773801f1d820fcc211805d0022016c747800d1c224d4c13b8393024203ac17f8016803f00140108019003d00260368005005e008400d80010aba191401280cf02ae0022012c02f0c8a05fa002c02100060064002806d000e037c6658cd3199e2104664842300ba016c6618cab1b0a3312010c0290001000e000859d004200940018029805e))) (q (ReplayFast.packedGroup 2 0x8040e282b103a6002c04a8009000a012405d8003000202f40bd80572522118c9f8825d049a01fc046400b800a001c03690cf21a60032004c06d014a0bb2002c06300da188400380490176000c0118001005e18fc002807901ea01dc14d8201019e12b404b40058006001c036804900460362001c0070006) (q (ReplayFast.packedGroup 1 0x2400080f500f2037c062861a8013002400280730005000600280030c3609e40368201000a000c0038049004600040298083045500060368079000e) (ReplayFast.packedGroup 0 0xc0368007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35025 : (runProg 6 (evenMask 217) (s35025,get4 s35025 0) p35025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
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
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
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
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h20 h24 h60 h63 h64 h72 h78 h80 h88 h103 h106 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u84 := (R u20 Z989 20)
  have u28 := (R u60 (R u20 (R u12 Z1433 12) 20) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s35025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R Z7775 u64 64),(R u1 Z3 1)⟩,⟨Z1192,Z5471,Z1192,Z1192⟩,⟨Z2002,(R Z6400 u64 64),Z2002,Z2002⟩,⟨Z2797,Z7279,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z221 65),(R Z4440 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1404,Z5594,Z1404,Z1404⟩,⟨Z2219,Z6693,Z2219,Z2219⟩,⟨(R u60 Z3009 60),(R Z7408 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z512,Z4616,Z512,Z512⟩,⟨(R u93 Z1591 93),Z5719,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6842,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3384,Z7493,Z3384,Z3384⟩⟩,⟨⟨(R u20 Z894 20),Z5262,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1836,Z6036,Z1836,Z1836⟩,⟨(R u49 Z2589 49),Z7085,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3691,Z7613,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4232,Z7798,(R u65 Z31 65)⟩,⟨(R u24 Z1216 24),Z5510,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2055 u8 8),(R Z6512 u28 28),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2840,Z7311,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z286 72),Z4495,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1473 29),Z5619,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2242,Z6757,Z2242,Z2242⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z7438 u28 28) u80 80),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z560 u76 76),Z4695,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5757,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6868 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3500,(R (R Z7521 u28 28) u64 64),Z3500,Z3500⟩⟩,⟨⟨(R Z984 u84 84),(R Z5287 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1857,Z6120,Z1857,Z1857⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z7126 u28 28),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,⟨Z3758,(R Z7700 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4334,Z7819,(R u65 Z67 65)⟩,⟨(R Z1330 u28 28),Z5533,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6568 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2872,(R Z7349 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u72 Z329 72),Z4536,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1500,Z5657,Z1500,Z1500⟩,⟨(R u45 Z2297 45),(R Z6779 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7455 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z5218,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨Z1770,Z5803,Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R Z6941 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3591,Z7542,Z3591,Z3591⟩⟩,⟨⟨(R u93 Z1070 93),Z5426,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z6240,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),Z7183,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3813,(R Z7718 u28 28),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4378,(R Z7851 u64 64),(R u65 Z116 65)⟩,⟨Z1360,Z5557,Z1360,Z1360⟩,⟨(R (R u106 Z2184 106) u110 110),Z6632,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2942,Z7384,Z2942,Z2942⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4575,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5682 u103 103),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2332 45),Z6797,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3318,(R Z7472 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z750,(R Z5239 u103 103),Z750,Z750⟩,⟨Z1820,Z5960,Z1820,Z1820⟩,⟨(R u113 Z2551 113),Z7039,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3645,Z7562,Z3645,Z3645⟩⟩,⟨⟨Z1139,Z5448,Z1139,Z1139⟩,⟨Z1957,(R Z6332 u80 80),Z1957,Z1957⟩,⟨Z2772,(R Z7240 u28 28),Z2772,Z2772⟩,⟨Z3863,Z7748,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4196,Z7780,(R u65 Z19 65)⟩,⟨(R Z1197 u88 88),Z5477,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2032,Z6420,Z2032,Z2032⟩,⟨(R u63 Z2804 63),(R Z7297 u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z244 u77 77),Z4450,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1409,(R Z5600 u103 103),Z1409,Z1409⟩,⟨Z2224,Z6704,Z2224,Z2224⟩,⟨Z3045,(R Z7414 u80 80),Z3045,Z3045⟩⟩,⟨⟨(R u12 Z519 12),(R Z4632 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1639,(R Z5726 u103 103),Z1639,Z1639⟩,⟨(R Z2456 u64 64),Z6849,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3432,Z7497,Z3432,Z3432⟩⟩,⟨⟨Z908,Z5268,Z908,Z908⟩,⟨Z1840,Z6064,Z1840,Z1840⟩,⟨(R u113 Z2603 113),Z7089,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3706,Z7618,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4247,(R Z7802 u64 64),(R u1 Z36 1)⟩,⟨(R u29 Z1255 29),Z5516,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2069 72),(R Z6528 u28 28),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2846,Z7315,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z290 78),Z4499,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5626 u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 Z2250 60),(R Z6763 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7442 u28 28) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z566 12),Z4704,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1712,(R Z5764 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2495 49),Z6874,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3531,Z7525,Z3531,Z3531⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z5299,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1861,Z6140,Z1861,Z1861⟩,⟨(R Z2675 u124 124),Z7145,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3762,(R (R Z7704 u28 28) u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4347,Z7825,(R u65 Z71 65)⟩,⟨Z1344,Z5538,Z1344,Z1344⟩,⟨(R u109 Z2128 109),Z6584,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2880,Z7362,Z2880,Z2880⟩⟩,⟨⟨Z340,Z4548,Z340,Z340⟩,⟨(R u29 Z1505 29),Z5663,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2302 45),(R Z6784 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7459 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u78 Z714 78),Z5224,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1789,Z5812,Z1789,Z1789⟩,⟨(R u113 Z2521 113),Z6950,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3615,Z7546,Z3615,Z3615⟩⟩,⟨⟨(R u93 Z1083 93),Z5432,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1936,Z6260,Z1936,Z1936⟩,⟨Z2748,(R (R Z7191 u28 28) u80 80),Z2748,Z2748⟩,⟨Z3821,(R (R Z7729 u28 28) u64 64),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4392 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1383 u28 28),(R Z5564 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2197,Z6648,Z2197,Z2197⟩,⟨(R u106 Z2978 106),(R Z7391 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4589 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1556 29),Z5694,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2384 45),(R Z6807 u28 28),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3325,(R Z7476 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5245,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1824,(R Z5988 u28 28),Z1824,Z1824⟩,⟨(R u113 Z2555 113),(R (R Z7071 u28 28) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3656,(R Z7582 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R Z1144 u88 88),Z5454,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,(R (R Z6348 u64 64) u80 80),Z1969,Z1969⟩,⟨Z2776,Z7251,Z2776,Z2776⟩,⟨Z3873,Z7755,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4212,Z7785,(R u65 Z23 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z5484 u103 103),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2038,Z6436,Z2038,Z2038⟩,⟨Z2817,(R Z7301 u80 80),Z2817,Z2817⟩⟩,⟨⟨(R Z270 u8 8),Z4463,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1440,Z5606,Z1440,Z1440⟩,⟨Z2233,Z6748,Z2233,Z2233⟩,⟨(R Z3049 u124 124),(R Z7418 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z550,(R Z4643 u103 103),Z550,Z550⟩,⟨(R (R Z1656 u80 80) u88 88),Z5738,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2460 u64 64),Z6856,(R Z2460 u64 64),(R Z2460 u64 64)⟩,⟨Z3460,(R Z7513 u28 28),Z3460,Z3460⟩⟩,⟨⟨(R Z933 u84 84),Z5273,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1848,Z6084,Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z7093,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3722,(R Z7689 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4318,Z7808,(R u1 Z43 1)⟩,⟨(R u93 Z1286 93),Z5522,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2073,Z6541,Z2073,Z2073⟩,⟨(R u24 Z2853 24),Z7324,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z315,Z4519,Z315,Z315⟩,⟨(R u93 Z1488 93),Z5639,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2260 12),Z6769,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7446 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z572 12),Z5209,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R Z1736 u42 42),Z5777,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2508 113),(R Z6880 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3566,Z7534,Z3566,Z3566⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z5308,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1865,Z6160,Z1865,Z1865⟩,⟨(R (R Z2679 u84 84) u124 124),Z7159,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3767,(R Z7708 u28 28),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4352,Z7834,(R u1 Z92 1)⟩,⟨Z1348,Z5545,Z1348,Z1348⟩,⟨(R u106 Z2170 106),(R Z6600 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2890 u88 88),Z7371,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4558 u103 103),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1528 93),Z5668,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2318 109),(R Z6788 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3310,(R Z7463 u80 80),Z3310,Z3310⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z5229,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨Z1811,(R Z5828 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2525 49),Z6994,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3619,Z7550,Z3619,Z3619⟩⟩,⟨⟨Z1102,Z5437,Z1102,Z1102⟩,⟨Z1945,Z6280,Z1945,Z1945⟩,⟨Z2754,(R Z7196 u80 80),Z2754,Z2754⟩,⟨Z3829,Z7734,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4405,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,Z5577,Z1390,Z1390⟩,⟨Z2209,Z6664,Z2209,Z2209⟩,⟨(R u106 Z2991 106),(R (R Z7400 u28 28) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z459,Z4600,Z459,Z459⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5703,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6829 u28 28),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3335,(R Z7481 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z787,(R Z5250 u103 103),Z787,Z787⟩,⟨Z1828,Z6004,Z1828,Z1828⟩,⟨Z2574,(R Z7075 u80 80),Z2574,Z2574⟩,⟨Z3674,Z7597,Z3674,Z3674⟩⟩,⟨⟨(R u24 Z1154 24),Z5459,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1976 u110 110),Z6368,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2782,Z7265,Z2782,Z2782⟩,⟨Z3877,(R Z7762 u64 64),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4220,(R Z7790 u64 64),(R u65 Z27 65)⟩,⟨(R u24 (R u20 Z1208 20) 24),Z5497,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2047,(R Z6496 u28 28),Z2047,Z2047⟩,⟨(R Z2836 u103 103),(R (R Z7306 u64 64) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u72 Z277 72),Z4489,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5612,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2238,(R Z6753 u28 28),Z2238,Z2238⟩,⟨(R u60 Z3055 60),(R (R Z7434 u28 28) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z556,Z4676,Z556,Z556⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5745,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2469,Z6863,Z2469,Z2469⟩,⟨Z3465,(R Z7517 u28 28),Z3465,Z3465⟩⟩,⟨⟨Z962,Z5280,Z962,Z962⟩,⟨Z1853,(R Z6100 u64 64),Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R Z7119 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3738,(R Z7695 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4327,(R Z7814 u64 64),(R u65 Z63 65)⟩,⟨Z1307,Z5527,Z1307,Z1307⟩,⟨(R Z2077 u103 103),Z6556,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2867,(R Z7345 u28 28),Z2867,Z2867⟩⟩,⟨⟨(R Z323 u8 8),Z4530,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1493 93),Z5648,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u106 Z2270 106),Z6773,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3205 u110 110),(R Z7451 u80 80),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u12 Z580 12),Z5213,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u106 Z1755 106),(R Z5790 u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2512 113),(R Z6936 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3574,(R Z7538 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u20 Z1005 20),Z5421,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1869,Z6200,Z1869,Z1869⟩,⟨(R u113 Z2708 113),(R Z7173 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3774,(R Z7713 u28 28),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4364,(R Z7839 u64 64),(R u1 Z102 1)⟩,⟨Z1354,(R Z5551 u103 103),Z1354,Z1354⟩,⟨(R u106 Z2177 106),Z6616,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u49 Z2907 49),Z7377,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4567,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5675,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2323 109),(R (R Z6792 u64 64) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3314 u127 127),(R Z7468 u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z745,Z5235,Z745,Z745⟩,⟨Z1815,Z5855,Z1815,Z1815⟩,⟨(R u49 Z2531 49),(R Z7021 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3635,Z7554,Z3635,Z3635⟩⟩,⟨⟨Z1114,Z5443,Z1114,Z1114⟩,⟨Z1949,(R Z6312 u80 80),Z1949,Z1949⟩,⟨Z2763,Z7206,Z2763,Z2763⟩,⟨Z3858,Z7741,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4432,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1395,Z5588,Z1395,Z1395⟩,⟨Z2213,Z6680,Z2213,Z2213⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7404 u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4607,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1580 93),Z5712,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6833 u28 28),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3373,(R Z7486 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5256,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1832,Z6020,Z1832,Z1832⟩,⟨(R u49 Z2579 49),(R Z7079 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3682,Z7606,Z3682,Z3682⟩⟩,⟨⟨Z1167,(R Z5465 u103 103),Z1167,Z1167⟩,⟨Z1996,Z6384,Z1996,Z1996⟩,⟨Z2786,Z7270,Z2786,Z2786⟩,⟨Z3881,Z7771,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,Z7776,(R u1 Z4 1)⟩,⟨Z1193,(R Z5473 u103 103),Z1193,Z1193⟩,⟨Z2003,(R Z6408 u28 28),Z2003,Z2003⟩,⟨(R u63 Z2801 63),Z7285,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4446,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1406,Z5596,Z1406,Z1406⟩,⟨Z2220,Z6696,Z2220,Z2220⟩,⟨(R u63 Z3011 63),(R Z7409 u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4627 u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1593 93),Z5720,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z6843,Z2435,Z2435⟩,⟨Z3385,Z7494,Z3385,Z3385⟩⟩,⟨⟨Z900,Z5263,Z900,Z900⟩,⟨Z1837,Z6048,Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z7086,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3696,Z7614,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4235,Z7799,(R u65 Z32 65)⟩,⟨(R u24 (R u20 Z1219 20) 24),Z5511,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R Z2056 u8 8),(R Z6516 u28 28),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2841,Z7312,Z2841,Z2841⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z4496,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u29 Z1475 29),Z5620,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2247,Z6758,Z2247,Z2247⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R Z7439 u28 28) u80 80),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z561 u76 76),Z4696,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5759,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2487 u80 80) u110 110),Z6869,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,⟨Z3501,Z7522,Z3501,Z3501⟩⟩,⟨⟨(R Z985 u84 84),(R Z5288 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1858,(R Z6128 u28 28),Z1858,Z1858⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7138,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,⟨Z3759,(R Z7701 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4336,Z7821,(R u65 Z68 65)⟩,⟨(R Z1333 u28 28),(R Z5534 u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6572,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2874,(R Z7351 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u72 Z331 72),Z4539,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1501 29),Z5658,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2298 45),(R Z6780 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7456 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u28 28),Z5220,(R (R u12 Z590 12) u28 28),(R (R u12 Z590 12) u28 28)⟩,⟨Z1786,Z5805,Z1786,Z1786⟩,⟨(R u113 Z2517 113),(R Z6942 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3596,Z7543,Z3596,Z3596⟩⟩,⟨⟨(R u93 Z1076 93),Z5427,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z6244,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R Z7187 u64 64),Z2734,Z2734⟩,⟨Z3816,(R Z7719 u28 28),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4381,(R Z7852 u64 64),(R u65 Z117 65)⟩,⟨Z1380,(R Z5560 u103 103),Z1380,Z1380⟩,⟨(R (R u106 Z2185 106) u110 110),Z6636,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z2946,Z7386,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),Z4576,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1553,(R Z5683 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2337 45),Z6798,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3319,(R (R Z7473 u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5241,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1821,Z5968,Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z7054,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3649,(R Z7565 u64 64),Z3649,Z3649⟩⟩,⟨⟨Z1140,Z5449,Z1140,Z1140⟩,⟨Z1960,(R Z6336 u80 80),Z1960,Z1960⟩,⟨Z2773,(R Z7241 u28 28),Z2773,Z2773⟩,⟨Z3864,Z7749,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4198,(R Z7781 u64 64),(R u65 Z20 65)⟩,⟨(R Z1198 u88 88),Z5479,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2033,Z6424,Z2033,Z2033⟩,⟨(R u63 Z2805 63),(R Z7298 u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z247,Z4451,Z247,Z247⟩,⟨Z1410,Z5602,Z1410,Z1410⟩,⟨Z2225,(R Z6708 u64 64),Z2225,Z2225⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7415 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4635 u103 103),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1645,(R Z5727 u103 103),Z1645,Z1645⟩,⟨Z2457,Z6850,Z2457,Z2457⟩,⟨Z3434,Z7498,Z3434,Z3434⟩⟩,⟨⟨(R Z930 u84 84),(R Z5269 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1842,Z6072,Z1842,Z1842⟩,⟨(R u113 Z2604 113),Z7090,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3716,Z7625,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4248,Z7803,(R u1 Z39 1)⟩,⟨(R u29 Z1260 29),Z5517,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2070,(R (R Z6532 u28 28) u64 64),Z2070,Z2070⟩,⟨(R u24 Z2847 24),Z7316,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u78 Z293 78),Z4513,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1484 93),(R Z5627 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2251 12),(R Z6764 u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3158,(R (R (R Z7443 u28 28) u64 64) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u12 Z567 12),Z4715,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1731,(R Z5766 u103 103),Z1731,Z1731⟩,⟨(R u49 Z2505 49),Z6875,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3550,Z7531,Z3550,Z3550⟩⟩,⟨⟨(R u20 Z992 20),Z5301,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1862,Z6148,Z1862,Z1862⟩,⟨(R (R Z2676 u84 84) u124 124),Z7154,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3763,(R Z7705 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,Z4348,(R Z7826 u64 64),Z88⟩,⟨Z1345,Z5540,Z1345,Z1345⟩,⟨(R u106 Z2164 106),Z6588,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2883,Z7363,Z2883,Z2883⟩⟩,⟨⟨Z343,Z4554,Z343,Z343⟩,⟨(R u29 Z1507 29),(R Z5664 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2305 45),(R Z6785 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3304,(R (R Z7460 u64 64) u80 80),Z3304,Z3304⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z5225,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1791,(R Z5823 u103 103),Z1791,Z1791⟩,⟨Z2522,Z6951,Z2522,Z2522⟩,⟨Z3616,Z7547,Z3616,Z3616⟩⟩,⟨⟨Z1091,Z5433,Z1091,Z1091⟩,⟨Z1937,Z6264,Z1937,Z1937⟩,⟨Z2749,(R Z7193 u80 80),Z2749,Z2749⟩,⟨Z3823,(R (R Z7731 u28 28) u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4399,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1384 u28 28),Z5572,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2198,(R Z6652 u64 64),Z2198,Z2198⟩,⟨Z2979,(R Z7394 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z446 65),(R Z4591 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5696,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6808,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3327,(R Z7477 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z776 u77 77),Z5247,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1825,Z5992,Z1825,Z1825⟩,⟨(R u113 Z2556 113),(R Z7072 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3658,(R (R Z7587 u28 28) u64 64),Z3658,Z3658⟩⟩,⟨⟨(R Z1145 u88 88),Z5455,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1971 u110 110),Z6352,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2777,Z7252,Z2777,Z2777⟩,⟨Z3874,(R Z7758 u64 64),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4215,(R Z7786 u64 64),(R u65 Z24 65)⟩,⟨(R u24 Z1203 24),(R Z5486 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2041,Z6440,Z2041,Z2041⟩,⟨Z2820,(R Z7302 u80 80),Z2820,Z2820⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4471,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5608,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2235,(R Z6749 u80 80),Z2235,Z2235⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7419 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z551,(R Z4644 u103 103),Z551,Z551⟩,⟨(R (R Z1657 u80 80) u88 88),Z5739,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2461 u64 64),Z6857,(R Z2461 u64 64),(R Z2461 u64 64)⟩,⟨Z3462,(R Z7514 u28 28),Z3462,Z3462⟩⟩,⟨⟨Z934,Z5275,Z934,Z934⟩,⟨Z1849,Z6088,Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R Z7094 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3724,(R Z7691 u28 28),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4320,Z7809,(R u1 Z44 1)⟩,⟨(R u93 Z1287 93),Z5523,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u72 Z2074 72),Z6544,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u24 Z2856 24),Z7330,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z320,Z4520,Z320,Z320⟩,⟨(R u93 Z1489 93),Z5641,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6770,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7447 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z574 12),Z5210,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1737 u42 42),Z5779,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2509 113),(R Z6932 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3568,Z7535,Z3568,Z3568⟩⟩,⟨⟨(R u20 Z999 20),Z5418,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1866,Z6164,Z1866,Z1866⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7162 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3769,(R Z7710 u28 28),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4356,Z7835,(R u1 Z99 1)⟩,⟨Z1349,Z5546,Z1349,Z1349⟩,⟨(R u106 Z2171 106),Z6604,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2891 u88 88),Z7372,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4559 u103 103),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5670,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2319 109),(R Z6789 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7464 u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z5230,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R Z1812 u103 103),(R Z5830 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2527 49),Z7004,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3620,(R Z7551 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u24 Z1107 24),Z5438,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1946,(R Z6292 u64 64),Z1946,Z1946⟩,⟨Z2755,(R Z7197 u80 80),Z2755,Z2755⟩,⟨Z3830,Z7735,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z139,Z4407,Z139,Z139⟩,⟨Z1391,Z5579,Z1391,Z1391⟩,⟨Z2210,Z6668,Z2210,Z2210⟩,⟨(R Z2994 u124 124),(R Z7401 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z473 12),Z4602,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1567 29),Z5708,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),(R Z6830 u28 28),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3339,(R (R Z7482 u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z796 12),Z5252,(R u12 Z796 12),(R u12 Z796 12)⟩,⟨Z1829,Z6008,Z1829,Z1829⟩,⟨Z2575,(R Z7076 u80 80),Z2575,Z2575⟩,⟨Z3675,Z7598,Z3675,Z3675⟩⟩,⟨⟨(R u24 Z1155 24),Z5460,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1983,Z6372,Z1983,Z1983⟩,⟨Z2783,Z7266,Z2783,Z2783⟩,⟨Z3878,(R Z7767 u64 64),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4223 u103 103),Z7792,(R u65 Z28 65)⟩,⟨(R u24 Z1210 24),Z5499,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2051,(R Z6500 u28 28),Z2051,Z2051⟩,⟨(R (R Z2837 u103 103) u127 127),Z7307,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u78 Z282 78),Z4491,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5613,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2239,Z6754,Z2239,Z2239⟩,⟨(R u60 Z3060 60),(R (R Z7435 u28 28) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z557,Z4679,Z557,Z557⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5748,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2478,Z6864,Z2478,Z2478⟩,⟨Z3467,(R Z7518 u28 28),Z3467,Z3467⟩⟩,⟨⟨Z979,Z5281,Z979,Z979⟩,⟨Z1854,Z6108,Z1854,Z1854⟩,⟨Z2626,(R Z7120 u28 28),Z2626,Z2626⟩,⟨Z3739,(R Z7697 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4328,(R Z7816 u64 64),(R u65 Z64 65)⟩,⟨Z1327,Z5528,Z1327,Z1327⟩,⟨Z2083,Z6560,Z2083,Z2083⟩,⟨Z2868,(R Z7346 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R Z324 u8 8),Z4531,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u93 Z1495 93),Z5653,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2273,Z6774,Z2273,Z2273⟩,⟨(R Z3207 u110 110),(R (R Z7452 u64 64) u80 80),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u12 Z583 12),(R Z5214 u103 103),(R u12 Z583 12),(R u12 Z583 12)⟩,⟨(R u106 Z1756 106),(R Z5792 u103 103),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2513 113),(R Z6937 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3575,Z7539,Z3575,Z3575⟩⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z5422,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1870,Z6212,Z1870,Z1870⟩,⟨(R u113 Z2713 113),(R Z7177 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3803,(R Z7714 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4370,Z7844,(R u1 Z103 1)⟩,⟨Z1355,Z5553,Z1355,Z1355⟩,⟨(R u106 Z2178 106),Z6620,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u113 Z2921 113),Z7379,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4568,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1533 93),Z5676,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),Z6793,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7469 u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z746,Z5236,Z746,Z746⟩,⟨(R Z1817 u103 103),Z5858,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),Z7022,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3639,Z7555,Z3639,Z3639⟩⟩,⟨⟨Z1120,Z5444,Z1120,Z1120⟩,⟨Z1950,(R Z6316 u80 80),Z1950,Z1950⟩,⟨Z2764,Z7207,Z2764,Z2764⟩,⟨Z3859,Z7742,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4434,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1396,Z5589,Z1396,Z1396⟩,⟨Z2214,Z6684,Z2214,Z2214⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7405 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u78 Z502 78),Z4608,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1581 93),Z5713,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z6839,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3375,(R Z7490 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5258,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,Z6024,Z1833,Z1833⟩,⟨(R u49 Z2586 49),(R Z7080 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3684,Z7607,Z3684,Z3684⟩⟩,⟨⟨Z1186,Z5467,Z1186,Z1186⟩,⟨Z1998,Z6388,Z1998,Z1998⟩,⟨Z2787,Z7272,Z2787,Z2787⟩,⟨Z3882,Z7772,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4194,Z7777,(R u1 Z8 1)⟩,⟨(R Z1195 u88 88),Z5475,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2030,Z6412,Z2030,Z2030⟩,⟨(R u63 Z2802 63),(R Z7293 u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4447,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1407,Z5598,Z1407,Z1407⟩,⟨Z2222,(R Z6697 u64 64),Z2222,Z2222⟩,⟨(R u63 Z3018 63),(R (R Z7410 u64 64) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u12 Z517 12),(R Z4628 u103 103),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1606,Z5721,Z1606,Z1606⟩,⟨Z2450,(R Z6847 u64 64),Z2450,Z2450⟩,⟨Z3388,Z7495,Z3388,Z3388⟩⟩,⟨⟨Z901,Z5264,Z901,Z901⟩,⟨Z1838,Z6052,Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z7087,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3703,Z7615,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4236,Z7800,(R u65 Z34 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5512,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2067,(R Z6520 u28 28),Z2067,Z2067⟩,⟨Z2843,Z7313,Z2843,Z2843⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4497,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R u29 Z1477 29),Z5621,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2248 60),Z6759,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7440 u28 28) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z562 u76 76),Z4702,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5762 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),Z6870,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3505,Z7523,Z3505,Z3505⟩⟩,⟨⟨(R Z986 u84 84),(R Z5290 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1859,Z6132,Z1859,Z1859⟩,⟨Z2660,Z7139,Z2660,Z2660⟩,⟨Z3760,(R Z7702 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4339 u103 103),(R Z7822 u64 64),(R u65 Z69 65)⟩,⟨Z1337,Z5536,Z1337,Z1337⟩,⟨(R u109 Z2121 109),Z6576,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2877,Z7357,Z2877,Z2877⟩⟩,⟨⟨(R u72 Z332 72),Z4540,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1502 29),Z5659,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2299 45),(R (R Z6782 u28 28) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7457 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u28 28),Z5222,(R (R u12 Z591 12) u28 28),(R (R u12 Z591 12) u28 28)⟩,⟨Z1787,Z5807,Z1787,Z1787⟩,⟨(R u113 Z2518 113),(R Z6944 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3613,Z7544,Z3613,Z3613⟩⟩,⟨⟨(R u93 Z1077 93),Z5429,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),(R Z6252 u28 28),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2742,(R Z7188 u80 80),Z2742,Z2742⟩,⟨Z3818,(R (R Z7722 u28 28) u64 64),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4384,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1381 u28 28),(R Z5561 u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6644,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u60 Z2959 60),Z7388,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4583,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1554 29),(R Z5685 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z6799,Z2382,Z2382⟩,⟨Z3320,(R Z7474 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5242,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1822,Z5976,Z1822,Z1822⟩,⟨(R u113 Z2553 113),(R Z7068 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3651,(R Z7578 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z1142 u88 88),Z5450,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1962,(R Z6340 u80 80),Z1962,Z1962⟩,⟨Z2774,Z7248,Z2774,Z2774⟩,⟨Z3866,(R Z7753 u64 64),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4203,Z7782,(R u65 Z21 65)⟩,⟨(R Z1199 u88 88),(R Z5482 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2035,Z6428,Z2035,Z2035⟩,⟨(R u63 Z2807 63),(R Z7299 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4452,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1411,Z5603,Z1411,Z1411⟩,⟨Z2229,(R Z6712 u64 64),Z2229,Z2229⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7416 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4636 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5728 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2458 u64 64),Z6851,(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3437,Z7499,Z3437,Z3437⟩⟩,⟨⟨(R Z931 u84 84),Z5271,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1845,Z6076,Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z7091,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3718,(R Z7629 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4314,Z7804,(R u1 Z40 1)⟩,⟨(R u29 Z1261 29),Z5519,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u72 Z2071 72),Z6536,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u24 Z2850 24),Z7318,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z300,Z4515,Z300,Z300⟩,⟨(R u93 Z1485 93),(R Z5628 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6765,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7444 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z569 12),Z4716,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1733 u42 42),Z5774,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2506 113),Z6876,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3563,Z7532,Z3563,Z3563⟩⟩,⟨⟨(R u20 Z993 20),Z5303,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1863,Z6152,Z1863,Z1863⟩,⟨(R Z2677 u84 84),(R Z7157 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3764,(R Z7706 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4350,(R Z7829 u64 64),(R u1 Z90 1)⟩,⟨Z1346,Z5542,Z1346,Z1346⟩,⟨(R u106 Z2165 106),Z6592,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2887,Z7364,Z2887,Z2887⟩⟩,⟨⟨(R Z352 u103 103),Z4555,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1509 29),Z5666,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2306 45),(R Z6786 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3305,(R Z7461 u80 80),Z3305,Z3305⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z5226,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨Z1799,(R Z5824 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2523 49),Z6952,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3617,Z7548,Z3617,Z3617⟩⟩,⟨⟨Z1095,Z5434,Z1095,Z1095⟩,⟨Z1940,Z6272,Z1940,Z1940⟩,⟨Z2750,(R Z7194 u80 80),Z2750,Z2750⟩,⟨Z3824,(R (R Z7732 u28 28) u64 64),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4403,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1385 u28 28),Z5573,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2199,Z6656,Z2199,Z2199⟩,⟨(R u106 Z2989 106),(R Z7397 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4592 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1564 29),Z5698,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z6810,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3331,(R (R Z7478 u64 64) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u12 Z783 12),Z5248,(R u12 Z783 12),(R u12 Z783 12)⟩,⟨Z1826,Z5996,Z1826,Z1826⟩,⟨(R u113 Z2557 113),(R Z7073 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3671,Z7590,Z3671,Z3671⟩⟩,⟨⟨(R Z1147 u88 88),(R Z5456 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1972 u110 110),(R Z6360 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2780,Z7257,Z2780,Z2780⟩,⟨Z3875,Z7759,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4216,Z7787,(R u65 Z25 65)⟩,⟨(R u24 Z1205 24),Z5494,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2042,Z6444,Z2042,Z2042⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7303 u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z4476,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5609 u103 103),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2236,Z6750,Z2236,Z2236⟩,⟨(R Z3051 u127 127),(R Z7421 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z554,Z4674,Z554,Z554⟩,⟨(R (R Z1658 u80 80) u88 88),Z5741,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2466,Z6858,Z2466,Z2466⟩,⟨Z3463,(R Z7515 u28 28),Z3463,Z3463⟩⟩,⟨⟨Z936,(R Z5277 u103 103),Z936,Z936⟩,⟨Z1851,Z6092,Z1851,Z1851⟩,⟨(R u113 Z2615 113),Z7100,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3733,(R Z7692 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4322,Z7810,(R u1 Z45 1)⟩,⟨(R u93 Z1292 93),(R Z5524 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u72 Z2075 72),Z6548,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u24 Z2859 24),(R Z7343 u28 28),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4523 u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1490 93),Z5643,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6771,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R Z3183 u61 61),(R Z7448 u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u12 Z576 12),Z5211,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u106 Z1749 106),Z5781,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2510 113),(R Z6933 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3570,Z7536,Z3570,Z3570⟩⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z5419,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1867,(R Z6168 u64 64),Z1867,Z1867⟩,⟨(R u49 Z2682 49),Z7165,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3771,(R (R Z7711 u28 28) u64 64),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4362,(R Z7836 u64 64),(R u1 Z100 1)⟩,⟨Z1350,Z5547,Z1350,Z1350⟩,⟨(R u106 Z2172 106),Z6608,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2892 u88 88),Z7373,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4560 u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1530 93),(R Z5672 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2320 109),(R Z6790 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7466 u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z724,Z5231,Z724,Z724⟩,⟨(R Z1813 u103 103),(R Z5833 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2528 49),Z7009,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,Z7552,Z3632,Z3632⟩⟩,⟨⟨(R u24 Z1108 24),Z5439,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1947,(R Z6296 u80 80),Z1947,Z1947⟩,⟨Z2757,(R Z7200 u80 80),Z2757,Z2757⟩,⟨Z3831,Z7736,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z141,Z4427,Z141,Z141⟩,⟨Z1392,Z5582,Z1392,Z1392⟩,⟨Z2211,(R Z6672 u64 64),Z2211,Z2211⟩,⟨Z2999,(R Z7402 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z491 78),Z4603,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5709 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6831 u28 28),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3341,(R Z7484 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5253,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1830,Z6012,Z1830,Z1830⟩,⟨(R u49 Z2576 49),(R Z7077 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3677,Z7600,Z3677,Z3677⟩⟩,⟨⟨(R u24 Z1158 24),Z5462,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1984,Z6376,Z1984,Z1984⟩,⟨Z2784,Z7267,Z2784,Z2784⟩,⟨Z3879,Z7769,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4224 u103 103),(R Z7796 u64 64),(R u65 Z29 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5501,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R Z2053 u8 8),(R Z6504 u28 28),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7309 u28 28),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z4492,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R u29 Z1468 29),Z5615,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2240,Z6755,Z2240,Z2240⟩,⟨(R u60 Z3066 60),(R (R Z7436 u28 28) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z558,Z4687,Z558,Z558⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5753 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6865,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3495,(R Z7519 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z980,Z5283,Z980,Z980⟩,⟨Z1855,(R Z6112 u80 80),Z1855,Z1855⟩,⟨Z2628,(R Z7121 u28 28),Z2628,Z2628⟩,⟨Z3741,(R Z7698 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4331,(R Z7817 u64 64),(R u65 Z65 65)⟩,⟨(R Z1328 u28 28),Z5530,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2107 u42 42),Z6564,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2869,(R Z7347 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R Z325 u8 8),Z4532,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1497 93),Z5654,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u106 Z2279 106),Z6775,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3208 u110 110),(R Z7453 u80 80),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u12 Z587 12),Z5216,(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1761,(R Z5794 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2514 113),(R Z6938 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3578,Z7540,Z3578,Z3578⟩⟩,⟨⟨Z1042,(R Z5423 u103 103),Z1042,Z1042⟩,⟨(R u45 Z1873 45),Z6220,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2714 113),Z7180,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3810,(R Z7716 u28 28),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4374,(R Z7845 u64 64),(R u1 Z104 1)⟩,⟨Z1356,Z5554,Z1356,Z1356⟩,⟨(R u106 Z2182 106),Z6624,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2928 113),Z7381,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4571,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5678,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z6795 u28 28),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R Z3316 u124 124),(R Z7470 u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z747,Z5237,Z747,Z747⟩,⟨Z1818,Z5864,Z1818,Z1818⟩,⟨(R u113 Z2549 113),(R Z7026 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3642,(R Z7556 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z1128,Z5445,Z1128,Z1128⟩,⟨Z1951,(R Z6320 u80 80),Z1951,Z1951⟩,⟨Z2768,Z7209,Z2768,Z2768⟩,⟨Z3860,Z7743,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4435,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1400,(R Z5590 u103 103),Z1400,Z1400⟩,⟨Z2215,(R Z6688 u64 64),Z2215,Z2215⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7406 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4614,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u93 Z1582 93),Z5715,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),Z6840,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3378,Z7491,Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5259,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1834,(R Z6028 u64 64),Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z7082,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3689,Z7610,Z3689,Z3689⟩⟩,⟨⟨Z1187,Z5468,Z1187,Z1187⟩,⟨Z1999,Z6392,Z1999,Z1999⟩,⟨(R u63 Z2795 63),Z7274,(R u63 Z2795 63),(R u63 Z2795 63)⟩,⟨Z3883,Z7773,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4195,Z7778,(R u1 Z18 1)⟩,⟨(R Z1196 u88 88),Z5476,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2031,Z6416,Z2031,Z2031⟩,⟨Z2803,(R (R Z7296 u28 28) u80 80),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z233 65),Z4448,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1408,Z5599,Z1408,Z1408⟩,⟨Z2223,(R Z6700 u64 64),Z2223,Z2223⟩,⟨Z3041,(R Z7413 u80 80),Z3041,Z3041⟩⟩,⟨⟨(R u12 Z518 12),(R Z4631 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5723,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2453,Z6848,Z2453,Z2453⟩,⟨Z3390,Z7496,Z3390,Z3390⟩⟩,⟨⟨Z903,Z5266,Z903,Z903⟩,⟨Z1839,(R Z6060 u28 28),Z1839,Z1839⟩,⟨(R u113 Z2602 113),Z7088,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3704,(R Z7617 u64 64),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z35,Z4239,Z7801,Z35⟩,⟨Z1254,Z5515,Z1254,Z1254⟩,⟨Z2068,(R Z6524 u28 28),Z2068,Z2068⟩,⟨(R u24 Z2844 24),Z7314,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u72 Z289 72),Z4498,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1478 29),Z5623,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u12 Z2249 12),Z6760,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7441 u28 28) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z563 u76 76),Z4703,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5763 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2491 49),(R Z6873 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3506,Z7524,Z3506,Z3506⟩⟩,⟨⟨Z988,Z5298,Z988,Z988⟩,⟨Z1860,Z6136,Z1860,Z1860⟩,⟨Z2666,Z7140,Z2666,Z2666⟩,⟨Z3761,(R Z7703 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4340 u103 103),Z7823,(R u65 Z70 65)⟩,⟨Z1341,Z5537,Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z6580,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2878,Z7360,Z2878,Z2878⟩⟩,⟨⟨(R u72 Z334 72),Z4547,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1504 29),Z5661,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2301 45),(R Z6783 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7458 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5223,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1788,Z5809,Z1788,Z1788⟩,⟨(R u113 Z2519 113),Z6946,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3614,(R Z7545 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u93 Z1082 93),Z5431,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,Z6256,Z1924,Z1924⟩,⟨Z2743,(R Z7189 u80 80),Z2743,Z2743⟩,⟨Z3820,(R Z7725 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4391 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1382 u28 28),(R Z5562 u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2189,Z6645,Z2189,Z2189⟩,⟨(R u60 Z2961 60),Z7390,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4584,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1555 29),Z5693,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6801,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3321,(R Z7475 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5243,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1823,Z5980,Z1823,Z1823⟩,⟨(R u113 Z2554 113),(R Z7069 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3654,(R Z7580 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R Z1143 u88 88),Z5452,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1963,(R Z6344 u80 80),Z1963,Z1963⟩,⟨Z2775,Z7249,Z2775,Z2775⟩,⟨Z3868,Z7754,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4211,Z7783,(R u65 Z22 65)⟩,⟨Z1200,(R Z5483 u103 103),Z1200,Z1200⟩,⟨Z2036,Z6432,Z2036,Z2036⟩,⟨Z2810,(R Z7300 u80 80),Z2810,Z2810⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4455,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1412,Z5604,Z1412,Z1412⟩,⟨Z2232,Z6740,Z2232,Z2232⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7417 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z531,(R Z4642 u103 103),Z531,Z531⟩,⟨(R Z1655 u80 80),(R Z5730 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2459 u64 64),(R Z6855 u64 64),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3439,(R Z7512 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z932 u84 84),Z5272,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1847,Z6080,Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z7092,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3719,(R Z7688 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4316,(R Z7807 u64 64),(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),Z5521,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2072 72),Z6540,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2852,Z7323,Z2852,Z2852⟩⟩,⟨⟨Z314,Z4516,Z314,Z314⟩,⟨(R u93 Z1486 93),(R Z5630 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2259 60),(R Z6768 u28 28),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7445 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z570 12),Z5208,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1735,Z5775,Z1735,Z1735⟩,⟨(R u113 Z2507 113),(R Z6877 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3564,Z7533,Z3564,Z3564⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z5305,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1864,Z6156,Z1864,Z1864⟩,⟨(R (R Z2678 u84 84) u124 124),Z7158,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3765,(R Z7707 u28 28),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4351,Z7833,(R u1 Z91 1)⟩,⟨Z1347,(R Z5543 u103 103),Z1347,Z1347⟩,⟨(R u106 Z2166 106),Z6596,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2889 u88 88),Z7370,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u72 Z380 72),Z4556,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1527 93),Z5667,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6787 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3306,(R Z7462 u80 80),Z3306,Z3306⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R Z5227 u103 103),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨Z1800,(R Z5826 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2524 49),(R Z6982 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3618,Z7549,Z3618,Z3618⟩⟩,⟨⟨(R u24 Z1096 24),(R Z5435 u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1943,Z6276,Z1943,Z1943⟩,⟨Z2752,(R Z7195 u80 80),Z2752,Z2752⟩,⟨Z3825,Z7733,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4404,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1388,Z5575,Z1388,Z1388⟩,⟨Z2203,Z6660,Z2203,Z2203⟩,⟨Z2990,(R Z7398 u80 80),Z2990,Z2990⟩⟩,⟨⟨(R Z455 u77 77),Z4599,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1565 29),Z5700,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2393 45),Z6811,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3333,(R Z7479 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z784 12),Z5249,(R u12 Z784 12),(R u12 Z784 12)⟩,⟨Z1827,Z6000,Z1827,Z1827⟩,⟨(R u113 Z2558 113),(R Z7074 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3672,Z7592,Z3672,Z3672⟩⟩,⟨⟨Z1148,Z5458,Z1148,Z1148⟩,⟨(R Z1974 u110 110),Z6364,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2781,Z7258,Z2781,Z2781⟩,⟨Z3876,Z7761,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4219,Z7789,(R u65 Z26 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5495,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2044,(R Z6448 u64 64),Z2044,Z2044⟩,⟨(R Z2835 u127 127),(R Z7305 u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u72 Z276 72),Z4479,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5611,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2237,Z6751,Z2237,Z2237⟩,⟨(R u60 Z3054 60),(R (R Z7422 u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z555,Z4675,Z555,Z555⟩,⟨Z1659,Z5743,Z1659,Z1659⟩,⟨Z2467,Z6859,Z2467,Z2467⟩,⟨Z3464,(R Z7516 u28 28),Z3464,Z3464⟩⟩,⟨⟨(R u20 Z941 20),Z5279,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1852,Z6096,Z1852,Z1852⟩,⟨(R u113 Z2616 113),(R Z7106 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3735,(R Z7693 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4326,(R Z7811 u64 64),(R u65 Z62 65)⟩,⟨(R u93 Z1293 93),Z5526,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u72 Z2076 72),Z6552,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R Z2861 u64 64),(R Z7344 u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4524 u103 103),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1492 93),Z5645,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u106 Z2269 106),Z6772,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3195,(R Z7449 u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u12 Z578 12),Z5212,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R u106 Z1753 106),Z5784,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2511 113),(R (R Z6935 u28 28) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3572,Z7537,Z3572,Z3572⟩⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z5420,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1868,Z6184,Z1868,Z1868⟩,⟨(R Z2705 u61 61),(R Z7169 u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩,⟨Z3773,(R Z7712 u28 28),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4363,Z7838,(R u1 Z101 1)⟩,⟨Z1353,Z5549,Z1353,Z1353⟩,⟨(R u106 Z2176 106),Z6612,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u49 Z2895 49),Z7375,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4566,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u93 Z1531 93),Z5674,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2322 109),(R Z6791 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7467 u64 64) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z729,Z5233,Z729,Z729⟩,⟨(R Z1814 u103 103),Z5853,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),Z7017,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3633,Z7553,Z3633,Z3633⟩⟩,⟨⟨(R u24 Z1111 24),Z5441,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1948,(R Z6300 u80 80),Z1948,Z1948⟩,⟨Z2762,Z7202,Z2762,Z2762⟩,⟨Z3854,(R Z7740 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4428,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1394,Z5587,Z1394,Z1394⟩,⟨Z2212,Z6676,Z2212,Z2212⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7403 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4604,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5711,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2397 45),(R Z6832 u28 28),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3372,(R (R Z7485 u64 64) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5254,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1831,Z6016,Z1831,Z1831⟩,⟨(R u49 Z2578 49),(R Z7078 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3680,Z7605,Z3680,Z3680⟩⟩,⟨⟨Z1161,Z5464,Z1161,Z1161⟩,⟨Z1987,Z6380,Z1987,Z1987⟩,⟨Z2785,Z7269,Z2785,Z2785⟩,⟨Z3880,Z7770,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4231,Z7797,(R u65 Z30 65)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5504,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨(R Z2054 u8 8),(R Z6508 u28 28),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7310,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u72 Z285 72),Z4493,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1471 29),(R Z5617 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2241,Z6756,Z2241,Z2241⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R Z7437 u28 28) u80 80),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z559 u76 76),Z4694,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5756,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6866,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3498,(R Z7520 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z983 u84 84),(R Z5286 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1856,Z6116,Z1856,Z1856⟩,⟨(R u60 Z2645 60),(R Z7124 u28 28),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3756,(R Z7699 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4332,Z7818,(R u65 Z66 65)⟩,⟨(R Z1329 u28 28),Z5532,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6565 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2871,(R Z7348 u28 28),Z2871,Z2871⟩⟩,⟨⟨(R u72 Z328 72),Z4535,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5655 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6778 u64 64),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3209 u110 110),(R Z7454 u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R u12 Z588 12) u28 28),Z5217,(R (R u12 Z588 12) u28 28),(R (R u12 Z588 12) u28 28)⟩,⟨Z1765,Z5802,Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R Z6940 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3589,Z7541,Z3589,Z3589⟩⟩,⟨⟨(R u29 Z1044 29),Z5425,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1880 45),(R Z6232 u64 64),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2719 113),Z7181,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3811,(R (R Z7717 u28 28) u64 64),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4377,Z7846,(R u65 Z115 65)⟩,⟨Z1358,Z5555,Z1358,Z1358⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6628 u64 64),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u113 Z2933 113),Z7383,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4572,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u93 Z1535 93),(R Z5681 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2331 45),Z6796,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3317,(R Z7471 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z748,Z5238,Z748,Z748⟩,⟨Z1819,Z5956,Z1819,Z1819⟩,⟨(R u113 Z2550 113),Z7029,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3644,Z7559,Z3644,Z3644⟩⟩,⟨⟨Z1138,(R Z5446 u103 103),Z1138,Z1138⟩,⟨Z1954,(R Z6328 u80 80),Z1954,Z1954⟩,⟨Z2771,Z7219,Z2771,Z2771⟩,⟨Z3861,(R Z7747 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4436,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1401,Z5593,Z1401,Z1401⟩,⟨Z2217,Z6692,Z2217,Z2217⟩,⟨(R u60 Z3007 60),(R Z7407 u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4615,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u93 Z1590 93),(R Z5717 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),Z6841,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3382,Z7492,Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5260 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1835,Z6032,Z1835,Z1835⟩,⟨(R u49 Z2588 49),(R Z7084 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3690,Z7612,Z3690,Z3690⟩⟩,⟨⟨Z1191,Z5469,Z1191,Z1191⟩,⟨Z2001,Z6396,Z2001,Z2001⟩,⟨(R u63 Z2796 63),Z7278,(R u63 Z2796 63),(R u63 Z2796 63)⟩,⟨Z3884,Z7774,Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35025 ok35025)
