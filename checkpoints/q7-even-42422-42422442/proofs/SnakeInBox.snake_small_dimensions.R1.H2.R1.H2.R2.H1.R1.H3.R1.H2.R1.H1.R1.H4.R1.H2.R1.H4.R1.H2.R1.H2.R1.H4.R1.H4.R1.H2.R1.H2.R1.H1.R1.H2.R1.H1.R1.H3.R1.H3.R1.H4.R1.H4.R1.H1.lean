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
private def s29250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 105563317452864) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 1130531059214909452) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 1071946878649925664) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268778631) (lf 138551552573564) (lf 10268778631) (lf 10268778631)) (node (lf 64325255864341) (lf 1134993975838097438) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579145) (lf 1130533259983028262) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 1153022670682914852) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 151736094466052) (lf 900818886352986164) (lf 151736094466052) (lf 151736094466052)) (node (lf 105565532897460) (lf 8265060175009817395246) (lf 105565532897460) (lf 105565532897460)) (node (lf 14564384969) (lf 1107960283042938888) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606910140) (lf 7969930289725995352120) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 86441664369572614550798358) (lf 138549404860494) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 565315) (lf 9298077853035035983936) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 7305793436785970806798) (lf 1990885) (lf 1990885)) (node (lf 3457321) (lf 1153052362060709992) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674252) (lf 117657945423950) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772262603) (lf 1130534357884059662) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 1071964470836232224) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1206988890263601156) (lf 1008895937332641822) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 134702859460757) (lf 7896017206044386557996) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 1130512371275055172) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 8707800041680603316260) (lf 8389566517) (lf 8389566517))) (node (node (lf 47832447049751) (lf 1008906383028650038) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056383) (lf 8855301945472603127860) (lf 2056383) (lf 2056383)) (node (lf 12765570287955020955674) (lf 8560172030501967134728) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1157563658807279808) (lf 8707755023276515573828) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1368227) (lf 864778000074801182) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 1135017065582280776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1107966880112705556) (lf 7047258181) (lf 7047258181)) (lf 3506491))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 131404458745999) (lf 7895981169550786134046) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886871693) (lf 1130531059885998102) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856700463) (lf 1044953867785797664) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863667727) (lf 900827139401121836) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407855638) (lf 7896107278036934131756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 1130538759688732742) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805189939383) (lf 9076861023945032040484) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782145171) (lf 1080969474624847936) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 9298167918430513791028) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 8560027917512914272268) (lf 6376054863) (lf 6376054863)) (node (lf 3195149) (lf 9002947965552190685254) (lf 3195149) (lf 3195149))) (node (node (lf 127005338427527) (lf 1008900884732313644) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646665) (lf 1080987063388209230) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 6125057705276382412822) (lf 1892455) (lf 1892455)) (lf 3227975))) (node (node (node (lf 2617434119) (lf 105564056256576) (lf 2617434119) (lf 2617434119)) (node (lf 925761) (lf 7896071241543333707806) (lf 925761) (lf 925761)) (node (lf 44535523156041) (lf 1130511269615927332) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211053) (lf 7969741127546529169444) (lf 7584211053) (lf 7584211053))) (node (node (lf 13959807116) (lf 1135014320024813612) (lf 13959807116) (lf 13959807116)) (node (lf 1515577) (lf 7527082325669036064814) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 1130534363923857512) (lf 135804116164807) (lf 135804116164807)) (node (lf 7047159865) (lf 1153049059096592422) (lf 7047159865) (lf 7047159865))) (node (node (lf 119309428007061) (lf 1135017065582231619) (lf 119309428007061) (lf 119309428007061)) (node (lf 516127) (lf 1080963973643878454) (lf 516127) (lf 516127)) (node (lf 12986944728738332016672) (lf 6125057700878335901710) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277079) (lf 9003056057440805912656) (lf 3277079) (lf 3277079))) (node (node (lf 466981) (lf 918833290231250996) (lf 466981) (lf 466981)) (node (lf 57729259970569) (lf 1130531058946473992) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 7969885235038023893014) (lf 16040911015) (lf 16040911015)) (lf 3408215)))) (node (node (node (node (lf 155659) (lf 3195245) (lf 155659) (lf 155659)) (node (lf 59926403964965) (lf 1135012669415194688) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668971721) (lf 1130538755796418572) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792478797) (lf 1044926379994693664) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13490004101) (lf 783715955963707422) (lf 13490004101) (lf 13490004101)) (node (lf 93091568025198314593337364) (lf 9298167906335885885470) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948557) (lf 140754334040102) (lf 16174948557) (lf 16174948557)) (node (lf 1085498367919587536) (lf 8560172045895129923620) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12147925139) (lf 963869287243235380) (lf 12147925139) (lf 12147925139)) (node (lf 105565532881048) (lf 1008901980485697582) (lf 105565532881048) (lf 105565532881048)) (node (lf 119311441666201) (lf 9002749773083725561864) (lf 119311441666201) (lf 119311441666201)) (node (lf 210014640521278) (lf 1153035866164822072) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 122056462221454) (lf 1135024762163740739) (lf 122056462221454) (lf 122056462221454)) (node (lf 1614019) (lf 8265105220901695832128) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 7969885230639977381902) (lf 1990887) (lf 1990887)) (node (lf 3309873) (lf 1153056760509939822) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 3154436111) (lf 1008923974476496982) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162629) (lf 1130494775867523092) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 972886377069330464) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11610988683) (lf 1134993975838007326) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424759956) (lf 7379517379178834346028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443400389) (lf 1130531062973005892) (lf 16443400389) (lf 16443400389)) (node (lf 139104664461493) (lf 1153035864822644772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256777044239291965446) (lf 900825483422752832) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1126004373065187498) (lf 7896107282434980642868) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1728715) (lf 8560181037701221892104) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 8707800059272789360708) (lf 3219847) (lf 3219847))) (node (node (lf 3557138469) (lf 963857191877132318) (lf 3557138469) (lf 3557138469)) (node (lf 98530627489893313900199942) (lf 8855446071655795523656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 7674584206371291693076) (lf 6778560549) (lf 6778560549)) (lf 3408193))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260750) (lf 7527055295275178770462) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062963875027697860) (lf 137999849668640) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 110620845065368920025317422) (lf 1108013059601661984) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9961593105864873598982) (lf 94563235029036) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 105015777091751) (lf 8265060173910305767468) (lf 105015777091751) (lf 105015777091751)) (node (lf 47834326425623) (lf 1130533262801600592) (lf 47834326425623) (lf 47834326425623)) (node (lf 1112522164304265398) (lf 8560118003799113007142) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782145159) (lf 1135014321366990912) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091053) (lf 8265006136212335362102) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 8560181039900245147660) (lf 6375989279) (lf 6375989279)) (node (lf 3162383) (lf 9076770970644182138950) (lf 3162383) (lf 3162383))) (node (node (lf 1035927981061849222) (lf 819750799894036526) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 9298167937122211463254) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 7674584207470803320854) (lf 7986864231) (lf 7986864231)) (lf 3375437))) (node (node (node (lf 10134560903) (lf 109964250251336) (lf 10134560903) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 900806792127774750) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434569) (lf 1130531060825522212) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695761) (lf 9002758795676143108132) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 900827139535339566) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 7379517380278345973806) (lf 4362543159) (lf 4362543159)) (node (lf 8191327264458147414166) (lf 1130534364192292972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072827) (lf 7674728341350577111096) (lf 2072827) (lf 2072827))) (node (node (lf 972878684850667668) (lf 963882483530252364) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819292335) (lf 8855446061760190873654) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490641) (lf 7674584203072756809742) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473695) (lf 9076861048134287851600) (lf 3473695) (lf 3473695))) (node (node (lf 466953) (lf 1080962876816883764) (lf 466953) (lf 466953)) (node (lf 57730333745161) (lf 1130538755527983112) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 8560226081394077073430) (lf 1908841) (lf 1908841)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 1008916277895102536) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769540) (lf 1130493675953225742) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129722466349) (lf 1044936275599491104) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1138699) (lf 900806791725080606) (lf 1138699) (lf 1138699)) (node (lf 134702322573477) (lf 783720898397323308) (lf 134702322573477) (lf 134702322573477)) (node (lf 16175079633) (lf 1130522266074546232) (lf 16175079633) (lf 16175079633)) (node (lf 7986913395) (lf 8560181053094384680996) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147957909) (lf 1008913530995081268) (lf 12147957909) (lf 12147957909)) (node (lf 417835) (lf 8855446057362144362542) (lf 417835) (lf 417835)) (node (lf 123709622395033) (lf 8707610875103090622472) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304224686273) (lf 1153049060304551992) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 53330676293663) (lf 1135030259721961539) (lf 53330676293663) (lf 53330676293663)) (node (lf 1613893) (lf 9298239982621621616704) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 8560226076996030562318) (lf 1925315) (lf 1925315)) (lf 3424565))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 1135030261601239136) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 140754333892628) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167084) (lf 1107994367903711264) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11610988677) (lf 878297596391964716) (lf 11610988677) (lf 11610988677)) (node (lf 1499191) (lf 8855256905078282829868) (lf 1499191) (lf 1499191)) (node (lf 16443449493) (lf 1130538759554515012) (lf 16443449493) (lf 16443449493)) (node (lf 974963) (lf 9002983975657512042532) (lf 974963) (lf 974963))) (node (node (lf 87421443301511) (lf 918841539252813888) (lf 87421443301511) (lf 87421443301511)) (node (lf 8389140541) (lf 8265060178308352278580) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 8560262102494514708488) (lf 6510321741) (lf 6510321741)) (node (lf 3449251) (lf 8707836088069808390212) (lf 3449251) (lf 3449251))) (node (node (lf 1026915284114751620) (lf 783720903363379244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023060679) (lf 8265105227498765598796) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 8560226080294565445652) (lf 15638241445) (lf 15638241445)) (lf 3178821))) (node (node (node (lf 1105927) (lf 107212988153886) (lf 1105927) (lf 1105927)) (node (lf 4362461229) (lf 810734799580200990) (lf 4362461229) (lf 4362461229)) (node (lf 61028331806791) (lf 138004279394336) (lf 61028331806791) (lf 61028331806791)) (node (lf 1080995317913796782) (lf 1108016358136594464) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11745222791) (lf 963877534184423468) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 1080958476085739564) (lf 100617327796375) (lf 100617327796375)) (node (lf 103366625961301253300994070) (lf 140754334384208) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913369) (lf 8707745999584586399782) (lf 7986913369) (lf 7986913369))) (node (node (lf 7896026202252887867526) (lf 109956397858883) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362592303) (lf 900819986267308086) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 9076861010750892507148) (lf 14967038111) (lf 14967038111)) (node (lf 3293455) (lf 1153049061244076102) (lf 3293455) (lf 3293455))) (node (node (lf 2617548809) (lf 95667712802862) (lf 2617548809) (lf 2617548809)) (node (lf 57730333745223) (lf 1130485978969063432) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 8781388851895389683734) (lf 7986798631) (lf 7986798631)) (lf 3359055))) (node (node (node (lf 11208351879) (lf 13087473742) (lf 11208351879) (lf 11208351879)) (node (lf 12282388627) (lf 9298059819944828796958) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 1130538757407031332) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 7305739405685070168100) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161191059) (lf 1008901984982138926) (lf 14161191059) (lf 14161191059)) (node (lf 4362543157) (lf 8265006131814288850990) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 1130537662861443182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436585663037532) (lf 9002893914660080746552) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 12684796045) (lf 1080976073842098252) (lf 12684796045) (lf 12684796045)) (node (lf 4362543137) (lf 7896107289032050409536) (lf 4362543137) (lf 4362543137)) (node (lf 140752589668560) (lf 8781388847497343172622) (lf 140752589668560) (lf 140752589668560)) (node (lf 3277089) (lf 1153049062452035672) (lf 3277089) (lf 3277089))) (node (node (lf 10920940896786177097736) (lf 918834389742878774) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 119311039013063) (lf 137998104789004) (lf 119311039013063) (lf 119311039013063)) (node (lf 132506789404873) (lf 747687700647411744) (lf 132506789404873) (lf 132506789404873)) (lf 3539291)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 963882480644571212) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769480) (lf 1130512367651176462) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 110016824881924623630630988) (lf 936856480001851424) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624254603) (lf 89620801503262) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 7084360466799689891884) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761491) (lf 1130537659237564472) (lf 1761491) (lf 1761491)) (node (lf 16577880275) (lf 9076689887159191650340) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925125) (lf 864791194952532022) (lf 12147925125) (lf 12147925125)) (node (lf 1548459) (lf 7379562419573154644020) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 1153022668803866632) (lf 761931) (lf 761931)) (node (lf 141304157569216) (lf 1153056756886061112) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 303139) (lf 774706007527227422) (lf 303139) (lf 303139)) (node (lf 11953940559313576148996) (lf 9298077857433082495048) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8929278100447367282850) (lf 1153052356020912142) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971407) (lf 7084324430306089467934) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939107644646129676) (lf 1130504671606538262) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007367613317292) (lf 1062963868517138464) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13758734477) (lf 864785697394393132) (lf 13758734477) (lf 13758734477)) (node (lf 65424767508503) (lf 8265006130714777223212) (lf 65424767508503) (lf 65424767508503)) (node (lf 134154915823764) (lf 1130531063107223622) (lf 134154915823764) (lf 134154915823764)) (node (lf 7986667575) (lf 8781695104366632828964) (lf 7986667575) (lf 7986667575))) (node (node (lf 118207768879239) (lf 963875879145463872) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953559221) (lf 1080962874132250676) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 936825693675978764) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 9076861041537218084932) (lf 3211529) (lf 3211529))) (node (node (lf 3691372583) (lf 900814493675225132) (lf 3691372583) (lf 3691372583)) (node (lf 963880284776317062) (lf 9298167931624653324364) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547845) (lf 1153051256911921172) (lf 16443547845) (lf 16443547845)) (lf 3293509))) (node (node (node (lf 4764803079) (lf 95668451606574) (lf 4764803079) (lf 4764803079)) (node (lf 7583834159) (lf 8264961087021922041886) (lf 7583834159) (lf 7583834159)) (node (lf 100949364644900102929465414) (lf 138005219033120) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407344877742) (lf 6789149506826970382372) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14026924169) (lf 1080958476085649452) (lf 14026924169) (lf 14026924169)) (node (lf 9076653869361651925142) (lf 8855446056262632734764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 1108004263508508699) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986683961) (lf 8781587019075087368230) (lf 7986683961) (lf 7986683961))) (node (node (lf 101715094462601) (lf 963880284506996808) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309023) (lf 9298059833138968330294) (lf 4228309023) (lf 4228309023)) (node (lf 53332287299617) (lf 738668406630514702) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277077) (lf 9076770976141740277840) (lf 3277077) (lf 3277077))) (node (node (lf 860199) (lf 1135002773810544686) (lf 860199) (lf 860199)) (node (lf 57729796874309) (lf 1130511267736879112) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 7305793441184017317910) (lf 15638257863) (lf 15638257863)) (lf 3244369))) (node (node (node (lf 13356032135) (lf 123158389784672) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 9298077834343338311710) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078771788) (lf 1130512369261789222) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 141303419363561) (lf 8707691955289546227748) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220629) (lf 819754099167117364) (lf 1220629) (lf 1220629)) (node (lf 101717107974297) (lf 7896107279136445759534) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973401673) (lf 1130538762775740532) (lf 5973401673) (lf 5973401673)) (node (lf 14020088509751603462204) (lf 8560181064089500958776) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1540236) (lf 117653516173379) (lf 1540236) (lf 1540236)) (node (lf 106115624304824) (lf 918839882334961728) (lf 106115624304824) (lf 106115624304824)) (node (lf 876647) (lf 7674593210272011567118) (lf 876647) (lf 876647)) (node (lf 3227943) (lf 1153056759033544792) (lf 3227943) (lf 3227943))) (node (node (lf 11611234443) (lf 1080963976328511542) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125705) (lf 1130511268005314572) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108541542600) (lf 936838887815544864) (lf 128108541542600) (lf 128108541542600)) (lf 3490145))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 90117) (lf 90117)) (node (lf 3020251173) (lf 963875883574804544) (lf 3020251173) (lf 3020251173)) (node (lf 128107668906181) (lf 1130533258238197772) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 1098968476816801824) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004103) (lf 774708756708950046) (lf 13490004103) (lf 13490004103)) (node (lf 64324987297813) (lf 8855401012569777553438) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 1130534359494672422) (lf 14027432137) (lf 14027432137)) (node (lf 141303419347153) (lf 7305793448880598712356) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268876947) (lf 900827139937992756) (lf 10268876947) (lf 10268876947)) (node (lf 864792845495992472) (lf 8855355985369596788782) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14564384921) (lf 6789140484234552836104) (lf 14564384921) (lf 14564384921)) (node (lf 1139548161054703804) (lf 8560226100085774745656) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 86441664369572614550798350) (lf 138546787237955) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 581699) (lf 963875879145553984) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 8560172033800502018062) (lf 1876163) (lf 1876163)) (node (lf 3457325) (lf 9076870070726705397868) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3506545) (lf 1335443) (lf 1335443)) (node (lf 1062952877763625100) (lf 123155503644750) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980235) (lf 1130537656418992142) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091621) (lf 1107993268392067104) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887797121270128132100) (lf 1008893184392585246) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702322458773) (lf 8264952087519248678956) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564352197) (lf 1130517868833275972) (lf 14564352197) (lf 14564352197)) (node (lf 16980549875) (lf 8781587017975575740452) (lf 16980549875) (lf 16980549875))) (node (node (lf 10256632915856606773254) (lf 1080963977066709046) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466539) (lf 9298023803242437673012) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 1153029265873731592) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 1153030369411907652) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 900806797093830686) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 8265105225299742343240) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 6125057704176870785044) (lf 7315693637) (lf 7315693637)) (lf 3522875))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 855780147877691534) (lf 8264916051025648255006) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323589) (lf 1130534358420930582) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960527) (lf 1108004263508508704) (lf 7449960527) (lf 7449960527))) (node (node (lf 9961448981879698046982) (lf 918828892922937388) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104703966975552176150) (lf 8265042159511796252716) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106488855) (lf 140754334302278) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805928259798) (lf 9076870031144286797860) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100615985488007) (lf 1080969471201927232) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548469) (lf 9298239976024551850036) (lf 1548469) (lf 1548469)) (node (lf 778327) (lf 7305793435686459179020) (lf 778327) (lf 778327)) (node (lf 3244301) (lf 1153035867104346182) (lf 3244301) (lf 3244301))) (node (node (lf 819750800901554310) (lf 1080958478770372652) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453701) (lf 1135030259721961550) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 6789140491931134230550) (lf 7449944167) (lf 7449944167)) (lf 3260743))) (node (node (node (lf 4764917767) (lf 105563317362752) (lf 4764917767) (lf 4764917767)) (node (lf 1369155863667130412) (lf 8265006123018195828766) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 53331750412365) (lf 1130512369127571492) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 8560036937906308562980) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13959807112) (lf 810743601377476654) (lf 13959807112) (lf 13959807112)) (node (lf 35737953558581) (lf 810743595673223214) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 1130537662458789992) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693418338862825528) (lf 9076861025044543668262) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 119309428007049) (lf 112155421147203) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575607) (lf 8265105215404137693238) (lf 12953575607) (lf 12953575607)) (node (lf 12986944727638820388896) (lf 6789140487533087719438) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359007) (lf 9076843033735778336848) (lf 3359007) (lf 3359007))) (node (node (lf 303113) (lf 98966247686196) (lf 303113) (lf 303113)) (node (lf 57730333810761) (lf 1130533257969762312) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 8560181045397803286550) (lf 16577781959) (lf 16577781959)) (lf 3424599)))) (node (node (node (node (lf 286739) (lf 3244397) (lf 286739) (lf 286739)) (node (lf 3020201997) (lf 918844285347528776) (lf 3020201997) (lf 3020201997)) (node (lf 119311039013001) (lf 140754333827084) (lf 119311039013001) (lf 119311039013001)) (node (lf 59930564993069) (lf 1062940778772611104) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 110511187370117) (lf 864780749256523806) (lf 110511187370117) (lf 110511187370117)) (node (lf 93091568007182266614972436) (lf 9298239963929923944478) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 132506252353737) (lf 1130511270958104632) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153054011731837136) (lf 8707745998485074772004) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1220755) (lf 963869282075697204) (lf 1220755) (lf 1220755)) (node (lf 499739) (lf 1080959575597367342) (lf 499739) (lf 499739)) (node (lf 15101272265) (lf 1153011673687425032) (lf 15101272265) (lf 15101272265)) (node (lf 210014103650366) (lf 8560262128882793775160) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 122058542669974) (lf 1080987066810892384) (lf 122058542669974) (lf 122058542669974)) (node (lf 1630403) (lf 9298122889031309770816) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 8560181040999756775438) (lf 1892547) (lf 1892547)) (lf 3195187))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 1080981568514555990) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 1130504671472320532) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091565) (lf 1044943972181000224) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13758472331) (lf 1135014319085289502) (lf 13758472331) (lf 13758472331)) (node (lf 9002839869819446395028) (lf 7527091331768779194412) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14161584277) (lf 1130533261996294212) (lf 14161584277) (lf 14161584277)) (node (lf 16980549813) (lf 8560262117887677497380) (lf 16980549813) (lf 16980549813))) (node (node (lf 87421443301523) (lf 900827140743299136) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548349) (lf 8265042163909842763828) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 1153030365385375752) (lf 2056403) (lf 2056403)) (node (lf 3227907) (lf 9002947964452679057476) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414894044026257412) (lf 1008893188150919198) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 9298167929425630068808) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 8560027921910960783380) (lf 15906709733) (lf 15906709733)) (lf 3506497))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664227982) (lf 783713201815928862) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 936861435992506508) (lf 138001863180320) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192090799) (lf 1071986461069115424) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671480971) (lf 107213927071788) (lf 10671480971) (lf 10671480971)) (node (lf 101717107859607) (lf 8855355984270085161004) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003799) (lf 1130534362313244752) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805122822326) (lf 8707691956389057855526) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 6715326495144419672198) (lf 918844286085726280) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2072765) (lf 8855301946572114755638) (lf 2072765) (lf 2072765)) (node (lf 778271) (lf 9002902897670079692812) (lf 778271) (lf 778271)) (node (lf 3211535) (lf 1153040265150922822) (lf 3211535) (lf 3211535))) (node (node (lf 8486322024707295297670) (lf 864786796167823406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 9298240000213807661152) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 7969732112650693017622) (lf 7449927751) (lf 7449927751)) (lf 3391821))) (node (node (node (lf 11208302727) (lf 112160387203139) (lf 11208302727) (lf 11208302727)) (node (lf 12282405043) (lf 7896107270340352737310) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192783) (lf 1130533259848810532) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194665) (lf 9076545771971115532324) (lf 7584194665) (lf 7584194665))) (node (node (lf 3422740499) (lf 918829986596020270) (lf 3422740499) (lf 3422740499)) (node (lf 4362543159) (lf 819750794927980590) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571222) (lf 1130537662727225452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 7969876246530466807864) (lf 2056435) (lf 2056435))) (node (node (lf 972878684850667656) (lf 1008918473160097859) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292319) (lf 9298167919530025418806) (lf 12819292319) (lf 12819292319)) (node (lf 141302345441489) (lf 7969732108252646506510) (lf 141302345441489) (lf 141302345441489)) (node (lf 3490079) (lf 1153051260938453072) (lf 3490079) (lf 3490079))) (node (node (lf 860217) (lf 1135006072345428020) (lf 860217) (lf 860217)) (node (lf 114912455614661) (lf 140754333794312) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584161865) (lf 8560262110191096102934) (lf 7584161865) (lf 7584161865)) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (node (lf 90673421238057828838834188) (lf 1080973871933161544) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7969930299079227113608) (lf 1130494775464869902) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792429613) (lf 1107986671322202144) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1006739467) (lf 900827138461597726) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447589) (lf 7895990184446622285868) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080987069898653896) (lf 1130531062167699512) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7986896947) (lf 8707755005684329529380) (lf 7986896947) (lf 7986896947))) (node (node (lf 1253525) (lf 1080962877555081268) (lf 1253525) (lf 1253525)) (node (lf 11584834534455200006170) (lf 9298167915131978907694) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1008925627905540248) (lf 9002758780282980319240) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304224555201) (lf 9076861034940148318264) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 158333969637406) (lf 1135030264486920288) (lf 158333969637406) (lf 158333969637406)) (node (lf 11953940561512800755778) (lf 918844280381472840) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925283) (lf 8560262105793049591822) (lf 1925283) (lf 1925283)) (lf 3473717))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943849737030778894) (lf 1135039057694261360) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344237589254090412032012) (lf 137998775877654) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855504637150434525356) (lf 140750776483872) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758472325) (lf 810742501865848876) (lf 13758472325) (lf 13758472325)) (node (lf 31339772796951) (lf 7379562415175108132908) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443285653) (lf 140754334285892) (lf 16443285653) (lf 16443285653)) (node (lf 974935) (lf 9076770951952484466724) (lf 974935) (lf 974935))) (node (node (lf 100615985504407) (lf 105558351306816) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074925) (lf 8855355988668131672116) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 1153040260990173192) (lf 8389402717) (lf 8389402717)) (node (lf 3482023) (lf 1153040265016705092) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682161262724) (lf 810742501127651372) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118210990497927) (lf 8855401037858544992332) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 8560262109091584475156) (lf 16443613413) (lf 16443613413)) (lf 3195205))) (node (node (node (lf 1006706695) (lf 94568939978796) (lf 1006706695) (lf 1006706695)) (node (lf 7583686701) (lf 8264952079822667284510) (lf 7583686701) (lf 7583686701)) (node (lf 44535523106831) (lf 138004547862560) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080995317913796782) (lf 140753461166112) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11745353871) (lf 1008900885470511148) (lf 11745353871) (lf 11745353871)) (node (lf 135801968320663) (lf 1135001672419491884) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 1130531064315183192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913337) (lf 8560181054193896308774) (lf 7986913337) (lf 7986913337))) (node (node (lf 7896026205551489900678) (lf 109964249645128) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362592287) (lf 7896107283534492270646) (lf 4362592287) (lf 4362592287)) (node (lf 123160269340830) (lf 6051198666989325418510) (lf 123160269340830) (lf 123160269340830)) (node (lf 3326223) (lf 9076861042636729712710) (lf 3326223) (lf 3326223))) (node (node (lf 7046750245) (lf 963865987970154542) (lf 7046750245) (lf 7046750245)) (node (lf 48933166964745) (lf 1130493675550572552) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 9002749780780306956310) (lf 6912794663) (lf 6912794663)) (lf 3457359))) (node (node (node (lf 13355835527) (lf 117657945423939) (lf 13355835527) (lf 13355835527)) (node (lf 16308953267) (lf 7896125284738862252062) (lf 16308953267) (lf 16308953267)) (node (lf 101553901350691461298487368) (lf 140754334023716) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507192107241) (lf 7674674287159932289060) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 1080959575597277230) (lf 12013723795) (lf 12013723795)) (node (lf 466997) (lf 9298023799943902789678) (lf 466997) (lf 466997)) (node (lf 1777753) (lf 1108016358136594459) (lf 1777753) (lf 1777753)) (node (lf 1711436585663037500) (lf 1153029269094957112) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12617678988) (lf 1135019267223158860) (lf 12617678988) (lf 12617678988)) (node (lf 11806208975238779568160) (lf 8265042170506912530496) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 140752589619408) (lf 9002749776382260445198) (lf 140752589619408) (lf 140752589619408)) (node (lf 3309861) (lf 8781713147352444665944) (lf 3309861) (lf 3309861))) (node (node (lf 1400875) (lf 100065759313974) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 1130493675819008012) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992019110461640) (lf 828752495148040224) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (node (lf 846771849111306380) (lf 1008918476918358092) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262142083443753096) (lf 1130517865209397262) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 110016382146554406048989228) (lf 972885277557686304) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624270987) (lf 86866653634590) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 7379508371979579588652) (lf 134702591025317) (lf 134702591025317)) (node (lf 1990867) (lf 1107986671322202139) (lf 1990867) (lf 1990867)) (node (lf 16577880243) (lf 1153030367264423972) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220741) (lf 864791188510081078) (lf 1220741) (lf 1220741)) (node (lf 2056381) (lf 7527136372163099492404) (lf 2056381) (lf 2056381)) (node (lf 761883) (lf 7305793433487435923464) (lf 761883) (lf 761883)) (node (lf 141304157438144) (lf 7674737355146901635140) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 319523) (lf 783713206781984798) (lf 319523) (lf 319523)) (node (lf 11953940561512599404548) (lf 963880277192065096) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 6051207677487115059220) (lf 1876069) (lf 1876069)) (lf 3506487))) (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (node (lf 105015105872015) (lf 7379472335485979164702) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114897932) (lf 1130511268676403222) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 1071971067906097184) (lf 1957999) (lf 1957999))) (node (node (lf 13758472325) (lf 864785690951942188) (lf 13758472325) (lf 13758472325)) (node (lf 65424633258007) (lf 9298023798844391161900) (lf 65424633258007) (lf 65424633258007)) (node (lf 134154513055892) (lf 1130533262130511942) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986896983) (lf 9003056033251550101540) (lf 7986896983) (lf 7986896983))) (node (node (lf 118209782161559) (lf 963877535526600768) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559213) (lf 8855401024664405458996) (lf 12953559213) (lf 12953559213)) (node (lf 6510338127) (lf 1107962482066194444) (lf 6510338127) (lf 6510338127)) (node (lf 3227913) (lf 7969930297422576746566) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120685952352403462) (lf 918828892184739884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035937878814244998) (lf 9298239989218691383372) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 738672804677025814) (lf 16443547813) (lf 16443547813)) (lf 3342661))) (node (node (node (lf 1543626759) (lf 95667712712750) (lf 1543626759) (lf 1543626759)) (node (lf 532525) (lf 7379562407478526738462) (lf 532525) (lf 532525)) (node (lf 100949364644900102929465358) (lf 17181925408) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 7231871364596804927524) (lf 1974385) (lf 1974385))) (node (node (lf 14026907785) (lf 1080971124496269356) (lf 14026907785) (lf 14026907785)) (node (lf 9076626847213796245654) (lf 9298167914032467279916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 1130538760896692312) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852597337) (lf 8560262118987189125158) (lf 7852597337) (lf 7852597337))) (node (node (lf 119307280507017) (lf 1008916280780783688) (lf 119307280507017) (lf 119307280507017)) (node (lf 516151) (lf 8265060179407863906358) (lf 516151) (lf 516151)) (node (lf 12986944728738600517712) (lf 936826793187606542) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162391) (lf 1153040265822011472) (lf 3162391) (lf 3162391))) (node (node (lf 3825524745) (lf 819754098428919860) (lf 3825524745) (lf 3825524745)) (node (lf 44535120437257) (lf 1130512367248523272) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 8560172038198548529174) (lf 15638257831) (lf 15638257831)) (lf 3342673))) (node (node (node (lf 7305658333200028598407) (lf 131951596797987) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325255864371) (lf 963857187447881758) (lf 64325255864371) (lf 64325255864371)) (node (lf 12396716473473078771784) (lf 1130517866820010022) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507192074449) (lf 8781478931584518651940) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 151734014066692) (lf 878301994975412276) (lf 151734014066692) (lf 151734014066692)) (node (lf 106115288719513) (lf 8265042160611307880494) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288969) (lf 140754334679156) (lf 6510288969) (lf 6510288969)) (node (lf 141304224719085) (lf 8707755016679445807160) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12617678988) (lf 117660831105102) (lf 12617678988) (lf 12617678988)) (node (lf 140750441922748) (lf 7896125303430559924288) (lf 140750441922748) (lf 140750441922748)) (node (lf 106994141370981130044981282) (lf 8781397854696597929998) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260711) (lf 9003074085033454960744) (lf 3260711) (lf 3260711))) (node (node (lf 11745452171) (lf 1135007171857055798) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 1130512367516958732) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033582792) (lf 972867685371379744) (lf 131957033582792) (lf 131957033582792)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 155653) (lf 155653)) (node (lf 3020251149) (lf 1008911879848591424) (lf 3020251149) (lf 3020251149)) (node (lf 119310502109321) (lf 1130534357749841932) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726091) (lf 1107975676205760544) (lf 15906726091) (lf 15906726091))) (node (node (lf 110511187370119) (lf 774706001822973982) (lf 110511187370119) (lf 110511187370119)) (node (lf 93089501971846011145191444) (lf 9298122870339612098590) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132506252353741) (lf 1130537658029604902) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419314385) (lf 7674728330355460833316) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 99516071190675) (lf 918833290969448500) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717040857240) (lf 9298077843139431333934) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709622509769) (lf 7674584199774221926408) (lf 123709622509769) (lf 123709622509769)) (node (lf 210014640652382) (lf 8707800052675719594040) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 86441664369572064459407374) (lf 138551552344142) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 614467) (lf 1008911876090347584) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 8707745986390446866446) (lf 1876131) (lf 1876131)) (node (lf 3506477) (lf 9076897092324469669996) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 131951596798030) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 1130538755930636302) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057823949) (lf 140750642249760) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1207006484530044932) (lf 1080950779504255006) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 6936804533563976614036) (lf 8855247897879028072492) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443449555) (lf 972885277557686299) (lf 16443449555) (lf 16443449555)) (node (lf 139104664576181) (lf 9002947946860493013028) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10256777031044682629126) (lf 1135007172595253302) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056371) (lf 7527172400960118521908) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 7674737322161552801800) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 7969930296323065118788) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 918821195603345438) (lf 1466531) (lf 1466531)) (node (lf 47834058006599) (lf 8855401035659521736776) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 6789140490831622602772) (lf 7852564549) (lf 7852564549)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260774) (lf 8855211861385427648542) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724033677) (lf 140754333909014) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 140751984590880) (lf 7449927759) (lf 7449927759))) (node (node (lf 9961593097067773902854) (lf 918828887084392492) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 93696104730989123407757334) (lf 8855337969871575646252) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254295) (lf 1130522267685158992) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928259766) (lf 9076897052742051069988) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118208171532423) (lf 1135012670153392192) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091061) (lf 7379562420672666271798) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 8560172032700990390284) (lf 6376054815) (lf 6376054815)) (node (lf 3260685) (lf 8560262136579375169606) (lf 3260685) (lf 3260685))) (node (node (lf 1035927981531652258) (lf 1135001674298916908) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166964805) (lf 1135039055815114830) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 7231862349700968775702) (lf 7047274567) (lf 7047274567)) (lf 3293511))) (node (node (node (lf 4765048839) (lf 107215269855296) (lf 4765048839) (lf 4765048839)) (node (lf 3691421747) (lf 9298023791147809767454) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 1130517866685792292) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211049) (lf 8707610890496253411364) (lf 7584211049) (lf 7584211049))) (node (node (lf 13959790728) (lf 819750800632234030) (lf 13959790728) (lf 13959790728)) (node (lf 3825655861) (lf 7896017207143898185774) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 1130538761970434152) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862694456) (lf 1153052357631524902) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 828746454143238280) (lf 112163272900684) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 8855401025763917086774) (lf 12953575599) (lf 12953575599)) (node (lf 123710025179345) (lf 7231862345302922264590) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408159) (lf 8781713142954398154832) (lf 3408159) (lf 3408159))) (node (node (lf 860197) (lf 963869286505037876) (lf 860197) (lf 860197)) (node (lf 48933703852041) (lf 1130534357481406472) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 8707754997987748134934) (lf 16577781927) (lf 16577781927)) (lf 3490135)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315234853) (lf 109961363963976) (lf 7315234853) (lf 7315234853)) (node (lf 128107132035209) (lf 1130485979371716622) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930637) (lf 1107976775717404704) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13490135177) (lf 864777994370547742) (lf 13490135177) (lf 13490135177)) (node (lf 93091568025198314593222676) (lf 6641611587432091074604) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101206729) (lf 1130512370469748792) (lf 15101206729) (lf 15101206729)) (node (lf 1153054011731804368) (lf 7674737337554715590692) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12147925139) (lf 963877534721294388) (lf 12147925139) (lf 12147925139)) (node (lf 516147) (lf 1135002771931119662) (lf 516147) (lf 516147)) (node (lf 15101272217) (lf 6789149491433807593480) (lf 15101272217) (lf 15101272217)) (node (lf 1720439936224313406) (lf 9076770962947600744504) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 122058542669966) (lf 1080987068958376032) (lf 122058542669966) (lf 122058542669966)) (node (lf 1663171) (lf 8855446067257749012544) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 8707754993589701623822) (lf 1892515) (lf 1892515)) (lf 3375413))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 7449468943) (lf 1135024764043100246) (lf 7449468943) (lf 7449468943)) (node (lf 59928820162573) (lf 1130512368053829652) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057627309) (lf 1062958370958917664) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13758472331) (lf 783720904101576748) (lf 13758472331) (lf 13758472331)) (node (lf 9002857884217955877012) (lf 819749695416352812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443449541) (lf 1130534361507938372) (lf 16443449541) (lf 16443449541)) (node (lf 1135041812513980596) (lf 8707836070477622345764) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100615582834835) (lf 918839888039215168) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362575925) (lf 8855337974269622157364) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 7969930263337716285448) (lf 2056395) (lf 2056395)) (node (lf 3260675) (lf 1153035866970128452) (lf 3260675) (lf 3260675))) (node (node (lf 810742502000967812) (lf 1080950782188978206) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821732469624815622) (lf 9298239987019668127816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 8560117993903508357140) (lf 16443580645) (lf 16443580645)) (lf 3522881))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 7379508364282998194206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062963875027697804) (lf 138001997414432) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507192058031) (lf 1108015258624950304) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745222795) (lf 963864889196724268) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 9298077842039919706156) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 1130537660848177232) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 1153022670817132582) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7895918115861830975622) (lf 918844280247222339) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 9298023804341949300790) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 8560262104693537964044) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 8707908146763358076998) (lf 3244303) (lf 3244303))) (node (node (lf 319525) (lf 900815593186852910) (lf 319525) (lf 319525)) (node (lf 57729796874311) (lf 1130480481410842632) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 8560027923010472411158) (lf 7449927719) (lf 7449927719)) (lf 3457357))) (node (node (node (lf 13355786375) (lf 112163273506892) (lf 13355786375) (lf 13355786375)) (node (lf 12148170899) (lf 8265042151815214858270) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 1130534359360454692) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194641) (lf 1153012775078117412) (lf 7584194641) (lf 7584194641))) (node (node (lf 10134659219) (lf 95662746656814) (lf 10134659219) (lf 10134659219)) (node (lf 466999) (lf 7896026214343152943150) (lf 466999) (lf 466999)) (node (lf 9076770979996205891734) (lf 1130538762238869612) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056427) (lf 8560172056890246201400) (lf 2056427) (lf 2056427))) (node (node (lf 972878684850651272) (lf 1008918479804039244) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819226783) (lf 7527172407557188288576) (lf 12819226783) (lf 12819226783)) (node (lf 123709958062288) (lf 8560027918612425900046) (lf 123709958062288) (lf 123709958062288)) (node (lf 3178785) (lf 8707908156658962727000) (lf 3178785) (lf 3178785))) (node (node (lf 860169) (lf 864791194214334518) (lf 860169) (lf 860169)) (node (lf 128106595147973) (lf 1130481581190922252) (lf 128106595147973) (lf 128106595147973)) (node (lf 925801) (lf 8707908120375079010326) (lf 925801) (lf 925801)) (lf 3473755)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 1135017067461705800) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 1130504671069667342) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 59930162339885) (lf 140749836845088) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 9597722763) (lf 918821190502998046) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447573) (lf 8264925065921484406828) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 1130533261190987832) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 8781541981979301953572) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876933) (lf 1135006073083625524) (lf 10268876933) (lf 10268876933)) (node (lf 1564861) (lf 819754093462863924) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 1153012773199069192) (lf 778333) (lf 778333)) (node (lf 141303419248833) (lf 1153052358839484472) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 158336117121054) (lf 1135039055815114819) (lf 158336117121054) (lf 158336117121054)) (node (lf 11953832472922519257092) (lf 8265060189303468556360) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990851) (lf 8707908115977032499214) (lf 1990851) (lf 1990851)) (lf 3359031))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 96218744414351) (lf 6641602572536254922782) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 1130493676490096662) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007368015970476) (lf 972891874627551264) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1417357) (lf 819749701120606252) (lf 1417357) (lf 1417357)) (node (lf 31339772698647) (lf 7527136367765052981292) (lf 31339772698647) (lf 31339772698647)) (node (lf 134154915823812) (lf 1130517868967493702) (lf 134154915823812) (lf 134154915823812)) (node (lf 974903) (lf 1153040262869221412) (lf 974903) (lf 974903))) (node (node (lf 118208171548823) (lf 107215269249088) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107765) (lf 9298077846437966217268) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 1153049057083326472) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 8707908145663846449220) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 819749700382408748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044231) (lf 9298122895628379537484) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676933) (lf 8707908119275567382548) (lf 15906676933) (lf 15906676933)) (lf 3227973))) (node (node (node (lf 1543577607) (lf 94568201084972) (lf 1543577607) (lf 1543577607)) (node (lf 532527) (lf 7379517371482252951582) (lf 532527) (lf 532527)) (node (lf 61028331806735) (lf 138004682096672) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957436268718) (lf 1108019656671526944) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 9597722761) (lf 1008900880973979692) (lf 9597722761) (lf 9597722761)) (node (lf 7010591510958326464662) (lf 8265105209906579554348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215052822) (lf 1130533263338471512) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986815065) (lf 8707755006783841157158) (lf 7986815065) (lf 7986815065))) (node (node (lf 84122774184073) (lf 963880282359513160) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 8265042165009354391606) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 8559955861018387841038) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 9076870049835984470086) (lf 3178773) (lf 3178773))) (node (node (lf 466983) (lf 1008901984243941422) (lf 466983) (lf 466983)) (node (lf 57729259986953) (lf 1130494775062216712) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 9076536757075279380502) (lf 16040927463) (lf 16040927463)) (lf 3178833))) (node (node (node (lf 11208417415) (lf 117660831645782) (lf 11208417415) (lf 11208417415)) (node (lf 16308920467) (lf 8265060166213724373022) (lf 16308920467) (lf 16308920467)) (node (lf 12396644407632502292552) (lf 1130504672680280102) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 141303419363565) (lf 7969822192339821985828) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161207443) (lf 1135002774548742190) (lf 14161207443) (lf 14161207443)) (node (lf 532537) (lf 7527172397661583638574) (lf 532537) (lf 532537)) (node (lf 53332287348809) (lf 1130538762373087342) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711436585662906428) (lf 7674737348549831868472) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1212556) (lf 1135019264605519939) (lf 1212556) (lf 1212556)) (node (lf 141300197744825) (lf 8855337980866691924032) (lf 141300197744825) (lf 141300197744825)) (node (lf 843877) (lf 9076536752677232869390) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 9076861052532334362712) (lf 3162407) (lf 3162407))) (node (node (lf 3154485291) (lf 963870386016665654) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614601) (lf 1130494775330652172) (lf 114912455614601) (lf 114912455614601)) (node (lf 131957033582820) (lf 882795691481792544) (lf 131957033582820) (lf 131957033582820)) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674276) (lf 1080976070956417100) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 1130531059349127182) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 1044942872669356064) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 909820592747806859) (lf 107212987547678) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702591025301) (lf 7527082324569524437036) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728659) (lf 1130538758749208632) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 7969930278730879074340) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1482901) (lf 900827140072210486) (lf 1482901) (lf 1482901)) (node (lf 1564851) (lf 864790089736650804) (lf 1564851) (lf 1564851)) (node (lf 778267) (lf 7674728314962298044424) (lf 778267) (lf 778267)) (node (lf 1157563658807279808) (lf 7969885260326791331908) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 417827) (lf 810734804546256926) (lf 417827) (lf 417827)) (node (lf 13758963909) (lf 1008916274136858696) (lf 13758963909) (lf 13758963909)) (node (lf 7315726437) (lf 738671705165398036) (lf 7315726437) (lf 7315726437)) (lf 3359035))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (node (lf 131404458746023) (lf 7527046288075924013086) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082829) (lf 1130512368188047382) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211023) (lf 1107999865461932064) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758734477) (lf 878307491996762156) (lf 13758734477) (lf 13758734477)) (node (lf 65424633159703) (lf 7527172396562072010796) (lf 65424633159703) (lf 65424633159703)) (node (lf 134154915709076) (lf 1130534361642156102) (lf 134154915709076) (lf 134154915709076)) (node (lf 7986667575) (lf 9076843009546522525732) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488019) (lf 1008911876090257472) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581245) (lf 9298122882434240004148) (lf 1581245) (lf 1581245)) (node (lf 794719) (lf 7305649320498383061004) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 8560226107782356140102) (lf 3326217) (lf 3326217))) (node (node (lf 100617059360903) (lf 94568201175084) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 1008923970718318670) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 891795194289324054) (lf 15369543845) (lf 15369543845)) (lf 3162439))) (node (node (node (lf 2617368583) (lf 98966247596084) (lf 2617368583) (lf 2617368583)) (node (lf 925741) (lf 7527136360068471586846) (lf 925741) (lf 925741)) (node (lf 100949364644899552838074382) (lf 1130494776941264932) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946281) (lf 7305658340891777351716) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9530605704) (lf 1135001675037114412) (lf 9530605704) (lf 9530605704)) (node (lf 9076653869361651826838) (lf 9298239971626505338924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 140754334449752) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852597305) (lf 8707836071577133973542) (lf 7852597305) (lf 7852597305))) (node (node (lf 101715094446217) (lf 1080973869248479299) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228243487) (lf 8855355989767643299894) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517664) (lf 1044913185855111182) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211543) (lf 8707908152260916215888) (lf 3211543) (lf 3211543))) (node (node (lf 7046897703) (lf 864790094702706740) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745221) (lf 1130517864806744072) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 8707745990788493377558) (lf 16577847527) (lf 16577847527)) (lf 3293523))) (node (node (node (lf 1122313) (lf 131951596798019) (lf 1122313) (lf 1122313)) (node (lf 29140480991253) (lf 1008893184392675358) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716473473078755400) (lf 1130522264866586662) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363537) (lf 9002839860469435924516) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 151736094466066) (lf 864790095440904244) (lf 151736094466066) (lf 151736094466066)) (node (lf 106115288703129) (lf 8855337970971087274030) (lf 106115288703129) (lf 106115288703129)) (node (lf 1549291054346977352) (lf 140754334695542) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 141304224719037) (lf 9002902921859335503928) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1302559) (lf 131948912164931) (lf 1302559) (lf 1302559)) (node (lf 140750441922744) (lf 8265060184905422045248) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892581) (lf 1153012773601722382) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 9076861061328427384936) (lf 3309863) (lf 3309863))) (node (node (lf 15772016811) (lf 900825488791502912) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013061) (lf 1130517865075179532) (lf 119311039013061) (lf 119311039013061)) (node (lf 131957033566408) (lf 1044925280483049504) (lf 131957033566408) (lf 131957033566408)) (lf 3539297))))) (node (node (node (node (node (lf 90119) (lf 3178861) (lf 90119) (lf 90119)) (node (lf 7315234859) (lf 1080969473886650432) (lf 7315234859) (lf 7315234859)) (node (lf 128106595131529) (lf 1130537656284774412) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 140748494503968) (lf 1941613) (lf 1941613))) (node (node (lf 10268778629) (lf 878296495940796446) (lf 10268778629) (lf 10268778629)) (node (lf 93091568025198314593337380) (lf 8855446048566051340318) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206733) (lf 1130538757541249062) (lf 15101206733) (lf 15101206733)) (node (lf 9445818464107210014928) (lf 7969876235535350530084) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268876947) (lf 107214463942708) (lf 10268876947) (lf 10268876947)) (node (lf 105565532897432) (lf 963865983540903982) (lf 105565532897432) (lf 105565532897432)) (node (lf 123709622509721) (lf 8707601867903835865096) (lf 123709622509721) (lf 123709622509721)) (node (lf 210014640652350) (lf 9076734934150581715000) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 104464276177038) (lf 1080981565829988419) (lf 104464276177038) (lf 104464276177038)) (node (lf 680003) (lf 1135012667535769664) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 7674737325460087685134) (lf 1925351) (lf 1925351)) (node (lf 3457327) (lf 1153056760375722092) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 138548666662990) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 140754333843470) (lf 1679437) (lf 1679437)) (node (lf 132507057823917) (lf 936857579513495584) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1155211) (lf 1134996726899245086) (lf 1155211) (lf 1155211)) (node (lf 9002857885867424759972) (lf 9297969755648862617644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564352149) (lf 1130522266879852612) (lf 14564352149) (lf 14564352149)) (node (lf 16980549861) (lf 9076734923155465437220) (lf 16980549861) (lf 16980549861))) (node (node (lf 10256777044238822162438) (lf 1135007169977540662) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056363) (lf 900818886755680308) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 7969885227341442498568) (lf 2056415) (lf 2056415)) (node (lf 3195139) (lf 8560226106682844512324) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 86871619780638) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848834) (lf 9298122893429356281928) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564517) (lf 7305649324896429572116) (lf 7852564517) (lf 7852564517)) (lf 3375425))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 1071952929991475342) (lf 9297933719155262193694) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886822541) (lf 137999715434528) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 1062977062656868384) (lf 7449731119) (lf 7449731119))) (node (node (lf 9961593105863866925062) (lf 918841537910636588) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101717107957927) (lf 9298059827641410191404) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 1130531063778312272) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805928128694) (lf 1153056755543883812) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118209782210711) (lf 1135012667535679552) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548461) (lf 7527136373262611120182) (lf 1548461) (lf 1548461)) (node (lf 778319) (lf 8707745985290935238668) (lf 778319) (lf 778319)) (node (lf 3293453) (lf 8707836089169320017990) (lf 3293453) (lf 3293453))) (node (node (lf 1035923583015338118) (lf 810743600639279150) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 8855446079352376918102) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 7305649325995941199894) (lf 7047274535) (lf 7047274535)) (lf 3342663))) (node (node (node (lf 9597689991) (lf 109961363914819) (lf 9597689991) (lf 9597689991)) (node (lf 3557187603) (lf 7527172388865490616350) (lf 3557187603) (lf 3557187603)) (node (lf 53331750412361) (lf 1130522264732368932) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211025) (lf 8781397866791225835556) (lf 7584211025) (lf 7584211025))) (node (node (lf 1204243) (lf 864786796906020910) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 7084369475098456277038) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 140754334580840) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693417238545760312) (lf 7305793459875714990136) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 972861642219094152) (lf 963882476215304259) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575583) (lf 9298122883533751631926) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490649) (lf 7305649321597894688782) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440927) (lf 9003074071839315427408) (lf 3440927) (lf 3440927))) (node (node (lf 3825508361) (lf 1008905282778824756) (lf 3825508361) (lf 3825508361)) (node (lf 57729796874249) (lf 1130537656016338952) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 7969930271034297679894) (lf 15503777959) (lf 15503777959)) (lf 3277145)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (node (lf 7315234829) (lf 963880281621315656) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906121) (lf 137998239006734) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930605) (lf 972878680487821344) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 900803497552822404) (lf 878307491057238046) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134702591025331) (lf 7379481350381815316524) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948553) (lf 1130517868027969592) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011597586640) (lf 7969885242734605287460) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10268876933) (lf 1008905283517022260) (lf 10268876933) (lf 10268876933)) (node (lf 516123) (lf 8855401021365870575662) (lf 516123) (lf 516123)) (node (lf 14564270233) (lf 7674593206973476683784) (lf 14564270233) (lf 14564270233)) (node (lf 141304224686305) (lf 8707908139066776682552) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 999903581552427150) (lf 1135030262339436640) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1728707) (lf 9298167925027583557696) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 7969930266636251168782) (lf 1990891) (lf 1990891)) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810471) (lf 1080987066072694880) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 1130531059751780372) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 1071965570347876384) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155205) (lf 783720897659125804) (lf 1155205) (lf 1155205)) (node (lf 9002857885867424645268) (lf 8264961094718503436332) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564237461) (lf 1130537660042870852) (lf 14564237461) (lf 14564237461)) (node (lf 2023543) (lf 8781623046772594769956) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879251) (lf 918839882200670272) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575917) (lf 9298059832039456702516) (lf 4362575917) (lf 4362575917)) (node (lf 137453853360330) (lf 8560226073697495678984) (lf 137453853360330) (lf 137453853360330)) (node (lf 3416479) (lf 8560262135479863541828) (lf 3416479) (lf 3416479))) (node (node (lf 1026919682631049378) (lf 1134993977717522462) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217821735768159698950) (lf 1080976068271784012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241477) (lf 8560172037099036901396) (lf 15638241477) (lf 15638241477)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 86871619690526) (lf 13221798021) (lf 13221798021)) (node (lf 385069) (lf 7527082316872943042590) (lf 385069) (lf 385069)) (node (lf 1062963875027648652) (lf 138002668584992) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 131957436268774) (lf 140753326932000) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10671480967) (lf 963864884029186092) (lf 10671480967) (lf 10671480967)) (node (lf 135802102669463) (lf 1008900880974069804) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 1130538760359821392) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913385) (lf 7305793449980110340134) (lf 7986913385) (lf 7986913385))) (node (node (lf 7896026205551489900690) (lf 918844288233209928) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362592311) (lf 7527172402059630149686) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 8707908114877520871436) (lf 15101321375) (lf 15101321375)) (node (lf 3260687) (lf 9076843028238220197958) (lf 3260687) (lf 3260687))) (node (node (lf 3825524773) (lf 918829991696367662) (lf 3825524773) (lf 3825524773)) (node (lf 44535120453641) (lf 1130481580922486792) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 8707601875600417259542) (lf 7986798663) (lf 7986798663)) (lf 3490125))) (node (node (node (lf 10134610055) (lf 10201186371) (lf 10134610055) (lf 10134610055)) (node (lf 16308936883) (lf 8855337962174994251806) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418185) (lf 1130537657895387172) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584161873) (lf 7231952429390097743908) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013707411) (lf 107214061289518) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 7379562416274619760686) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061472918) (lf 140754334613612) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 8707746009480191049784) (lf 2072701) (lf 2072701))) (node (node (lf 253979) (lf 1080976068271767619) (lf 253979) (lf 253979)) (node (lf 1581121) (lf 900825483825446976) (lf 1581121) (lf 1581121)) (node (lf 140752589668568) (lf 8707601871202370748430) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244321) (lf 9076843038133824847960) (lf 3244321) (lf 3244321))) (node (node (lf 7046897673) (lf 900819991233364022) (lf 7046897673) (lf 7046897673)) (node (lf 110514274869385) (lf 1130484879725854732) (lf 110514274869385) (lf 110514274869385)) (node (lf 860233) (lf 9076861016248450646038) (lf 860233) (lf 860233)) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3309935) (lf 1138823) (lf 1138823)) (node (lf 103915460010125) (lf 112160387219532) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262138234951729288) (lf 1130511268139532302) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792233005) (lf 891820483057057824) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476770955) (lf 918841536971112478) (lf 11476770955) (lf 11476770955)) (node (lf 134702859493557) (lf 6715425585324827770924) (lf 134702859493557) (lf 134702859493557)) (node (lf 12470512451469747699730) (lf 1130534360702631992) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662515) (lf 9002902910864219226148) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147957909) (lf 1135006070465912884) (lf 12147957909) (lf 12147957909)) (node (lf 1548467) (lf 8855256909476329340980) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 8707691939896383438856) (lf 761939) (lf 761939)) (node (lf 141304157569248) (lf 1153055657374416952) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1297089473536073758) (lf 1135039060579942512) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 97926681079912863791333380) (lf 8855355999663247949896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 9076861011850404134926) (lf 1990819) (lf 1990819)) (lf 3408183))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971431) (lf 6715389548831227346974) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 1130494776001740822) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 1044949469739221024) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1679501) (lf 878301994438541356) (lf 1679501) (lf 1679501)) (node (lf 65424767508519) (lf 7896071249239915102252) (lf 65424767508519) (lf 65424767508519)) (node (lf 118761350267028) (lf 1130522267014070342) (lf 118761350267028) (lf 118761350267028)) (node (lf 7986798679) (lf 8707908128071660404772) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615582834823) (lf 963875884313002048) (lf 100615582834823) (lf 100615582834823)) (node (lf 8389107757) (lf 1008905279020580916) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 9076861008551869251592) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 1153049061109858372) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 864785696656195628) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789314) (lf 8855446073854818779212) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676901) (lf 9076861015148939018260) (lf 15906676901) (lf 15906676901)) (lf 3260741))) (node (node (node (lf 2617319431) (lf 107213927677996) (lf 2617319431) (lf 2617319431)) (node (lf 925743) (lf 819741998834958366) (lf 925743) (lf 925743)) (node (lf 61028197523471) (lf 138005084799008) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436235950) (lf 140753998102560) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14026924173) (lf 1080958479508570156) (lf 14026924173) (lf 14026924173)) (node (lf 9076653869361651925158) (lf 8855401020266358947884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038389123694614) (lf 1130537661385048152) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986815033) (lf 8707800042780114944038) (lf 7986815033) (lf 7986815033))) (node (node (lf 101715094462613) (lf 963880277192015939) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309039) (lf 8855337975369133785142) (lf 4228309039) (lf 4228309039)) (node (lf 53332555800657) (lf 6051207674188580175886) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195157) (lf 8560262142076933308496) (lf 3195157) (lf 3195157))) (node (node (lf 319497) (lf 1080959578282000430) (lf 319497) (lf 319497)) (node (lf 48933703852101) (lf 1130504670667014152) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 8560117995003019984918) (lf 16577798375) (lf 16577798375)) (lf 3211601))) (node (node (node (lf 13355901063) (lf 123155503644739) (lf 13355901063) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 8855355976573503766558) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716465226540220488) (lf 1130511269750145062) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192107217) (lf 8560118002699601379364) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 945853788350218387) (lf 1135002771931029550) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 106115288719541) (lf 900815588220796974) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288983) (lf 140754334629998) (lf 6510288983) (lf 6510288983)) (node (lf 1711436585126035516) (lf 7969885253729721565240) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1540244) (lf 1135019269370642508) (lf 1540244) (lf 1540244)) (node (lf 141300197728441) (lf 9298059838636526469184) (lf 141300197728441) (lf 141300197728441)) (node (lf 876645) (lf 1153011674090078222) (lf 876645) (lf 876645)) (node (lf 3211559) (lf 1153052360986968152) (lf 3211559) (lf 3211559))) (node (node (lf 11745468587) (lf 1008906382290452534) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906183) (lf 1130504670935449612) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110461640) (lf 891802890870751264) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408225)))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 1062944631225090188) (lf 1135019266484961356) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302231115) (lf 1130533258372415502) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873101) (lf 1062957271447273504) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1155085) (lf 963857187447791646) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 810742496161595436) (lf 134702859460773) (lf 134702859460773)) (node (lf 16309215443) (lf 140754334187576) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 8560226089090658467876) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 963877534855512118) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 8265006135112823734324) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 7969876220142187741192) (lf 680011) (lf 680011)) (node (lf 141303352131776) (lf 8560181070686570725444) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1351843) (lf 819742003801014302) (lf 1351843) (lf 1351843)) (node (lf 13490495621) (lf 1080973869248528456) (lf 13490495621) (lf 13490495621)) (node (lf 7852597349) (lf 1044916484389994516) (lf 7852597349) (lf 7852597349)) (lf 3391803))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 131403384938639) (lf 774706002561171486) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 1130517865746268182) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 140751447654432) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 900814488306475052) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 900814488709169196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 1130537660177088582) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 1153049058962374692) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171532435) (lf 1008913531800387648) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980123837) (lf 8855446060660679245876) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 7674584201973245181964) (lf 6510338079) (lf 6510338079)) (node (lf 3178765) (lf 8707800060372300988486) (lf 3178765) (lf 3178765))) (node (node (lf 127005875364007) (lf 963864888458526764) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 1080981565829988430) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074085041038983332) (lf 1107967979624333334) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211591))) (node (node (node (lf 4764852231) (lf 107214464548916) (lf 4764852231) (lf 4764852231)) (node (lf 7583834157) (lf 864777995108745246) (lf 7583834157) (lf 7583834157)) (node (lf 1712209) (lf 1130504672546062372) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 7674593222366639472676) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114358739894408) (lf 1135001672419401772) (lf 114358739894408) (lf 114358739894408)) (node (lf 9076653868811560468630) (lf 7084360467899201519662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 1130533264412213352) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852466233) (lf 8707908129171172032550) (lf 7852466233) (lf 7852466233))) (node (node (lf 119307280490633) (lf 1080973874818842696) (lf 119307280490633) (lf 119307280490633)) (node (lf 516143) (lf 1008906378532208694) (lf 516143) (lf 516143)) (node (lf 12986944728738600452128) (lf 1107963581577822222) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227927) (lf 8781695128555888640080) (lf 3227927) (lf 3227927))) (node (node (lf 7046750217) (lf 900818891721736244) (lf 7046750217) (lf 7046750217)) (node (lf 48933166948361) (lf 1130522262853320712) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 7674737329858134196246) (lf 16040911047) (lf 16040911047)) (lf 3359063))) (node (node (node (lf 1188989884648439812) (lf 138548666662979) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 31339638464533) (lf 1080950779504345118) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 1130531060959739942) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419347177) (lf 9076626836764408348708) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1243022085866012676) (lf 878307492533633076) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 864792845495992472) (lf 9298059828740921819182) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101272279) (lf 1062924286098145288) (lf 15101272279) (lf 15101272279)) (node (lf 1153060609606975676) (lf 1153030368606601272) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 18144022421519) (lf 131954482479182) (lf 18144022421519) (lf 18144022421519)) (node (lf 140750441906360) (lf 8855355995265201438784) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925349) (lf 8560117990604973473806) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 1153051262549065832) (lf 3326247) (lf 3326247))) (node (node (lf 8633859947400709554314) (lf 918839887301017664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035269) (lf 1130522263121756172) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 1062939679260966944) (lf 1925227) (lf 1925227)) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p29250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x372202bd0f11d0a00bc8798e5f00ae435487ac7b310621ce403f50f38bb243ae0d090eb039143c62ec83ed21df16bc2fc50ed80aa0e04017807f0e7240ce4189032a1d70b34874c1e91ce5433e86790e59d1a07a473990e521cf075c72f50e380b20e0c26190e30759439602c83830342176c81d81c91b920ac41668ea7214a1334871c7bd0f8620bc40a87370ec201fc0028126a1c31b6475350df8c0618ca86ec22b0c91436e16681c8a1b312fc2618dc92063055c818501b8ce6406a86bc67f1d5143561c0802f0731434e0fe8328a1a300bc27746fd8dfa1ab2867c5d907160fdc1dd50cd82fe37e2865c6950d8542fe2bd8679217d43262ed903aa18f0dc46fc50c5805e00b46d484af1d09430e75190c18cf23aa285fc6011d4542f61c185cf09820eb285dc2b11d4e12fc36350b99fee1efa85bc7a50f8d42d63f9877ca167058c0ae8e9d1b52130c07490a8a163163c32c44ef870216941cc44ed89da148c27750af80f2402a856c6950b721662855c38100c60f1c26690a5214e049a854c383075a0494853d09d0f8542962e784cd0759428e0ad8069011d0b762f1806d07790b6e16d831d05b942862d685f8a13f20943a6414b89ba0ef2008c011001e052a1dbc38b076d427640a8760855f01cc1dd42ab855e0c5c155509b8a9a15b27fac0791fe9426609a855109d5425e08984b882a70ffc2d785f2829f0cc4196832f154d00660a98019029d42560cf8047035918e6285856c8c6b18e42bf8634a1271c3c2b8478390421e0a848c7190ae5423e2de81b4a11b03dc01344ab895614ba845c6950b721ab2844c54f0319072e1b5836d0395421e4d0899d05c6267a0a6c0ed02991b2e374871a8d8f1b1c2c486ca81eb03d42975085821605da3d7c5e503951e8e42683130f5e1e8a841c2c1108e1e664168798a10312cc0bb507f8afa194283ec6c50d860b4c274507b8a9e15b20fcc1a303f2009a83cc5d50c9d41de1b28378a0eb006c2cc50738ba60eae1c183aaa0e30e0c03283aca0df06842f08598a0db178403581c6a0d7023c03380e0a0d3416c3ea50678f7a20bc39b4c578d9e315a832cccd20c71b3c667505787ce0f345ed46998b321bac34c852ea0a316cc33a86fb0c5e415c22390510c6120d62ea85f48e5f20d439787f70ab941862f78a12905720e437287318e6220aa82fc3310de541761c08396874f0e0c1d3505b905e1ef2704d05b1c1207346fe505b83ca07646f846538486194a82cc3350de5415e33a85b30df618c431786fb0cea1c6419d85b30172112c29686551fb23e947e681f70d5a0a3c1945055870216841ec8396a0a738f471b86d51c69414638c833b0caa3f647d28fcd03ee1ab414d821aa09f107c29884328f5b0dac3d6504d873a112a825c16f06ba03040c150498d4e1a8c2cc50478d661c1228cc3370c2e1bda21dc7f90ff61eaa21ac4350a3210ea822c4d30e531f8c3b3437f833e01042dd829b03650df61bf831506f91c9e00687290e4d410e2af90418e1640fe7cb87f4a07b16c42fb503b83420b2c0e4503985a6409a81bc5e30d2a0b3c364503584e60ca27b1c38b07e617641de4f079ec63c0478186d51e0d3d8e81a8f570db23d8a81ac6e10dae3d62819c7b3073140c60768150a04b0e2c812502f87da4082816c8310ead203e417880ea05716f402783a0a0531fcc3dc50278d2a1b22812c4dd07e20ee2811c3f32043176480c40ef81de0ca23f3c8150fcd407e1c583b8a0330e2c1dd500b871640623b1d00b0ec5407631d82488ed31ccc3b44fad8fea157a3e9cfad0fa5406e301864ea033179c1dd50178bca072280ac1a10395404e079814aa02303b40a5500f88fe15b2806c3471f15402e42187f4a013046c0858026822b041c08a8026a00f163c356500583ee09221dfc38b077d400e7f8855ea0030e2c2f383be9fff06842f381ca9ffb0cf41bd4ffb8f6a1d0e41287429ff30cfc1bd47d190861f423acc8150eb1202e412880a8e031ba43804ff790621eca7fac5e703913fce40588250f691f7e42187de8e671ccc3e94ff19f3e1fda3f2c7fb0fc91f8e39887e29fdf0cf40bc4fed869605e27f5c35506be2bba7f4c6a1066a1bd27f3c3391fbd3f9619e83789fc71e4441688389fc307dc1224fdf823a05da7eec6d91c9117f636a8e128bf717ec2be85fc9fb706a46f94fd98b12163c3274fd78afa15fc3274fd58a8e3e9a420c5dd0d89206e42088431035207e399881e9fa71c247e8cf9710653f3e2a3863d0e093f3619d83789f970bf47ca4fc985be0c8c1264fc7834606941944fc585e2151c1aa863d1f7e0dca7e1c1f704413f0609d81669f7f3e4c3854fbd869e1ffa7ddcfb306e53ee6198832f158d03d607a818a8f1f20dc3c74fb7871a0e3c2974fb584d607dc1a083289f673e7c3d44fb1934629347d7c343022205da3ffc26505811eb6099818a8eeb16b42f94657905e1dd232ac6550b0e195a39ac7350f591c9639287ff0af53eb641088488f0f20843c34fab8c7e3ea62a5870a9f4f18f43854fa586ca1c627d1c0ed004d3e8624c84b89f3f20dc41a4f9d8f4e3e6e42187629f33212c3b5c7fb0ed53e5e42188409f2b0ce41bc4f939082210c3d340bd817a3e461a381789f1f11ac29d855e9f1b0d2c7c5c11302ed158e0b7853f06a60602210c421089115862b185150ac1) (ReplayFast.packedGroup 6 0x430c409c2290ba6066c1c18457216a204c40c88250f4a1f043bc8753075e06ec09080c8a16b115c30086610c91202674f90e721ca3a323dcc83110111ece0dd90b5075d1dee746800b07823a7c3d987b91d3a0f4c1e290c11a0a3a1472f804321e6066c03285d3011e17542eb815902ba3a8c7538dc91b52130407482bd024e1d8440a877b045606ea3a4c82f0e9134fe41288128f730e0c00583c11d3e43a40b185fb21b2023c32d8da9008600f47428d3f0f7217042ed85d50bae397c7518ea7033608ac03286b503761ddc418880921ae433610785a3085e43aa3dcc00b07823a7c2fd865b0bf2166c2d58ea1041e10bc86687b90fe6203430d8601218543a674f8d0521d2439e2ed90e6a1d33414872ce9f00160f041e490ef1d091ece3d98e8ca1b3057c819c03f011d1ece3d99032a19b16bc742859b00720e6a862c00902451ece86087b31d3943060058e9f07a60f1468290f71d091ece74f85db1ce6002c1e087b31d3e176c739800b078243a468290f70bf2428474285ab1d4a3a84860808f007e00f46d482ab1a7e0a04217844f13c143062c085030d85404610780a48f3b210c3ce83128f673a9c85091008e77127407b400b80161cec0368d0500f2439a39dc00b1d3e3a3439d87b300d6397c0338d690452174c0348dc900a237e4808874d1d3940466b48df91b9205fc11485d32022103c85dc9a30ede273285bc0e9216700e407f5011a19a42ca3d9c00b0f66397c0eb8d048f6701c4071476f86da061a39dc73b00d640ca39dce731a0a1dbc7468d050e763a7403a8dc9098601c46b48051202200146fc817f2152172c3d950119d1a341439d80711ad2014403f873d0f4a1f1c75487b39d46176c86090e48e7739cc39d80750edf076c72f473b9ce6076c72f8e731b92431402880711ad237e40bf807f0e7620943b787b29d53172c22b83aa8f7b0d9c0c347b386e2064a02bc6950d89002e02b8d051d3e002c3c0c38b0bb20fec1dd475783423fd2150c155011d0a2e1b8825d14063f344df41f18676086a07dc17f1ad1002e74f80571a0a3a34150800b080e3a142078e9d011a1ef407d90c91cbe174c0328d3f006a0e0c0f88305060e0ce40b9829d21b23a941d690b909dd07c603282cf216e3a9c11590bd1d461efc41887b309de3a9475485ad0cf220d207dce9f00ae341474682a10016101c74287bd1a7e00d4046840f1d3a0e0c6e48063098607c42e983ad0f7e20c43d9875709de3a9407d8da9053a3fbc18440fb806a03a407d41f19d1a3a746e484c300c63a7c02b82e10706397c0d085db03920ac41668ea709da42943e181f10da220543c08ea50ec22084093879301d603a41458da9053a27923dece8d0542002c04684071d0a103c74e80d51bf235a402f90fd1cbe174c114874d1b921ef485b8305060e09e485d8da901da40440a891098aa2441e1b3818ca177017c1c1803909de3a9485d83ad0f7e20c43ab8100a17712fc2608ea7204f175c81350b78ba6066c15882cf03763a9c3bf90b721791ef62e9819b1ad2017c1c187b90f621fcc417877d0f7a06ec1d690bd21751d3602f8383098605fc1d690a90f820024412874d018543f66b48df91d3a3a340d085db207607246e482cd0592130c0bf84ed030e26a2005c00b1b92056404790bf807e00f40ba400b8016397c2e98065217e34fc87e9105811e00fc0ba50fd8706058c0ae8e9d1b52130c0748031075a1efc418875701f542fe01e80d5011e37e46b4817f2165002e2fd83830342176c81d81c90bf242846e482b1059a166c2d58ea500c63a9c75086910b9e133485287bf0f8620c440a88010ec2049c00590bf1d5143860a6815106d64222150ce730542166c870840f080e3a7474285a321fa3a82881c0c7213e1f0287ec6d91d523a9c33f9104a1c317e42ed9032854339cc1508dc92206438487e51058bae17d2870c40f1d3a06842ed90e10391440e87e81a10bb607242fc82d30b5a3a9c880c6d31d4943fe19e817285430a84819ce5f03aa39ca1cbc32304850a8674682a11a7e39cc0d085db038e0e5c74690f71d0a103c74e8d3f006a03841c18063098608fc75185cb075a40cc3df50c78bea16640fe864b04910e5e87b8e85006a176c0d081c7044a0e0c2fd85f90cb616ac750842f072e1ee43f98789041e431c13142a19ce60a8487ec1d51cbd0a8673981a10bb6072487e840f1d3a0a846e490e185a64382150ce8d21fa103c74e85db0342071c0e48369056243dc742838300c6130c8768da91bf2047c739808d01aa35a40c3837102fe268417986df06f226741508ea4a1fb176c0d081c703920da401e8e73011e17e406a85ad1bf235a4752837121fa372416986d31d4d43f608f817f030e296c7e582f3149943ee2fc85810d8543e61b182d5062e0de287bc5db21e7101c87750ed807203a41cc81270f621d6e417875a89c30e2402484e0852b0a5418450eb8c02186a872c5f50bf616bc209414b8bb20e2c1fb814aa1c7127429750b5a16a1f12270c447074110fe21f852e87db138429740579d3e015c873859b0342176c0e485f50bf20ac48728ea703d239cc81d8dc907da3a142d190d7a1ae3a821f6c40307da3a748718e8ca1cb176c875405780ae3a7a871c5cf21c5433e0d081c880af439c87290cf00ae43c47428e9d0bb24384739903b21da)) (q (ReplayFast.packedGroup 6 0x2e6c2608e0505a607546f850e188564152866c3cd07863a22864c5b50741414636c9050a15b19bc3368eb6a0e70da416b506d9bfa0f346fb504f9bf60f2c6fb4fff85c201a4005901f2146413c7ff90ad0ae6430c83990b520d9430e81e85faa15b407c85690c308a635ac2ac8ba303aa13046b082d31ae9430e1708d671d1e0dc422a855916e63a541be90b58cf217ea856c2e1173a15641b881d516de39842ed81c7214b0d947f24fff80163ffc5cd8ea905a6423c0f58eab09823af2847c1eb1d2141f60f58eaaa0e70bd45b7506d9f7a359c22a8e94a0a31b8475e504f801620b441b90f7208f411c1e5904b83aa3982823c1d51cb9402e05380269fff402c7ff50439fb237e281ec71506f940ae2b3852ea04b03b48705013868605e2805c4531ad61b846b64fff9d1e1b847484fbd88a611446b8482d905a3a3c1e68eaa9f6b148c25c4ea983d6075473148438bc2071a41bc8371d1e0f0c743483787ae0f2c741483185620062417c759001920b61f183cb1d2120962f383bc904317641de48158bca41f2409c05d102520162e590b49007180c82840fb871203ea3fdc66121991fe61c490ac8fe70e0c85247f18a86411a3f7c463209d060e0b78182835706640d5439387020e4a1cac38107290e6e1c0839a8fdb0b8c7de418582de06120c0c16f030106ee0cd81ba875b0e0c1d643a987060ea21d7c383075d1fae1ee90e68f171fec3c547cf8ff61fe23d2c7fb0f9d1d4e3d287528e7b1e9439e44978fe6125a3e2c7f30f891d463f987508e8f1fcc3a347cd90421f323c8c82d0f211cb641b872c862720dc18947cb906e1f2a3cfc8430f3d1e5642187948ee320543b847d9904a1f62134c83104d11d0641887408e4720bc391457b900a15ea3f4c8030af514863f885208fbb1fb4290479f8fd214823c5c7ef0a411cb63f58520892f1f7424b43138f3e0c4a134c78b04d10036396800c8e571cac00647238e460032753c5d300ca114c1d54ea58bbe0eda751c05f1d513a7627f909a85bb0e2c16e42af87160aba746c19f211d39ce0d0906c9cbf01948394dc98a92412a6b4c3651f99319603b90248e07176c81e469d8dd61a720ffc1a303fd071e0d081c6838b06840e24425871a10922b1c1910ac506d60cf81b48367067c0d941af833e06ba0d8c19f0361070e0d081c28dff1ba437f43bd87160ef213bc1a504ed06b60cf81ac89c71ba438143a187120e82169c07505a5111603a90c8847701e47ff4223871240aa07dc4450741002e6e4800b1d1a03ec0328e5f0342017c6b484e3044601a463290ef1ce60b2c0e180d3047608d4809832906730c1419c83069b93002c74680fb00ca397c11184e302b23a8c73943b98256009a005c4e3044601a41c5800b1d3a0fe426e83b89b53032c01344e582fa0322005c22300161b8436a86db1ce63a9c75284e5206d088e2718da900d6372411180631d1a179c80c800b1f6a39cc2718dc90446018c74683f92085088e7da900a843f087c18c82229f6b3ed427190c31d3a36a40358dc900c643f47464fb589c6430c7da8e9ca1fb179c1fc9018a187138c6d4903321851d863b088150e9d430603683be846f148418982370fdd402e80590c0a1cf00e41cc500b89c63ed607d800b20163ed286bc06d2163177c80c500b87f201b480550ab87f20e2c26d82dc9f6b076472f4ea380161b847518e9c89c316d427047a186d23ed211bc7fb0f41072603581a120da178411b823d03910a561bb8294a153080405040fb89c6002c07d8e9d0dc21b547398ea71b5240ce0358ea081f703ec6d4477f8f4a1dfa07dc4e301f6002c03590a91ce63a8481950a981f6002c36e84b11d493a8e36b8ea70bca137c86b41c983923a16163832890831774858884081f703ec6d4cda91cbd37e62ee86c29b530764005428f8086101485140fba1fa002c271806b1d423a9c87384e321fa01ac746800b02c603ec1e083c7011e010c74240fb89c643f40b1806b1d423a9c0d08da900163a342e28c650d9e3a942568e851d46372407484cd215242ac15881c3060a0c1c19c828f06ca0ca46fc823501f53a8e00584e300d63a8475386cf1d4a058c0d08e8d18ca0b2c0e181c9060a0c1c2f08339051e0d947518329046a35a422b86b513e544063e0909f0191410e3708e9ca02f14f482142d383420b4c80b50fd9ce643be0f5800a839706840e58186a1d3068416685e50389439e36a8e9c9d4306847504399870216841cc50c1a1823a72872c0792001436e1c08398a1af0b4c86b47af80ea068416987aea1af002c36e86c90d2a3a92861d0c300154306860800a9a0b068468250c38daa3a9a860c6e11ce53fd60d082cd1fe940ce75384b10d9e3a92682c2cb1fe9138e2718d049d43179486d4e9f8d2a1dee2f286c289c707b400543bb81d2049a005ce9f0ef617641c5800b0782138c1dd8d048f67057481944e383ae1eca1f6c4e307d920463bf857b0f4a20120a5c0770295129e253852e8f673a7c3bd85d90716002c1e087b31cbd20062bd88111062200240cc5d910130e2c1ddc06d07751ece03c83ba8ef71dec0288e8d07063a7c4048d0500d201ac0338dc91cbe35a40cd85d3103217542eb8ea31d4e08c422b84cd057a1eca40cc8091a0a3a7c0058e8d078217e42d58ea10bf61dec0338d6900d6397c0348dc900a2) (ReplayFast.packedGroup 6 0x5fc41b8a5700b6433425686c90fb61384889822903b2032475b909f10261f043bc8eb9075e06ec26682b10d363af2364c17f00b6024c062874f0ee2144c2aa81948d37177419c8305095e1b2434d82ac94af171c2e98e90906f39741e68e628fb735041e68d3c8557048c00587db055643bc6b591390796359a3edc83700861d4e035808e85d3175c2fc42ab801611d489d882d106e010c2d783a1084e44cc82780e109c20ba41e58e611d5a204c1558eae85d305fc02d800b1cba44f474982290cda09d474a82ab8baa17e213ac0c908f21d4c3ed415fa27a288c8a289a68247048c13a815f02c60ba46a98d591ac602041b88a57164e35b42ed90a1038e433c1558d7306d20a047f28b18964f07ac6b14a579ac607546b042e984ea058c0af913b024611d40058a571b4e114c17485db224e42841558d9b14d205fc6ce8e03164e0a048914d9b8556366c59342e980be002c22982e91cb2448c82542e985d2075489242e994d2061c1b5836716a20ba45b74da79b8e369c6fb8e7102fe447c2ed912721420aac74b82811499295e0b1800b211e114c52b806b1b4a3ffc8918a689fff369453481eb225136960c3836b06da070a52bc16322b913f619e817684eb44ec27e8d6708ea355c6b584c304ea048c0058d590ab22e8c2b98b9b216a3ef23f3c03909dd13f613a913b024611d400584fd224e1f9c0ae903314ae114c6d28fff1bf63acc0bf84cd14d5369659b8b9a8fcf002c3f384531b4a3ffc6fd817f14d136960058dbb1b96370c2ac8371173a430c5b747e78016371c6fb8e710fce05fc1b890c314b513f623a8123227609d400584fd02ba295c229805f1b4a3ffc6fd8e6102fe412e753822922013ffe8a7800a9b4b114c6dd8dcb1b8215646d28ea694af295c2eb90a121e612f227ec4fd209639d227ec00b223e453c6e181d51b8109d689d812308ea002c13a8d571ada45246b5427584ea44ec0918475001613f48198a5708a62e6c59b914f099a3aca59bcdcb0982375252bcdc71d1e37dc89e914d02fe2e8c8a28a6a8fcf3a3c7ff8df689fb002c27e9141229e41f227ecdc303d6373213ad13b024611d400582751aae35646b68d611ad6359c2e38065098615641d687c30fce13f213ad13b024611d4005911314ae453c13a4a579b8207646e64a51a28637da13aceab03b23982091c0e108ea002c13a883702be058c89d90cd223a456c02d82b502fe44c452b806b0bb6449c86790a105620aac52884531d06369c74b80e900720a0409180ff205a1d72528c2f314a1295e41b816302be44ec898915b223a0ad40bf90cd007a020459b8a5708a6447a52bd0cd14ae175c87d4a57a262456c88e82b502fe0b6c52b81890a4612ea59bd0a10b1616342ea85d71d2a0b6c52b8189228a148c59b51319ce20f0c7374b3794ae061c18e831506ce03dc1528027015644c42368b3705ca2d7a898c2f516f1295e1768a56962b0c540bb42b59bea0f0c6fb427588ea002c13a8d572262443c6b383cb1ad6057c0b184ad21ee354c6b18d730556358414082b5226e3ef458a513180da20848984b07960e048457550478bae432a13ac0e1071200f4005913b04ea057c0ae882d226a16bc1d08107010202ac82381a1004d449e03585db039509d60708dab04e92c5658a82db0bae43ca6d5c5af007a02dc1d04275810209d42568475001644ec0b182ab222244ac836817f1b56061c1b6836b03863aa26d5cdab079a449a44cc1a10bc2433c013827101ed09d689d80e1071200f423a800b209e20b4899817f0b5e0e8413a91371d2909d641681691132020413a4fb5862a3e2a13ac82d007a02ac13a80269133163444c90a11f6a062213ac49d01ee12e418b831d04e209d413683010bf61ab4388837aa2bb3aa473b81d91cb1456e6e383c31b89456685c83aca2af12dc294844aa2ab2e748a28a68a2a7112c8a8c5250ad9453e22984c31735453626184c51d31452e3ec87b49fff05fc2ac8a6c906f20dc03688211ffe3a1c1ec8eaaa293359c03184c30b8a0eb43e187e709fa15646ac4d9b9b36370c1408dd2a28f0e842dc84b8a0fb41f473a51458a9e06228a1cdfb098636ea8a0ce911d1e44fe3708e70a27b3a3c2ac8df69d2b11542298e94a27701b480f5051a0a239fc36a8e76a27301b441051378baa43ca89ace71079639d2899cdcb0796371a898cd6d21de058c2568d630dba35ca6d5ce911d7636ac229828114a144be211809ca25b318c297512b9b9a0f346e34fc986d23f22894cdcd02fe37f2893c6dd1d2d44966e0817f1be1448e6e1817f1be5448682e85750755447e72e81d51ce144766b383c31ac9423e8478e70a2273a440ec8e5c88eb42fc23a50cda19a3a441ec8e829fff0f8c1eb8e8888eb01a40058fff203e11d404790a302b239d46b18e711be615641e58453173a15cc85a8e7b1d4636962fd87c10fd7196c889447580d2407c7ff800b011e428c0ac8155105a39d46b18e771ce237cc6d2855900be171422983ab0f7e1f047fb87d90fd611ec23a8e6f0cd2109c8648e78a2370c640bb511989ee283a88bd0fd1cbd44562e283aaa2271f6423d51119cee0f34738510f9ada0f346b3510d9ada0f646b2510b8b8a19bc1d590fda0d211ea877cd6b07c635b2873c66f0cce3ae27ffd0a300163ffc034901f1bf635648278df708a6))) (q (q (ReplayFast.packedGroup 6 0x1f0484f85e505a6071c11280c903d6448a3edc45300be17141d587c1213e07ac73f8e7b045a032489186b30bff056c51042b58016114c1e082b520a215642f282d3038e08942ff8e7706e21f6a2ffc5c50dc21d346e142b580be002c22983a303420f042088e751d561b5c36e85c50cde3acc75883ab0bca1fe415a87c10bfe3abc69f8836941b42e47514837845a19223edcdcd22521dbc0cb87710e9d1de62298eb921ce43f4751474b82be01ac0918779141e1d2c1c885e9106e318c6fb8411141a058c8198e990d9e3a5c74d87db219e0b2c6e381cb14ae07246b0c29706ee0c2252bc17f00163a543598a7a8fb71de40918a0f0e9620dc0af800b141a40cc74c86cf1d2e0e442f4841102c637dc03585e109623a5419c8dc71b4a1f6a19cc16305960ce40bb4a0d9ce21b5c36e8e991d3e3a5a41bc00b0cde057c035812307820fe42f38a571bf620dc73a8d052066372c3ab81c71d660b2411286cf0ede3ac475a87490faa11dc21384291d5a200c2d986fb049207f40fb8636906f1b5c36e8eb321963ac23bcc15f106e1a6c74890690ef2283473847798bb637dc035844520661de2506c6df0db23a5c8238e98906f057c2f4869b209e1b548198e988ef3371c0e5817f229a26a23b7c05b20a91d2e3a58e91081e3a3a3a5c3f907f63aaa2bac5751bf91a6e0af806b200115d67ff86d5206638120afc15f1ac2048c2ba8d6b081e1a6a2e8c36706f515d600581230782057c6b085751ace17446ac8559222e3ef43a58d6d080e359480d8d6f08521dba3a5c6d50db620da2e8c66f0cda199c6b68d6f203635c22bac3fb0d35057e0af805f0016114c8348123078217446f8874b1cc6103c2038e611cb615643bc847b0fae1f547fb905b07563a8c2ba8e6720360e4c2148e648ef3002c33686671cca406c733474b9be2017c22983c10b8a19bc1d587bf0f823fdc84f87d908f6156473084051cb6168486d8003007203146d1817d1b3644922e8c00b02be017c229906902460f042e98ea70f821f1c84f877f0e96103c2038229019217443bc8a0d1bf605fc6e54a0d80be3a9c3e3877f0ba608a40dd82b108a61f0484f85d10192031c00187d90f7e3fdc277883108f615646e08dba906319b43338831141a406c0bf8dfe9b830af48134a0da036373a418ce0102fe37423bccdf502fe37123a5c1230782057c0058ea70f8e1dfc3e0909f0ba6017c2299069045203242e881d92251174641880c888f3168c0498035041e028c7fd905c855708a402e8093006a10ac063874b0e921d043ea80a304ba11da0afc1230782002c0af8df11cba40dc2ac83f907f601b423c8e630cde11ec3ea8749204a1b5436d8a0d1cd639a402d817f056a03241168e6682bf41a4091800b02be103c1fd913d1bee3a3c11485d11b8e37040bf8e950556406c2b991451d2619e433689ac8ba3048c834815f081e0fec20380691d06002c89e83c10ba23a5480d8e93085219b43b7c5a308fa1f5c7fb83928ba3002c89e8ea9001644f451186390a4612da155c9ab0ede27520afc12302be444c1fc81d91d55057e02e800b02460f0427985d102be10441558e090ab20764894822901921d3c3a487710faa065c130847a8ba34574889805d001641a409183c1055638242ac81d90452174400c830706ce06342a78a228ba3002c15882cf1d7a174436881bb1d763afc3bc87d908f642b440190e6906305f441881baa0d30234091501b8baa406a82ac17f019120de41b8d74a04f38148138e029b4f369c6ea42ab80da0aaa812ce63204a3982827d13f1d21412e2149054a06f39741fc8e60941f40dc1fc8a0ea06f3a3c1f78e868557115415583bf0daa178c2ef8ec2a04b1b8472c4fff9bfa1b846f9415f89e6048c00583ef1d2237dc6e386d50db605fc74c8e97056a3a54046815e9d5340945114dd38fb211f26e0c4f3001637dc6e3817f02bd36ae18c81789b4f374415a8dd29b3701a40a64a5788aa0efc2ef8eae941f10147414a0d9b82398436a86db1cd640dc7344837856a35ca23cc455077e177c73342ab88aa0efc2ef8eb882470aac0358123106d11d68348476821b043407b42dd806a438215ac6951bf10aae155812308ea002c23c9139056a359c16e8fbd1aae283c2ea84cd21f635d216ec2ab0246283215ac2b502460aac16e800a856b11e489c8e5d08ea048c1558dc71bee05fc15a447988f2358434dc1d91ad911e600582ab2276048c88982dd88a6283215ac9a32176061c0dc836b13dd0aae091800b056a0aac6b0806b104a1a6c88e42ab88ea0ad46ab82ab0246002c03082dd2272359c88e85d30b5e350421382e90a2617ec8798d750aaa196c2ea84cd1f7a0ebc834847885bb443c6b6910d05ba12b46ba86cf1ae50ad609182b500d620de047803d01c11a6e021808e856b048c34d913b055611d400585130aaa451441b83c314ae038415a8dab1cb50ad6070800b1b360ad487984e10baa37fc4098e009b37002c22987da9a83010c69ec5af0741295e02f84530bf6196c8ad8dc1008616bc87985d307420ba42ea84271baa374423c82310faa195c82d81bb0d7a0eba41bc12305561a6c2898475228a44ec0058dc71bee1f6c74a90b51d351f6e0bf89a684eb19b413a469ba276002c23a812305563aa4888912b20da1a6c22985ef1d211b2629285708d37) (ReplayFast.packedGroup 6 0x7ac789474f9ea6065404180a11d820104676845f08221fe42d88ee3036606c41a0874f0ec30754789474f832a3ce41e080a11d820dfc14c8f851b6e169401c90db0f62416c7538d97034f03540b94195880e064e7be80a11d823dd436d8f850dc20dfc78940a1832a028420381e51ef902867ba80a101b23da40ca80d5034e087c6a8820b0ec2064c3a7476180ce0fbc85890211ed23e0c3338f7d0d120f8c56240a181421d3e4028dee8143365c0ca8f7500b602847b48e4d0ab21dc43b08f7d0ede283c1e5874e941f15640bf811f22a91dbe229874e8ec306546cb805b01423da47ba8e4d0ab21dc40bf811f07c61d847a9806d22aa11543b7477187820fbc2038f531efa1d86229910a8327047c7ba8f5309da130c1e58ac08143365c06d8d511c9a00ce0bf8093041600cc02d80a10e7e1d143a48771018609540c9419583323ce44028def03ca07340f08f7d1dc63c4c03585db032a036406d840d1b2e35443d990a100b6024c6db8f8505061d820cac8051bde3dd479c8e4d039a3b8c03581e51efa176c86782b1038e08940d38f6907ae06546cb80d51aa2087c2278831041610ac0468abc832b3dd42ac817f10861db40ca484380b61d243ad90c5018520de3a180a09063117c79c81a71aa2087c227820b085626ea402c1e5039a07847be8ee3088a3c4a10bc2170359200e18a81728ff3176c2d887eba19e071c0d987a103611f6e2de81b28f2f16f40d84779808206b23b7d0b11f051d8601c838101d220bc85b474f90323d4a3a5c06d0f011ade1a181768bff17fc7ba469b8076436a2ffc1d303ba3b04789837f0aeb1b6c7c244e58f2e0b0219cc03907290a2e11f85e1202908f60768da90299057e11f88428247179481c40198032057c09183c100161a6c6b390690672355c03184e51ad6130c11e90331aea1fcc3e1909d0aea304403585e10392433c15883bb1aa605c4070423d80321a6c6b383391aae13946b584c30016057c83485751ac601ac2f081c7047a07ac6b685ff14560a2c6ac45ff8cf235da272c00b0246057c00c869b1ace41a419c8d571822103c6b684e51ac640cc6ba84cd0d9e35cc6bb8d61039215d67de8a2089cb0064091840f03d635b219cc0190246002c0af869b1ace13946b5840f1ada0b4c6ba806b0dae358c1659031067113961698d751ab20f042728d6d088a1b646b144e585a635d426085590b9e01ac27285e1219e0b2c59344e59ae23ef433190fd074d11ee17d8378873300d42158294852f157439687f6852b11dc3eb87d51fee416c890427580be3a8c1169102825317940e340c983fa166200cc15f00d6048c1e0800b0e960e8c229805f025240cc00c8c471c0a173c1d587c10f8634fc84e80c9081e176c2228dfb038e433c5288dbb0da2089415883bb1c06381c6ce85ad02ba0a542fa81c90cfe38044028dfe8193114c02f83c1206638142e783ab0f7e3fdc6fe85750d9e37ec70184051bea168425890db0072367200cc15f025240cc3a5805f0016114c09183c10032103c22280c90f820eac1d486b7166e130c75940c980d6176c0e38225088a427c3ec829701921564418847a8033002c0af812920661d2c02f845300d6048c1e08275080a058c00c85e11ce6433c11282cb07320eac1d485c50d6e3af21ccc05f08a61efc3e08ff7213e1dbc0638dcd1b8a000c1cc40198016017c22984e51d863a8c11687c1213e00643b78dd489cb114c15ac6b31441006616581c3003208942724275801604a43a5805f08a6057c09183c104ea3aac2e283ab0f82427c14b8225045a39cc75742978ede03246e5817d02b20b2c00c42758016057c09490330e96017c2298123078215648858c691d7a1de436881c91d763afc14b8377011a0c22094c74b0016114c1d1815f00d6068409181291be609d420785db1bf6071c86786df0db20da47018e050b5a1a5416990c714a225ea13acdf31bfa1b5c36e8e051d3e380a094c00b0e96114c0af806b02460f0415a840f0bb6101c0e390cf044a0da415887db0d5e0b4c6d285ff0c76406c0948e871b963ab43b784290cda1d243ea84768253017c2298559025239bc73c9123085209d2094c05f0dbe369c0bf84c30ede1d8409445ff844a002c229824906320de42ff8e751b960dc40bf8a5e8bff114c2ac874f0bfe16ac3e087eb0be91f6e09183c102be1d2c15a840f080e176c005805f08a61f6c80d87f91d0e3acc75685cf085219b423a83aa8ff3406c2ac87f91cfe39bc73c90bd085219b46e987c08ff31b7c36c8ec51d8e16b433c85f48fb7048c0af874b056a103c03585db219e071c1b4800b00be114c124831906f21f6c73a8eb306e21acc5c147db878215643ed8e7f1cf642f433390fc8fb70dc40468a008e9f114c2ac85ff0f82427c3ec876f08f6374432f8dce8bff017c75183a90986374215ac00b0e96017c229815f00d6048c15a87db1cee0dc42ff8ebd0bca0b4c0e39129044a03243a78771032517fe09184051d12002c3a5805f08a60f042e786d307563aec75f87c10fb217fc40190ad1d6e10a423b45ff80161d2c229805f02460f042e783ab0f82427c75c822d01921acc2ff91288fb7048c0af806b0e960ad4202800b00be114c1e085c507561f043ec87f90cde07ac23b8e7f1cde3a0421486cf1cf239f440187da8ff3114c02f85c50756)) (q (ReplayFast.packedGroup 6 0xcfc38986ff0e0216cc24386330b0e163c362835b16ba180c302869f0dd212342a186bd094a1e345688add165a2b1457e8bbb066609940fa8cd999e61e8c3864add99b22b72568cad116720ccc13282e7051203e40bb4cd98c8e0e947aa44a58d7a150c1bb8209067e1c4c37f87010b66121c31985870b1e1b141ad8b5d091a18143748f970e1a2eec2528add95ba2c2a252c6bd0a860d6c7cb870d0c8e2b4459c81f50666099427c879d19b215942524bbb973e191c57e4b5d86ca0dea56ec3a5094a159427c8f48894b15bc252852e8a370e9426a420986ee121c56e8da916ba2ebc5998bbb0a8e0d6c199826505ce1a846e788450f1e3e7c14386f50de6146c10483129b5336a419e8f8b1465371e35e87089b532b746e386170a6a107c22f833d1b5205e26e8c5471b9f0d6c6e6c6b50e11372e29184b49b8f0cf47c58a249b8315346e04dc581a642226e1c50d0add370627f856e95bb0ddc2438acb15622b4456e8aa50a6a151c1ad86b51fa63fa26ddc0d3049136de2ed81c49b470104047437786c60ddc7f24d6f8fca212a1bbc48d090e35bc6ce87131ae60bec1bb8d771b4536a604f8d970a31369e3d2883c9b4718d44f48a1d146641844e186a10352185c7bd8eb70b7606ba6cec3631ff9366e6c98e4102fe37aa6cbc83b0f9a10da6bbc0b502f135d602690c89ae70d8c17b8f949ae3012c0d64d6f891a17ea6b6c11f0d5e0b626b5c5b1035d359e03b901e829b05540a64d658b62358e02081b09ac30fec89c4d5980de3e8a1cac42b0729355e33e864e9aa701cc8584d518cf617da69bc04701c9295e2de83fd01f5057e038815e8e471e743c682888143011c0d84029814234dc0148a570e463df40f18d511d81201602588048d3716a434d4d518b6220d2007c00f0365210e0bf884299db16f402787ea970701d481d42a3809616ec15181b2966f28942318a2e964f0d8c7e54a5780521c8c7be86791f0d283e1a38176906f16bc1ff80fa9063013c3fc40fb809203ea402c5b10f430a640d9477d80f240ba3a8c5a920b90fce2ec83f2855709ac16c42938b5e100c2fc40299f06028469b82930e463df43a880291aa2011c155475b8b6217e2014c7231efa00a400780a11a6e075c0f481e31dc63c4c76085db088a013c02585b1219e37bc79c8db705620154074807f0e721cdc7fb875b024e12fc3be8f691ec63d4c2618f75081217e23bec0a11a6e098c3be8f528f1310242fd43f387e60aba1fbc5d907ee17e23bed0231ed210ac19c47518ea23b042d883c1014234dc0eb8ee30ee3176c2fc47518142078c69b4723814207b469b45ff8bce071a131c5cb00b200ac228826307550a4e0508d3705260aae0f18ec08517014c1454293814234dc1558f130526075c77142ab814207a469b42939f06028469b81ed05263df47b485b10bb617fc2fa4293814234dc67681ed1efa16c43fc81b300a201e403882991ea6365c6db83cf005a0a2e7518263a0ce01fa050cced01421dc47898263007a0a2c2078f7d03ca07647608ee3042e072415542178526085a155c0a105160fe47a982630ee23c4c0b1840f1efa03546cb840b1ed2114c337868914490a2e131803d01421dc47898163011e01b4035806701b63d4c7718d971ed208a40e681d908a63b047be85b10bf206c42ea8215048e2742131c28b1bde354405087711e26058c1558f69081603646cb8e4d0126016c0bf8723001e01b40358f531dc608a42e980c30ea207340ec877d0f123b047be81bb0b6217ec15881b10cb60c1c100836f04c51c8e1558f6901421dc478981630816393406c8d97051637bc6a8808f008200cc76042ab88be02843b88f1302c60aac021840520d50aae6a8828b1bde3ce41c0803508561e844028d970126016c391806d00d63d4c77183c308a60aaa391c28b1bde354405087711e26058c3d9808f1b6e01040748ec10332082c391873f0145201605087711e26058c033808f008220c476047a181420f041fc840f1ea63df4031866f03b20a54771845108a601ac7c1815f1b2d0a2e6a887711e260284034828f1e721e841e083f90816103c7a98f691efa10ac16e866f0f6a1f640ec84771dc6114422982cb1f060a2c6cb47a18142428c02088051d811dc63b88ced03c20754760876f1dc51dc60f58f7c8bff1a147c34575881e010485141938b7606ca050cced1eea02847608041032601b42ba8f7d0bfe3b8c3ab87710bce071c3d08a0e8ee315d47be80a11d8201047ba8837036517fe2ba85ff1ef91d862be90188e9b0d047e145758e96064a0cac12f01ed064e0c98575032a3d4c0508ec100823dd467685b103660d043b78ee30ba601943a683c507963ce47b4822301b2036c24484871b2e35447e185f70452024c2ea8f8308ae031c584909f09ea1f041d7474d99da0284760876f1dc601042d881b30e9a365c06a87610aea0d0405087711d811d367a98ced01423b043b78ee30ba601040ca8f75045239343a681d51bde3c4c528c06902b2023a3b7c04100d61fe23a7c5b1036115d60508ec100823dd40d885b10b7615d47be419581423b040208f75078206543a78f6901b2036c2068d971aa23df4049876f141f06c441bc5bb0ae91dbe79c8d51006a0284760804104021dbc0d985bb1f0a13bc41b87b48edf028476083410ede1dc614c81728edf) (ReplayFast.packedGroup 6 0x443e6e48f9d9f3a0dca2ffc0790bfd20be41780fea21b1a042fa45b58cca257a1d0c5b5008610041d0510b9ae6433a881c40d0bf5440604685f8a1fb1144003c42b000d43ee33f85f4800f0f0c01a847707321f5c00387410145401e2ed85f49f1f401c3184eb39f1e3acc3fa50f3812609d622b8274a1df180c83750e787120e2c20b50e1859a1b121fec5b507fa0e8622183a0a1bf1a043c450cd8b0e18da865c5ab0d0210242f950c98126028a23cc42f08f1431e406902920b943163e2881680230b2c00850c38bb6071a676c35306e518962f3807919d9187e30f86250b3142f60d181a10485026e04d80950a5e42ee18d817888433fb40229038828b04fc0a280268763120431484990a020e741d884b50842412285cc4990a0212da85bc1fb049142d61c4838d08911aa62988f688c3b188c30e85988d4b1a943548598828f0dac2a88147031542b61b58133030d04d62a881350311423e2a88135031541f61b58143030d0ec62f883b1082141b62819060a0d33c9c69783c91e79413e33b90de93df0644428424b849635dc4f7825b13713f7e257844a9b2f0d2c37f4b1986863f7a526c5351b2e3e0a4f7c9ef049627f228cc19113f9092e4f78a4d1aee2c64125819104b62b0a125d04f1566092c30b85189d6b16ec0da424b849614667c68b7684972dcc5598eb50a32118c5b7424784960c7c12345198a3214c441d87cd086e027c7aa45198a6214627c3c3431f0d419e2988dd50a313ae62a28eb8a0c3044c25b4b1993de2c647c581130a1a0d2c0b6817520b200f405b8523212e39d425b45218e6a148282cc56d0ade4156248871896333ebc58c5051822240e258ccf8d163140ee05b8feca0730d2c0bb4b1985c240e44f78d7715662c645bb86a1066e40ec7c1904f9ec62db281dc1a90d420cdc41c883b0f221e0c7f3828701f20c440ba809f0426185c05b8b6ca07335dc130903904b62b1a81cca4d06a635dc12d8ac5153612448138ac10a961acc38488451f3e3fa429a8113205e2af281bc50d212140be05b8174a04f1534283856ca04b1a847c1883310721e743c88f749cef099473b50238a663fa2810c4a101ed1c0619f8700a03b0cfc389837a942b152c1b086bd142927be80089eea03701c40e150159bda05fc6ca4fa986c23ea2800c33d1f153ffe38b837c9ff7196c38b4fab86ba3eaa7f3c33303520bcc1464f87822205ca4f7cd771f0e27ba7dec7130e013ec629a86f68f471ad413287a30e113e560de83049f0f09744dc4f3984060a1250ac1210e1a3e640c249ef9aee29344f7833d1372284c38a8b5d049e27324f7ca1102de14fc4dc8a13067a0d847d38a0b0a623ce450a87110dfe2d741be837b02ee273414e836303ea277c4f783331f0e09943d14f398c2e0cdc19e86f7106620e441d8f970f221e0c6e789ef06c635cc1bc89df05c21a840d4828d050e03e41888173013e084a568c0bf203906be2db81ae949b3ce452d8fe714de29341708ad0949b3f9c5378d7714763e545388f3914b6268c7de8a6d149a14f47d888331f2e373c52a83631fc93ec67f38a6f1e72296c6bb8f9514e23ef453685331fd23ec2526c533066e0bf417d8a4d14aa09940d486a11fd23f8e7f182869f7b268c51d83370e2a40f417e82fb149a295413281a90d420a1c3c687911f2e20e47c18a67090a15c429b8dce95a32b4481e8a6c95a335dc51d8f9514e20cdc79c8a5b0a663ef4533833d0c2e0de41b1853d0dee2b4452a4fe79aee097451d4fd38d4241627decf3914b63e9e05b8fee9f4719547c04f959e72296c19f8f8b13453e1e29e8dcc9f0b027c7f64f838c2e14d437c4f7d86961c027bdc5350a313dd61888203050d3da620f84369ec702dc7aac11302e93d4e2a685709e9316cc86f4f399aee096c51d46218c4e18842cc4f13810e0392733c5431ccd3b8e3598ec786aa1c2223dc36308f53b167cb8ec38a7a373a760c347016a05cc081810f010207e47314ebd8a8a3e5c75cc3611ccd3ad620f8b6e9d3f121c2b640b181623a7a759cf971d6315241b08fa69d5318fc3854e9f8152009a3f6c6b90fd93a6e4198f971d33152c6e74e959b4e10c273ec41f086139ee0db82be9cb70cd472d4e7786b2151409086b9030a0b043b3c7990ecd39d62dc83a09ce717840e24e71837a03441214e6f81b60882735c70f092215ca733c6b30e11398e05a81730442086c0878e5c9cc3152406081849cbb16dc0d94e5b85121e4441c86f49c9b12642744e03816a3fb26fac1b9057d37ce13286b503720afc3cc88471b9d37c62b98209892208225a9c6b30d6a2d4a22dc41f08b537be08b82a89bab20f46e9c7cf0ab535de1a38d769b8b18b405c82208f5b153c3d64da9867e2d72679c36d1b89158627b856099b30d843848bbf9f32060a5ddc5e3076d1f4e3e9845896cb151c20f8adc96c3191c3854b2d908a2c3e7cf8fe88413082419d8d7695bb1c2c3e9845a84133f9c1044ad79fa21bd2568cfd11b9d12963d2884a86ef1e2c425420986ee121c24682090e260cfc37f87010b6618cc2c785870c0a180c5ae84a516c22d5c37486c51b820edc5b286b315b9129610487131b820ddc104833f0e261bfc38085b3090e18cc2c3858f0d8a0d6c5ae8603091a0edc2528b0f15ae2efc59d864703ea151c19982650d6a3362252c3770412)))) (q (q (q (ReplayFast.packedGroup 6 0x18da6b1c5b71ac506561368194a19b15f48665235853612ea919c31d01ed48c679d8f5707aa34b234ec03f0d3a023a917c5330a6229e2916c32f06622372915c46d20cd48a629985311701489e1a191819f8e460419452258f9e157a911c0b702f11d8e2af87630305221e44b88871ef622aa6fac3571be9293630b833714992b467cb8f9b03ee0da456852218a8a04840c244d389a63fa27a4cd971e923df272ec221009639726f9c2e51be53aa67548fd11f61487e7e886f6a43b42546b88172858f0ca41638242a43716ec35652198b6e06d2904d20916810b0613283590581485e0e1917700ea059205dc10f0175461617d837c9e3304848414d6d8aa24612379c3691ad91a5630786f2817702ec0ba451d86621bda117cf97045e14746e740579e323c5c02b869523e91a662f18698a42b07d41998312a3bb14d47f446f38d421bca37cc3350df1174619e85d0a307460c5dc8adb0c222f2a8c1d1dd0c1a460a8eed1dd15b1484e1a48328a42316dc31746978d2e1ab2907c3731f263a62142c0f9050948367cd8f9715a12ef62a185471779482e1969206845f0994117520985c62daa8d0c3351f612c268d08b110c7a2c228d0c63f234108be35a822ea40f0d5489b52058f4e480e7cb8e669cf71ad41ad82e704ca05bc2a5914d19b21e8c42380bf03e61e6473d8242a403130c0c051ff8bb216628d3c3671ff144de1788372a1070d6c35e90831b8d3e3e2d98f8e826742b409991a7226d47f61388328a3f716c40d94d6d9f363e5c6b6832315a147e67e88e66a3ef0d3c1b94ad186c22b428b6c35922d947d62be86aca3e72cb474c4767809e1f6a160c1210a8a0b043b38180a3e316b435651ef808e064a8f6c38f071212d28f5c3651ff147a61aa8fd4a3cf1b1c78c51e58a960d840c051e3868a1aac271511386c2444a8f0d1c700820a928c3d1871409477e21a8da71ef507760ee8d14a3bb185c5db44d38a2e134a8edc1fb015a44ba8ecc3550a8e0dcc7c98dcea3af18ec05f8246a3ab0e7425b42bb857620ca8e9c075048d47460d181a104892efe7d483610a962efa8e3c2a5238e06c2869c6ed21a5473e1ce84b4a39b161c31842bb9f2e0aec31d8fa885770d640b78f9b1f2e444c15d80bf0f3a07cc1244143828604f401342bb86b6152c8a682bb0301472e12482430bc2433a8e0d1c11b2d452e8a584729adf35bc26751c99fa2468a6b6c54b06c23e6c7cb8d6ca38f0a942dd82a88f2b212c386422f86ae3e5c3ca822f0f391d4621487508eab1d5407f51a7a34e0b628e2c52b096d470e2a38b84a3830a7481c50458a8a41128dfd039053a138a56ec54715b946f617a8a04843308640bd51bb8b16164432751b98e2218ac7be51b78c7a2e128dac63d1ca546ce69a81e51a1545ee5c1917b030d46c61e38d24a32f0d848cb51af831601bc0c651ad90663e5c6e351ab97ae07ac5f051a98e3639128d3c5e500e2071a8d2c5d70d89464e2a283611b8e04848c951a386be399a8d0c6471781467e7668d1503ce39b28cec06902a1466e3cc82c2a32f07dc1218fe1017e18ec8cb9112a33301ac86751979f323ea28cac5431d511c1e19886f4845f08bc3834b6186d20922426c62d043d04062a38b6081fb45c442640058202001407e51939f3206026b6d14d1ada06028c8c1bf1fc1463e1aa918e95a33ea45689112a31f20cc41f9149a29245c21dcc13107714636095873aa317140c24c9096845f0c4411782bea31314240b550b9873a42e27f9cff30c3504260848119004d461e17589f6a30b05140c540c986460c64064498d8b0a160c191831903f60aa4153804b0d3b0414013426f84de1a724c5c98b131a16628c1c60f159146061368026a2e7045c8b940c99f8e0324194517f808e1d3a8bec0711d4145ee03890cea2f30e241c58410a183106c8608410a2ef01ac0e15175873a11228b9c39d0a1e12f27ddc34f1f7545c639a8372a2df143c830516d824215140c04fb18c1a3ec28b5c7970362010420d47858f4a1e12898c64b0c9a1662760d1431d810e661e18398a23300dc8984f7586663dd2754c35f1d5141b624c906c8d53118c3544cd98a963362131c3cf04c5125e27d911884d30e1c24b419d833a09a28a6c54b2299371e1ad8dc68ea300ec3a850d187be43420a6c06902993e0e19b8f828247137c0914217808e085a3f9c0630fe545a61b39088a2cf115c33085cb045a180432442c58b6e0b123cbc04f0f2d3ef619f8fbc9a83101c6a0482580f22092746c04f1d19458e1b08f9b1f2e458a8b2c367211d458e2a5914d03021abc08f84eaa2c314c4238855e9b87153c6e1515f82ee05e404a9008a2b7152c4198f9b1f2e060c8aac22d1f5145361b087089b8f150c6e351498a963e6c7cb818105721c228a2c53d0ab9450e05a8f86a08b41140c05141862a087289fc093006220ba7fcc7111ff144f62ae9139a07e1c2289bc13306d60b5289ac18d0495131e263872c858b011c10c81b485870b1418682c2a2670c2c3ee5131850603fa895c407103144a603480ed02aa054237dc6fb224f15ac38b5125888618ba83ac01d20e90fae1f59122a007400c37b51238886088a88fc047223d43ee2d590faa243114c5cd511f8b6e08640d84b078462115c525cb071495447620784e6a22f16c41fb51138a96060a888d14b20b9) (ReplayFast.packedGroup 6 0xf2c65340518782136c118804100da023c1c583270a5a067c02880db01b202740138761020a44ea3b0c327063606b40d985b704411aee85190d901ed01461e0805109b608c432e804100da023c35d927702c642ac93946bb8782014426d82310cba0104036808f23fe0e2c376852d0636149c192852b033e16f43b3924d0d32045c2e384b906fe3c1c1f187608b8f12b42e3465d808201b404791ff19521e5c8a1876689b701448ff84db1952190e8ff819f0b7a493495444db80a20f9c1f484db0f2e190c36b86cf250e4a4466683fd19ad190e293838b033e1bb429685bd0d321e5c66d83fd199d136e3758ca707d6136c65843eb8dae1b3c6459291195d0ed667a86cf19e10abe300865d0c3508c60cf805117b216f4293838b0dda14b434c8be9078247fc5f082af04622f72157c3e317be12b4126c6cf17cd08c63cb85bd064e0c6c1f5926680a30e2c37683270a5a1bac2938321064a067c1c08ae70b420f84157924d0d3216642e085df2556014403b807300da0ed45e882df049a2f3c5ea8be917ca0af4118819b15da2bac0dd86430d762042955cae707c2067c157924d07820f741ec92ab255b07645ea52ab833e0e2c92683270a5a0c94295804103621d8485190d901ee009c058809d01b24a360ec8c7a8ec3076463e45c7a1b2058c15442af95ce0f741f083c10b7616dc2be85a107020abc3b0805100ee01e40368bd117aa2f7c5f18be7179e171c9468be50c0208c42bd929b17d115ee0cd8691057a15ec3bfc77f037531961c583270a5a0c6c0cf80db011e02741108027020a06b2573d1ff078231945f0806d0ec247fc6328be1078201b4020808f07161bb429686eb0a4e0c84192819f249a1a642cc81b318fe33942ef92a7198e0f5c66990a302c6310416c8c9305722b9a953c19b04f20e04193852d01b2036c60e8c01013a0174013869d01ce44fc61751ff833e16c48ff4c6587be0f6c1e08cc719a6319495387572553075c63f52a7a5360c8419290af05bd4a966998c50a547326436d8c90a49b1bb4375838b249908fe2f086ed08a6196411f8bcea49f12bc92752a186360c8494fc56b253b0de4365477b8dd61dea94dc6eb09b54a661e387e6a24b1bb4374865b0cde19ac5ee912517c5136e2f184db0d854a5e36d8cb6a52b32fc3678cc087fb013c193831b07f94a4e7fb90d4a5231bac374829b24354a3e2ef8cb8a51b1bb419383210bbe354c121865887fb295c1fe8220a517137c36151ff8dda1bac1c591fea5131bb42968527196232841c58698805700ac0168beea50f1b3c92e84ad19314a16374912724b94a0e31e8afca50310bc82e527f87aa0f84650527d99a60f545ef527b99660f245f5491f8d66247a93cd27917be32dc1e48ca6a4f349e45ec83d3194149e61e283df17b5469637591a4a4ef49dc65383d9198949de1ee83e3194549d666786d7191d49ce65886d7191549c664f86d719f949be92b9224a4db49b41e683d9194149b665a83c7194548969128c90a4d749ac1e383d1194d49ae65b83dd194149a63708cb6a4cf03ec1104ae798fe0c9c190824519c208ac573526588aa2baa573cc9306360c841bc8c5106e22b9a931c52b24b14986646806518e9497e89a8c48a4bb1b5c36a8c90a4b71bb4375819f071216f42cc52598b7612d292bc6e10daa3272912c6d719b547de66a83a11989467e8cf91ef83b2304a8cfd05b03b2320c7518c78a29732e465483c917c1167e2d0859f195d444621485a3222211f28a2c7510852452a863c33f24ad3ee6238860d200500061e184290b460eac000905c8f2b152c1af8dc90c8e1dac3ca4f5b9aee3ee27a1c3550a664512799c3370c1e400a699c18b04951a5e17591f68b4f153c1b3818a8047491424e8023004a12ec07b85bb20921a5a0d5c0370b4e06aa695c29b23dd0a86034803f0541348e6918d331a55073e8cf81db039e342a732ce651e863c8c1eb8f4a9a673c8c1ef8f4a9a47348c69983c91e65348e1e283d31a4539967328f3307863d6a732c3a307963992838c0b7089d174e2e99070a18b10bc01a90c70ff53cb686291669d973bfc1e28ef29ccb3cb41e28f429a2f48947634d118c7a289a683ce651a0e345c0e78d109ccb3b2c0f381db1cc93b2e73c81d11d9544e629e91389adb0d9c6b652578e261bfa7d0c4ff1f4145161989145227a1fdc3fe8f9f0e6a1c1c36983729bdf09ac17c8deea4ab20ac3835137865a44da929c53909ee157226ac3610309071635984d4801f07140e1857d001d1bee34186faa4430d649104bbd8a7a2ef28c6c107231904061af8100a00f16b48035025866e40923d1c35b0f45398e1a38e62852b0f0c14a423d80de08f2876c38121d9400e29990028d6f0a6435b525186b62b9a8adc35122b5410629e90410ab9065619b86f4820b04140ca524f895a0aa2926c5e70b3108661a082990431492e91e923f9a3e48fc69843bd8afa0ef2912d225109544e689c855ea49314f47634d0f839a078c6875243833e490a923c355202d491624e810ca35746ac0f481ed192548f691e8f2f07923d12921c1a30439490691e8d1f247f0f1c693523d87aa0f8478e523b8b6e18da0cac4a1032948e61a286a509c544f629e913c8f5f1ebc273426d853209b291ac4fb16e102ce059802684db088c91a410d84da043291bc5850b26)) (q (ReplayFast.packedGroup 6 0x584204800503d632746458c2b0072436c3d8905b0b4a048c3bd8c39097e018c1d645a58b8a0e8c0028321064a498463a83ad03be12fc5eb86c720ae0b5226fc1eb19310586204826d252205846718cf90376076464241618b4a1024136816119ca137c0f68be889bf001429383210816415c6998c5882c309b400281610376137c63f8651185e012c14c8d710b6e01440eb8be08ca3195c65444df83764a441d180050b3e076463b84df18521f9c3d88c890d0619f46408c83218a467c06b8bf489bf07640dd804b053235c42db805103da2f520ddc6eb0bca43820b0c5a504da001437686eb181e058436b85c50eee1b0c36284bf09be0ac416687a100ca06ec2e986510f8e08943bf47a198ee30a461b87e700c645623bbc5a5181e179464485dd0bca1694948800504da303c0b086d703760ac436384bf0f42174a0ddc5a52522303c3bb81ba8f431e843df47778f421dda0ddc0650b4a171460780050fe606ea3d0cff70f411fce6a8840b0d3a33da36bcca9185e195e3f387b10cae416c3f985c10bca177463f8ce100ca174c72f84bf0dae1b1a3f9c6eb0d861b1425f82cd0ba631fa0b0c26d00960a640b08d710b6e0c1416680511aa24aa45f045a5881209b41d185a519b51b5e15886470375169666986eb0a4e14ac0ec881518f9102613683a30dae16943f98cd30812105a3f9c5a50dae09b4948840b0fe609345f047f38dae33c4136881103da012c2cd8005187631043f992930f7d30ee025857d17064aa22d2c6d7187609b48938c3d0b4a09b462b9057252214ac89f804b097544fe2be8b830d9e2f9c0ef8c848b4b09b462b90572522173c1c1852b19c62f842d28691227e1ec425d804b0afa16dc5c18cdf18fe066c392860119c219f4609513f8b4a001486a4c57800a149c1908d3318a2149c19080051a664a4462b512784da32dc66946d784da1b5c92e8cd29cdf431460046d78dae09b49508ce699f7001429383212356102c82b92a48daf33c461d826d0dae33ec2d080050d0619f464a91ab192e431406d8bf699e309b461ec3eb195130ee61e8e6f18761b3c6078cf0987730ec61e440986fe102282bc0410816428a737c26d19f6339a6a8cbeb03be322267dc6af18264a4493847a199f632cc94c8c308097012c3d04cf1a522335a65bc6cf187f303466b4c3d84da334c6078ce698771abc94292709827339c3678cfa981f1ba489344098d9e335a136c26d081214ac25a8c0d854647125fdc1d7191109b618d826d01ae05e234ec6470c7e2e7a136c5270b62063c1908005226a0c9c1248c55181e08b422b8af681cf3594028c327063639ba002c3c100a2039c002826d044649e434e8745005649ea52bc6ed0dd21a0431747458e8a0f3c1e48ca28e8b2f741e18bd88d3b039c1e0826d04460144002927917b632841ed8cb50056330a136c00507820c9c18d826d0f2e0ae66e285fa84db0014073805106360c8493c80a504da0ae41bd802b8ad600aa15cc6e919861a1438c426d800a0294073805124f209b4242878884db039c00280a5005649ea0c7c5d51aa100ae374802a814b14b4225911f089100ae3428716800b063c07380510782452c5f08cb90f2e1d9c11183d3079e080413c842724fa331c52b84af180230bc01580a5000a1d643a2418f80a2039c13683c1031e088a136d27f17b60f1c5ec418f817a0c6c0bb811d2439041682b8bdd07aa32d2073c051064e0c6c02080e723f606b43b381b30b6e041465c8e6f24d904160738767008247ec028810501b61d82082d26d0209039e073806700a22c1c034806b003a0f0437683270dd60c84192819f04863034936818f196a306463c8c3d197208a42d882e90b320b7c66085d5057a499465e418f81ce01445838c0d24da01a40358067003a0f0437686eb0a56067c0828d650b6216645fd826d0afa49b419083270486149c0c783c1064a14ac16a869d078632a461d82e90baa13c415c4c0d960e039c02883c10f2e496c1118bfb86420c9c033806b048601a418d80811b8a19545fd8cb5183231e465e845518252fee1908327048619545fd8a4b186e30fc6068c4308a6304e33382291615292e1908327048619545258c7b1826320c2298667045a2c2a525c5270caa0c840c78a4b18363084333822b08a22c2a525c6550a4e0c84192852b045232bc6708ccb0bae114c16f84f1149532be114845713a12fee1e6928c97a30ff43cb4b0781b642ea576c321064a0b7c293818f05722bae61b81d518710ae615c8c1303aa305215ccaeb18ea321c64184cd057208b45764aeb960e075464b40e780820f0404780e70b062b9e0d891430365171e34085f6846332e4082cca90786331a073c3c10082023c193852d06360c9407384db020a08c42e38766820b0f04028852d064e039c26d810521b2204618d81768d3b323c0ea8c7a89b7036c06c809c81cf01041e0808f00a20c9c18d8321064a14ac0cf802701ce1aec11880db01b21d8413c869d01ee056409691e12396088490b83a109b632440ea8c7c89b7136c63c8bfb18323284616819b00ba0e0489f44db878a31dc0ea8c8a84630f0402883270a5a0c6c0828797044602e46e2844d0bf6181c11884db196a0f4466344db87c60f2c65c4231996e334c1e691f6820b04141188cb707863312118c3d7078a32d2082cca11946) (ReplayFast.packedGroup 6 0x75c0ea8bdd191e0dfc40284ba800f00543a780010246001c193831b0a5608840638c8f100a1dda063c01d064e0c840f481d517ba31ec06a82492185001e0008123000e19e466840078dda41e2000c3ab0246029400286ed0dd6067c00380c70b6217542cc80150e9e0a5432783270636196c33c8221076a10a40008c2702be2fec06a8bea876b19e467742958dda1ba4339862e818f0eac063842908560a5466f911f18010a5600383ab018e10a42158295076a447c33a8c0a876b0eac06384290b4a07ac0ec8c95190240cc1bf80290d9e33aa14ac123014a182466f8475047d031e00383ab024602941d18005018e182414a8cdf047e02fc3368b97082a03543288c00852b048c05280c70c12001c1d18005064e0c6c11f8475013e088414a80411fae06c214ac5a5082a19a45cb423f8dda0c9c190864f0caa178412140c7800e001432d823f018e447c60083b508ea2fb2063c23f0cb6001c1d5800508fa337c6008001183a057c63f81d701aa2f82000c5a300be114c23b82950fae1f5400187b91fee416c3a48001018e15e4127861a88fb001c11f865b000a11d41da857703da07ac5e78c1520660dfc61286cf184511d60af847503b207b406a8bd488eb07645fa43b588a611d43d042f78bc2196211fc3b50756196c2e28035013e001c09180050d1e19440f682dd03d607643da87430fb211dc23e85550d961b5c0af85e1047e30548cc804105ee1d8236bd011190119463758cdf183a168c36b815f0f6231fc82d85d3097e1acc6fc8ce4876b001c33a8123014a16dc00383b51912075c64481d917c200140ec81d519260dfc0258ce3182630bc3288ce48b8b017c22983988aef47bc60e43b58dd6057c877896508a6309a003c3ab0246029437686e9033e15dc2e2865b0ef633a488f85b70c6e3014100842b000e114c610877f17ca1f1467081eb03b2325c641837f20660ed23e2c67f19ed1dfe1d186eb0a4e14ac0f681e903ae338464b8c83088a176c8be84f11886188467a84cd12d11dee2bb83ab000a168c214877b17ca016401790f520b91dee1d584290c0e17142bb8123014a1a2432d80050dda0c9c375831b033e16c46b287f308a61dec61045c58aee0e8c09183ab014a001437686eb0a4e14ac0cf860919d210a42e28ce10b6219b44b88b970b32175c2ed8cf51906075c3598be5223a2eca2e2c3ab0aee048c052860919d210a41d180050bd219a45d78b9708a6105461080410b8a15f40d8832706361dee06a82208b8b17a409183a3000a02945cb84150a4e14ac0f581d9192e320c5c1903309e2310c67a84cd176515de09183ab014a11442bb85c50f8a182466f8663175e048c05283ab074615dc22885c5000a1f143048cdf0cc62e7c20a842b18061dec2be832706421dfc03581c701aa09223bdc3ab0856048c0528609180614ac0f58c9500961dde69584ba8c131bb437492108b8b048c05283ab074615dc22880050dda1bac374852b033e196c2e2911f0b6e18dc100877b0c1218844a98965082a10ac0f58bf700960dfc25d46098756114488f8123014a1bb437485b70c6e08043bd858b0c1210ac0f581ed03b22fdc5e68bf506fe179460386cf181118261d58451223e048c05286ed0dd216dc31b82010ef616840028b930eee41747fb86088ef7001c60047778b6e447c01c803517de1ddc02581eb17ed182622880050fae11da2e2c123014a0eac344857788a2172c00286ed064e1bac190819f0b6218242cc907512ca10a421587c70cb6171440881c7044a09242bb83a7097e1acc3bd80288aef1efc3e08ff71a7e19242bb84290856300c00290d501aa2f8a408c32706423204122822b11dd1f1e333897e8c1316c422886ed0dd2176c304862f0f8a1dfe1938321048a1dfa3e2c4290cbe2eba3bfcc810cce08ac58546098bb616c400286ed064e1bac190819f0cb617c43f9842908561714640824504562bda2e2d11f0b890eae09180a50dda1ba43bf8ca90b620eac655862f0cfe32ca1d5c77f1952048c65186ed0756196c32f907919590eae0918ca3182e32b42288c17195a172c09187c70efe32a42d88ca3014a001437686eb033e1fcc304842d102e2fe43e283ab00b2204260bc7c70c0e1dfc65485b10dda0c9c375831b033e17542cc8015036208840af8c7703ae204606a8bd88c131dfc65485b10246029400286ed0dd6067c3f986090b8217542ed8cad18ee180486e46098dda1bac374859920ea26144bf8609196619e465685cb0c92089411590c318ed1fce5d78b9312ca17c42cc47c78efe32a40918ca3000a305c22987f30f8e1f023f9c05f0dd60eac1d485c10b9e12fc3618cb08f8f1bb469f9167195a1754327867919651dfe0f581ed03b2322c5ec8c7700d63a843bf47a180be114c88a477f87d632c23bbc6ed0dd61ba40cf911f0b6e30042cc85f10c5d1bee66f90470051195e37686e90cae18ba36bc0352501195e33f8cd08b8b19fc60544098db610222d2c1ed17c5048e09184f3181a048c279852b096910263708c9884db01ac16580d902c3472c8bb412382c2048c13684090dba3242204c26d0246058420481612541167e18d83212539102636e8c9e84db09b40b0840889bf14ac25d412382c209b4091840999f6334a091c1230b4216742cf8ca719561bec6594123987e058426f82a30b8a))) (q (q (ReplayFast.packedGroup 6 0x8fc08b82a1011e019c0358dc514962baa11fc31b0a4e0c9429582a9095a08fc2eb85fb09ce18b437d8c950db2335211fcc9319a6048e0ea8c7f0bca1b6467240c78002088c01780a50b7a1e5c027832706360c84295837f009612e40b1808f00ce01ac6e28243047e17ec63f8cb9183a32bc67040a580020e441f7865c805f000401780a5018e190c000925b1972176c0eb8c7881cf0b2c80d402f800216f405286ed07121bac017906f24b6176c063807d19be338488f82631801031e0f680a588be01f45f1911f01c900be000925b0b7a029401791250cce2f842ea8be4805f02943378667005e0004091925a814b0014000925b014a031c07381238baa4aa2073c07d03ae3204641911f04c62fd2063c32706422f545f085d5048a2f94228822b15ee17c458540a583da4ab203ec0010f2e181c193831b0442000405a879680f30dfc00340518f2e02e4111402f83ae320a003c04b097100060cf8001018e49342cd80790bce02948ff805100fa001c22f8005024632a4017842920ba1eec39e90af077e106c26e8c4100aa01fa063c051000247fc0f692a8814b00048ff838b00a2001c22f80a50dd6067c0f681d719be31fc30480c70bce1882000c00101ce32e4091c1ed00a1039e0288001194200bc003845f014a00140cf85b1024632ec2d1842920ba1ed440580e704020a5465e82af0cb620d214ac65f21d5039e0008ca1000e048c65d842900a200bc00285a320ba1ec42d883810dda1bac0cf8d6b0e9e00542cc85db077a31e465f81db05363232028c00708be029400080050dda0c9c375831b033e01442d891ff19422f6c6b280e7024632ec1108429055e32f43f980d505290abe37686eb0baa16644b886791985048e00091ff000e117c05286090cfe330a073c00100a247fc003845f014a196c336860919750146000805117b6000465c812301cd0a5622a8c188247000465c812303d63232091c00108e9039e0ec8c7880a3067c02880e702462f8c2db924d2559048e000819f052a048c1c5800708be0294375819f181a0abc36d86d519d633e430480c70bc61882157c38b0dda14b4293819f19aa335c2db86cf0d32336a091c041000e117c05280050a4e0c8419283f921560b3409190a31a661d5c2158c33169e312415e8c5882470104002852706420fe48518d3318a6447c5f840e780a20e2c003845f014a001437683270dd60c84295819f19be32a45f0911f0b6e30049268599085631fc2ef8ce1048a08ac57a83f903aa324c94884b480a30e2c00286ed0dd614ac0cf805101ce048c67085df0b3216ec25a852706420fe46a9913518a1048e0208321064a048c3ab82af059b01b41fc90ab011e428c0b182d8855f067c09192632499048e1c586ed0dd6067c09185df0b3216ec0ec8c85055e1b6c63e42af80da14ac1fc90d9097509360b1808e8247076464140e780a20e2c37686eb033e2f845f285df0b3216ec5f386cf0db62fa494d8bde80a3001c0288bd908522f8432f863b0c0e117c052832706420fac3448b03055e09148d580731d424a441268be880a3001c32f863b0c0e117c052800500a216743448123085243145cb83f9055e03540738bff0b761b6c60342af8c760c9c19082490bfe2c0c11685768247197c31d83270642048c06a82490bfe076463b41238c0e0c9c18d822117f210b41078aca81cf00040cf8123008206c410085270716067c376852d0d321674036800708520abc406902905ba412c60480390daa32dc5f783f921b10146003865f0c0e32a4214863b000e117c05280050a561a245cb83f924b20014003845f014a2e5c31d8321033e49348b58c7f1fc208ac58140078002001400383ab0c0e014416680e7197232a45f085a301b639bc1f840e7a3fe039c5ed42cd80a2001c1d58001000a0b346508cb90702168c2d883b5100a4a446168cbf0fce1ec41de8cc30d0a17d21dec5c10baa175c2ed8cbd198231e4300869103361c921dac00103d23232166c00700a247fc03e91ab03ae0b3463f405180a2001c0f68001077a11dc5ed8c8d076a49a223bc6ed08ed0ef637683bd08ef0fc45f285df0c9e19f45f543f1800a149c19083f521ae036489a8c54877b4a440008bdb197e4a5c1dac0050a4e0c8482b840b1a663132028c0070756181c1da83f1008201b41fa80d900a231941de81b087e311dc0f68bd8859b149c29585e70eae01e468282cd20320efc1f884ea88ef001c1da83ab0b3a0014862847703da2f346958be70d9e2fa40ec8ff517a911de2f491aa87d7089411585ff17a90ed600081eb03b207b46468c7908ea2f6a1d5c001075632ec1da8cb907d62f6c0f581d9191a31e423ad03306fe4a521f5c3b503da32e21dac5b714ae1a048818bdb03ae31e424187028757067c1c591ff075632a466f85b7249a31fc0eb8be1008201b41fa92a703650eae0cf83ab249a16dc85783f50b490eae0028527064207640f68bd507ea036492f4295995616dc091c3eb2511001e0008cb523fe331c0038001196a47fc663838b0dda14b4293819f0b761a649489274818f1bb4374923a800f333436786db199e4a6c66240018002048c0038cc7018e33340f681eb03b22f746478c7b2066418a063c1ed03d62f741bf8c8e800f048c00080a50b62195c2d8800102461bb4375852b033e001c2cc85db18f6) (ReplayFast.packedGroup 6 0xb4c01b431d871a0e3c2b4852e85730b741c58e3305720f141408e4485bb09fc1c583891896389470b83cb053e386a169c3c1059b162c2c185f885730e2c1c48e25078638ca131c26307160e2415c42c987c246c215cc2b91a360f2c68e42b987ae0f14692426387be098a15bc6850bed0abe7cb810085030a04627829f1c7d0aae2c58583071217d486042a9811a104a13fc2a904fe0e242b48c4b1f6d0aa61c48e188543162c2ca86c2853f159c7db429b88c60234436429590da118c438429185222594238897e8523118c2358970850315ac2b28c5b1f6d09fe1c48e2484c70e2c1c483e507a63c6a10ac2c91d09064e2be85870c65048e03587b281ff0cf45ae40c78d5637ba062c3370c1e14cc37b40a9867a457a04bc689043e2b1201bc2631c8238d41e68e288047008c6de84c51c61008e26184c11b7d0036046806b01aa044c0068023006e05646d2824b012e048c6fd805106fe12f204bc0db001a008c01b903302b20234857806b01aa3694125905309da025c71586d51c61025e035809700d636941258dbf229e357a04bcda50496130436a91211ab900de011811300d6035401e8169006e06841dc90ad012e070c1b691ca806f0234011811302d20b4c006824b006d02468a384b6806f00dc0488fdd1c2102460f585fc806f39040f58e0e8047044c04680d5007a0242006c113011a035401e80db0046003401b809182b6029c0c9403780d600f40548159215e0a54150803703ca3cf201bc29b03ca018c1c181991b6236447ab803701d20f1426181251e4e1d743af84e1205a1c9c69f8f5d223202448b38f611ebe12a444c40a9850205a2006c023011a00f406d800d2146056485780c6801b008c0cc8113011a035401e82150152058c2818193104a02441488383001a03fc031827f02fe38440628d9e84ff06646bf8d55018b09fc01b80e9105d0036062800d01ff07846eb40c583c236b2006c0630706066401b80e90e561c9c006909f0eba1d6409280ff074a09fc0628d7e8523078477c40a9842a008c089808d01aa036c0b49033215e0a5415482911e8a02a41eb84e11e3d0a461e58d931b6637ac7b7805f08a603a426685cf024a429c1d740a989da01ac06a8da5034200f406d8f4d1e8a378c7a7866d041a13145208a83015202c4344849d113108560f28022832701ac0d08027093a1aec44c831d064609c412481c28047044c046806b0342035401e80db0046085415783cd07b201440c982b70b7612f40b18503104a07ac77342158046044c046803d01b6002c10a90a302b20a061698f06842b0234028806b034200f406d82b70b7612f40b18503104a08541e38ee90dba3caa10acef50dba3d02011c113011a01ac0d080d5007a036c0118e37001636c46c880511e4e00e410a815b02c60adc6f48f030afa16ec0749199038e3d8415882250502210c3aa42159e4e331c7ab84bd078a16ec79e85e70fd5008e04680d501b60abc01180510327056401e808d214601ac88f80050226068406d84bd03260a442dd829f0d56471c3f580a9042a02c42f085e7230204b434481c31f4a3992011c11300d6068401e82b70b7a16ec25e816300d600f40d082b70afa071c2de811300460aaa15bc1b10366491405842ab80d6068406a82ab03ee02c4124849d24650aae035803d036242542be898d16c24662011c03d000a01ac2f087eb0afe16048cc81c706d2044c0b485030342008c05890950d860aaa157c0190a0642bc41642a985420aa415783e31bc605fc6c542af9bc205fc6c442a987960f346cd42a1853605fc6c88d8f07a2361a14dcde91bbe0f446f342958246098e1318e3707a2389a131c3e3079638aa11fc37d06f20cfc38b40c7847e0794063423f83ca078411f83cb1df108fe0f08f02835b0794628412383ca3902052c06b1b26048c047803f10060292091cd4d1c823e1c04381231cc606b475581e11e1605640198dea82470c640fb8173243a057475580c783c23c2a052c06b1a9a364c7208041007e3aac0b981e100660c647858deb0596472a03cc60320fe18ba017c5ed0bde2ea2003c625000b00bc0028007198a000492d8767014a323c14d8ccd0db61b4403c40a58db21b8403ccccf0bae331a003c0010b7a1e5c193831b014a00041ff84010ece001c14d91aa800f00bc00085bd0a56001c0178001018e0ffc03c92a3192501e600080c707fe00bc091802f00f1048e36e840919ad01e603c8ce2818f000418d85bd0f2e0c9c052d12324cd01e636f8cd2805f00bc000876706360c94927402f800a000492d8767053600bc2f2807920ca2f4400040798002496c01785db000a1e5c1fe8cc6805f00140008797064e0c6c1fe802f198e100c15c8222805f00bc00280010f2e0ff4667876705361b3c666402f8002496c2eb80050f2e0ff463d81d9198d001600087670f2e013c18d832508be00bc0028405095a12bc11182a902c6023c03380b901c10016002800124b601e405285e500f90296002807924ae00149128079805e00042de852b00f101f60ec81eb18e90016017807d00021d9c3cb8005080e337c10c802f00020014203840519a6496c0918c92800b00bc052807d0002496c3b38797009e001419083250446031c11f8cbb1972323431685d50bae176c65e8cc105ae31e433382b716ad08fe22f83270636)) (q (ReplayFast.packedGroup 6 0xdea1f7cfb319d90fae1a586ac875f0d541d743bf869605ea1ded039132640bc4b68535163224fc4c984f30b22162c2c1838b0b2a0e2448886ad05e21a847f488390e621b9c2f483bd02c617bc2f6895b1316123c20a43bd8bd20e2c1c48efd1de23c5c1e3872112b6123c0468414876b3ec4306883b0f9a10d21d7c32d240a481a18ece6903ae3422169c6e91f6d0aa681f855a82af0e2c1c4848f055100060008157091615cc0ab838b0712000424584130e2a0234155c8651aee096c42b41578066055c24880018002098e2c585830be90496092845708a235e2092ced908a635ea052c00518d6079466f4001824a02941c58389000212342084001806624ac4af8001049633cc12c88e8824b00cc131800109220492131c38b0712122c20840a5814a098c1be427f84fe25c430b88da84ff183430788c684c70294131827f06f20c8418e427f86360c72131c03307160e2413140a580660e2c1c480a504c710440abc001024b41ec12540a5891a00cc2c58583003a005405282fd05f606cc8678e090496169c0ab83aa814b21a4019c27f00660f042c58583014a0ef409240a5814a098c1e2838907a20aac13f8ca9063a0ed215bc87909ea21d213fc0a504fe13ec43c427fa00200ce01980a5056e0aac248803304c609fc2b7838d071e14bc15cc6e90e3109fe2a6827f1275098e169826307120e2c78f8ca10b16160c00e801503ca3a0c3f581d91d9d098e13183c1003a0054047838b014a0f7465c858b0b06007400a82b91df207840ea8e910fd63b4a15cc26302ba0eaa15bc4fb127d0aae052838b05a60aac1e283dd07ae3cf2092d03d0be500ce05283bf00660b4c1554033814a0fac1e883bf075e0f042c58583071200cc15b83711c3900ce1d780a50782162c2c18033056e0ae2019c015003a098c1e080db01b202941f583d1077e160c1c483bd14a21ecc70e8d831a8a376c6d7805f0126130c0bf80e9006600c40928e890eba06c43a090a887d70efc13183c10b060e2c00e801507120fc404780db01b20fbc6a18e171b023b9c5288dd900660fac74143ef87160e241f743f1877e0f0405282cd05550fbe1b88e16877f02941e283dd07de0dc41df43ef87160b4c71543bf814a0f5c1ee83c50782162c2c1838b077e17e479e43bf814a0f741e283af07160efc1f783bd1c550fbe13180db01b202941ee83c5075e0f041c583bf077a362c1c58d490b06007400a808f14a2378c0198e9107d73e1c0d943bf87ba0f141e0858b0b060e2c15b8ef8875f02941da83af077b0f04131801d0f66162c1c490a109790ed61c483bc875f0ebc1b883b4877b0ef41e283d11e6d0ef61c583891e460f747a843b5814a0e2c7198389078a38921d7c38b07123b2a1d5c389071e12da15cc38905720f141e88eec85730e2c1c48ef907ba3b9a155c38b07120aac78f83e31e350aae1e883cb1e4d0a061b6908e814b0054052801d0b06098c1e08ae7011d02961e0858b0b060e2c05282810bf23d12140c38b014a079474740a58782162c2c185f904c600741e083890502036406d858b05563aac0e68edb014a071a155c3c703ca3a1a140c2811e4a0f1c7ab4281879a0f0c797426387120e2c140829f0782162c2c185f307120e2c1408263053e1a14691429fa47a0f4c1f483df1e3d0a061318281053e1a1415c838b07120aac16ec3c507a2348213fc3a51269098e131827e85730e2c1c4923e85030e241c583c10b16160c14092410be634c2140c5830b160f041c582b9078a0a0215cc5830b160f041c48d1f0716346c1e885f31a410aae68d82a187ba34a214fc38b0712348a140c3dd0be634a213fc38b071209fc68f8d27078634b213fc38b071209fc1e783db1e3909fe1c583891e4a0f2479d403786da0632000c2dd000200dc28582dd000200dc2b6854d055500de01b85910b16257c140827f0c9e254c31e8e3a8503257c2c8858b0716193c4a9863d1c5d09fe01b895f071a0e3c13f82b90a5d09fe2a7828080030b7413f85731c7e0e2c7198001006e0e341c7852f0a9e142c140c9531126114c2288bbe84ff000416e803707160e341c4838f0e2a09fc140852f0a9a256415086b31c4638f41d78e3084ff0b74000827f053e0e2c1c48413082235dc6b2427f853e1c5432d80370aaa0e2c1c4827f0502104433f86791c7638847258e0100764442140c29f006e0e2c1c6838f125641ec1aa852f112614dc2a68fa912b20a8442586b30ed6390c9008e3084ff0a7c01b838b071209fc7138e171bee0a0422a8e29075645e471586d520f6336444943ab8b52196c33f8e2d041a10a43a886011fe50a0632d855512a645141d5427f871a0e241c7828104fe1144297854d054225ec3598e22850300dc1c6838f075e0a0471a800b076a254c83d84570a5e224c2a68cd9098225621dac5a907160e2420984110cfe38e4862820d1a720ed422b80d51ab50ed605a88ca875f0e341c4845112a60eac3038429089225921d5c38b071a0e241c7852f0ace153420882a112f619fc359802880030b7401b838b0712149c0008c5b189a311c62783ab18aa114431c8952875719e40d642dd8922123401b85910b16257c16e831d12a6193c8da42dd891a00dc4af82b992a616442c5864f0c7a315201bc2dd006e0e2c62683c705a6314201bc2b9071a0e3c18e902b0716) (ReplayFast.packedGroup 6 0x16442c1801d0c66060c1318f5d071610541488f67046a098c19f838907161044258817685231b743678f05005240cc0ec8ed684c700741314235803a08d40008716846b16442c1801d0c66060c23d85910b0618cc38042158b46431200ec47d067a09dc23b801d081e47b200ec183002a160c0d8800b02ae162c00e80e31a1e071c8679077046a08520c1c18300020eac287829484ef00942c885830d1a1a243888636830700041d5818308fa0a420c1c5910b0618dc1c4838b082610446b2800107560094148829b03060adc23188c704ee11441068e8e84ef08347574183804a162c1c5801d1ee63d1c7568451119606a40e6890722163b720abc1570dd211dc8f641578306055c06b8fee82af1ba413b85910b0618dc0c18005071a055c0158409056e10b422b8c1103ca3072216c005004a31b40f28ce0881300941938321049233a460f8457045a23ba1c6c38b19760e2c0028c631832009465e832706420924106822d116109de0c1831b06421224607837a83071ba42c8858307120e340c18449085a18c20c1c0010756060c2c886e90b0618dc13b82b70812231c254820d000a149c012838b071a0e3c6368451225912a6002820d00151026002802507160e24231800b1996328c65a8457085e306c169cbfd01aa078c5ee42b7930a259430b88ca84ef0094344800518d633242f9840f03c62f8a0c1c5910dd2160c31b85c504fe3322000c0250b22160c1c5800103061c5438985670ad609dc31890b504fe3edc65d8ce9199211443e34277867600040c185670e261c542c8858304ee02f431742779f6e0c9c2fe4241879a0f9c68d423986c640720c1c1831f4e35dc2c885830c663ef413f858b0b2a3ff419083631f6e153436686090051060e00080250b22160c23e81571f6e15946bb84090c6e1a2a025cfd11ef5009602581830c7621447d488451f3e08e40c18025075646ec2488d770812215c7bd886c847300941d58001237608e41a5870f02ee12c437f42399102060e01283ab0a1a00020abc32106360dea025c025075616442c58cf30cb100ce72c81d71a05009611c81570cae15548dd863b0482130c012865f00660db432e82770aa21b5c15b88688067178c923901706c2223a012c5910b1619648dd86570482130c11c81570a7a19a431d858306ca03fc33c86750c4a00cc06980248067130c1c583890bce156c35d8032804b0cf483b83650a7a160c012801d030e44240a884a909fa35cc2ad804b0fea002c7cb87f10305090611c91bb08fa0904432427782ae14f432b863b0ab61fd42638f970aa2178c2fb4241a37611f416981570cae18ec29e83550e16212c3e7886d0a62491c2ad85e30aa212a2019c55f0ab6092c27980328473055c33486570c7616442c586590afe02fc0698239048216ec7d7858b0b0600542ca8e630366002c2d28fe5067a0bec13b86c50b820ca435a8cce8b7714f41aa870b10961dac2dd9247222614c444b45bb86aa0dbc2dd819116ca22722bfcfb5071241b42bf45a591fe06a445e457f8cae162c2c886590cd20384071857f011a055c29e85550aa602d416985a5189e3eda2d2c24b006613cc0b18fe50b4915fe00e836d215a04d40c391cb2252446a0abc6690cae16442c581570cb217cc06985690cae0a520c1c90d035223420abc6fb08c622740c186fb08da092c8dd863b1f5221147cf857f0a1e055a2bfc5e308fa35dc2bf88808df7060c32b85bb200221b20c1c657030617ce2f9896508da254a2f9c46308ce253a0c1c53d0cd2195c8dd85550c760e2c1c4829b0df63ea41b0884b20821dac29885f3030625942a984530a02104433c8f4a8df72274231889685370e2c1c484f30826055c14d88708daf13cc0ab84a88d7713cc208467389620a92334cb190cd1131e31d87f50fee3e5c3e8870b0e0a0c3c1aa8931127624d420f84c708b119a68dd86770cfa117c32b863b0ce61aec33488648d770cf48dd867d0b22162c5ae86588d333afc0ec8e6c8ce746ec33b867d1efa160c2ca86ad0cdf0e241c78113097519a643685310a7a0d5438586691efa2202334c85f066a21144258f9f0f9e1bd42ad869f09e647b232fc5910b16196201bc0d3006d1976069818c8caf10b48dd4651a43e3ea2321c0d3239510261c68389081116962d285330ab61fdc7cf85bb110e419c0c888bc88f73dac13fc27f132e2384308897684ef00942ca847b1f9609da312c347016a05cc10f804b1fc9186e6cb84b12071182635a891e8bfb001410e45f7a0823ea41aa888e8be73edc37484c28bcf1fd43fb8f971f3e3ea444345e5800a0c9c18d821c8bc727bc43245c5871a0e2422f84490521170647d81a9116d16ee4988191112d1696455819112910f561ea8d1c8b3b0e9422c457f9ef6215a21dc43b06e515e6231855e8aef123c2b4c08d01c513d62ad84dd961e1fda266c6291ef9130e299853112ed12a627b887488fb1c446cb869f1efa18ac81c80ff01f23fe41be85d1069a0d8c17091c1096200cc23e88c111d224744818893066607d4132816f0e4511f60ab830487570eac49f900110f111de2c1859516321ab223ac0050fd5115605a80e0877b02d47e143ab86de21e408983bd07550c3617886a106623fa472d883f061a45c2216c38d07121224204c0b7089510062328f6887fb02dc80943f18e2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4232073d26d04610036073800d09c242ea0ccc005035a311a006c00101ce066402180610a5a0ba40da8123011e058c006844d05a506d603080e7033203d40da42e980c2039c0cc81b500d603d60f280f485af2224127888285a714ac8a341b58086001429685270a56002c63482d3225a06d41f18c67253612b463886cf18dd06d60028527064206d2169c0050016149c19083cd036b29446998c46833301840cc81b503ca06660028c6903da2f4a0a9c4a91991052e0028153029631aa0a9c20d0416300a073c061000a054c63480e7033206d60f18be083330c9c18d8005043631a40cc80f5839a31fa073c06102a632a466380f501ce0f0c1ed8cb917c201b418d86e92032488c86640e780c200140a98c690a4e0c840e68c7f18a2092c89a8d33006e039a0a9c005036a03d40a982bd07b20014193852d0636149c19086e903ca076462e82d3188e112c10d824b1a664334165917a85a700142938321188e035489a42bd83da00140f28bd2834f00140ec81e518b90666000803d064a14ac0d0812300d6294407b80b082a700140f28c6081eb018400280f518c2079465440f58a5a11240308005014a03d42df8153036a00040a9866b000a1bb4375842907b22e5c0f2894b0d1231bc2cc85dd0d9e31c20a9c001000a0c9c18d821d0dda1bac6348cc7041a10a43368abd1596230c1e18689251e166207ac061014a14b422480f50d3e0014193831b043a01841708527064231a4663820d085219b455e8acb07860f5c34486e7197218ec6a98827031a3e5c7d48a3c81eb14b42248005064e0c6c10e80f507b206d207ac001000a07940058429157a083c5f981ed03b22f4c62e806b007a003404740618002019400286ed064e14b4375831b0a4e0c8403081a10bb611142cc85fb21f642842d786790d0a087422480f502a634cc6258c53000a311c1068abd03c610a42178bdd01aa2ff20a9c0710332054c3a290af1941066600086eb0dda06842cc859b0376069c6648ccd199e1a446658005001606641c086010b921c9440387fb05a5069e1e183db00e2054c8578bda82a70c6c3d981a68297083c5f940f580c201942fd83270cf20c8412490c300d61a14071406180ca1bb419383210a5603d42ec814b00c21a1401581530eea12d20a5c5d91aa619e432940618bb214ac03090f1214212d2030d29b029617640028327063643c487d90a10bf208742cd829318da31746358c71186a3184637822b0b9a180403083810af50a4e2968449064a0c8416f81cd18f6321c6408c77041a10a435a8aaa81eb01940028327063603d40e98293005617ec32d86790cfe087415e82cf06420c940e68c7b190e320c6408451041a2afc1e186b518ee2ab414782de859f0014193831b043a0c8412283830dd231b40058c5d18d631c42e58451033608ac3008a91161a1924358861310010af600282bd18ba075c5e942bd839a078c5ea429380ca03d414981d2856f1a749418af6852714ac29384e7000a0c9c18d83210bf619e433f8685048a08741498c7b18fa321c64183cb08a213045cd4293852600140e6824f18ce002c63884c107962be2149c005039a319c6368c71098208ac54941d398f200140e68c6281eb0014293852b234a0e3c16784e901ea318c0e68c7881eb469416785d701ea00ac14981d3039a31ec1e18c7683a7001400583c318c103d60028527064234cc62381cd189101961c48ce700ca03d40028c730a56073464485db071501961c48ce7000a31cc03282930bb60eaa032c00103a6330c1c48ce705ae16bc1748cfd0b9e03d4618800518e61bb437585270a56337427384c1056e0e344aa87c30b3242742ed8c8903a201945f5804314a2311415e83ba856f33740e98cc3000a31cc15b83ab839a32221c7c6eb0bae1b0a1c6c5d3075a3224031844518890e2600281e518e5074e0028c73071a339c0e98388871b03d429585d9214212ec295829309710e2e85084ba871342bc64442d7993e00140f08c7285ab1bac190832505ae0b542eb928a859b0014375831b0dd20c9433991f0856f00040d086ed0dd60f441e28ce71966176c2d7859881eb001463980f503c2327a07ac00518e6078c0e68beb02463222078c0f1162a03d2059c04f0f2e1d343ed40ab800202ac05942ab800202bc805429b800216dc877429582023e646e4429185c21bca13fc4f7227909de06990ac80032c6400085830b2a3e2c1f5866e84c70db46dd42358aa200da000c001055506d60f2800a83632c6418440019aee00020abc0b5043500561548ec2800306c41c4838f000211dc25a400182ae3edc7d381b1002a00041d585372002117c279886d10ae419c44041b1802a3e9c19e85910b0611f431984e30362162c81c84b11fde036c2fa90e68363000423e8492830745740f081e5039a3b22012cfe909ee375200ec72f0ded00567d38001075600742f9801d0b16160c2fc85910b06005413b8632802b005400e802507160e2479f8f651e523d741e382770b6900560da80250c0e08d413181b10b060054148818284c71c443434235836a09dc13f41b5803a0b320d8c277004a3d7c13f86070b06005433088db041a060e00591e3036900762c18015030600740d8800a803b098c00e8183004a08d414a8f5f041a236c31e88ca852b08d400e8291841a19ac46d42358712) (ReplayFast.packedGroup 6 0x343226fce0302a5136e3159242898f06840d286af0d6a1acc48c893702760da416f44c3a48643ec07a44c19d8a1e9a254cdc30a1a12a2256c7a71f363e5c21f44a9a0aa41ea152c1170549128e299819107df0cc417883ef1fd111f67f8925288b7372c2b644478a661c1a21fd11323ae3ea21ddc5330ab90b960d081a306da116a16bc32d065e22ca101c3551f7e481a0a9c15304060d9416b82fd10b2093c42942d7833e054c18a8203034a0474152422b8a660652101c15306ca0d9c16b854b0406054c1b28363069a08ac45688e311ca0ccc13281a905ca0a1c3c68f971b9a2392115c15306c608ac0a9834d0776093c45943bb8a9637ca1bdc64701822852115c24f11690836116822b1af9080e34f815306ca0d8c1a6837b218e080c45988b5115a234c29e8df284070dec2cb815306c61634362869f1b2e0d9c1b183650d3e431c106871106ea080c491825311c9080e29e819f0d6a0eec1738c9b04050eee47182531225080e35a833305ce1e8c1018e7e841b228449088f1041a243a1bdc15307760dec7d3923686f70d9c1b1836506f51046251843e86f73e9c2cb858d0d8a0dec208861700521a8435a88f888231a84482437b922a229c49288f5041b0ccc0b7854b03ea1e8a0a9c3b10dd20c6c2968b1908fa12a41bd8717001a10441068447090225cc247815308c62602223c3b10dd20c6c1bd8593035a03d2106c3b1163216142cb86e90d5a11f418d837b09521c5c10686a1082214cc19b800d0a5a14ac0cf8447095a13046354447a46e1a0c223904c895b1a84006852d095a130630b8905090312048ba44ad8342073464044478342068c30392370cea1bdc2238245106612d44718f970a02468c484420d8dd2164c0cf8c6f041a33ac0d681e519c510462c285970dd21ab40cf890f082206a463744a987620034293847a88fb067c58c85850b2e0ec437486ad077631bc0d081cd1909069e0d0819f1912073463940f58342067c0d380f518d111ee246863888ef067c0d081830b1a16142fa431d8b0a165c35681a1033e0eec18e44099a16075c73640618b2616140d0819f03060184683431d88120c7222dc0d3048510b60d0819f085911360d0819f0d3110b675d81d91cd1104648786a1131d10260f181cd1a250fae0d081a520e50ee637483b8877722cc35088dc841f083c1058dfe87730d2c7e343b1867a3f1a1d6c6c305bd0a6e1b481f704920d1c194827104e602c414d43ab88ca116a1c7c555071e2cdc50e438f88d611c450b438d85ba346a1c5c12105ce1ae41ac87fe83033e740c041c18382091a1c4c36d01a6061a192cd77064a2d2c12d8ab0864b40044fc42f7867a05e417b8176864306348d7823085ef169c1699168853707dc14d42e983ee401414dc2431f860a6c10d42d98d420bc492a408b891a15ca042c08b010a009a16ac20f01450b4e04a804500010b3e0c682cd862a05e2159c54f069605dc0bc84212112062c04a8000833b07dc8a08fe0824f01cc80f40eb81d60acc0ce875d024d0af62278e8d00150ae62d585c6855f1a142fd42a78c0a0264212400180023562054c00101510a4e0008d6c851f000491c426d8002489a084c0010211050e0008142847b00041dc40c980020322118c00122bd07e6000862083a7000489841458002051208ac0010229070e000861c837700041d841998002187a0a5c0010d4904a6000900881630004058410580023b02073c001047902960008898812f00040fc407d800241ba032c0012091009e0008026805701040d9401d8e1e186c73540118a6614f400e400d801a004403e81c300d601940dd800d002200ac19083250252074c03585e9038e428c147803d012e03640cc4097864e0c6c002821b0bd214b4374844b219a02940a5866b012d01960dd8065001a0044015831b0642041494f85e9215e039c021806b06420c94047806b02b604a20e9c6ed05ed041600890af020a0194015856b001a167a0ddc1bb038700442f4800d235506ee032800d0056004418d8321254206ec1bc86cb000a33cc12581e5188d06ee2f490af01ce010c035831b06420de4365850d011d04a609482d9038506d61578832805700ac008800d036a1bac293852b102a49ba0dad0af00570044006807c80230034008800500562f5c0f08bd2805700140f181e918bd0046008800d00ca001418d8321064a0de401582a7059a06d2015c065001a004418d802b00d206ec86c817680570194006832106360de40da83210dd21bac03291f1001a0c6c1bc871b005608c402190f71f42143415c86791ac20e3c1938321048a023c0e9806715d908c6032800d00561ba437591f109bd00ae190831b06f20ae4257816105aa469440c867900560c9c002831b0cfe087432d81d305260b3a0ddc32106360de40dac5270dd21c6436586850ad906b62d5806082c301ac86c40618cfe18c2008c00d000a31a40f08c92801b0184006801102c22c1c5f04161800a078c6344011834e0194030800d057a000419281230a56004407b806b035a06ec0d086ed064e14b4293832101b2136c013808702c206d42ff84f1033249ac2b585128333149c1909135033106d612481bf1aad0586035832706420582008c06b064e0c84165815914a200443219176835b0004091806b03420c9c2968321064a14ac021826d09b6)) (q (ReplayFast.packedGroup 6 0xac6d0805302c60dfc04785f91caa019c2ea87e71abe2834728402b804608b4706400980123684402803c801300242ea8e51005a34043a58e31007600ac71e840d01b217ec6af86811d463cb4014402b80121754728802d1a021d2c718803b004638340018e2308a2397c3df8ff703d20ce2004c02d1a021d2c718802b04f23594100803b004638340018e230eb6103471e8053100a0dfc6d08e5500721f9c3d887b50f6e416c3a187591d4e357c06a8d3b0856028c00490b280a7384c01181d51c1900f670982a3012d00ee0168d010006388c1e0803b1c860f1440c8e308077008c706859500463834027802d1a020f040b180231c1a000c71185b1008215d41fb85f9011e36fc71885d500ce0f0c7288d5f1c7a204c86f8028805b1664011c0231a02000c711803b1b4200e401e8d5f00a600b43dd873d00fe078c1e483df1c0a38c488b8e42805b00b401180631a0100f601680231a02000c711803b1b4200e4038815f07e6394471883c900b201fc39c8ff70fce395401e802903c608547028d3b008e0aca01ec5ad005a176c886402d8046340471e802d1c26079c702803d00e234dc159403d8046038a016c0231a0211146df80550006388c1ed803b1b4200e403f87391fee1f9c72a802d1a7634ac13a402d80060e547114023807636842ed84411c0a008c69d802d1abe038420682b9005208440018e23085e00e486487470ee642840d58e54805b008c69d80031c46110470285a900d6176c01d8da102be39440168e3d081a0ae4014842f0ff62034814839a805b082c0018e230cce43f4059402381b603546af803d00d638f4016802301671e0471840239b7e016c0018e23088238142d485db23320ac4035803b1b420e8c1e180231c86103c12680b28047008c876402d88823814222802c8077176c0d08c59007612fc0c78d0102c201ac8cc803f1ac2390c8618369004603b40aa814d05a2009c073818d03f614941948171013907a6214842b0052447c69d403b83d22014702803b03c63404206812280c7018c3428e5680c7000c7118789200e390c8688e54807707a44028e050076430c03583a6807738f40018e2303d22014702803b088a36fc2ed818f1a02048c0ae83c107f638c403182d51abe114c1d487bf1fee1d4427780291caa43ec14e80ff06110b560018e2302be03547288d3b0cce11441cc418f83d220140c7428b817e038a0f4c0b31a0207a470942758d363812059c44104e900b60f08e12800702cc680802d1c92000c87b8e0c8007000c0168e49039a3814116c8050b2902ce001802d1c9212bc0f18e05100a390c70984b3012f1b7c72a404f839a3812016c003095e000c2598e55000f1b6c7214003800639240598e05009e025c0038d5f00ce00b4202822383d611ca016c0031c92025c72180b31c0a00b41bf8222805b00b472442238db6395204bc0971a01075e0af8e508167000c1c9400780063924003805183ca3812003c5bd009e02fc0018e49012e34040eb806b000e11d471885e100be394422b8665045a01441e0911521e61f0469d8d3f223e459c01440518446014407083a1091202cc58541d7800639240ec8e0c812f000c018c1ed1c9100b62c88e428007000c718912b1a021df42cc4003812e357c6d080031c7a20dc1ff8d3b006200b46a082231a02063e0f18e04805b20dc69d809307fe16bc213844300520b5439f880f031e459c7284003812e357c02f85af1b42114c00185d50bf20e8c1e0840708063404721802d03ae383403f873720b60ea40118075088a0ee413ace1303c23812001c0971abe39442cd83c1080e09d468080030515166e04b845f0b3616bc3b8459b9c1a073470280e301c2101c0284097812e019c03885991a0111ce1268e12812f11cc70280971a020ee42ccc1d71c19025e1dc8e0d009e35942038d4100560d042ca8a51248a17ec04b8dc48b2b07547094473839a383487b83a783c634021c9c1e51c9109fe21486630b860f642d0839308a218043d887b520b6203c40587d9074e192430c847306be14cc13f45918dc2384a2c5c61723bd160e29986a110563fa2227c34b09c50b361668186853701043a9407d86d242f40fb8243037a01f414d42e98ece113a03ec36903ee090c80286eb0dda179403e86271fad02c61b481f7048606f4374834905d247f405842e986921ba41b481f7206a0ba22bfc7070da249222bdc629091241c20e2c543038915968a18e6289ab14f4771439b80720e6a16ec3d305b90b261ec82c88773001441842b3800a1fe2141c3b9056505862078160818f0d1406341ab850606aa18fc54b09a9032618f80c8888300143b742a788820a9a015c5b100550fd61fa90d6858f0da4163452d86661a52064c327019114ae2b084f19d7a1fd221dc43b0ab90fae1f584db8692136a23bc0b910990fae0d181a508ee0c72106c20d1b3208a4772431d8dd2484a0acc15905af068c0cf8157868e055a0acc1531172098412a88d7115a054c45c82e510a60b5c1aa88830b1a06842cb81a505ea12b40c888d309223ebc81388b3119a1b0c73388470f320e2c45a836905be0fac1dc8159063912b62568cec85af48b482882d689d3455488944df8bea11360d0844d039a07947704477862a137c2c9858508ee380c9118633237e3e2c18440338342067c01981cd03c6) (ReplayFast.packedGroup 6 0xe1c1c186b31cce150c6b741d78c1a3a547d841d38202151c1bb419d83a6006c0eb80f511521c4c0ce41d78036074c1c0838503ae35dc7f78fa7110a027c44a853503cf3dec30b81db90761f3421c41d781ea074e00d888d03871234045c54f0c71006e0e1808b003640ec4b141c3803612340e1863d1d620e141c1854b10921ccc22e80bf011615a40e8d03b10d5070e00d819d0e1e022c81d896e8117142c045801b0e1e070c0d881cf9f1a21f20e1cf8d10dd06c62a58383070a06c20d9c1a723d106c62328eb1034f18f43e941a38e1e15ca0d0cf8d10c505661988cec8037069c285801b0342122c2b9871510c6142c089854b02de15b40d185231d724754422892f0a6a05620d0c1a70036142c0d080bd201e149423f8b19073a45d47c7845a834305bc1c383850a9606c44978943034224ca0d8c16f1fde13f46bb809f0362044c43541b187020e1c1c285350f3e1f2441984391ef6183446c41a18a6a06820d6d00110d5006e00d819d8a16022a00dc54b06de069c0ce87190916142c0d58535000e15b429181b1035a181c82f88331f2e3ae400d8872835b149424581ad0365006e00d8966835b149424583530a160e1c1c18481035a1acc7338113108e1f8c26b811f037702340b341b3a2ea21aa0d8c69f212e473c43541ab82de0e1c1c2879f0e5a20cc42287070da245320d3c87f130611ec2a689890a161234046828b06c23ae4424873310961dac2a48383070a11740c28647023e23dc0b380e3034b0334068803283430d841bb8fd4833b06840ce819f131106860ce81a1034a142c0d385370a9240342b688c90916097c4be41a7891a069c0d58535003606b674e8966835712340b78387070a1e2c41e8fe91d3a3ebc48541a7834a12341b7850b2121069624681a3a0023a7449c41a1833a21cc0cfc54d08f5063e19887070da633b2042c18f010900ee396803a833b15141c3838303331acc267818f8fc6211c75c403b8fc200ea0b8c5511c99028613580a10559058e7888d3503b63b820b0c1f7062e09c410e8fc3008e00820afcf9b1f2e13a20acc385070e1cb2042c5170a2a00ee35984ce80370e74287811322de006c8ab849d093600ec05680850be2106a0aac64715b9054e1a383bc829b0bac17389dc82970cc47dd870680e701cc410409d81da36ac04e41458a9e025c0c541438a662cb4761412986aa0cc47a1853306e61b6436f8ad7249103c6078852e8247380c81d81931ef9045e0698246816318f45a84013802602c208ac01305a5021600980848213004c19040f580260bda076c013055502ae00980aa8003004c00040a9802602a2073c013052502ce009828e8147004c08440978026050a03fc013047901c6009823080db004c0fc40658026074a030c01302890156009811480a3004c0e1403d802606ea01dc013033100e6009814a8067004c094402780260192010c0270027004c019806d0361004e0d0819f030600cc009858d0b0a17d4010867f0cf247440ce836510a6096c430402182b200841008152806700e417a81a1033e00f40c1858d0b0a440401940398342067c01e81830026164c2c2803900a2054c01d924301720fac33f862e80a3015401c819f007a069415240398342067c01e81830026164c2c68585062a0c6c1d8807106820d1445c81ad0bea17e4046806100a200e2038c31506360ec402ac8fd0342067c01e81830b1a16142fc808d05e600ca028c1170a1e006a010c02100a2239a01ecfaf007901461278158807b068403680130042056412e8941049e239c03880f505ca222c2a5805111fa06a42c685850346165c0d28301098e0da43848fc7048a090c4258675017e1dac18f811f05be1b0c37e842d00aa25140898503007901c603680130cf20c041b491d080db004c2c681530676130c0098375076100f62c681a10b2e069425c84e309320c541d6401b890214a48ea4013802616342c284de8027004c26d81530042006c2c68585089a17e404688608043096c0ac401b8342006c0e681e31a29006e0d0819f0811004e01e81a1033e004c00d81d503c239b200dc1a1033e3a040e68ecc80270b842c6858502b211340d3825b049e17a42fc894511ce0b944458013098e453442288471f3e1cc47bd86e3125a1a7c8b980548027004c0d1801b00420c1c184836904d9018e245857280b314cc27d853b08ce13d202ac6a111f9014e35c800280a30d541b0835f11160b94473404f8a9e01062489092807b0b5c0a9403b8346067c0f881528073251430b892c8063073c7668e8103a23462016c6b5000500a656b8eb88047126427f84ea80131a34301868e800f141484d4003801239240018e23000e0f8468083c71c6201b41ee8e43078200b2003c0311a0200247248051000e00a40048e490b6e01046b181b303d608647094007801239240018e2303da07640f281eb1a0238347028e13000e34ec23c821503ae357a003c37f1caa008c0048e4918b2085c0e48e51007238c41fc8006807300247248023007238f4205800680730024724800304fe388a011c0231a0200c600480308047002472480510046383403580091c92000c02081eb0446384c1bf8123097900b60f2822300823812015c2712041008e00481d91c9100260118e0d009e00ec0168d010006388c2d880410e9638c40048e43081e))) (q (q (ReplayFast.packedGroup 6 0x3e2c1958347067a1bdc45d8617125d07a681781e881cf2c54847404d81ce0a4c026810b022608b2149d06d0216046c116c86303b6213c10ac55103a206b60c48215059d039e299853d070e0e147d380e702de1e7c41981ad1ef60a4c836822c852712cc8c5822d9aee2152073c53307020e147d3822d21fe027c05a80af01cd08b67d3853307020e147f7809f008a02d4073c0a701ce08b2145c53d05260a2c4b3429d89ba1572145c28b1aee419c46741e78a6640347aa809f03ce233a149cf6310e5006e00d887f003600ec81c903b0a7a0e041c38385051e21ac298855b0fea1fdc3cf87cb0862181c22784b309623292147c86b04ff118c437401b8036044c81c84fd128d006e1b7801904fe0a3c08990390036140c8d4427f807600640c8827f051f3e344c4428b88c625e213fc1cf1f1a22a20e7cfb5211d00ee00d8877051624f400d8f8d13223d8c4b581cf1eaa006c04f80b504fe00ea111c09f1fdd047624c82230d56478c08e901309c212ea145c01b200221da13fc61711a909362a8910906ce3fb481c81150315088e24c86ab023a140425c4215814e01820f4c5331aee05d404f823c827f0e0c1c2853b08b103ee2a880fa821b128409f810c83b714fc299821483af0cc434b403b87020e140ed851c8033088c01d801b2002044c7d78f8d201a3e2c7aa8317062a02bc05382750032073c4ba85311321073e00d85330a6a25aa00cc09f00360e041c38385003226444b588a311aa05bc2a286170f3e1f2421c4019813e0e1c1c28539049a05bc00c82150f3e1f240eb40198a7212fc4a38191039e249c0f4813702ca035400c4137825a04dc076401991be245c06d8779035200620f4c2e103d1093612688a884eb46340e8807f030d09b60e882cc849b027c05780a7016a08f403f8389049a24bc462825111d509361c081e7115e23243f784a50201079e1c0838503cd08f61c08385045b22140f3889483af0e041c288bb03ae24ba111cf63007506660bc831503a2061c1678131033201fa0e8c0cf019600820e7c3870706073a01dc01b10ee00ec299887f0a62074209ec21706d6061c0c6813d0a4a03b404e81c2842f033c83e4215870e0e140b78191052d07a61c383850aba07a43fa830b0f3d07c6299847d1fd107a61c3838508760c3c14b41d78c2e10e20e1c03302e90666292809c8213033c10c40fb867a0d9c084408b83720b0a01dc03b061e07a200dc0fb0116006c80088728037022c0cc801b2002219c1168361109d06c627c824a833303d4045c08b033222340d8835b12361eb443141b1811603ec49c801b045a24a20ccc0fb011624e42a183870706006c49484f9033100ee1c38383070a150c01d40fb89fe03ea0cec6af004503ee2a680fb0ade15b40ce81a3035a3fbc04f8715067a03d422f8381070e0e140d8853508661f240e182151149070e1c283810a6a10cc3e68387076a44cc2a581c2836303d44ca88a90362260a0cec54d0ada117c07d808b00360e04494892f1aee124445d8943126618440d989471fda027c2f5863d086a067433841b387020e1429a8e951ef5068e389856e81f7153474f408b811606cc07d81a303e106ce7b181f1036603ee11181f103ae1bbc045801b06aa08b411e8217090a259c8c5906d1eaa16e407d421786de1c6410b423d8116409c118cf6312cd088e0f8808b10d621f424283551d3a08b4439421da05e02dc7ef42179b82261a0ebc21703ae40ec4ca41d783e212140eb870f06aa08c20ebc48503e215c42a684cd03ae262210bc1f10116006c1c0838312de25d41aa822d0e1e1ba47f690391efa259c1538d750a9a14bc79184d9042d08660658033205d07c600d808b129a0864125854f03e1086600d808b129a08640f8ce9f09e607c427f89568433006c2a68957075e08620ebc4f903e1008e2a680228347068c4b141cf824245b439484d0836721bc0d1c469034506ae262914c8347151c1c183850365022e045801b06aa073c0d1895d045a3a744c341a3839e06ac0eb81a2839f124404581cf0357022c10e822310fa12440eb856d0a6e3a741aa823d0a6a21cc1aa81e90356213a111c21d01160d547aa900d013e088c4ca8491047b006c4b082319d3a2624116c4f903d1088e00d838104462244442858b08c2226a111c53500360e041c3838502de152c3c587dd107a1f347bd8433117e1184464421d83ae153c2b6808b08be0e0c1c28cf3092223cc4be81010c8e151c3e941d3870e0e140e9421990ce3ebc48042178e1e15ba10ac16f0a961e7a108c8331ef5014e158805283f31ad419241d789e6143427f81d68117022c1a981a71aee097c46441d783e221ca045c08b03ae0a0c1b6834d034e096447641a787060e142328547034e3f52045c08b1aee097c46f408b80360e041c2860d0a6a0cc47d8883b0f9a022c21841d780360e041c2889108de07e40eb88a883f30d2c0e1cf8b109d06763d28822811711bc232895080371234045819d06de12340e1865b000e006c44f81f109e6213c2b98f8d0e31070e0e181f9003622a40ce8355091a006c6bb8007110a227c73388451f3e213c7bd8f63112907e600d81f9114a06741aa848d0036001c735889f09e607a20fcc48d0a9e00dc83d8007009e23cc279898706be07a20ebc3310a6a075a0f8c35503d1014e363805283d3) (ReplayFast.packedGroup 6 0x3ec6bb839503b60e644d741db873226640ed899e87330a941c9439587320a941ca43a188c62a021cdc46300290e660a389af028e0e54080804b13310e5612789bc872726f4513804b06990e1e23189a6870b118c10a43838a7a0aa43824381867a02d40ab8e5d21fd0dfe7fe8363060a0df20afcf7b02be20ca1bbc46313790d266bb899885171554145433b83be275a19cc4fb13450c7e58c8304861f270c7bd8a328617183430889c485871c447fe837d06c6470418242b986be266a0f3c35f03cd0a3e2988578808f011c14741a78a76069a029c4bf00a50a9e1a482c2843735a40fb833b04350606178902481370d4c0c04061854e018415c809b0322269204dc2b9142e026c15c8061054e26941a9853b139e287c1858dc8854714cc187409b8572285c04d82b9052a273a04dc09b08d60ae403082a7149229dc12882a314790c3e198843a85730a9c030809b08c60c3c15c8531134e289c198853f13a20d440d08f9722b615fc7a1430f8322269a15cc2a70136118c1c789d1054609444de42a38aaa18ac05a82b9077e0a8c10f41db83b63dea162cf7b136d0a9e092809a84d3020c071412593fe03c62318a008137026c1348125054e03c419c82c4859f183428e42c593b2266c29e831f0abe1fdc3fe8f9f0e6a063a153c12504d2026c4e78531036604744e3426984aa03c404d82690a62297414a8b7884d3026c134853d0abe057c3fa4269813603c429e855f0fea3e5c0808a5e805700ac076423b852a285a11bc0b5202508364ff8a0903de26da0c4c251138503c6078809b0aaa1c6c086830e82e709a411b40618aa2013406780cb00e2070c18a80af00c2062a04dc1250322026c4cd8d7704a2266204dc555028e03c4086814d06061c6c78485510932013404d80cf01ae070a08cc9b5028626ca078c555041a03c2026c551009a02bc167410d8aa2043408c80af014e0744030818882331544086811903a20b3a092c125028e05ca10ac35f0c8e0aa4385417393fe272c50082a5134104661a1811902e503c62a886e91efa3fb421082a701e20852106c71b069610848428214824b14f4162855513fe272c4f68a010a62191c7618015083e2b74152884909e613ec05f89a10e6627f424c855108b206241d1823b09ce2104092871f0419049605f848f045204921bac6b513d90d6e05183be82c307dc0b0423b84761eba0f6c1ed03c63afa1a6cec313e505860de832904e606fc0b0421b8d6e086a0efc63d13a10776021803f096d05061d9807a80570504015416382c6077468c81df1d990d162998531143d0d0634680090cb1088611085b704350ce6299853116090cae7f186f886430d5421d41b38a7a06ca18fc53d1a2d0c3e0a38303029a3852185cf9b06620682183c353226d0bde29f8762829b0bdc0a689ec85ef053416b42e58292050401042d785e2276a16ac3550fea45243fe42d3a0da39d48c542d18d821afc83a41dd83ba058a166d06905920f5478d42c586be4942156c13905590b0e3158fc28573365c227862b0e3d0ace1768df4855b04bc01042ab8766104a152c35d0182079a081c12f020605a2149c065048d0a3e75a82c5089d0a0e1b6828281e703cc121403d893a00f2145c7171ff9005629e801484ff463c28e427b8a622ed213ad19b108d09be286856c83df14cc2af8ff11ef507760f781dc847b1bac81a40f781ee008200cc0190e5508de00c87e8808b0d0c02242318c8a1c142e78458845b14ec510422b81f23f9a10cc3351f7100b60168b66828b0cf41b283f0812b274c14a8a20808b05e40bb804506d6051404a908883d3369c354416180da05820f3c64708c62d920edcfd11d8505462a48641018237243b483aa81e703cc0a8418d8a6606320a8c07502a1074e33092468367157c3fe87352415069e2358f3283431e9c3fa883306e60eec36f8446831b3dec7f8857881cf0cc46e78f930d2d00f608591d4805b1b1c016403b893e09ba00dc6d10de9006601d801b003213cc29e818d007a13ec4b0887f022642e44ba85312002251c8c5906d09320e1c1c28b19201a245c845814f05e24264454816f03221484676403d9f1a006427d801b031a13cc433803d109e039c81c413f908a1f2c7c287ee807b006427d88670a7a0e1c1c2816f06c200f443585310f3e1fd443781d3034e15e442d887d032247ac0d0403d807a21f44378eb10c7a11ac4248733027d06360c684f71f1a21ca0c6c4f71311006e00c801b031906b67c58f55062e0c5405780a704e9063627b818c833340bc05b80bb020606620c6c87303ce08c200dc01b0a7a14cc1c383851f1640347aa918b062a0cac04f869f211e1bd4419879f02de02dc11e417185c6052a0aac08102cd039e2a884990216046c026809b00c200841d98170809b15440d6401b8032006c435804d1aee215430b81b2809b0a3c00dc0bd24463e9c42a831506560d0c431885d00361564026884f0aa246bc10c818c809b0d5429e8533070e0e140b7879f0f4e20cc0ac822b0dee09ec103823680373e9c431853d0a660e1c1c2801b109e05bc0c8879f1f59006e7d3886306aa488c18a83850aa208d40c6885b10de02fc0aa4019803200ec00d828b009a039c0ed8a0f10a9076e026902f01ce21ac29e827f20cd039e81785330a7a0e1c1c280e703d205bc0ed879f1066)) (q (ReplayFast.packedGroup 6 0xc5c05780ed012e1cea0b0c7830425050617086b30b0504fe38b844f210212c420b412981a604f2092c5310709018619e907716ba034c1c4813d09fa44a40309030823b0e24131811706320b2c83b41199096118c6e9406180ea07d407140159fda029c81c8217006500160028125023a27840308235134a046400a89ff24161e9c7cb802b1d8627c2092c005002a27fc1a28a1f00360466002801513fe01840c882351349006e19883550a7a3d0c09481a10f523e5c7cf801b2491039e260869680b700ac3d340158aaa018400a83ab000a011e4dd825d14390056002806123d6287c10d824c800b00142a8803700c1001600280471342018402d8015135a380c028c25f1331005602d8fed014e40e400a8339028200ca00acfed014e40e41c38531002a01444cf405b9342016c4cc80e704be26b2073c53d134226bc02d89991ef620cc7cb9249070e419c2aa871b06721b6458c811880b708041a44047808e016c03083a9076101b6238853d0a6218f435487c90f963e5c3fb881d1f9e156c36a867080b7011c02d8060808f01848f58061000a26bc10d89991ef620cc7cb853d070e011c6e780e7133d011e0f7821b133100160368005032205840238a071c063fb44db809f0c220e9c500404782c200147f6809f00c201b41c7813f008e18441d38124808f0e3c0308a250762018443d8fed013e40e407c8e03067e41dc37484bf1ae6011c4f483330352002c06b82c703e605cc3548785042505ce199841f06c214fc0b785310c0e1854305844f0d3e3f9c3c68f970fa21e7c3ce914d04621a4c1338172827f0d84701853f0a62270c4de841f1d6218f4424884b027e2b7439987cf017e11642ad83a3078a092c1cc83b1037a0524041807a82c301b4002819102c2281c5048d77136e03140d9c8331f2e063e7588a0082c301841b2806d0515049612e8a2480db00140c8806100da47ac0928fed014e40e48f581910a6203ac4f6801509f600cc28c814181a2123c13440eb9fda029c81c8051806601440688d97089e19d415340b3823602cc153406d800a06440758d77136e28247bd88331f2e453441e87cf0a62155438d806d0ab213ec36c8b190a32046624783091e1103ae03083651aee03ac2318a27137a3dec30b8337107220ec3c8878307263f946b982e1051a278a075c0611aee001429f837d01cf0d947fe833d0a6235cc90e80e701d627ac0d4800b0cfa0e64068829281d7185c8338f7b09f620ec12587cd091e002c0d489e304461aa2073c9c51366408c41e87cf0ab613ec1cc8141049502864e281d7136900ee17086f313690016002803b0fea01847cb914d0a6200ac1a68eb303f1016e1b2828a807714fc298838f0abd00160028061023200ec231805b1f2e00ac1a6405b8f4e0494905811d13c500ee01d83610a7e05bc29884bf0abe44e417b87f50fee1ff47cd8f970f961cd48f2805b00560dd41978ced05aa0b5c13c86b101d61e741a68207040a1aa201dc17b0a620ddc4db83610a7e157c89c81b30fea1ad44d9803b1369001603081190a62001410081bf0a7e157c0508160800b0464298818f08c626f4231811900c214fc0028a271402039c4f9418f86c214fc030855f22721fd43fb87fd1f3e1cd40b08ad1041a063c4e2416186c214fc2af87fd0e6a1fdc7cf913906ea063c35a89fa823301848f5821b023205840dfc463144e3dec419802b072505861b0853f0a62157c89c81ef0fea1ad40abc02b13f5046610d853f138a04646b989b3137a408c7f8828e828303440de814901060502036c53d024a156a032c369068e07dc05a8fc3044208f40368065232102ce08580a3819a0344010400586d20d1c0fb807d232e055c066800502c1028601587f480731ba41a5836904d60ca40fd90d3037e06f4059803906b6028c31180a0854f0da412390b7037a00ca149c1bd048d05ee05a82a680570da47cd8f97241a10fc18c81fb037a00cc015817a80a300cc35386a301a206f4149403b9f2e3e6c1b4920d229a10fc0fe86af037e00e401d805101650ec61b28fe5023a0c121d6c1fd0c9d0eae1b28ffd1c061c5a1d4c06106ca0e640de814901a2090c123832303fa0b7c360864e870335cc0fb8380843707dc10d838087330cf47f7908501d9086e05a821a86fb0d9418f8fe483eb19f412341db8d422932030c1db139e07d407d806083eb01840ed89a502de0d7c1cc8e03137607d41be825314390df670189bb207203e419e87111ff20df437f836305c2470434f89f113c2099419987228733076c0308a1f1aee09364dd84fd01f22c644f090230d4220e43c88fe683b7018407d81db049a275c4cd83991fda380c04f89b10c2227441d3ceb1094a1aa21ccc24d1336076c4eb89d91aee26c406288331f2e0a2675889d0849b076c0308399221202fc29e81e7049a04345128a270512278a1ccc39904a635dc4cc82a513790e660ed89ad054a2892144c3351d51076e03081db07321c447be8d97237240e47f686070d3e03e404f89b11ffa0df41b182e1238227244e3833304ca0a243c987cd074d0e660ed8061073227621d3c6a913a10e666bb89b10c2e0cdc7bd8833107220ec7cb87910f063b0c4e483631ae63f944e382e1051b06a43508287850e0a3418880f9072b084c04f90fe83b7018416181da82332c6408c41db80c2) (ReplayFast.packedGroup 6 0x15c47d5881b040d001e03c811d0372001c6bb819306163a74246824b03121234006854d1fde027c24c8b190a5e1074106418983ae289c4d78eb1103606220c9c54d04263ef438981a303be19540c985710a0a432c12585eb1f0104766bb811c8247371c7cc9220823b06e403c80f5037201e40038123143a26ec4d28a171d6221147cf8253139e084c08e8a1e82473fbc04f8123163207bc29a81f9106620ec7cb87cd046208cc5158eb9135908ce18584008463269c75c8a2082470cf47f790c70e26048c840861b0ae6123406d824b076e348a08ec52d023908be8fc81f884430d84025420d8a6a0c2c23784370f9a20ec0fc420788be123433885eb1415078e73388451f3e3fa458c89dc8373078c10681b900f1012e0258e66837312444ff801d14123a745018207134233cc4e5835f0371081e1b089ff003a282450181b99aee26dc19b8e67108a3e7c0dc41f98a6a3dec7f489b283c7078c6bb825b1375078e6bb820d03c601e20dac1b51ef5078e24881e3066206e44198e9d1f2e0d5473381f584b626fa0f1c01d04b627120dcc5351ef61bd435081e2831f46b47bd418988de17ac33841598116272a0a5c63f0ca1047658c89e0821b28cc0c78a088117022c0c48a068117096412989b680f335dc086808b138201e45188a1b0296275411a8a29177a1acc7bd88331f2e07d4382863b0239052e086808b1446270403c8a311436052c4fb804b1ba1052e0a38d731452279c35091c91f0501e6086808b234e01e2045c9ab021a001c0ac814b143614d4103822113ee0bb44d58e9910921e1c42387990d6a0d840dc808b056605fc18881f90465088610d89d4840f26ac6b989e71fd220cc7cb8fa91446191c1c089d48297286c08689c1066e185c0a589e70d423e0c41c883b0f221e0c17981a9050d05660868079146246e451889c1021a01e48f581588403150420f84610b3904366bb810c83f3191c511410d940a096c4e0407980f202841d5810c82bf030456e410d945e095c4ea40a1846228ba03ccd77140a28bc12f89c0802b272435e89d2800f001c00a8079007300e418f903c811f1acc4e940538d6628b201cc7151b39001e6bb801500f200e400389bb04b627fa003c49100a626dc00e8a0919e626842a583611ef620cc7cd8f97222610fc7338dcf017e280c4f680e101c6001c0de80af011d014e12d801d138a14d46798200807300e4022c9ff137609444e74039802a00e40af8535008a272c4d883310c2e0d5437b8833107e3e5c39a8e670d2e07e40a389c8808b1bbc10389b7066226dc02289bf028e043405089b5029a26cc11787a6808b0ebc02989b3008a26d2103c2511ef620cc7cb81011401057e0af89cb04b626c20afc53502be26dc100c99907de078a0afc25102be268201cc01500f20074015ca09138a09444ec40159aee005450d8079138200e401589e723d628c46b989f7040e26ac11a8200840f0cdc1b282bb1ef500ae03c80150072286c103802b046a0182015c9ab146214d451889c106660d943508e7b1fd200a44fb8833005628a2103c079002a47ac01c4159849e275201cc03913a9052e6b989f701fb012c74c4039849e270200aca1b00f2088400a8039146214d45188065029500e600a817b044100561108a0513820cbc00a8a311ef620cc41f87350d2e27dc09489ab0522056200aca0513820cbc1108225007200544fb86970f4e3e5c1034039940a270419789ab06a600e44fb9187241d016e07e8ec6807326ac1108a0513820cbc02d89e7007246f4256405b940a0ebc905805b1451088611e89c1044228c429a824c829728144fb9187046e052c35089e6849b2814507823701f20c344f34221844208f6502825113a908060298a2880f3080403c8a2f1c0608c612e89c0844703cc18e42219c062702100c079041a431c389820109fa12c46f8420184261c4c10042138e2636a2106cd77041a281c12d89c2841b098412e89b6840b0a5450042018caa077c72941c9a4960a7c1c6419d8bbe42bc123407d88361764209407980f2067438b4079833a286c5188a2f0c1a01f407f89d50c7e01e20cecd77008e01f46bb81c9061e20cc7cd8f9701ea26b48f28eb9229a047c0ce8a2a839308046bb863501ea07241028f7b10663e5c1298289133508164cc89b10a963aa419a81e3963226ca0e4c60d067a41dc7f78c530bda391c8bf85fb1bfe12340e681e31c72382c67f86670392392a03cce4f00f2394a0efc63f03bd08066bb81ef938a0974519407d840201f45048d77031f097c4e2407d840201f450289ff1aee26dc7bd88331f2e35dc4db818f134233cc12989ca80fb080403e8d7704be26ea03ec33106aa3ec412f8833107e09647cb873523d20dcc170820500fa07bc103c23503e907be1aa825f06623ec441982591f2e47a441f873506e60b8403e8d77136a07bc4cc407d840a01f43798348840b35dc4d84201943a281c5178201064a28cc1988d7713860c3c8c789ad04a233cc4eb420194660cc41aa8d7713860c3c419883f0e6a09441b989d705c233cc37989ac80fb274467980d300fa27020fac1f91b8e07d44fb41f9945233cc4e941f599e627220f9d19313f507be29a8331231e0b3a0ebcd11146506fe35c858282e70d6435c9044827b1c441bf40cb81da05e2038c217027a032c03881c30066)))) (q (q (q (ReplayFast.packedGroup 6 0x2e0204dc5390a7e2982016c171005a3d8c58c8f8d051a03dc2988b19029e064429f81730f561f3c2af855d08da13cc04d828682e709ec07bcb19029e0d4c0c8853f154e06847cd811302ea158c08f80f7154205cc27b8a970546041c17080ed0102068a146ca9d09462b3204dc08d022608cc0b382e1013505c60168f63035a28f42988b19146a0a3452083171f1a291c15c86a1061a28ec0b880f9011a14247e08a36862f00b40d6828d14823e3415c824b05cf044c83680f702ea0e7c05382ac857306b40168b19146a291c02c8a3e851b00b40d68f63147a14c458c8a350a723e34523802508c628fa13dc353032244da07bc1130a0612647c5817502d2059c18b80a7010203da0f4c0ed1ea906ee29e8320805b00b47b181558226140c83681750092029c16982ad037500b60d6853d065e3d8c58c82b902263e340ba81e906a60a3413d801b022605d47c68b3d005a0bc40838137087603b42798154851b06b47b182b91f1a044c0ba81e916320a342998531075e2cd20f4c09f163248bc0f4427b8a6609ea15ccf63035a2c640c881131f1a05d4917809f03d30ae41738a7303d229ea173c3291ef6185c419883b1f2e1f3435482e68653293c16cc6b309ee0b6215cd22f0a7a2a1427b84d510961f3c15c855a85cf135453d42b9874229e2154c53305510abe1578dfc825705bc090812a825b0ae4083c12d020d004641981ab002107a630b81e91ef50a1e2518ac68137047c04d41ab9f363e5c0d591e4835f06a40d741db84ca0b8c8414131883e076a095c2e70d720a1a087c4630049008601b838901a61494098812b01da02740878020837f13dc17381be84eb09d46e341959056065215cc24d057203440558f1300410c8e5c5817316990c765c5812116990a461a9832f0a7e157421d831d05221fd218ec32f0a7e157416a825f06490c4e0248e7480df01bc8e9430b8dfe1a0c27142f78d72267a162c2c513fd0636002818d14590bb600284f713510636002822d143226fc0c68a20851b0d4c14642dd89064132150c365047d0a7e30684008393492c0e4829f05ba0a82167c3cf1e8907b67e89248822f034c1b68117048617541d641c183da46ca0b1c64d038100c60b1874f006103ce19180f28193034c1b690e5022e090c7ec8fd70bbe032215dc387134905ce8b681211f361fd42b092530a2e155c0b942b981c6038404080aa82bf021c0af4115822a05aa159c295144d08be83580e48297183c19b814a83bf077c80682ba83bf08bc15d81df045e096c54642a98cce19b43284165826e0592149c4f124a508be7d782ba824b0aa475c41198a620a32047c119024a023c7d781dfa0022b7a047c125045e271c1fe800513ae273c0ef808f071e0ae4167422f824a0bb44e391a71ae60ff400289cf068a274c4e88293139106662c491f4824b066417b822f16320c2c6bb91650626191c09282530565049629e8b3b166613dc09243139672094c54f42f7963208bc29e830b000a27841c789e513c614c417b430b9f4e066658c811905da06646bb8a98845f35dc1179001045e2c6408c8a990333066458d8b1d020221147cf8f7b1f1a2c8a117cd77045d0bde27b8214845f0bb48d38b191f4e03ec4f089eb13ca0d7c11742ed963204644ee42e9a44640bc05b831500e20424085818705af467406f42cf8a620e0a165c4f724690b1e04180e2857b371c4f641e7936e031450341199632079c1638ae10a620af429e81cf15ca2b8c27b811909a90b1e0cc82bd83ce0aee58c89c683cf2c640f382bb0332073c32382511aee0ace5508a9d09ee1acc29882b2857735dc1288a9e83cf2c6415e800513c227940f389eb1c060aea15ec0bd057709444d941e78a7a0cc475489e913c6079c0808647017e21144248f9f0e663dec10089b313be123c22a42b989ee274a159c46307050a4e27b839a82670dac13582f9026508b629c822c851f0a2c4f5428da4a6480c3fa428b8a66006a05cc489017218b4174847685130ccc07c827d07290a1e1328357242a1392134c48904cf02dc07042638d421b9441388290fbe3e7c269425786ba39820d1cf550226068a07bc08702ba03da0d7c00b035e0af2126c0cd23b50136084804c847b044c0b340899a5e48c41e88d2481070224041802083af075c57882571719028670180a08313123c0714165a3c20592050cb191f1a0282083c271020e1cea050c0a1027a06220dcc3330f1e3ce418941898696488c0dc40a1831240040504237a12a1de406e4233811a143c0b6423189f2146a0c4d03b0311084e1cb82de841b02348c441f9838e0b7a02ac05502cd06260038189201a2df45db825f15910626003818903f22e345c7820d1f6220cc7cb821314c6470c7548af1050209dc5c48dc71691084e0c481f9171e2e34003820d0c1a14d48db8650841b0cd419b8b1f22862ae2103c3711e2907e600381d704c207bc12d8ad883df07dc2b2410f821e05d20ebc261162235dc1288ad8834704dc0b2419384ca0b8c78c41899f1a001a0afc081004101e61b082b880531a8419a80288073191c0af4007800e01e401c81b8823b132422e4007837201e408e800704123a72003c1b900f203d408e81b900f2001c4d28a17031235dc4dd41898312287c7588849103e18f430782071d3906262a682131f7a1c4c0ef89cf0c0e) (ReplayFast.packedGroup 6 0xd8c7f282e10026274c10d89bf0c2e3f9c0d4832b06220a22009c013005a00140124015803e0044009802d002a086c58c8051008e00b4008801516320cf483b83050022005458c802d0026007c028809d0732034427e82a70c7600a40294015803e004c0168b1900a2005401d803703bd00ee0168013003e02746bb803b005227ec09589c480a302744f08029143d00566bb802d1632007c0098015008f27ac11089b2802b00441b18fe505c235dc016801f013a004c27b803b013a0054075403b8052276200fc01f005a001401d81711456380c7f689bf013e18440368a20807700b400f8e03008e14c4009802d029e045201bc2a513c500960b882a51441007e01682c3002300dc016805116320014008807913c1004600f802d00a22c640098011004a27a40df89ea804b0044016801f013a01bc02880130a7e0cb4012809500ca04340df830f007620ca04ad19303e606fc4fc4065865a004c56887a705de33b2008c02d003e027403780511632004c002806513ca27ac8c9833113b6004404a821113650196016801f013a01bc0288005018a28b40c68013005a0014032815313ea181c0e940c580a20eba04ac1ab0de60b840dd4011805a007c04e806f00a2004c032815303e6181c008851c803f00b400f8051163227840028079875e286200fc01300de00b40288b190a6201e400f89e91d66278a00fc0130a7e00b4002832d012a28ac8b0825f0fea007c4df8ad113e900ee8c981ab03760a4401d4095805a004c196814f012901e6037805102f600b4002807903e902568c9853106c214fc0b7855f22721fd47cd81ab0ac606ec26582e1052e1bcc20f89f280f314c4149801280df004c0168051000a02540168051002601bc11d89ce80df004c1b0811900a3004c0c88037802600b44ff8531034203c408a4025800a28ac0b8821914590056002822d070a289c35986a10329004e0168015004a004c01b89a5135a11c458c8399214a034401689a50a6200144d482ed1f2a1acc123863b070500de01680050aaa0e240648d7707320cf407f84fd00f201bc03a806909263f5c8278117027d004e0128015005a004c4d689a11aee0142009c02d0712047c0098d77163201c401b89e900c326cc12f89dc806f001409e8027002e03144198f9704be062200bca2b140e076c1924013806e14941c480d306da00b400285550026005c81c803300de1c7c7a44025802a00b401289ad133626942388531000a26a417686b30249009600a802506ce3f94038802d063d00960168d7702b20014012827b13a500960168071163200142aa871f0606053435991e6802b00b400a802523d601844d7800513522c64852899d05da0502030c02d000a0182029c09d000a289c029846309ee0e0a075c005045a02744dd89bd021e2712012c015005a001401289a1134a26a46bb8355133207b458c899d1aee26644d08355135240e407580f9133e421c18186c705ee371c1328c9b03722112012c015005a001401b836d01a60e24292811f1aee2c64038801701e600940b189eb13c227944d9818f13b5058e0168005027a058c50c89ff03b627c20b1c02d000a009c7bd88331f2e058c0c4c2bd0341058e016800504b6009a09ec9fb1412076c5164027937e26dc0ed89b4804b0d2c81c90d3225200cc0718163004e0c2a009c1f70026088a00ac02d002a009422f8399057601e606787bd00d2038a012c015005a08cc58c8005073201e44d289a90a7a14c409e8025135d01e60168005234e033c116809d0f7a09d410a80690312125a00acd77005a00140e88015134a26644d4807903db012c4d7401580e200520e8c1d113422664022c251133500560168045005a09fc00a81ed04aa0af47e882c483db27141288a08802b00144e589d9136200540f68f7a84ff001413f41d180e20d2c7f68421210a029c0e88287091e0b1a143cb19029a1b1c18185550a26125c78686b304ff274c501827b84a226fa10ac35f000a08b42ad87f51f2e085415a870884eb00144ec802513a508ce58c808f1339015608f805482db0c040b64231a26e3ecc81140558a1e01520e9c331032209fa0dfc3310a6614fc15481d3200500b66bb802c83471af413a41a1800a280a0b9c5410461007e0c882d4802f005c00f4171800a28620a7c38f000d04ce13b8132813b0d14003401f803e0272092c63f070500b6800802c822b14fc27b8124813704540b6402d805a026c0a784f709f62adc1738ab2829f00b458c809b15323e3455d9023107a1f3c0d68a390a7e3d8c55a85310aba156c236814f0495026e0168f631632026c0898175015e03dc0a782ca81373d8c0898175015e026c07bc2e705a5026e58c81ad1ec600b407b8f8d02e248a40898175013615743fb8f9f1ef629945918323020e04dc076808102ce143c5bb909508da17bc0d48e07055e002a0b8d22914ba2c6c5c0853f053905562d986ac81ef3d8c0aa817101ee00b40d68b19029e026c12582cb245505c607b802d1ec606b458c8171049605cc1738b7a82e7023458c8f63005a2c6c0df8b47022605d4287813702cd05c658d805916f103de07b82e701ee3d8c0898175015e0b4a07bcb1901ee053e046811302ea143c1198167026e0c0207bc1ad1ec600b407b85310136092c165846d0ab61fd47cb8f8d14ca3ae45c540f79f1a)) (q (ReplayFast.packedGroup 6 0x14003402f800a00ba0b4c0052305059e0028b6282c700144e04159800a2a520abc0051625053e0028bca829b00145dc414b800a2d6a0a1c00516a905060028b48827f00145b5413d800a2b5209bc005174504b60028bb0825700145c44125800a2f1a08ec005179104660028196822f00145364115800a29d2087c00514b104360028a52821700145314109800a2a1a081c005140903e60028b8e81e700145be40f1800a2dca075c0051719039e0028aa281bf001459840d3800a279a066c005168103260028a28818b00144fb40bb800a28ba05cc005146102b60028a1081570014557409d800a2b6a04ac0051485023e0028ace811700145644085800a2ae2041c00515b101f60028bc280f300145e04075800a2d7a037c005160101b60028b1080cb00145784063800a2eda02cc00516d101560028a7c80a700145444051800a2eaa026c0051739011e0028b94808b0014595403f800a2bea01dc005158500c60028b3f13d200ec59d854d0a0e00c42b7403b800a2cfc4f4803b007b3d5408981070a1a029c09b815f02cd00ee4f48d77154a2c5c01d834b1686063c7b18b3280773e2c4f4403180624004590403186de1c647c689e8805700ec0188b77007a2e2c27c802b007a2e445c3863d17161c643598f7720863de2015c005007e299401e8b8b170e15040188b77074a2e3c248804517020d8427c86b31cce211c424884b0fc61ccc3b584cf038a147c015831d15e604b4504404580622ddc5c38461000a2e3c248803d171600c45bb8b87074a13e43598f3b17763d6201fc005171e153c74f8b8119e62bcc01e8b8b00622ddc5c3856d09222e4432082010e6621248ca403d800a2e3c2a69058806300145c7848d006200dc5324031806200140cf8b8e807700145c7850d141100c65c583610062011a01bc005171e153c1378a08806300145c7848d0ed60d842a184bf0a1618e42b98525170e282404690910d6600dc5798031170245d41ce867f00fa430201bc08d0aee02fc06880cd00aa0612018c00506c2109c2a18b8f0c8e1c34424884b0e661dac100825716ee047c2858007011a08f2016c7e502e62eb2015c54304ae191c060811c804b044c8c58f550a0641b418980bb02ce05d405682ac803f044c24c8f550a060774169810302d204e4055401b800a0bd41798b1e802f00145b982f1165500560029208802714440314011970a001600b8011005a0014009819107fa0054119803b133900560028011017a005c01680130322007c00a8235005626fc12f8036802b007c0028013032200b400b8011003602f41fe80b706de26a400a803d0496119c12f81af091226b200fc011017a005c016801f009a0ba4244803e803f001400880bd005a004c0c8836f008a005200bc011005a0014009819106de007c00b89ad017a097c00a4013806200b40128013046a005c50140138022009412680b7002600a40e14013805a004405e89a10026079c0d98a06804b00c40088025005a005c0294025805a2c644ee8011017a014400f80130dde0092028c02d002614cc4e589a1136e052c50340138062004c0168a08807708d44f24037935a08d4515401b934e08d45104005802600b40188b19000a27ac14589dc800b00c4008802d000a006c01b8235005602f401d40378062006c0168005004a0cb41aa920b01ce08c43d389af02ae28b2012c031002200b45048a03007a280402c89fc803700b40f88024800b00dc028802d13a60014026801a806f00c400d802d002202f401b808a80c301341744053809a280a028c017003500de026848905d1006e028801b005a266a00dc02d00a200dc4d785330062006c4d04037802200b40188037134209644d6405180a2014c01685330062006c4e5405380a200b44ec81df0a7e0044016803113960cb401b833b0405014602982950dde00b458c8031040a456c028405396320044018829500a600dc5c3806104a22b4a030c0b90021014e0298295005a09645124053806200b4102403d816e120c01e405193c6408c15940479096399a01fca2b137e094c4e9403d85ba108c85c8501073a00f404182ab006500ee4df8a2d1456069c51040319f4e0042013d0951ae205d200bc01f002200b400b8b1913d23e9c05e8060802f007c008802d1f4e02f400b8a07136e094c4e5802d097e007c0088fa7007640bc1c4824d0aaa1bbc38e80bd016e09e403881c3023644a403a82ff0061005e0089223062a02f47d3801f097e00b40848187023e005c12f8071004d005e03880168077007c008802d1f4e40ec05e810c804b0ebc504401f80223e9c016801f163200944ee828f002200de05b86290af6113c25983be804b009400f802d006e13dc4d086b306c214ac66c913d010a114c5004037803e0eba012c0110912009200fc011003e3e9c008802d006e0ff44ce819113b900de008808f0057034c1344029816e1224134806701c90096008922306320c5481780b7097e0424897818701be44a401f8096803f00447d38011205e004c244801f034a09a200fc011205e02f405b84bf005a00ac08d810b004a007c038810905ae09b2012c53303220d840f1401f8a660b644d04015933206444db4013a07600460168005002a004458c89e4802300440168005003e28b40b8809d1fd2050c19a86a1107220ec4fa87910f06) (ReplayFast.packedGroup 6 0x94401f401786a202841b780ad00a20cc400b910f035a045a058c0230075015e125804500e2018a022c24b06de01146bb805704a212a44dc405799e612a44e640458d6a0bac158824b06de1c6c0d68b190606011402b40a9819e02846bb8283009e2b141288afc8107008c0be824b017602a40588279010502c601180b0815302a4058cd7716322a6a054c17d049613fc24c854d22c61e9c18380ee810735dc5598a9b075e2b02011c02301521ea40be824b0142014419b807f01e20bd4676407fa00202b2011c0a902fa092c3b291e5023e21142a58361163201fc041804b04b61c24357802316e206ac1278af881071ea43b2817d04962cbc90580831b922e8203fc07f016102ee3898dc10472000a054cf9f1ef605f41258427015202ec5d6805109223a74001803d000d02ee05480b1814200747c68a1281533e7c7bd825f084e094c0418f8d000d020e57f81ab16ed01fe0be824b23ca047c1b08eb1229a399c357804d00db008c5cd405b85ea0dbc1aa805b174e04dc198808306e61e9c7cb807f14d63a6403680631aee2c6401e8b29004e0c247ed407f826e33cc03f8af88107016c09b824b19e6095457c407f82022e6a02dc25b01f61acc2a182f500fe092c7ad805a80ff096c6798255015101be0678b7480db35dc560406380de2d140368063028601e62488e9c80c7000c0378b450286092c6798ae904a2018a037c0010496050c03c8715092201ba03ccfa7169e050c5ab80cf0496295403c871316b214d43068d7715520cdc058865080f303fc5748fa7169e033c52a815116a101be7a9800280db2d5c12f80639aee2aa2001c6c716a6000a030c0610d423e9c03785351fd220e43c88d7709fa08ac0ac406180c235dc0ac406184b60192009c7150025016619883370109007e02680f123b2050a00ac01f0049003e05080b91f5e028402c80b9001e047407c8015027e073c029854b02de033413280f9065a0d3c35a8ec70f462114423878f0f320afc113815703de02747ba869f2315003e050813f00b203e400a80b9019a001400781ad00a5003e35c8e7702420e2c05f879b0aee1f94007805080b3028480080b8801f05cc03e40058176003c00290011aee3e2c0758083062a0c64122825100d9003e32a8079024a00b480080ea800b06dc03082e100c601640028125001e068c0318059023e04841c48108801f01b400780eb04a240340414005814201e4007871d00c2018c02c86b521d239cc0028f88801f0284030806305fa1c5c8bb800f1b6e070203cc0a1028a03ac140810900c6060402c406180fe044403f80c1024a018c02c806101063f3403c836706f60422030c06300b20304092807f030a063c7d3806080ff01fc050871d01d61954002814680ff030409280eb0a86018c02c86bd1d8e21147cf81ef00fe020a060c06300b203040368281021204d4075818183de020c74d807f830a3dec7b1807e826b0304088c2a100d9030608880bf026a042406080788223089400280a1044a1954088810922ca03ac38e8147840e0602088c0a1177e0444075871d040d04460508ffe80c706240318363047d018e050818901d61c840a3810901760444031414781d6051c0168124831302ec0c5818901d609dc12a806c83170624075810901421c7405d82f900c5062605087171b39061e0ce8808811302240c481870316349a0d5c1ab06323e2c0d5819f06ca0c6418f837883570e641b280d104862c6419e8fe51f163e520d4c0e71ef6037a0d3c1992141067e0cf82fb03433e9c003419f86d23f920cbc19703c207ac75b41979e1e079473c419586d239c20c8c369042506365cc8611158d011602286a100a1062e0c483cd1a610626044818707c60f2c694418787ce0f94167407780ee0b7c1688bba8113022491883e907a63cf20c0c6550e3a394a0a7c14f059a0b24120416182a22dba0a7c2cd029e0f6c1e18d28829f34841e78f1e826300147d14061800e018403fcd7704b62b2a030d00116fd00b603f80bb000e121c81d8061005a26b203fc07f026206b4084413180fe0dbc28681ad1f1a3d8c6bb8b191eaa29fc545909114ee2914018809f08be04c203fcf8d005b053c03f8a331f5e00c41b7803d0a1a0c9484881210d721fb45e2848d005a1e6a03fc14f0a8a05f41b78b1900620bc403f803d0a1a0c9484881210d720b0424681b104c501fe58c80310d4235dc25f836f000e270c24380b7205e424408d84b1095e142c8388a13144a01fc90c83a5030d053e05d8faf01420dbc3908063806202840a7833106a605bc7b18d7702263d5403181690c6a020c6dc809f1ef6060441d831104fa05820c3c3b71d2e082c6a541858142053a02dc35500b503d6130825d0109033e06780f501f735dc01d40f58002097c07840ef9aee2aca024c04901c9033e0678487035a0182067c1ad000d02a66bb8a8e8137028404e409781aa026a03fc57d2399000607d800100fe025c3de407f9fde029c057807f012e13f489480e301de174204bc0cf0151000619e8179042e04a41b380af01da02d40538097000209c40ff858f0b0e1b0c0fc40ef81ea03bc0b2c489000d03be050871680030d9c07791070316000427e40ef86ce0cf429380ef09f904461358f870222450c1a1816482f702040e34005800a2c220b8c00503ad028600280a0800f))) (q (q (ReplayFast.packedGroup 6 0x4ec16d86bf01423ebc8f8921b030500468f881550d1d003e24880a10912117c32d8017002201f40a68157001e01c40194011802e12442448d77002200640d681628033117c01a4011892200e400b84890032004407981b500c9006600b849104a200fa00bc491007235dc32d8017001e007c244848f08be010400c80f30296001c7aa8faf01b6037c012819302590066248865b002e003c6bb805300ea02ac30b8f7b1b4e0062029c4910cb6005c007853508be35dc2448039003e010458c80c908be35dc24484910072007c00b865b001e03f402040198922196c00b800f0a6a117c20f8e7d086e0e4404f817502f2069418a831901ba092433b801880830164087810b022a025402a85350c2e3dec20f8b19107220ec08687910f9a0b8c1328437013e082c1428174807312248008006806700cc02940358116023c04a815900670d8401c4017802e035c0d28174802f005c2478369032a090c124864b008200d424c80dd015e029c17280330149010606d8f55220900d600f84910aa600d406e831b0132438c0764017803e1224247849106320c9c0fd81fd084a36ac06d80d7015e05dc01a80b3037a19ec02080f10aa6129c25580168083010417283ed00f5017e7888ef300b63bfa02ec36106aa042a01cc41f007100ee05e825b015500066bb8001003e00ea01ad085019500066bb8001003e033a00cc0190cf6440a00cc0db006a00641fa80cd00ba04041fa805f02b601a46d181d9039a3ada02fcedf00b63b5202ec01907ea03340ad85e105362e0c0cb401987ea036400c85e100ba017c035809301f6018c075409380b6024a035c06b01b2072c06d8d851a8e37740bf80c305363a2c10f820b1331030e060817b2332030c77740939b1a379404980c102f6466477d80c3844a0ac41b880ee81270a6c0f28e9280bf387c723805b1c5901762f0806b091e12348cc81c7033e03fa00cc0db01b2006401ac48f091a3fbc07f4019820200d400c81091dbe07540e68f0f1d6e0a647c88236806b00d402d805f1b2900d66c6805d1da9006608081091a9e365476f8ded1b6a00d40498229033603a400c909f1c8e4054061410980b6076476a41019da2076479a40ff81ea054c0b840f581ea001207dc0db020a03040cb8f870ef103ae0b2800501423fec7bf40cd81f60334075807f1e4103ee7988f6d00b63d1a031c487000d000e0018f251a3a020c78d400381f6000c0318f3a81f7349402b8d2c812f2c64286803d1eaa0c0404b40f9843a001a026c39d0a160132078cbbb1d4a359c7e440ef82fe210c3b6811881d7033479a40d18076033e032824f0109033605d80571e9900b60d08007000a40ec50384870e3200b47a98a2a805340bc0148032806300c477a40c9a3e6039a04cc0990191008e01181de819310f421240c7a276049c07140c58202023a048c04301210306060815d020e057c0538174818303047d783008183057427e400387be000a05dc3dd000502c62308002815b0f6c00140a987b2000a044c3e50005020e1e9800280ff0f440014079879e000a037c3cd000501b61e5800280c70f24001405b878e000a02bc3c5000501461e18002809f0f8c001404d890e454a023c535053d01161eb80028083052406881bd032100fe03081de8077096c12a8158806f14340034031874a000a011c06102ad008620c80890005007e0008b19025200841c4811f046a33cc0698103018a076c064401d882a053c00140178392000e0018fa7002e000c7b189fc8007005c001824b0002007c00e8b7516da2dbc6bb8cf30922013c5598aef036a00da001c003002e2dbc0018023002e00745ba801f1fd635dc5598aef16da00c45b8854d008206d45bb4031802e012c3598b770f2a013c52d4023802e000c5b6801f19e6296c6bb80231565000e00e8d7700062b140008a6f00462e5a001c01d003e082438a8ffd1ea60d8c001401f808e35dc00b80f1000202c408b401d803a005c03f80f0803b00740188b19003e00ec7bd91a11aee2a6a00fc83b0f9a20cc018801f1fde027c000801d007e14d42008a691f2e3e6c00f800104963ae48f2914d023e1abc036403f9f2e007c0008a671d622e4a018c01f000200c45388b991aee008c563403b96323f4c592401f803e005c5b6803116ee007432d8d770c6a2dbc00b8d7715663dec41d87cd1066196c01f8a5b02de00ec29a854908ca107c14f8e7d0f3e38e404f8391092a15ac0ba81790686046c25a8eb5041d00fe00b806e8077196c00b803a8063007c32d80170e2600c401dc06f049500c600b801f0e262db432d803115de01bc0b08a5a8063007c00b871316da0a0c0418a5a803b007c00e8713002e2db430880ee803b35dc00e401f8cb635dc00f8f49019e092c32d80171ca618f415b80ff16dd007e067824b1aee196c31a8e4f003b0634306860f1579005e00b825f163235dc00b801f15360cb47e28abe802f005c018801d00b6005c03c8031802e00c4243800704b64034562403180762eb45098017204e2e9400f8003075e031c018403b802e0dbc37790371425007e12580a900ad005e050801700c6011400b806305d602841b780510662007a00bcd77007602840568051066202ec00b811706a60bd41b987a91f3e3dec7b18046802f02b413b8133009a005c01f40bb9aee00ec056824b04ee) (ReplayFast.packedGroup 5 0x13c00c401b803601b40228f1e80373c9c02b8f3c803300f403f80bb1e3500560058faf02264004019816c8017020404680c1002a148c017901f003235dc7d78f63004e00fc00581130121002e01e800b03c2006a01fc08d1ec6005429180871a7a418200dc03f008201b400d40419dd2015c77a403f9dee3c040288eea807b00f47928f1d00de3cba01ec03d1e76016c7ab403d80a202a47a24001812e000201dc04d0001004e0098000806f00dc00040398d92000201ad151000100ce01e80008063409c000402f8a9a0002016c567000100ae2868000804b142c00040238ae6000200fc56d0001006e0228ee6802b005400cc0db1ea900561378000801300b40008007090e40ec7d3865b21220004003902f090e02dc07280e100ce12bc22584230385001627f80019aee02840008015028a0024000825d000900260ac80a1013a00640428fa7011614d458c80e70d42002200cc36f002b000407a400980023e9c05081690de220ec3e680051fde027c1298047011d000600080151f4e001c0009001002900060008d73014200040cf80231aee3e9c00488331f2e093c0624009801206a48ee824f01150026127809a80030064081800f0002007c07240019aee0064042800102160d84050802b016e03cc004804b025500661b78015001e006400d801f802a020408381e88037039405780e30072041c05180d080330dbc00d800707fa02f4134902f01a6058c0d2825100c1005600a82f5003d005601f80350066006c00f8025003200540178167007607bc0a5804b015500be0f7802f017e048c12d813c805f003c0f780e30aee03840c380c104b6023c017813d016200c200ac015004a0304019800f01ca02bc05b80f6802b00d4019800f004a005409c812f01da0384072808701450056012820d002900fe00f8035004a07bc000825b012900e605a810501c900d6068900d004900ce0b8801f000a097c0128001006607bc04a4033803e001412f8025003600cc0f7808e80670cc475888451f3e3ec47aa802f83de02dc045401f804a35dc7b1801e804b040c6bb825b02c5007e00d80010282042c07980fd0109002617380088037028401580b904aa008c0f7825b01350066000805c802f010c024400b8016013c0228e88801300248c54011811201b40228d1a801300f400480a10276140c38d8b27033e0bec87c816b033205ea004c01705f6030417c8dc10142069c0cc85030032003c34680110682002401090b10b0209cc1b490af00ed00660178f711a6a04c407a808303ee3d440ca9018802f370400b90af0276140c27686bf230a3ebc050908b23e2006c02f40179b82)) (q (ReplayFast.packedGroup 3 0x6005857700260002005c02b0005001601b800f04ce00dc0078025001a001401580110bf6005c005800f01aa104400e4011802200da002c00f004a0014063401781ca42fc007822e8017003c0054011801e08742118028801700b400c4003800600440058006800702dc00880030086002c007906a8023003c0728003002e006c01080b71a79000e00885fb0022003c01a80230cfe1124003800f0016000c01880268023003c008801b801e007c01780c6801f003c00480158056005200cc023005600e407c4011803200f2001c0030022000c00d8d1f00a2349a013cd6100e6038a00dc00300f202b478e40198036) (ReplayFast.packedGroup 0 0x600540048007016e0002001c00500050006000803b000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29250 : (runProg 6 (evenMask 217) (s29250,get4 s29250 0) p29250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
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
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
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
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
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
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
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
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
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
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h20 h24 h60 h63 h64 h72 h78 h80 h88 h103 h106 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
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
  have u14 := (R u78 Z671 78)
  have u84 := (R u20 Z989 20)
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
  have good : Claims4 f s29250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R (R Z5004 u12 12) u103 103),Z1095,Z1095⟩,⟨Z1857,Z6080,Z1857,Z1857⟩,⟨(R u49 Z2682 49),(R Z7407 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z172 72),(R Z4116 u12 12),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1323,(R Z5290 u103 103),Z1323,Z1323⟩,⟨Z2068,Z6432,Z2068,Z2068⟩,⟨Z2878,(R Z7521 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u42 42),Z4431,(R (R (R Z485 u12 12) u14 14) u42 42),(R (R (R Z485 u12 12) u14 14) u42 42)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5554,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u106 Z2270 106),(R Z6791 u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3208 u110 110),Z7705,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z747,(R Z4642 u103 103),Z747,Z747⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5723,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),Z7128,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3512,(R Z7839 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1145 u88 88),(R (R Z5030 u12 12) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),Z6156,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,(R Z7449 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4234,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1352,Z5437,Z1352,Z1352⟩,⟨(R u109 Z2122 109),Z6536,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2959 60),Z7541,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z531,Z4494,Z531,Z531⟩,⟨(R u93 Z1492 93),Z5604,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6842,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3316 u124 124),Z7736,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4926 u12 12),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,(R Z5766 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2525 49),(R Z7200 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1194,Z5216,Z1194,Z1194⟩,⟨Z1960,Z6272,Z1960,Z1960⟩,⟨Z2797,(R Z7468 u80 80),Z2797,Z2797⟩⟩,⟨⟨Z320,Z4332,Z320,Z320⟩,⟨Z1383,Z5467,Z1383,Z1383⟩,⟨Z2197,Z6596,Z2197,Z2197⟩,⟨Z3045,Z7559,Z3045,Z3045⟩⟩,⟨⟨Z554,Z4538,Z554,Z554⟩,⟨(R u93 Z1531 93),Z5645,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2393 45),Z6953,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3373,Z7773,Z3373,Z3373⟩⟩,⟨⟨Z981,(R Z4961 u12 12),Z981,Z981⟩,⟨Z1818,(R Z5828 u103 103),Z1818,Z1818⟩,⟨Z2575,Z7307,Z2575,Z2575⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4078 u12 12),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 (R u20 Z1219 20) 24),Z5262,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2031,Z6364,Z2031,Z2031⟩,⟨(R u24 Z2844 24),Z7494,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4364,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1413,Z5512,Z1413,Z1413⟩,⟨Z2229,Z6660,Z2229,Z2229⟩,⟨(R u60 Z3072 60),(R Z7622 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z607,Z4583,Z607,Z607⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5683 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R Z2460 u64 64),Z7082,(R Z2460 u64 64),(R Z2460 u64 64)⟩,⟨Z3427,Z7805,Z3427,Z3427⟩⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R Z4982 u12 12),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1834,Z6008,Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z7363,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3811,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1102,(R Z5010 u12 12),Z1102,Z1102⟩,⟨Z1861,Z6096,Z1861,Z1861⟩,⟨Z2742,(R Z7417 u80 80),Z2742,Z2742⟩⟩,⟨⟨(R u72 Z180 72),Z4198,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1330,Z5305,Z1330,Z1330⟩,⟨(R u72 Z2072 72),(R Z6448 u64 64),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R Z2889 u88 88),Z7525,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u78 Z491 78),Z4446,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5561 u103 103),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2277,Z6803,Z2277,Z2277⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7711 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4687,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5738,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),Z7138,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3550,(R Z7851 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨(R u24 Z1154 24),(R Z5042 u12 12),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1936,Z6184,Z1936,Z1936⟩,⟨Z2774,(R Z7454 u80 80),Z2774,Z2774⟩⟩,⟨⟨(R u72 Z276 72),Z4247,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1356,Z5444,Z1356,Z1356⟩,⟨(R u106 Z2170 106),Z6548,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2990,(R Z7545 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z537 u12 12),Z4515,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5611,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2322 109),Z6850,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,Z7743,Z3320,Z3320⟩⟩,⟨⟨(R u20 Z894 20),(R Z4931 u12 12),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1787,Z5779,Z1787,Z1787⟩,⟨(R u49 Z2532 49),Z7207,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1198 u88 88),Z5226,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1971 u110 110),(R Z6300 u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2810,(R Z7477 u80 80),Z2810,Z2810⟩⟩,⟨⟨(R Z325 u8 8),(R Z4339 u103 103),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1391,Z5476,Z1391,Z1391⟩,⟨Z2204,Z6612,Z2204,Z2204⟩,⟨(R Z3049 u124 124),Z7582,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z558,Z4548,Z558,Z558⟩,⟨(R u93 Z1535 93),Z5658,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2397 45),Z7003,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3382,Z7780,Z3382,Z3382⟩⟩,⟨⟨(R Z986 u84 84),(R Z4967 u12 12),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1822,Z5855,Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z7312,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4084 u12 12),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1278,(R Z5269 u103 103),Z1278,Z1278⟩,⟨Z2036,Z6380,Z2036,Z2036⟩,⟨Z2852,Z7498,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z408 1),Z4384,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1418 20),Z5522,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2237,Z6676,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7689,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z614 u80 80),Z4600,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1590 93),Z5698,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2469,Z7087,Z2469,Z2469⟩,⟨Z3464,Z7810,Z3464,Z3464⟩⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R Z4987 u12 12),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1838,Z6024,Z1838,Z1838⟩,⟨Z2628,Z7371,Z2628,Z2628⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z5016 u12 12),Z1114,Z1114⟩,⟨Z1865,Z6116,Z1865,Z1865⟩,⟨Z2750,(R Z7438 u80 80),Z2750,Z2750⟩⟩,⟨⟨Z194,Z4215,Z194,Z194⟩,⟨Z1342,(R Z5423 u103 103),Z1342,Z1342⟩,⟨(R u72 Z2076 72),Z6508,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u49 Z2895 49),Z7533,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 Z497 78),Z4452,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u29 Z1477 29),Z5577,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2286,Z6813,Z2286,Z2286⟩,⟨Z3305,(R Z7722 u64 64),Z3305,Z3305⟩⟩,⟨⟨Z787,Z4703,Z787,Z787⟩,⟨Z1712,Z5748,Z1712,Z1712⟩,⟨(R u113 Z2516 113),Z7146,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,(R Z5049 u12 12),Z1167,Z1167⟩,⟨Z1945,(R Z6232 u64 64),Z1945,Z1945⟩,⟨Z2782,(R Z7459 u80 80),Z2782,Z2782⟩⟩,⟨⟨(R u72 Z285 72),Z4316,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1360,Z5450,Z1360,Z1360⟩,⟨(R u106 Z2178 106),Z6564,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7549,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z543,Z4520,Z543,Z543⟩,⟨(R u29 Z1504 29),Z5620,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),Z6863,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3333,Z7749,Z3333,Z3333⟩⟩,⟨⟨(R Z932 u84 84),(R Z4952 u12 12),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1799,Z5802,Z1799,Z1799⟩,⟨(R u113 Z2552 113),Z7266,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3632⟩⟩,⟨⟨⟨Z88,(R Z4056 u12 12),Z88,Z88⟩,⟨(R u24 Z1203 24),(R Z5239 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1983,(R Z6328 u80 80),Z1983,Z1983⟩,⟨(R Z2835 u127 127),(R Z7484 u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u72 Z332 72),Z4348,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1400,(R Z5484 u103 103),Z1400,Z1400⟩,⟨Z2211,(R Z6628 u64 64),Z2211,Z2211⟩,⟨(R u60 Z3055 60),Z7592,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z562,(R Z4559 u103 103),Z562,Z562⟩,⟨(R u29 Z1555 29),(R Z5664 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z7029,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3388,(R Z7786 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z4971 u12 12) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1826,Z5968,Z1826,Z1826⟩,⟨(R u49 Z2590 49),Z7316,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4092 u12 12) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),Z5275,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2044,Z6396,Z2044,Z2044⟩,⟨(R Z2861 u64 64),Z7513,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4402,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1426 60),Z5537,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2241,Z6692,Z2241,Z2241⟩,⟨(R (R Z3179 u61 61) u64 64),Z7694,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z714 78),Z4608,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u24 Z1623 24),Z5711,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R (R Z2485 u80 80) u110 110),Z7091,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3472,(R Z7822 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u20 Z1013 20),(R Z4993 u12 12),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1849,(R Z6044 u80 80),Z1849,Z1849⟩,⟨Z2660,(R Z7398 u80 80),Z2660,Z2660⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,(R Z5023 u12 12),Z1140,Z1140⟩,⟨Z1869,Z6136,Z1869,Z1869⟩,⟨Z2755,(R Z7445 u80 80),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z227 65),(R Z4222 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1347,Z5432,Z1347,Z1347⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6524,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2933 113),Z7537,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 Z502 78),Z4470,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1486 93),Z5598,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),(R Z6838 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7732 u64 64),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4922 u12 12),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1736 u42 42),Z5759,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2521 113),(R Z7169 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1190,Z5211,Z1190,Z1190⟩,⟨Z1949,Z6252,Z1949,Z1949⟩,⟨Z2786,(R Z7463 u80 80),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z289 72),Z4326,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1370,Z5459,Z1370,Z1370⟩,⟨(R (R u106 Z2185 106) u110 110),Z6580,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u60 Z3009 60),Z7553,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z547,Z4531,Z547,Z547⟩,⟨(R u93 Z1527 93),(R Z5628 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),(R Z6938 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3352,Z7761,Z3352,Z3352⟩⟩,⟨⟨(R u20 Z941 20),(R Z4956 u12 12),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1813 u103 103),Z5809,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2556 113),(R Z7286 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4066 u12 12),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1210 24),Z5253,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1998,(R Z6344 u80 80),Z1998,Z1998⟩,⟨(R (R Z2839 u103 103) u127 127),Z7490,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u72 Z386 72),Z4355,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1409,Z5499,Z1409,Z1409⟩,⟨Z2217,Z6645,Z2217,Z2217⟩,⟨(R u60 Z3062 60),Z7608,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z599,Z4568,Z599,Z599⟩,⟨(R u29 Z1565 29),Z5670,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2453,(R Z7068 u80 80),Z2453,Z2453⟩,⟨Z3417,Z7801,Z3417,Z3417⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R Z4977 u12 12),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1830,Z5992,Z1830,Z1830⟩,⟨(R u113 Z2604 113),Z7353,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4104 u12 12),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,Z5283,Z1307,Z1307⟩,⟨(R Z2054 u8 8),Z6416,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2871,Z7517,Z2871,Z2871⟩⟩,⟨⟨Z459,Z4422,Z459,Z459⟩,⟨Z1442,Z5545,Z1442,Z1442⟩,⟨(R u60 Z2250 60),Z6704,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3183 u61 61),Z7699,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R Z4627 u103 103),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5717 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2495 49),Z7099,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3501,(R Z7832 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4998 u12 12),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1853,Z6064,Z1853,Z1853⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7403 u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1096 24),(R Z5006 u12 12),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1858,Z6084,Z1858,Z1858⟩,⟨(R u113 Z2708 113),(R Z7408 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z174 72),Z4194,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1327,Z5299,Z1327,Z1327⟩,⟨(R u72 Z2069 72),Z6436,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2880,Z7522,Z2880,Z2880⟩⟩,⟨⟨(R u78 Z486 78),Z4432,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1462 u124 124),Z5555,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u106 Z2272 106),Z6795,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3209 u110 110),Z7706,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z748,(R Z4643 u103 103),Z748,Z748⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5726 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),Z7131,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3531,Z7844,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3831,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1147 u88 88),(R (R Z5031 u12 12) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1906 109),Z6160,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2771,(R Z7451 u80 80),Z2771,Z2771⟩⟩,⟨⟨(R Z270 u8 8),Z4235,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1353,Z5438,Z1353,Z1353⟩,⟨(R u106 Z2164 106),Z6540,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u106 Z2978 106),Z7542,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z533 u12 12),Z4498,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1493 93),Z5606,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),(R Z6847 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,(R Z7740 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4927 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,Z5774,Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z7202,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1195 u88 88),Z5217,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1962,Z6280,Z1962,Z1962⟩,⟨(R u63 Z2801 63),(R Z7472 u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z321 u8 8),Z4334,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1384,Z5468,Z1384,Z1384⟩,⟨Z2198,(R Z6600 u64 64),Z2198,Z2198⟩,⟨(R (R Z3046 u124 124) u127 127),Z7562,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z555,Z4539,Z555,Z555⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5648,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6992,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3375,(R Z7775 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z983 u84 84),(R Z4962 u12 12),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1819,(R Z5830 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z7309,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4079 u12 12),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5263,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2032,Z6368,Z2032,Z2032⟩,⟨Z2846,Z7495,Z2846,Z2846⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4370,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1414,(R Z5513 u103 103),Z1414,Z1414⟩,⟨Z2232,Z6664,Z2232,Z2232⟩,⟨(R (R u60 Z3074 60) u64 64),Z7625,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z611,(R Z4591 u103 103),Z611,Z611⟩,⟨(R u93 Z1580 93),Z5693,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2461 u64 64),Z7084,(R Z2461 u64 64),(R Z2461 u64 64)⟩,⟨Z3460,Z7806,Z3460,Z3460⟩⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R (R Z4983 u12 12) u103 103),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1835,Z6012,Z1835,Z1835⟩,⟨(R u113 Z2615 113),Z7364,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3813,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1107 24),(R Z5012 u12 12),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1862,(R Z6100 u64 64),Z1862,Z1862⟩,⟨Z2744,(R Z7418 u80 80),Z2744,Z2744⟩⟩,⟨⟨Z182,Z4210,Z182,Z182⟩,⟨Z1331,Z5308,Z1331,Z1331⟩,⟨Z2073,Z6496,Z2073,Z2073⟩,⟨(R Z2890 u88 88),Z7526,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4447,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u29 Z1471 29),(R Z5562 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u106 Z2279 106),(R Z6805 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7712,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4694,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5741,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),Z7139,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1155 24),(R Z5043 u12 12),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1937,Z6192,Z1937,Z1937⟩,⟨Z2775,(R Z7455 u80 80),Z2775,Z2775⟩⟩,⟨⟨(R u72 Z277 72),Z4248,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1357,Z5445,Z1357,Z1357⟩,⟨(R u106 Z2171 106),Z6552,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z2991 106),Z7546,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z539,Z4516,Z539,Z539⟩,⟨Z1500,Z5612,Z1500,Z1500⟩,⟨(R u109 Z2323 109),(R Z6855 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3321,Z7745,Z3321,Z3321⟩⟩,⟨⟨Z908,(R Z4932 u12 12),Z908,Z908⟩,⟨Z1788,Z5781,Z1788,Z1788⟩,⟨(R u113 Z2549 113),Z7209,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1199 u88 88),(R Z5227 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1972 u110 110),(R Z6312 u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2817,(R Z7479 u80 80),Z2817,Z2817⟩⟩,⟨⟨(R u72 Z328 72),(R Z4340 u103 103),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1394,Z5477,Z1394,Z1394⟩,⟨Z2205,Z6616,Z2205,Z2205⟩,⟨(R (R Z3050 u124 124) u127 127),Z7583,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z559,Z4554,Z559,Z559⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5659,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7006,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3384,(R Z7781 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z988,(R Z4968 u12 12),Z988,Z988⟩,⟨Z1823,Z5864,Z1823,Z1823⟩,⟨(R u49 Z2587 49),Z7313,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4087 u12 12),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),Z5271,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2038,Z6384,Z2038,Z2038⟩,⟨(R u24 Z2853 24),Z7499,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u1 Z420 1),Z4387,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1420 60),(R Z5524 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2238,Z6680,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7690,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z616 u80 80),Z4603,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1591 93),Z5700,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2478,Z7088,Z2478,Z2478⟩,⟨Z3465,(R Z7811 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R Z4989 u12 12),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1845,(R Z6028 u64 64),Z1845,Z1845⟩,⟨(R u60 Z2645 60),Z7377,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1120,(R Z5017 u12 12),Z1120,Z1120⟩,⟨Z1866,Z6120,Z1866,Z1866⟩,⟨Z2752,(R Z7442 u80 80),Z2752,Z2752⟩⟩,⟨⟨(R u1 Z195 1),Z4216,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1344,Z5425,Z1344,Z1344⟩,⟨(R Z2077 u103 103),Z6512,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u49 Z2908 49),Z7534,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4454,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5579,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2293 u124 124),Z6815,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3306,Z7725,Z3306,Z3306⟩⟩,⟨⟨(R (R (R Z798 u8 8) u12 12) u14 14),Z4704,(R (R (R Z798 u8 8) u12 12) u14 14),(R (R (R Z798 u8 8) u12 12) u14 14)⟩,⟨(R Z1733 u42 42),(R Z5753 u103 103),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2517 113),Z7152,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1174,(R Z5052 u12 12),Z1174,Z1174⟩,⟨Z1946,(R Z6236 u80 80),Z1946,Z1946⟩,⟨Z2783,(R (R Z7460 u64 64) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z286 72),Z4318,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1363,Z5454,Z1363,Z1363⟩,⟨(R u106 Z2182 106),(R Z6568 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7550,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z544,(R Z4523 u103 103),Z544,Z544⟩,⟨(R u29 Z1505 29),Z5621,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),(R Z6868 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3335,(R Z7753 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R Z933 u84 84),(R Z4953 u12 12),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1800,Z5803,Z1800,Z1800⟩,⟨(R u113 Z2553 113),Z7272,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4062 u12 12),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1205 24),Z5242,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1984,(R Z6332 u80 80),Z1984,Z1984⟩,⟨(R Z2836 u103 103),(R (R Z7485 u64 64) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u72 Z334 72),Z4350,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1406,(R Z5486 u103 103),Z1406,Z1406⟩,⟨Z2212,Z6632,Z2212,Z2212⟩,⟨(R u60 Z3056 60),Z7599,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z563,(R Z4560 u103 103),Z563,Z563⟩,⟨(R u29 Z1556 29),Z5666,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z7039,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3390,Z7789,Z3390,Z3390⟩⟩,⟨⟨(R u20 Z993 20),(R Z4973 u12 12),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1827,Z5976,Z1827,Z1827⟩,⟨(R u49 Z2591 49),Z7317,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4099 u12 12),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),Z5279,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2051,(R Z6400 u64 64),Z2051,Z2051⟩,⟨Z2867,Z7514,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z446 65),Z4407,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5540,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2242,Z6693,Z2242,Z2242⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7696 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4614,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R Z1629 u64 64),Z5712,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R Z2487 u80 80) u110 110),Z7092,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,⟨Z3495,Z7823,Z3495,Z3495⟩⟩,⟨⟨Z1042,(R (R Z4994 u12 12) u103 103),Z1042,Z1042⟩,⟨Z1850,Z6048,Z1850,Z1850⟩,⟨(R Z2675 u124 124),(R Z7400 u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1142 u88 88),(R Z5024 u12 12),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1870,Z6140,Z1870,Z1870⟩,⟨Z2757,(R Z7446 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z233 65),(R Z4223 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1348,Z5433,Z1348,Z1348⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6525,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u113 Z2934 113),(R Z7538 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4471,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u93 Z1488 93),Z5599,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2301 45),Z6839,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7733,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4923 u12 12),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1737 u42 42),(R Z5762 u103 103),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2522,Z7174,Z2522,Z2522⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1191,Z5212,Z1191,Z1191⟩,⟨Z1950,Z6256,Z1950,Z1950⟩,⟨Z2787,(R Z7464 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z291 78),Z4327,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1376,Z5462,Z1376,Z1376⟩,⟨(R (R u106 Z2187 106) u110 110),Z6584,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3011 63),Z7554,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z548,Z4532,Z548,Z548⟩,⟨(R u93 Z1528 93),Z5639,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2384 45),(R Z6944 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3353,Z7769,Z3353,Z3353⟩⟩,⟨⟨Z962,(R Z4957 u12 12),Z962,Z962⟩,⟨(R Z1814 u103 103),Z5812,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2557 113),(R Z7293 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4067 u12 12),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5258,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2001,(R (R Z6348 u64 64) u80 80),Z2001,Z2001⟩,⟨Z2840,Z7491,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z392 72),Z4356,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1410,Z5501,Z1410,Z1410⟩,⟨Z2223,Z6648,Z2223,Z2223⟩,⟨(R u60 Z3066 60),Z7612,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z600,Z4572,Z600,Z600⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5675,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2456 u64 64),(R Z7074 u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3422,(R Z7802 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u20 Z997 20),(R Z4979 u12 12),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1831,Z5996,Z1831,Z1831⟩,⟨(R u113 Z2605 113),Z7356,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3696⟩⟩,⟨⟨⟨Z139,(R Z4105 u12 12),Z139,Z139⟩,⟨Z1311,(R Z5286 u103 103),Z1311,Z1311⟩,⟨(R Z2055 u8 8),Z6420,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2872,Z7518,Z2872,Z2872⟩⟩,⟨⟨(R (R (R Z481 u12 12) u14 14) u42 42),Z4424,(R (R (R Z481 u12 12) u14 14) u42 42),(R (R (R Z481 u12 12) u14 14) u42 42)⟩,⟨Z1445,Z5546,Z1445,Z1445⟩,⟨(R u60 Z2259 60),(R Z6708 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3195,Z7700,Z3195,Z3195⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R Z4628 u103 103),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5719,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),Z7103,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3503,Z7834,Z3503,Z3503⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5000 u12 12),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,Z6068,Z1854,Z1854⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7404 u80 80),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1098 24),(R Z5007 u12 12),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1859,Z6088,Z1859,Z1859⟩,⟨(R u113 Z2713 113),(R Z7409 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z176,Z4195,Z176,Z176⟩,⟨Z1328,Z5301,Z1328,Z1328⟩,⟨Z2070,Z6440,Z2070,Z2070⟩,⟨Z2883,Z7523,Z2883,Z2883⟩⟩,⟨⟨Z488,Z4434,Z488,Z488⟩,⟨(R (R Z1463 u84 84) u124 124),Z5557,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2273,Z6798,Z2273,Z2273⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7707,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z750,(R Z4644 u103 103),Z750,Z750⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5727 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),Z7132,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3533,Z7846,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,(R (R Z5032 u12 12) u103 103),Z1148,Z1148⟩,⟨(R Z1920 u103 103),Z6164,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2772,(R (R Z7452 u64 64) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4239,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1354,Z5439,Z1354,Z1354⟩,⟨(R u106 Z2165 106),Z6541,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2979,Z7543,Z2979,Z2979⟩⟩,⟨⟨(R Z534 u12 12),Z4506,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1495 93),Z5608,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),Z6848,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,Z7741,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4928 u12 12),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,Z5775,Z1770,Z1770⟩,⟨(R u49 Z2530 49),Z7204,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1196 u88 88),Z5218,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1963,(R Z6292 u64 64),Z1963,Z1963⟩,⟨(R u63 Z2804 63),(R (R Z7473 u64 64) u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z322 u8 8),Z4335,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1385,Z5469,Z1385,Z1385⟩,⟨Z2199,Z6604,Z2199,Z2199⟩,⟨(R (R Z3047 u124 124) u127 127),Z7564,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z556,Z4546,Z556,Z556⟩,⟨(R u93 Z1533 93),Z5653,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),Z6995,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3376,Z7776,Z3376,Z3376⟩⟩,⟨⟨(R Z984 u84 84),(R Z4964 u12 12),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1820,(R Z5833 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2578 49),Z7310,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4080 u12 12),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1255 29),Z5266,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2033,Z6372,Z2033,Z2033⟩,⟨(R u24 Z2847 24),Z7496,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4374,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u20 Z1415 20),Z5515,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2235,Z6668,Z2235,Z2235⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7629 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4592 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1581 93),Z5694,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2466,Z7085,Z2466,Z2466⟩,⟨Z3462,Z7808,Z3462,Z3462⟩⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R Z4985 u12 12),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1836,Z6016,Z1836,Z1836⟩,⟨(R u113 Z2616 113),Z7365,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3816,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1108 24),(R (R Z5013 u12 12) u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1863,Z6108,Z1863,Z1863⟩,⟨Z2748,(R Z7421 u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u72 Z185 72),Z4211,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1333,Z5418,Z1333,Z1333⟩,⟨(R u72 Z2074 72),Z6500,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z2891 u88 88),Z7531,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u106 Z495 106),Z4448,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1473 29),(R Z5564 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2281 106),Z6807,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7716,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4696,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5743,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z7140,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1158 24),(R Z5045 u12 12),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1940,Z6200,Z1940,Z1940⟩,⟨Z2776,(R Z7456 u80 80),Z2776,Z2776⟩⟩,⟨⟨(R u78 Z282 78),Z4314,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1358,(R Z5446 u103 103),Z1358,Z1358⟩,⟨(R u106 Z2176 106),Z6556,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2994 u124 124),Z7547,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z541,Z4518,Z541,Z541⟩,⟨(R u29 Z1501 29),Z5613,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z6856,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,(R Z7747 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R Z930 u84 84),(R Z4933 u12 12),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1789,Z5784,Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z7242,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,Z5237,Z1200,Z1200⟩,⟨(R Z1974 u110 110),(R Z6316 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2820,(R Z7481 u80 80),Z2820,Z2820⟩⟩,⟨⟨(R u72 Z329 72),Z4346,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1395,Z5479,Z1395,Z1395⟩,⟨Z2209,Z6620,Z2209,Z2209⟩,⟨(R Z3051 u127 127),(R Z7587 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z560,Z4555,Z560,Z560⟩,⟨Z1553,Z5661,Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z7016,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3385,Z7782,Z3385,Z3385⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z4969 u12 12),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1824,Z5956,Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z7314,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4088 u12 12),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),Z5272,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,Z6388,Z2041,Z2041⟩,⟨(R u24 Z2856 24),(R Z7500 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4391 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5526,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2239,Z6684,Z2239,Z2239⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7691,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z617 u80 80),Z4604,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1593 93),Z5708,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2483 u80 80) u110 110),Z7089,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3469,Z7818,Z3469,Z3469⟩⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R Z4991 u12 12),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1847,Z6032,Z1847,Z1847⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7383,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,(R Z5019 u12 12),Z1127,Z1127⟩,⟨Z1867,Z6128,Z1867,Z1867⟩,⟨Z2753,(R (R Z7443 u64 64) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z221 65),Z4219,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1345,Z5426,Z1345,Z1345⟩,⟨Z2083,Z6516,Z2083,Z2083⟩,⟨(R u113 Z2921 113),Z7535,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4462,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u93 Z1484 93),(R Z5590 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),(R Z6817 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3310,(R Z7729 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R (R (R Z799 u8 8) u12 12) u14 14),Z4715,(R (R (R Z799 u8 8) u12 12) u14 14),(R (R (R Z799 u8 8) u12 12) u14 14)⟩,⟨(R Z1734 u42 42),Z5756,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2518 113),Z7158,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1186,Z5209,Z1186,Z1186⟩,⟨Z1947,Z6240,Z1947,Z1947⟩,⟨Z2784,(R Z7461 u80 80),Z2784,Z2784⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z4322,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1368,Z5455,Z1368,Z1368⟩,⟨(R (R u106 Z2183 106) u110 110),Z6572,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7551 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z545,(R Z4524 u103 103),Z545,Z545⟩,⟨(R u29 Z1507 29),Z5623,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),(R Z6873 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3339,Z7754,Z3339,Z3339⟩⟩,⟨⟨Z934,(R Z4954 u12 12),Z934,Z934⟩,⟨Z1811,Z5805,Z1811,Z1811⟩,⟨(R u113 Z2554 113),Z7278,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4063 u12 12),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5248,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1987,(R Z6336 u80 80),Z1987,Z1987⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7486 u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u72 Z380 72),Z4351,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1407,Z5494,Z1407,Z1407⟩,⟨Z2214,Z6636,Z2214,Z2214⟩,⟨(R u60 Z3060 60),Z7600,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z593,Z4566,Z593,Z593⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5667,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2435,Z7047,Z2435,Z2435⟩,⟨Z3412,Z7792,Z3412,Z3412⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z4974 u12 12),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1828,Z5980,Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z7318,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4100 u12 12),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1299 93),Z5280,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2052 u8 8),Z6408,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2868,Z7515,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z447 65),Z4414,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5542,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2247,Z6696,Z2247,Z2247⟩,⟨(R (R Z3181 u61 61) u64 64),Z7697,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4615,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨Z1639,Z5713,Z1639,Z1639⟩,⟨(R u49 Z2490 49),Z7093,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3498,Z7825,Z3498,Z3498⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4996 u12 12),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1851,Z6052,Z1851,Z1851⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7401 u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1143 u88 88),(R Z5025 u12 12),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,Z6148,Z1871,Z1871⟩,⟨Z2762,(R Z7447 u80 80),Z2762,Z2762⟩⟩,⟨⟨(R Z244 u77 77),(R Z4224 u103 103),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1349,Z5434,Z1349,Z1349⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6528,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2942,Z7539,Z2942,Z2942⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4476,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u93 Z1489 93),(R Z5600 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2305 45),Z6840,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3314 u127 127),Z7734,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4924 u12 12),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u106 Z1749 106),(R Z5763 u103 103),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2523 49),(R Z7188 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1192,Z5213,Z1192,Z1192⟩,⟨Z1954,Z6260,Z1954,Z1954⟩,⟨(R u63 Z2795 63),(R Z7466 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u78 Z293 78),Z4328,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1380,Z5464,Z1380,Z1380⟩,⟨(R (R u106 Z2188 106) u110 110),Z6588,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u63 Z3018 63),Z7555,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z550,Z4535,Z550,Z550⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5641,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6950,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3359,Z7770,Z3359,Z3359⟩⟩,⟨⟨Z979,(R (R Z4958 u12 12) u103 103),Z979,Z979⟩,⟨Z1815,(R Z5823 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2558 113),(R Z7298 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4071 u12 12),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5259,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2003,Z6352,Z2003,Z2003⟩,⟨Z2841,Z7492,Z2841,Z2841⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4362,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1411,Z5504,Z1411,Z1411⟩,⟨Z2224,(R Z6652 u64 64),Z2224,Z2224⟩,⟨(R u60 Z3067 60),Z7613,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z605,Z4575,Z605,Z605⟩,⟨(R u29 Z1567 29),Z5676,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2458 u64 64),(R Z7076 u80 80),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3424,Z7803,Z3424,Z3424⟩⟩,⟨⟨(R u20 Z998 20),(R Z4980 u12 12),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1832,Z6000,Z1832,Z1832⟩,⟨(R u113 Z2612 113),Z7357,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3704⟩⟩,⟨⟨⟨Z141,(R Z4107 u12 12),Z141,Z141⟩,⟨Z1315,(R Z5287 u103 103),Z1315,Z1315⟩,⟨(R Z2056 u8 8),Z6424,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2874,Z7519,Z2874,Z2874⟩⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u42 42),Z4426,(R (R (R Z482 u12 12) u14 14) u42 42),(R (R (R Z482 u12 12) u14 14) u42 42)⟩,⟨Z1451,Z5547,Z1451,Z1451⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6712 u64 64),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3197,Z7702,Z3197,Z3197⟩⟩,⟨⟨Z724,(R Z4635 u103 103),Z724,Z724⟩,⟨(R (R Z1657 u80 80) u88 88),Z5720,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),(R Z7106 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,Z7835,Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5002 u12 12),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1855,Z6072,Z1855,Z1855⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7405 u80 80),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3810,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1099 24),(R Z5008 u12 12),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1860,Z6092,Z1860,Z1860⟩,⟨Z2734,(R (R Z7410 u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z178 72),Z4196,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1329,Z5303,Z1329,Z1329⟩,⟨(R u72 Z2071 72),Z6444,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2887,Z7524,Z2887,Z2887⟩⟩,⟨⟨(R u106 Z489 106),(R Z4440 u103 103),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5560 u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2275,Z6801,Z2275,Z2275⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7710,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4679,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5730 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),Z7137,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3540,(R Z7848 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1149 24),(R (R Z5034 u12 12) u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1924,(R Z6168 u64 64),Z1924,Z1924⟩,⟨Z2773,(R Z7453 u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z4246,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1355,Z5441,Z1355,Z1355⟩,⟨(R u106 Z2166 106),Z6544,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2989 106),Z7544,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z536 u12 12),Z4507,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1497 93),(R Z5609 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),Z6849,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3319,Z7742,Z3319,Z3319⟩⟩,⟨⟨Z883,(R (R Z4929 u12 12) u103 103),Z883,Z883⟩,⟨Z1786,Z5777,Z1786,Z1786⟩,⟨(R u49 Z2531 49),Z7206,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1197 u88 88),Z5220,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,(R Z6296 u80 80),Z1969,Z1969⟩,⟨(R u63 Z2807 63),(R Z7474 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z323 u8 8),Z4336,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1388,Z5471,Z1388,Z1388⟩,⟨Z2203,Z6608,Z2203,Z2203⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7566 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z557,Z4547,Z557,Z557⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5654,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6996,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3378,Z7777,Z3378,Z3378⟩⟩,⟨⟨(R Z985 u84 84),(R Z4966 u12 12),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1821,Z5853,Z1821,Z1821⟩,⟨(R u49 Z2579 49),Z7311,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4083 u12 12),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1260 29),Z5268,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2035,Z6376,Z2035,Z2035⟩,⟨(R u24 Z2850 24),Z7497,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z406,Z4378,Z406,Z406⟩,⟨(R u60 Z1417 60),Z5521,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2236,(R Z6672 u64 64),Z2236,Z2236⟩,⟨(R (R u60 Z3078 60) u64 64),Z7688,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4599,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1582 93),Z5696,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2467,Z7086,Z2467,Z2467⟩,⟨Z3463,Z7809,Z3463,Z3463⟩⟩,⟨⟨(R u20 Z1003 20),(R Z4986 u12 12),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1837,Z6020,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z7370,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1111 24),(R Z5015 u12 12),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1864,(R Z6112 u80 80),Z1864,Z1864⟩,⟨Z2749,(R Z7437 u80 80),Z2749,Z2749⟩⟩,⟨⟨(R Z191 u84 84),Z4212,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1337,Z5421,Z1337,Z1337⟩,⟨(R u72 Z2075 72),Z6504,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R Z2892 u88 88),Z7532,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u78 Z496 78),Z4450,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u29 Z1475 29),Z5573,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u106 Z2283 106),Z6810,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3304,Z7718,Z3304,Z3304⟩⟩,⟨⟨(R Z776 u77 77),Z4702,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5745,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z7145,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1161,(R Z5047 u12 12),Z1161,Z1161⟩,⟨Z1943,Z6212,Z1943,Z1943⟩,⟨Z2781,(R Z7457 u80 80),Z2781,Z2781⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z4315,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1359,Z5449,Z1359,Z1359⟩,⟨(R u106 Z2177 106),Z6560,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2999,Z7548,Z2999,Z2999⟩⟩,⟨⟨Z542,Z4519,Z542,Z542⟩,⟨(R u29 Z1502 29),Z5615,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6857,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3331,Z7748,Z3331,Z3331⟩⟩,⟨⟨(R Z931 u84 84),(R Z4935 u12 12),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1791,(R Z5792 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2551 113),Z7251,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4055 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5238,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R Z1976 u110 110),(R Z6320 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7482 u64 64) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u72 Z331 72),Z4347,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1396,(R Z5483 u103 103),Z1396,Z1396⟩,⟨Z2210,Z6624,Z2210,Z2210⟩,⟨(R u60 Z3054 60),Z7588,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z561,Z4556,Z561,Z561⟩,⟨(R u29 Z1554 29),Z5663,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),Z7022,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3386,Z7785,Z3386,Z3386⟩⟩,⟨⟨(R u20 Z991 20),(R Z4970 u12 12),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1825,Z5960,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z7315,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4091 u12 12) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),Z5273,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2042,Z6392,Z2042,Z2042⟩,⟨(R u24 Z2859 24),Z7512,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4392 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1424 20),Z5532,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2240,(R Z6688 u64 64),Z2240,Z2240⟩,⟨Z3158,Z7692,Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4607,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1606,(R Z5709 u103 103),Z1606,Z1606⟩,⟨(R (R Z2484 u80 80) u110 110),Z7090,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3471,Z7821,Z3471,Z3471⟩⟩,⟨⟨(R u20 Z1009 20),(R Z4992 u12 12),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1848,Z6036,Z1848,Z1848⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7390,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3824,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1138,(R (R Z5021 u12 12) u103 103),Z1138,Z1138⟩,⟨Z1868,Z6132,Z1868,Z1868⟩,⟨Z2754,(R Z7444 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z226 65),Z4220,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1346,Z5431,Z1346,Z1346⟩,⟨(R Z2107 u42 42),Z6520,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2928 113),Z7536,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u106 Z501 106),Z4463,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u93 Z1485 93),Z5594,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),Z6834,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7731 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z802 u8 8) u12 12),Z4716,(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨Z1735,Z5757,Z1735,Z1735⟩,⟨(R u113 Z2519 113),Z7165,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1187,Z5210,Z1187,Z1187⟩,⟨Z1948,Z6244,Z1948,Z1948⟩,⟨Z2785,(R Z7462 u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4324,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1369,Z5458,Z1369,Z1369⟩,⟨(R (R u106 Z2184 106) u110 110),Z6576,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u60 Z3007 60),Z7552,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z546,Z4530,Z546,Z546⟩,⟨(R u29 Z1509 29),(R Z5627 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z6876,Z2382,Z2382⟩,⟨Z3351,(R Z7758 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z936,(R Z4955 u12 12),Z936,Z936⟩,⟨(R Z1812 u103 103),Z5807,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2555 113),Z7285,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4064 u12 12),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u20 Z1208 20) 24),(R Z5250 u103 103),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z1996,(R Z6340 u80 80),Z1996,Z1996⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7488 u64 64) u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u72 Z383 72),Z4354,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1408,Z5495,Z1408,Z1408⟩,⟨Z2215,Z6644,Z2215,Z2215⟩,⟨(R u60 Z3061 60),Z7607,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z594,Z4567,Z594,Z594⟩,⟨(R u29 Z1564 29),Z5668,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2446,Z7054,Z2446,Z2446⟩,⟨Z3413,Z7797,Z3413,Z3413⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z4975 u12 12),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1829,Z5988,Z1829,Z1829⟩,⟨(R u113 Z2603 113),Z7347,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4103 u12 12),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1304,Z5281,Z1304,Z1304⟩,⟨(R Z2053 u8 8),Z6412,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2869,Z7516,Z2869,Z2869⟩⟩,⟨⟨(R Z455 u77 77),Z4415,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1440,(R Z5543 u103 103),Z1440,Z1440⟩,⟨(R u60 Z2248 60),(R Z6700 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7698,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4616,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨Z1645,Z5715,Z1645,Z1645⟩,⟨(R u49 Z2491 49),(R Z7094 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3500,(R Z7829 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4997 u12 12),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1852,Z6060,Z1852,Z1852⟩,⟨(R Z2677 u84 84),(R Z7402 u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1144 u88 88),(R Z5027 u12 12),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1873 45),Z6152,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2763,(R Z7448 u80 80),Z2763,Z2763⟩⟩,⟨⟨Z247,Z4231,Z247,Z247⟩,⟨Z1351,(R Z5435 u103 103),Z1351,Z1351⟩,⟨(R u109 Z2121 109),(R Z6532 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,Z7540,Z2946,Z2946⟩⟩,⟨⟨Z512,Z4492,Z512,Z512⟩,⟨(R u93 Z1490 93),Z5603,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z6841,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7735,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4925 u12 12),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u106 Z1753 106),(R Z5764 u103 103),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2524 49),(R Z7196 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,(R Z5214 u103 103),Z1193,Z1193⟩,⟨Z1957,Z6264,Z1957,Z1957⟩,⟨(R u63 Z2796 63),(R (R Z7467 u64 64) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z300,Z4331,Z300,Z300⟩,⟨Z1382,(R Z5465 u103 103),Z1382,Z1382⟩,⟨Z2189,Z6592,Z2189,Z2189⟩,⟨Z3041,(R Z7556 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z551,Z4536,Z551,Z551⟩,⟨(R u93 Z1530 93),Z5643,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),Z6951,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3372,Z7771,Z3372,Z3372⟩⟩,⟨⟨Z980,(R Z4960 u12 12),Z980,Z980⟩,⟨(R Z1817 u103 103),(R Z5824 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2574,(R Z7305 u80 80),Z2574,Z2574⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4072 u12 12),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1216 24),(R Z5260 u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2030,Z6360,Z2030,Z2030⟩,⟨Z2843,Z7493,Z2843,Z2843⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4363,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1412,Z5510,Z1412,Z1412⟩,⟨Z2225,Z6656,Z2225,Z2225⟩,⟨(R u60 Z3068 60),Z7618,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z606,Z4576,Z606,Z606⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5682 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2459 u64 64),(R Z7080 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3425,Z7804,Z3425,Z3425⟩⟩,⟨⟨(R u20 Z999 20),(R Z4981 u12 12),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1833,Z6004,Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z7362,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4115 u12 12),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1321,(R Z5288 u103 103),Z1321,Z1321⟩,⟨Z2067,Z6428,Z2067,Z2067⟩,⟨Z2877,Z7520,Z2877,Z2877⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4428,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1460 u84 84),Z5549,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u106 Z2269 106),(R Z6788 u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3207 u110 110),(R Z7704 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z729,(R Z4636 u103 103),Z729,Z729⟩,⟨(R (R Z1658 u80 80) u88 88),Z5721,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),Z7122,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3506,(R Z7836 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z1091,(R Z5003 u12 12),Z1091,Z1091⟩,⟨Z1856,Z6076,Z1856,Z1856⟩,⟨Z2681,(R Z7406 u80 80),Z2681,Z2681⟩,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29250 ok29250)
