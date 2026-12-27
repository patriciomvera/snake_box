import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s35547 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 1071986461069115440) (lf 57349)) (node (lf 127554691580068) (lf 7527055294175667142684) (lf 127554691580068) (lf 127554691580068)) (node (lf 990906280989769868) (lf 8265096208204882935862) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1144045712696983726) (lf 1071975468972752984) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9597722763) (lf 1144006675268616232) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 8264925063722461151272) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419557713788998) (lf 1130493675550572552) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9372058511608756486326) (lf 1153035862943596552) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 810733704834072708) (lf 1008905279020490804) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 417835) (lf 7379517379178834346028) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 738675560972320788) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 972858889278455828) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414894044227608610) (lf 954875276826345539) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 8265060175009817395246) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1130537658029604902) (lf 7047274535) (lf 7047274535)) (node (lf 3539277) (lf 8560036937906308562980) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1597579) (lf 819744752848519196) (lf 130855843250256) (lf 1597579)) (node (lf 24741897609229) (lf 7896026204447548293148) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448841) (lf 7896125303430559924288) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 1108016360619688046) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758472325) (lf 963864884028997667) (lf 13758472325) (lf 13758472325)) (node (lf 99517816152213) (lf 7896026211044618059816) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 1130534357481406472) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140753864818904) (lf 6051198666989325418510) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 117657878806662) (lf 963870386754863158) (lf 117657878806662) (lf 117657878806662)) (node (lf 2056347) (lf 7896107278036934131756) (lf 2056347) (lf 2056347)) (node (lf 17248821471) (lf 738675561106538518) (lf 17248821471) (lf 17248821471)) (node (lf 3391773) (lf 1153049057888632852) (lf 3391773) (lf 3391773))) (node (node (lf 8412526040113556504708) (lf 1008922871206674499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 8264961099116549947444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 138004682096688) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539287) (lf 1153030367264423972) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1105927) (lf 963877533110681628) (lf 17181818990) (lf 1105927)) (node (lf 8707709974640019669132) (lf 7822338307344378200092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 9371864833728054919240) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576213) (lf 8707538817509052563464) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95667109314694) (lf 864786796906020910) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424633258023) (lf 9371846801737359360040) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384981) (lf 936833944040112140) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513900345000124) (lf 1153011674090078222) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269907) (lf 918839882200670272) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 9372080991117006307372) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 140747891458070) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 1153012774138593302) (lf 3211559) (lf 3211559))) (node (node (lf 127005875298439) (lf 1144037459110920259) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035271) (lf 7822338320538517733428) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 15973179502) (lf 1941613) (lf 1941613)) (node (lf 3260771) (lf 114360350015526) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13355835527) (lf 819747502097350696) (lf 8781695128555888640080) (lf 13355835527)) (node (lf 855780147877691534) (lf 6715389554328785485864) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1531287650685304852) (lf 9371909871923351961676) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 13798732086116386390070) (lf 972852292208689160) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 14161191059) (lf 1144009973803499566) (lf 14161191059) (lf 14161191059)) (node (lf 3691421737) (lf 7379481350381815316524) (lf 3691421737) (lf 3691421737)) (node (lf 1827027) (lf 891797947900542990) (lf 1827027) (lf 1827027)) (node (lf 141304359002337) (lf 1153040261392826382) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 157234323701774) (lf 1144021520621748288) (lf 157234323701774) (lf 157234323701774)) (node (lf 8523341871) (lf 9297978763947629002798) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 140748495478820) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 1153030366324899862) (lf 3391803) (lf 3391803))) (node (node (lf 57727112241161) (lf 9371702679952213475356) (lf 57727112241161) (lf 57727112241161)) (node (lf 630859) (lf 7527136373262611120182) (lf 630859) (lf 630859)) (node (lf 1067481769849749676) (lf 1098987171132375110) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3277175) (lf 1062958370958917680) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 77978150488493595035746308) (lf 756694358065217564) (lf 140753998102576) (lf 77978150488493595035746308)) (node (lf 127554691563656) (lf 9297942725255005323292) (lf 127554691563656) (lf 127554691563656)) (node (lf 1062970472298815628) (lf 9298122883533751631926) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 7449944145) (lf 140751985139800) (lf 7449944145) (lf 7449944145))) (node (node (lf 42333143932939) (lf 810742501865848876) (lf 42333143932939) (lf 42333143932939)) (node (lf 12282388627) (lf 7084360464600666636328) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 137997836484616) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249001705) (lf 1153051256106614792) (lf 17249001705) (lf 17249001705))) (node (node (lf 7822230220957683957892) (lf 1135014320561684532) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548459) (lf 8264961094718503436332) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 85222083657748) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 140747420860436) (lf 3514795) (lf 3514795))) (node (node (lf 95119098552453) (lf 1008918477656555596) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 9298113871936450363438) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 1269808) (lf 7986798631) (lf 7986798631)) (node (lf 3539279) (lf 891802890870849572) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1089541) (lf 864776894858919964) (lf 127557845188696) (lf 1089541)) (node (lf 59926403915789) (lf 7379562406379015110684) (lf 59926403915789) (lf 59926403915789)) (node (lf 663625) (lf 7896161332227578953792) (lf 663625) (lf 663625)) (node (lf 16443662547) (lf 5534689829625983565832) (lf 16443662547) (lf 16443662547))) (node (node (lf 95118293049477) (lf 1008900880973979692) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322458773) (lf 7379562412976084877352) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348821) (lf 140754333794312) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089211) (lf 6051207674188580175886) (lf 2089211) (lf 2089211))) (node (node (lf 1543675913) (lf 1008913531129298998) (lf 1543675913) (lf 1543675913)) (node (lf 4362575917) (lf 7896125292435443646508) (lf 4362575917) (lf 4362575917)) (node (lf 17248821469) (lf 10403102742) (lf 17248821469) (lf 17248821469)) (node (lf 3522845) (lf 1153055654958497812) (lf 3522845) (lf 3522845))) (node (node (lf 88859811120685952419553314) (lf 1144030862041055299) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729796874311) (lf 7527136372163099492404) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257865) (lf 17181138992) (lf 15638257865) (lf 15638257865)) (node (lf 3473755) (lf 1153049058962374692) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1543626759) (lf 1134996726765027356) (lf 9076734941847163109446) (lf 1543626759)) (node (lf 61026184060967) (lf 9371864809538799108124) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916691) (lf 8265105225299742343240) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 738665108900970504) (lf 16980549813) (lf 16980549813))) (node (node (lf 1171593) (lf 900815593925050414) (lf 1171593) (lf 1171593)) (node (lf 135801968418983) (lf 9298077839840896450600) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622493385) (lf 1071941932861472780) (lf 123709622493385) (lf 123709622493385)) (node (lf 1720444884832141422) (lf 936826793187737614) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 156132597465100) (lf 954870336271843392) (lf 156132597465100) (lf 156132597465100)) (node (lf 12684992669) (lf 7527082325669036064814) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 137999715532836) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 1044917583901753366) (lf 3326247) (lf 3326247))) (node (node (lf 8486322021408760414342) (lf 1144052856904466556) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147913) (lf 9371864822732938641460) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315497005) (lf 16510050422) (lf 7315497005) (lf 7315497005)) (node (lf 3211625) (lf 8781587019075087368230) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7305658333200028598407) (lf 918826693899681832) (lf 1153052360450097232) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 7822194198753371848744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002018649834406036) (lf 8265105231896812109908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880247) (lf 108860778528776) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 864790095440904244) (lf 1220629) (lf 1220629)) (node (lf 450601) (lf 9297942734051098345516) (lf 450601) (lf 450601)) (node (lf 1728715) (lf 972862741193359374) (lf 1728715) (lf 1728715)) (node (lf 141304358772929) (lf 82473304375316) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1843393) (lf 954873085252239432) (lf 1843393) (lf 1843393)) (node (lf 17114341567) (lf 7822284274044454305838) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 16845684774) (lf 7852630117) (lf 7852630117)) (node (lf 3375425) (lf 9076734915458884042774) (lf 3375425) (lf 3375425))) (node (node (lf 2751766537) (lf 7084324429206577840156) (lf 2751766537) (lf 2751766537)) (node (lf 1053954476615417994) (lf 9298023804341949300790) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8523735147) (lf 1044949473161969744) (lf 8523735147) (lf 8523735147)) (node (lf 3219847) (lf 1044949469739221040) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 774704902311346204) (lf 129755660517446) (lf 1335429)) (node (lf 11611234443) (lf 7527082315773431414812) (lf 11611234443) (lf 11611234443)) (node (lf 5033746447) (lf 9372080996614564446262) (lf 5033746447) (lf 5033746447)) (node (lf 7315726385) (lf 1130534363923857512) (lf 7315726385) (lf 7315726385))) (node (node (lf 10537246859) (lf 900814494413422636) (lf 10537246859) (lf 10537246859)) (node (lf 1482805) (lf 7896017203845363302440) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 1130512367248523272) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248985305) (lf 1153011673955860492) (lf 17248985305) (lf 17248985305))) (node (node (lf 712727) (lf 864791194952532022) (lf 712727) (lf 712727)) (node (lf 1564843) (lf 7527136367765052981292) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 972862741596012564) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 7674737328758622568468) (lf 3211529) (lf 3211529))) (node (node (lf 125905424130181) (lf 1135019264605519939) (lf 125905424130181) (lf 125905424130181)) (node (lf 6912794631) (lf 9371909855430677545006) (lf 6912794631) (lf 6912794631)) (node (lf 15638257863) (lf 114359611818032) (lf 15638257863) (lf 15638257863)) (node (lf 3375445) (lf 1071946878650023972) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483134469) (lf 900827138327379996) (lf 135254426697816) (lf 2483134469)) (node (lf 130303739125925) (lf 8265006121918684200988) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223437) (lf 8265105220901695832128) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056519836713138) (lf 7969660047360073564168) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7527046286980775231620) (lf 1135014320024813612) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1098977826827436180) (lf 8265006128515753967656) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288983) (lf 738675560435449868) (lf 6510288983) (lf 6510288983)) (node (lf 1711436586065756268) (lf 8781325797102559870990) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972877321) (lf 1144014371850010678) (lf 5972877321) (lf 5972877321)) (node (lf 4094074909) (lf 8265096202707324796972) (lf 4094074909) (lf 4094074909)) (node (lf 17248821457) (lf 972862741730230294) (lf 17248821457) (lf 17248821457)) (node (lf 3473695) (lf 7305649325995941199894) (lf 3473695) (lf 3473695))) (node (node (lf 96218610196615) (lf 1135024762163740739) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 9298023803242437673012) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638012073) (lf 13959913552) (lf 15638012073) (lf 15638012073)) (node (lf 3375457) (lf 11140464678) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764917767) (lf 1144000075715338268) (lf 1153040265150922822) (lf 4764917767)) (node (lf 61026049777679) (lf 8265105201110486532124) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929188018558074372242) (lf 9371954905720602493000) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 1153011673687425032) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1712269) (lf 918829986596020270) (lf 1712269) (lf 1712269)) (node (lf 135801968320663) (lf 9298122875837170237480) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905638600) (lf 698140415144149006) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304358953199) (lf 114358739402766) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12684861589) (lf 1008911880586788928) (lf 12684861589) (lf 12684861589)) (node (lf 4362592311) (lf 9297969756748374245422) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 1130512369127571492) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 140747555078166) (lf 3359023) (lf 3359023))) (node (node (lf 2751782949) (lf 6715371533333206204444) (lf 2751782949) (lf 2751782949)) (node (lf 128107668906121) (lf 9371900851529957670964) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639725) (lf 2097403) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408241) (lf 13288128560) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740205152082650513412) (lf 963877533915988008) (lf 1153055659521900632) (lf 9740205152082650513412)) (node (lf 3288719401) (lf 9371720700947792756776) (lf 3288719401) (lf 3288719401)) (node (lf 1761367) (lf 9372081013107238862932) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 129751499767816) (lf 16577781975) (lf 16577781975))) (node (node (lf 5704687637) (lf 918833290969448500) (lf 5704687637) (lf 5704687637)) (node (lf 532521) (lf 7379508371979579588652) (lf 532521) (lf 532521)) (node (lf 1663131) (lf 1130534357884059662) (lf 1663131) (lf 1663131)) (node (lf 17248821441) (lf 1153003977911222292) (lf 17248821441) (lf 17248821441))) (node (node (lf 352291) (lf 1008916278633300040) (lf 352291) (lf 352291)) (node (lf 1144019871287656622) (lf 9371810776238875213870) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16443580645) (lf 1130517866820010022) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 8781623039076013375510) (lf 3547567) (lf 3547567))) (node (node (lf 7046832169) (lf 7895981168451274506268) (lf 7046832169) (lf 7046832169)) (node (lf 1495254455284244554) (lf 9298059833138968330294) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 8523735087) (lf 1071971070926241872) (lf 8523735087) (lf 8523735087)) (node (lf 3441021) (lf 1107999865461932080) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335431) (lf 878297595318222876) (lf 17181491270) (lf 1335431)) (node (lf 15771984011) (lf 9371756723147742019612) (lf 15771984011) (lf 15771984011)) (node (lf 1504246260973486094) (lf 8265042170506912530496) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 1657385143260479536) (lf 140753058881640) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 112710479093899) (lf 918828887084392492) (lf 112710479093899) (lf 112710479093899)) (node (lf 3557072917) (lf 7084369471799921393704) (lf 3557072917) (lf 3557072917)) (node (lf 135804116066455) (lf 1044920334828765192) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999134952) (lf 114358605185036) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 5838921751) (lf 900827140072210486) (lf 5838921751) (lf 5838921751)) (node (lf 1466523) (lf 9298023798844391161900) (lf 1466523) (lf 1466523)) (node (lf 23623114832) (lf 1098963531162615828) (lf 23623114832) (lf 23623114832)) (node (lf 3195149) (lf 8781587009179482718228) (lf 3195149) (lf 3195149))) (node (node (lf 6641602578041397330052) (lf 1144026468625399884) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044231) (lf 7084369478396991160372) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911015) (lf 127553751547952) (lf 16040911015) (lf 16040911015)) (node (lf 3539285) (lf 118758262374436) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000375941) (lf 954852741669879836) (lf 135255500439656) (lf 10000375941)) (node (lf 846771849111306380) (lf 7896107269240841109532) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206733) (lf 9371954901322555981888) (lf 15101206733) (lf 15101206733)) (node (lf 13724904574675183108148) (lf 675614714117668872) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 122887) (lf 810743601377476654) (lf 122887) (lf 122887)) (node (lf 4228309031) (lf 7822320299542938452008) (lf 4228309031) (lf 4228309031)) (node (lf 5973385289) (lf 137998104920076) (lf 5973385289) (lf 5973385289)) (node (lf 141304224719085) (lf 7305649321597894688782) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 729109) (lf 900825489529700416) (lf 729109) (lf 729109)) (node (lf 8389107741) (lf 9298122878036193493036) (lf 8389107741) (lf 8389107741)) (node (lf 843843) (lf 1071941933532561430) (lf 843843) (lf 843843)) (node (lf 3195173) (lf 747680004737122326) (lf 3195173) (lf 3195173))) (node (node (lf 127004935774343) (lf 1144031966183538774) (lf 127004935774343) (lf 127004935774343)) (node (lf 57730333745161) (lf 7896107282434980642868) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 15570526312) (lf 15906726059) (lf 15906726059)) (node (lf 3490145) (lf 1098969576328527910) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208302727) (lf 878297596123529256) (lf 8781623070961850581072) (lf 11208302727)) (node (lf 91277957943850287122137102) (lf 9371954881531346681884) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327403610133) (lf 9298113888429124780108) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298262528114529304756) (lf 8707610875103090622472) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1543675923) (lf 1008901980485607470) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 9372080988917983051816) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810643) (lf 85221681004558) (lf 1810643) (lf 1810643)) (node (lf 9445881521099733975230) (lf 17181032462) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 157234323701774) (lf 1135012667535679552) (lf 157234323701774) (lf 157234323701774)) (node (lf 4228309039) (lf 7527091332868290822190) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 1130533259848810532) (lf 1925283) (lf 1925283)) (node (lf 3211569) (lf 127553416003606) (lf 3211569) (lf 3211569))) (node (node (lf 26940786663433) (lf 7822176177757792567324) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044953874296258696) (lf 9298167918430513791028) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 130307497500845) (lf 1044943975603830854) (lf 130307497500845) (lf 130307497500845)) (node (lf 3228021) (lf 15838576688) (lf 3228021) (lf 3228021)))) (node (node (node (lf 13490004101) (lf 1008913530189774888) (lf 1153055660998295662) (lf 13490004101)) (node (lf 4362477613) (lf 7379481348182792060968) (lf 4362477613) (lf 4362477613)) (node (lf 65426915254295) (lf 9372081019704308629600) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310421687) (lf 7674737322161552801800) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117110136283283) (lf 963869282075697204) (lf 117110136283283) (lf 117110136283283)) (node (lf 1007677) (lf 8264952087519248678956) (lf 1007677) (lf 1007677)) (node (lf 16980386013) (lf 140747891392526) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 7674593213570546450452) (lf 3195139) (lf 3195139))) (node (node (lf 1400995) (lf 1135017065582231619) (lf 1400995) (lf 1400995)) (node (lf 17248559295) (lf 8265042160611307880494) (lf 17248559295) (lf 17248559295)) (node (lf 16443547813) (lf 1130531060959739942) (lf 16443547813) (lf 16443547813)) (node (lf 3375437) (lf 1153051257046138902) (lf 3375437) (lf 3375437))) (node (node (lf 128104447402149) (lf 6641611578635998052380) (lf 128104447402149) (lf 128104447402149)) (node (lf 1495254455284244492) (lf 8265060179407863906358) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 1144045712696983726) (lf 140751448006736) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3359103) (lf 140751984590896) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 1099008059235991600) (lf 548869)) (node (lf 1044928033423917192) (lf 7822203199355556839452) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062963875027697804) (lf 9298113876334496874550) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449976937) (lf 1130534362850115672) (lf 7449976937) (lf 7449976937))) (node (node (lf 13624254603) (lf 1144021519011135528) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 9297942731852075089960) (lf 12282405043) (lf 12282405043)) (node (lf 12617969311018801217558) (lf 747682759421771784) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 17249001717) (lf 1153040260990173192) (lf 17249001717) (lf 17249001717))) (node (node (lf 954848892909928580) (lf 1008913530995081268) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104751533025017898) (lf 7527091331768779194412) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980353229) (lf 1130493676355878932) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 1044916484390125588) (lf 3416479) (lf 3416479))) (node (node (lf 88255274378863047984037892) (lf 954875284275494988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 9371864819434403758126) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 1107976778201088038) (lf 7449927751) (lf 7449927751)) (node (lf 3359055) (lf 8707610890496253411364) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1335443) (lf 819740898585133084) (lf 134154378182736) (lf 1335443)) (node (lf 26941055082509) (lf 8264961085922410414108) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223437) (lf 8265060184905422045248) (lf 6510223437) (lf 6510223437)) (node (lf 7852679251) (lf 1130538762775740532) (lf 7852679251) (lf 7852679251))) (node (node (lf 11611119757) (lf 963864884029186092) (lf 11611119757) (lf 11611119757)) (node (lf 134702322573477) (lf 8264961092519480180776) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061472918) (lf 1130537656016338952) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 7674512145478718750734) (lf 1024123) (lf 1024123))) (node (node (lf 117659959222418) (lf 963870381587324982) (lf 117659959222418) (lf 117659959222418)) (node (lf 9224227824150015983770) (lf 8265042159511796252716) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709890961617) (lf 747682760361295894) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440925) (lf 9003074038853966594068) (lf 3440925) (lf 3440925))) (node (node (lf 1368103) (lf 1008922877850550356) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 9297978767246163886132) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 138005084799024) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 8707836070477622345764) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006706695) (lf 1008895937198424092) (lf 7969930297422576746566) (lf 1006706695)) (node (lf 1062952877763625100) (lf 7896125283639350624284) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102158438002440724053245970) (lf 8265096218100487585864) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576181) (lf 8781325793804024987656) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9597722761) (lf 864786790463569966) (lf 9597722761) (lf 9597722761)) (node (lf 65424633258007) (lf 7822338313941447966760) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622509769) (lf 972862741059141644) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445872513899808129212) (lf 747675606690611214) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269899) (lf 918841539252813888) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 6715425586424339398702) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 747687708499165220) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 891795194289455126) (lf 3227943) (lf 3227943))) (node (node (lf 6715398561535624495238) (lf 1144037463741677664) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912455614601) (lf 7896125296833490157620) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792478797) (lf 16846274670) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309923) (lf 118758396592166) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208417415) (lf 864783498371137576) (lf 8781713142954398154832) (lf 11208417415)) (node (lf 1071961176664260774) (lf 7084324435803647606824) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771093) (lf 9298167931624653324364) (lf 134704738771093) (lf 134704738771093)) (node (lf 13798700558169410289718) (lf 1044909887320358920) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12013723795) (lf 1144009971319988270) (lf 12013723795) (lf 12013723795)) (node (lf 450613) (lf 7822203208151649861676) (lf 450613) (lf 450613)) (node (lf 1827019) (lf 1130512367651176462) (lf 1827019) (lf 1827019)) (node (lf 141304359002305) (lf 1153052356020912142) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1581213) (lf 918844280247222339) (lf 1581213) (lf 1581213)) (node (lf 1040447) (lf 9371765740242601426990) (lf 1040447) (lf 1040447)) (node (lf 1876069) (lf 91269867372582) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 7969930271034297679894) (lf 3506491) (lf 3506491))) (node (node (lf 3288670245) (lf 6420241642551826022428) (lf 3288670245) (lf 3288670245)) (node (lf 15772262603) (lf 7822284278442500816950) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930401964) (lf 1107994370387132486) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3342711) (lf 1107994367903711280) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1106053) (lf 756690503801831452) (lf 114362497499206) (lf 1106053)) (node (lf 1400875) (lf 9371729701549977747484) (lf 1400875) (lf 1400875)) (node (lf 7449747527) (lf 9371909859828724056118) (lf 7449747527) (lf 7449747527)) (node (lf 7449944113) (lf 140751984877656) (lf 7449944113) (lf 7449944113))) (node (node (lf 24740957888517) (lf 819749701120606252) (lf 24740957888517) (lf 24740957888517)) (node (lf 16308953267) (lf 7379508369780556333096) (lf 16308953267) (lf 16308953267)) (node (lf 122610110881991) (lf 10402988040) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249001689) (lf 1153052355618258952) (lf 17249001689) (lf 17249001689))) (node (node (lf 954862087519248516) (lf 1144013272338382900) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548443) (lf 9297978762848117375020) (lf 1548443) (lf 1548443)) (node (lf 17114603743) (lf 10403086356) (lf 17114603743) (lf 17114603743)) (node (lf 3547567) (lf 108861583835156) (lf 3547567) (lf 3547567))) (node (node (lf 125905692598437) (lf 1008918473160097859) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 9371900848231422787630) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 2056240) (lf 6912794663) (lf 6912794663)) (node (lf 3277139) (lf 972867685371478052) (lf 3277139) (lf 3277139)))) (node (node (node (lf 872488965) (lf 878307490923020316) (lf 129756868477016) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 7527136358968959959068) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 794705) (lf 8265096213702441074752) (lf 794705) (lf 794705)) (node (lf 16443662515) (lf 666607514862911496) (lf 16443662515) (lf 16443662515))) (node (node (lf 112710479093893) (lf 1008913530458210348) (lf 112710479093893) (lf 112710479093893)) (node (lf 846776247694688404) (lf 7527136365566029725736) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 48934106603593) (lf 698136016963354636) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056435) (lf 6124994650483552600078) (lf 2056435) (lf 2056435))) (node (node (lf 188437) (lf 1135007172595253302) (lf 188437) (lf 188437)) (node (lf 4362575901) (lf 8265060173910305767468) (lf 4362575901) (lf 4362575901)) (node (lf 141302345441489) (lf 16845553686) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359007) (lf 1153056754470141972) (lf 3359007) (lf 3359007))) (node (node (lf 88859811084653856798556166) (lf 1144030866671910996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 7822284277342989189172) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257833) (lf 13288824902) (lf 15638257833) (lf 15638257833)) (node (lf 3490139) (lf 1153051257985663012) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2617368583) (lf 1134992876326379548) (lf 1153035867104346182) (lf 2617368583)) (node (lf 61026184060943) (lf 7896161312436369653788) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309215443) (lf 9298122893429356281928) (lf 16309215443) (lf 16309215443)) (node (lf 16443547861) (lf 7969732104954111623176) (lf 16443547861) (lf 16443547861))) (node (node (lf 14026924169) (lf 900815587818102830) (lf 14026924169) (lf 14026924169)) (node (lf 105015642742935) (lf 8265096200508301541416) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 1130534357749841932) (lf 15101272277) (lf 15101272277)) (node (lf 1720444884832141374) (lf 1062927584633159694) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 156134677913620) (lf 963875884313002048) (lf 156134677913620) (lf 156134677913620)) (node (lf 16980091053) (lf 7822230230848925761582) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 11007123492) (lf 1876131) (lf 1876131)) (node (lf 3375405) (lf 1062931982679670806) (lf 3375405) (lf 3375405))) (node (node (lf 8486322024707295297670) (lf 6346436651858344083484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668971721) (lf 7896161325630509187124) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792429645) (lf 16846340214) (lf 68726792429645) (lf 68726792429645)) (node (lf 3309929) (lf 1153049059096592422) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 918826688061136936) (lf 1153049062452035672) (lf 1122313)) (node (lf 8781505959233624260750) (lf 7895981175048344272936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098997070630109332) (lf 9298122900026426048596) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114783975) (lf 114358336749576) (lf 17114783975) (lf 17114783975))) (node (node (lf 1946329107) (lf 878307492533633076) (lf 1946329107) (lf 1946329107)) (node (lf 4362510377) (lf 9371729710346070769708) (lf 4362510377) (lf 4362510377)) (node (lf 2056403) (lf 1044920335231418382) (lf 2056403) (lf 2056403)) (node (lf 17249050849) (lf 7674521155976508391444) (lf 17249050849) (lf 17249050849))) (node (node (lf 15033958556) (lf 963880277192015939) (lf 15033958556) (lf 15033958556)) (node (lf 12819292335) (lf 7896071250339426730030) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 891803996086911014) (lf 7315693605) (lf 7315693605)) (node (lf 3408193) (lf 1153035863883120662) (lf 3408193) (lf 3408193))) (node (node (lf 7046766629) (lf 7379472334386467536924) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 9371810780636921724982) (lf 1679437) (lf 1679437)) (node (lf 1040495) (lf 1130531063778312272) (lf 1040495) (lf 1040495)) (node (lf 3375485) (lf 1062963868517138480) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597573) (lf 878296495806578716) (lf 130855172161606) (lf 1597573)) (node (lf 15772000427) (lf 7896017197248293535772) (lf 15772000427) (lf 15772000427)) (node (lf 7449698319) (lf 7527172407557188288576) (lf 7449698319) (lf 7449698319)) (node (lf 7315529777) (lf 1130537662458789992) (lf 7315529777) (lf 7315529777))) (node (node (lf 11610988683) (lf 900814488306475052) (lf 11610988683) (lf 11610988683)) (node (lf 3557187621) (lf 8264952085320225423400) (lf 3557187621) (lf 3557187621)) (node (lf 135804116164807) (lf 936833943771676680) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443580633) (lf 891789696731316236) (lf 16443580633) (lf 16443580633))) (node (node (lf 5838921751) (lf 864791188510081078) (lf 5838921751) (lf 5838921751)) (node (lf 1564827) (lf 7822284272944942678060) (lf 1564827) (lf 1564827)) (node (lf 193520556769360) (lf 972858891627593748) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227913) (lf 1153030366190682132) (lf 3227913) (lf 3227913))) (node (node (lf 99517413499013) (lf 1135019269370642508) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 9298167915131978907694) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 138002668585008) (lf 15638257831) (lf 15638257831)) (node (lf 3391829) (lf 140748494602276) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9463472261) (lf 918823944650850332) (lf 17181638744) (lf 9463472261)) (node (lf 130304812884133) (lf 9298023790048298139676) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223433) (lf 9298122889031309770816) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 8707529810309797806088) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 1144008874291871788) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 9298023796645367906344) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401673) (lf 1130493675819008012) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050675347516) (lf 1153003977508569102) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 729111) (lf 1144014369366499382) (lf 729111) (lf 729111)) (node (lf 8389107765) (lf 9298113870836938735660) (lf 8389107765) (lf 8389107765)) (node (lf 9445746397716005191888) (lf 1130522263792844822) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3490079) (lf 7969732112650693017622) (lf 3490079) (lf 3490079))) (node (node (lf 127005338443943) (lf 1135024766928781398) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333810761) (lf 9371810779537410097204) (lf 57730333810761) (lf 57730333810761)) (node (lf 1049465172316979368) (lf 16846028880) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3408225) (lf 936839987327270950) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4765048839) (lf 1144021518205829148) (lf 1153051260267364422) (lf 4765048839)) (node (lf 91277957943850287122169894) (lf 9298122869240100470812) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1744981) (lf 9372081006510169096264) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 747672308155727880) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1712265) (lf 954870335063883822) (lf 1712265) (lf 1712265)) (node (lf 855784546461073558) (lf 9371909852132142661672) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 680011) (lf 738675560569667598) (lf 680011) (lf 680011)) (node (lf 141304358887615) (lf 118756785979406) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14832345237) (lf 1008911876090257472) (lf 14832345237) (lf 14832345237)) (node (lf 4362592303) (lf 9371756733043346669614) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1130522264732368932) (lf 1892515) (lf 1892515)) (node (lf 3408175) (lf 108861718052886) (lf 3408175) (lf 3408175))) (node (node (lf 22542605918217) (lf 7084306414808068325404) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874766045382) (lf 8265105214304626065460) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 130307900154029) (lf 936857584546742342) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457393) (lf 13959299120) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11342520455) (lf 1008898681950502947) (lf 8781713156148537688168) (lf 11342520455)) (node (lf 4362477615) (lf 6641611585233067819048) (lf 4362477615) (lf 4362477615)) (node (lf 48934106587207) (lf 9298167937122211463254) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 130851011411976) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 954862087988478004) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405158271735988264) (lf 7527082324569524437036) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 9224371956932425629850) (lf 1098963530759962638) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1157564759124213952) (lf 7305649324896429572116) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 417827) (lf 1008916274136809539) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 7527172397661583638574) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 972868789379727398) (lf 15638241445) (lf 15638241445)) (node (lf 3162439) (lf 1153040261929697302) (lf 3162439) (lf 3162439))) (node (node (lf 57727649128457) (lf 8264916049926136627228) (lf 57727649128457) (lf 57727649128457)) (node (lf 1495239061920104460) (lf 9371846809433940754486) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203773485231) (lf 1130534362313244752) (lf 140203773485231) (lf 140203773485231)) (node (lf 3473789) (lf 140751447654448) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1597575) (lf 810737553593761820) (lf 118761215164496) (lf 1597575)) (node (lf 8633859947400709554314) (lf 7084369465202851627036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1504262754050588686) (lf 9298059838636526469184) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 1657385143260282928) (lf 1130534364192292972) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 112711552835723) (lf 918841537910636588) (lf 112711552835723) (lf 112711552835723)) (node (lf 7852171301) (lf 7379517376979811090472) (lf 7852171301) (lf 7852171301)) (node (lf 9076798002144061571270) (lf 1130531058946473992) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140753999134936) (lf 118756651761676) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 118209782145171) (lf 918834384642531382) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 9371810775139363586092) (lf 2056371) (lf 2056371)) (node (lf 193520556769360) (lf 1130537656821645332) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244301) (lf 9076734914359372414996) (lf 3244301) (lf 3244301))) (node (node (lf 8412526040113757855906) (lf 963886874261880899) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575462789314) (lf 7379517383576880857140) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 138004279394352) (lf 16577781959) (lf 16577781959)) (node (lf 3359063) (lf 127554355527716) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074117765) (lf 954848888547205148) (lf 17181769832) (lf 11074117765)) (node (lf 1062952877763674276) (lf 8265042150715703230492) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101206729) (lf 9372081002112122585152) (lf 15101206729) (lf 15101206729)) (node (lf 16980549875) (lf 82472499068936) (lf 16980549875) (lf 16980549875))) (node (node (lf 385039) (lf 878300895061114926) (lf 385039) (lf 385039)) (node (lf 3691307031) (lf 7896107275837910876200) (lf 3691307031) (lf 3691307031)) (node (lf 6510288969) (lf 10403020812) (lf 6510288969) (lf 6510288969)) (node (lf 141304224653533) (lf 7969732108252646506510) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 729097) (lf 900825483422752832) (lf 729097) (lf 729097)) (node (lf 12953559221) (lf 9371909854331165917228) (lf 12953559221) (lf 12953559221)) (node (lf 876611) (lf 1130537656955863062) (lf 876611) (lf 876611)) (node (lf 3227941) (lf 7674593214670058078230) (lf 3227941) (lf 3227941))) (node (node (lf 100617059360903) (lf 1135030262339436640) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527527676485877768) (lf 8265042163909842763828) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943819) (lf 16846225512) (lf 16040943819) (lf 16040943819)) (node (lf 3514795) (lf 1107976775717486630) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 810740302842593320) (lf 9076770976141740277840) (lf 13355786375)) (node (lf 91277957943849737030778894) (lf 9372080982320913285148) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1531287650886656082) (lf 9371900864724097204300) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 2023543) (lf 1153012773199069192) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 1008913530592428078) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974220062870) (lf 6641611587432091074604) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810635) (lf 137998239137806) (lf 1810635) (lf 1810635)) (node (lf 9445881521099197104318) (lf 7969930266636251168782) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 19193315342) (lf 1135014321366990912) (lf 19193315342) (lf 19193315342)) (node (lf 516151) (lf 7822239238048180518958) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 1071946881670430756) (lf 1990851) (lf 1990851)) (node (lf 3244337) (lf 17181098006) (lf 3244337) (lf 3244337))) (node (node (lf 57727649128487) (lf 7895963154052764991516) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769480) (lf 9371954894725486215220) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104127393965) (lf 1130531063107223622) (lf 139104127393965) (lf 139104127393965)) (node (lf 3277173) (lf 2097200) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13490266249) (lf 1134999476013858856) (lf 13490266249) (lf 13490266249)) (node (lf 4362477609) (lf 7527055300772736909352) (lf 4362477609) (lf 4362477609)) (node (lf 65426781003847) (lf 1269883) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310323415) (lf 7969885227341442498568) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99516339626117) (lf 963877534721294388) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 9297969755648862617644) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 698140415546802196) (lf 15101304989) (lf 15101304989)) (node (lf 3219847) (lf 9932505108) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 1135017070347386952) (lf 1466531) (lf 1466531)) (node (lf 17248559293) (lf 9298059828740921819182) (lf 17248559293) (lf 17248559293)) (node (lf 1892455) (lf 1130533259983028262) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 1153052356557783062) (lf 3391821) (lf 3391821))) (node (node (lf 128104447402121) (lf 6715398554930970476572) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323595) (lf 9298077847537477845046) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407344877742) (lf 140754334384208) (lf 131407344877742) (lf 131407344877742)) (node (lf 3383707) (lf 1062977062656868400) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548871) (lf 109964249595939) (lf 140753326932016) (lf 548871)) (node (lf 1044928033423917192) (lf 7895990175650529263644) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898132620) (lf 9371900852629469298742) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976913) (lf 1130537661385048152) (lf 7449976913) (lf 7449976913))) (node (node (lf 7453250302387237781643) (lf 783720904101576748) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 9371729708147047514152) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713788950) (lf 1130494775062216712) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577896681) (lf 8707908112678497615880) (lf 16577896681) (lf 16577896681))) (node (node (lf 954862087519248530) (lf 1135006073083625524) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564861) (lf 7822239236948668891180) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 747682760227078164) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 1071938082557001748) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414891845003001860) (lf 963882476215304259) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 7896161322331974303790) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 1130538757541249062) (lf 7449927719) (lf 7449927719)) (node (lf 3408207) (lf 1153012775078117412) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1597587) (lf 878301993364799516) (lf 135253889826896) (lf 1597587)) (node (lf 59926672416805) (lf 9297978754052024352796) (lf 59926672416805) (lf 59926672416805)) (node (lf 663629) (lf 9298077853035035983936) (lf 663629) (lf 663629)) (node (lf 7986896979) (lf 76974940848136) (lf 7986896979) (lf 7986896979))) (node (node (lf 13758603405) (lf 1008900880973791267) (lf 13758603405) (lf 13758603405)) (node (lf 103915996881045) (lf 9297978760649094119464) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 1130538755527983112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 8781316789903305113614) (lf 1040507) (lf 1040507))) (node (node (lf 963870385950048390) (lf 963877534855512118) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548349) (lf 9298059827641410191404) (lf 1548349) (lf 1548349)) (node (lf 15101305049) (lf 1130494776001740822) (lf 15101305049) (lf 15101305049)) (node (lf 3473693) (lf 1153051256911921172) (lf 3473693) (lf 3473693))) (node (node (lf 56627600613383) (lf 1135023662652096579) (lf 56627600613383) (lf 56627600613383)) (node (lf 1646665) (lf 9371765743541136310324) (lf 1646665) (lf 1646665)) (node (lf 7047028777) (lf 135250333057072) (lf 7047028777) (lf 7047028777)) (node (lf 3391835) (lf 1153040262869221412) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617319431) (lf 1008892084880957468) (lf 8707800060372300988486) (lf 2617319431)) (node (lf 1433647) (lf 8265060165114212745244) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 9298113886230101524552) (lf 14430150867) (lf 14430150867)) (node (lf 16980549861) (lf 1153003977105915912) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171597) (lf 878307492130979886) (lf 1171597) (lf 1171597)) (node (lf 65424633159703) (lf 7896125290236420390952) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272279) (lf 1044920335097200652) (lf 15101272279) (lf 15101272279)) (node (lf 9335178535360133824700) (lf 7674593210272011567118) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1286173) (lf 954868685058244672) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 7084360467899201519662) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 1130494776941264932) (lf 1925349) (lf 1925349)) (node (lf 3260711) (lf 936831191234248726) (lf 3260711) (lf 3260711))) (node (node (lf 8486322024707362447522) (lf 1144052854756982908) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107668906183) (lf 8265060178308352278580) (lf 128107668906183) (lf 128107668906183)) (node (lf 8389501005) (lf 16375832692) (lf 8389501005) (lf 8389501005)) (node (lf 3342691) (lf 7969885243834116915238) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355901063) (lf 878307491728326696) (lf 1153051260938453072) (lf 13355901063)) (node (lf 1071952929991475342) (lf 7379472340983537303592) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269854716114) (lf 9371954907919625748556) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 17114783987) (lf 1062924286098276360) (lf 17114783987) (lf 17114783987))) (node (node (lf 14161207443) (lf 1144021519413788718) (lf 14161207443) (lf 14161207443)) (node (lf 4362526761) (lf 7895990184446622285868) (lf 4362526761) (lf 4362526761)) (node (lf 2056415) (lf 936833944174329870) (lf 2056415) (lf 2056415)) (node (lf 17249067233) (lf 6124994653782087483412) (lf 17249067233) (lf 17249067233))) (node (node (lf 1843357) (lf 918844288233209928) (lf 1843357) (lf 1843357)) (node (lf 12953575607) (lf 7379562416274619760686) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 137999849750566) (lf 7852597349) (lf 7852597349)) (node (lf 3522875) (lf 8707800033984021921814) (lf 3522875) (lf 3522875))) (node (node (lf 26940786647049) (lf 6641602571436743295004) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980235) (lf 7896071254737473241142) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413527748780) (lf 140750776918086) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3449251) (lf 140750776483888) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 878294296783290396) (lf 118760544075846) (lf 1138821)) (node (lf 3154485291) (lf 7084360458003596869660) (lf 3154485291) (lf 3154485291)) (node (lf 5436399631) (lf 9298167919530025418806) (lf 5436399631) (lf 5436399631)) (node (lf 7449747505) (lf 1130533264412213352) (lf 7449747505) (lf 7449747505))) (node (node (lf 42334217805837) (lf 864785697394393132) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308920467) (lf 7527082322370501181480) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415303) (lf 16845438984) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577798361) (lf 7305586270103599759372) (lf 16577798361) (lf 16577798361))) (node (node (lf 1237015) (lf 1144013269854871604) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 9371765739143089799212) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 16845537300) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 114359142055956) (lf 3383707) (lf 3383707))) (node (node (lf 99517145063557) (lf 1008918479804039244) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 8265105211006091182126) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 108862053597232) (lf 16040927463) (lf 16040927463)) (node (lf 3293523) (lf 1044925280483147812) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2483101701) (lf 900809546141335580) (lf 130856380121176) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 7822284264148849655836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750395977) (lf 9298113881832055013440) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 81372987424776) (lf 16577880275) (lf 16577880275))) (node (node (lf 112711552835717) (lf 1135001675037114412) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098981675319574692) (lf 7822284270745919422504) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5973401685) (lf 1130481581190922252) (lf 5973401685) (lf 5973401685)) (node (lf 2056427) (lf 675618012652552206) (lf 2056427) (lf 2056427))) (node (node (lf 5972877333) (lf 1135007169977540662) (lf 5972877333) (lf 5972877333)) (node (lf 8389140541) (lf 9371864818334892130348) (lf 8389140541) (lf 8389140541)) (node (lf 15101272273) (lf 891797948437413910) (lf 15101272273) (lf 15101272273)) (node (lf 3408159) (lf 6125057705276382412822) (lf 3408159) (lf 3408159))) (node (node (lf 88859811120682653817520134) (lf 1008923970718318659) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745223) (lf 7896071253637961613364) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241481) (lf 13288562758) (lf 15638241481) (lf 15638241481)) (node (lf 3539291) (lf 1153052357497307172) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4764852231) (lf 1135014318951071772) (lf 9002983994349209714758) (lf 4764852231)) (node (lf 25841409253391) (lf 9298113862040845713436) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 9371909869724328706120) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 8560027915313891016712) (lf 16443547829) (lf 16443547829))) (node (node (lf 1712271) (lf 900827139535339566) (lf 1712271) (lf 1712271)) (node (lf 135802505322663) (lf 9298113868637915480104) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 1107970729880502284) (lf 14564368585) (lf 14564368585)) (node (lf 1720444884832075838) (lf 140747018207246) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 156134677913612) (lf 963875879145463872) (lf 156134677913612) (lf 156134677913612)) (node (lf 16980091037) (lf 7896017207143898185774) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 16845668388) (lf 1925351) (lf 1925351)) (node (lf 3391789) (lf 1071939182068629526) (lf 3391789) (lf 3391789))) (node (node (lf 1384489) (lf 6420223628153316507676) (lf 1384489) (lf 1384489)) (node (lf 119311039013001) (lf 8265096207105371308084) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792233005) (lf 2097307) (lf 68726792233005) (lf 68726792233005)) (node (lf 3285391) (lf 1153051258119880742) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2751537159) (lf 918841537642201128) (lf 1153051261475323992) (lf 2751537159)) (node (lf 35737416622125) (lf 8264916056523206393896) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653364884) (lf 9371909876321398472788) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783959) (lf 118756383326216) (lf 17114783959) (lf 17114783959))) (node (node (lf 3557007381) (lf 900818892459933748) (lf 3557007381) (lf 3557007381)) (node (lf 532533) (lf 6715425585324827770924) (lf 532533) (lf 532533)) (node (lf 1728667) (lf 1130531059349127182) (lf 1728667) (lf 1728667)) (node (lf 17249050817) (lf 7969669061156398088212) (lf 17249050817) (lf 17249050817))) (node (node (lf 303139) (lf 963880284506996808) (lf 303139) (lf 303139)) (node (lf 17114325175) (lf 8265006131814288850990) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 1130512369261789222) (lf 7852564517) (lf 7852564517)) (node (lf 3506497) (lf 8560262110191096102934) (lf 3506497) (lf 3506497))) (node (node (lf 57727112224777) (lf 7527046286976412385308) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710733) (lf 7896107283534492270646) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523735087) (lf 1062963869524000848) (lf 8523735087) (lf 8523735087)) (node (lf 3391869) (lf 1071971067906097200) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138823) (lf 783715955829489692) (lf 134153707094086) (lf 1138823)) (node (lf 11745452171) (lf 8264952078723155656732) (lf 11745452171) (lf 11745452171)) (node (lf 7449665551) (lf 7822320312737077985344) (lf 7449665551) (lf 7449665551)) (node (lf 7047094321) (lf 1108013062084804712) (lf 7047094321) (lf 7047094321))) (node (node (lf 13758472331) (lf 900827139401121836) (lf 13758472331) (lf 13758472331)) (node (lf 7852171315) (lf 9297969753449839362088) (lf 7852171315) (lf 7852171315)) (node (lf 118211661586583) (lf 1130517864806744072) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248887001) (lf 936825693676109836) (lf 17248887001) (lf 17248887001))) (node (node (lf 3691175955) (lf 878307492667850806) (lf 3691175955) (lf 3691175955)) (node (lf 2056383) (lf 7896071249239915102252) (lf 2056383) (lf 2056383)) (node (lf 193520556769360) (lf 1130522263658627092) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293449) (lf 7969930269934786052116) (lf 3293449) (lf 3293449))) (node (node (lf 125906229502117) (lf 1144026466477916236) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 9371954891426951331886) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 118757658394672) (lf 16577847527) (lf 16577847527)) (node (lf 3424597) (lf 108862657576996) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000343173) (lf 918820090991370268) (lf 129757942218856) (lf 10000343173)) (node (lf 130303739076749) (lf 9371810766343270563868) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556937) (lf 9371909865326282195008) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329169461) (lf 1153002877594271752) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3154239499) (lf 1144008871808360492) (lf 3154239499) (lf 3154239499)) (node (lf 1098981675319459988) (lf 9371810772940340330536) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332287332425) (lf 747682759690207244) (lf 53332287332425) (lf 53332287332425)) (node (lf 1711436586065756220) (lf 6125057700878335901710) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 172041) (lf 1144021519950659638) (lf 172041) (lf 172041)) (node (lf 4094009373) (lf 9371900847131911159852) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 1044920335768289302) (lf 843877) (lf 843877)) (node (lf 3522847) (lf 8560027923010472411158) (lf 3522847) (lf 3522847))) (node (node (lf 100616656707719) (lf 1144031964036055126) (lf 100616656707719) (lf 100616656707719)) (node (lf 48933703852041) (lf 7527172400960118521908) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 14496784472) (lf 16040960235) (lf 16040960235)) (node (lf 3440993) (lf 1044926379994775590) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9597689991) (lf 774711505823563816) (lf 1153052359779008582) (lf 9597689991)) (node (lf 91277957880799342247591950) (lf 9371909845535072895004) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 48933972369429) (lf 7896161338824648720460) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664330421) (lf 91268592222216) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114358739894408) (lf 963865988708352046) (lf 114358739894408) (lf 114358739894408)) (node (lf 1107989974220161190) (lf 9298167911833444024360) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 190223699558474) (lf 747682759824424974) (lf 190223699558474) (lf 190223699558474)) (node (lf 9445881521099734106334) (lf 127552879132686) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 103914386137229) (lf 1008913531800387648) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 7084369475098456277038) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 1044925283906158628) (lf 1990891) (lf 1990891)) (node (lf 3457327) (lf 114359276273686) (lf 3457327) (lf 3457327))) (node (node (lf 57727112241189) (lf 7379454319987958022172) (lf 57727112241189) (lf 57727112241189)) (node (lf 972891882211819656) (lf 9298122882434240004148) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139104127590605) (lf 1130517868967493702) (lf 139104127590605) (lf 139104127590605)) (node (lf 3482023) (lf 14496235568) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13490004103) (lf 1008898686447255592) (lf 1153051262549065832) (lf 13490004103)) (node (lf 35737416605737) (lf 6715398561528040243240) (lf 35737416605737) (lf 35737416605737)) (node (lf 65426915254343) (lf 9371954913417183887446) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577650871) (lf 135249057988616) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626131) (lf 954870335466537012) (lf 99516339626131) (lf 99516339626131)) (node (lf 516157) (lf 7822230229749414133804) (lf 516157) (lf 516157)) (node (lf 15101305045) (lf 1107970730014720014) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 8560027921910960783380) (lf 3162371) (lf 3162371))) (node (node (lf 1351843) (lf 1008916280780783688) (lf 1351843) (lf 1351843)) (node (lf 4362592305) (lf 7822320302841473335342) (lf 4362592305) (lf 4362592305)) (node (lf 16443613413) (lf 1130522264866586662) (lf 16443613413) (lf 16443613413)) (node (lf 3293511) (lf 8781695096670051434518) (lf 3293511) (lf 3293511))) (node (node (lf 7046766601) (lf 9297933718055750565916) (lf 7046766601) (lf 7046766601)) (node (lf 12249124497688531386380) (lf 7822338321638029361206) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140203773452463) (lf 1107999867945271376) (lf 140203773452463) (lf 140203773452463)) (node (lf 3506557) (lf 1062968266563715120) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204363) (lf 810733699330375708) (lf 127557308317776) (lf 1204363)) (node (lf 1417261) (lf 7379517370382741323804) (lf 1417261) (lf 1417261)) (node (lf 1504262754050555918) (lf 9371846814931498893376) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 1657385142991847472) (lf 1130537662727225452) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10537246853) (lf 954857689941966892) (lf 10537246853) (lf 10537246853)) (node (lf 7852171285) (lf 7527091329569755938856) (lf 7852171285) (lf 7852171285)) (node (lf 8191327264458147414166) (lf 1130533257969762312) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135256306680024) (lf 7969930265536739541004) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 118209782145159) (lf 954863187500105782) (lf 118209782145159) (lf 118209782145159)) (node (lf 1400987) (lf 7527172396562072010796) (lf 1400987) (lf 1400987)) (node (lf 15101321433) (lf 140747891441684) (lf 15101321433) (lf 15101321433)) (node (lf 3424537) (lf 1153035863748902932) (lf 3424537) (lf 3424537))) (node (node (lf 8412490009117514285188) (lf 963886881576763476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 963880284776317062) (lf 7527091336166825705524) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781927) (lf 138004547862576) (lf 16577781927) (lf 16577781927)) (node (lf 3408215) (lf 7969885242734605287460) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074183301) (lf 954870333855924252) (lf 135255768875116) (lf 11074183301)) (node (lf 1062944631225090188) (lf 9298059818845317169180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123159329734856) (lf 8265060189303468556360) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662549) (lf 7674521149379438624776) (lf 16443662549) (lf 16443662549))) (node (node (lf 11745222795) (lf 819750800632234030) (lf 11745222795) (lf 11745222795)) (node (lf 7986405415) (lf 8265042157312772997160) (lf 7986405415) (lf 7986405415)) (node (lf 123709622509781) (lf 16845471756) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513900345131228) (lf 8560027918612425900046) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1261056275651919880) (lf 900827140743299136) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953559213) (lf 9298167914032467279916) (lf 12953559213) (lf 12953559213)) (node (lf 942147) (lf 1107970730551590934) (lf 942147) (lf 942147)) (node (lf 3260709) (lf 7969741119849947774998) (lf 3260709) (lf 3260709))) (node (node (lf 127005875364007) (lf 1135030259721961539) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532535098593320968) (lf 9298059832039456702516) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16040943787) (lf 15838961772) (lf 16040943787) (lf 16040943787)) (node (lf 3539297) (lf 140748628820006) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10134610055) (lf 878300894658461736) (lf 1153040265822011472) (lf 10134610055)) (node (lf 131403384971431) (lf 6420241649148895789096) (lf 131403384971431) (lf 131403384971431)) (node (lf 1531272257522515988) (lf 8265105227498765598796) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 69826975031351) (lf 9127198728) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10134659219) (lf 1135002771931029550) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 6715398563727063498796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 10403037198) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 8781587005880947834894) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 19193643030) (lf 1144019869408149568) (lf 19193643030) (lf 19193643030)) (node (lf 8523341879) (lf 7896026214343152943150) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 1130537657895387172) (lf 1990819) (lf 1990819)) (node (lf 3277113) (lf 7674737329858134196246) (lf 3277113) (lf 3277113))) (node (node (lf 2751782921) (lf 8264898035527627112476) (lf 2751782921) (lf 2751782921)) (node (lf 1044953874766045320) (lf 9372080995515052818484) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1135037413930598604) (lf 1071965573368102982) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3162487) (lf 972886377069330480) (lf 3162487) (lf 3162487)))) (node (node (node (lf 900812293645844612) (lf 1134999473396146216) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11215908654132681343016) (lf 7822203205952626606120) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 65426781003799) (lf 698140414741495816) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310323383) (lf 7969930263337716285448) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117108525670533) (lf 1008905279020367907) (lf 117108525670533) (lf 117108525670533)) (node (lf 516139) (lf 9371756731943835041836) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 675621316220600340) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 891794094777827348) (lf 3260675) (lf 3260675))) (node (node (lf 1351717) (lf 1144024264971190339) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 9371846805035894243374) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986815079) (lf 1071947981182058534) (lf 7986815079) (lf 7986815079)) (node (lf 3457357) (lf 747687701318516772) (lf 3457357) (lf 3457357))) (node (node (lf 128104447385737) (lf 7084333436405832597532) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323533) (lf 9371864823832450269238) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017663150) (lf 1130531064315183192) (lf 139654017663150) (lf 139654017663150)) (node (lf 3408255) (lf 1071984262045827120) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 548875) (lf 116561319460899) (lf 140753461166128) (lf 548875)) (node (lf 127554691580040) (lf 8264925057125391384604) (lf 127554691580040) (lf 127554691580040)) (node (lf 1062970472097464460) (lf 8265105215404137693238) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449976881) (lf 1108004265991782488) (lf 7449976881) (lf 7449976881))) (node (node (lf 1155085) (lf 878297596391964716) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 6715425583125804515368) (lf 16308936883) (lf 16308936883)) (node (lf 12618104419007622332438) (lf 85221278351368) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577896665) (lf 1153049057083326472) (lf 16577896665) (lf 16577896665))) (node (node (lf 954862087049461892) (lf 1135006070465912884) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548467) (lf 7896026213243641315372) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 1130494775867523092) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 1098959680723877908) (lf 3482023) (lf 3482023))) (node (node (lf 99517413531813) (lf 963882483530252364) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 8265096203806836424750) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 140748629696550) (lf 7986798663) (lf 7986798663)) (node (lf 3457359) (lf 11006246948) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7158066364012550996100) (lf 864780749122306076) (lf 17181573200) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 9371765730346996776988) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510223433) (lf 9371864829330008408128) (lf 6510223433) (lf 6510223433)) (node (lf 16577896691) (lf 78074452492296) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758734477) (lf 1008900885470511148) (lf 13758734477) (lf 13758734477)) (node (lf 134702859460757) (lf 9371765736944066543656) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777753) (lf 140747891343368) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 1153002877996924942) (lf 2072827) (lf 2072827))) (node (node (lf 117659959222406) (lf 1008906378532118582) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362575925) (lf 9371846803936382615596) (lf 4362575925) (lf 4362575925)) (node (lf 15101305041) (lf 85222217875478) (lf 15101305041) (lf 15101305041)) (node (lf 3490077) (lf 1153052356423565332) (lf 3490077) (lf 3490077))) (node (node (lf 88858040197222780681601030) (lf 1135023667417153620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852103) (lf 7379562419573154644020) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282128667113555558440) (lf 138005219033136) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440987) (lf 8781695104366632828964) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4764803079) (lf 1008913529384468508) (lf 8781587036667273412678) (lf 4764803079)) (node (lf 26941189316623) (lf 9298077833243826683932) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309199059) (lf 9371900862525073948744) (lf 16309199059) (lf 16309199059)) (node (lf 16980549845) (lf 6125057697579801018376) (lf 16980549845) (lf 16980549845))) (node (node (lf 14026924173) (lf 900815587817930787) (lf 14026924173) (lf 14026924173)) (node (lf 100617327796375) (lf 8265060171711282511912) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384969) (lf 1130533258238197772) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 1153012773601722382) (lf 2089087) (lf 2089087))) (node (node (lf 1279055281468375052) (lf 954868679756505152) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 16980091061) (lf 7379508373079091216430) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 90170355744804) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 972859988790083606) (lf 3309863) (lf 3309863))) (node (node (lf 8486285992611741450374) (lf 1144052852273938499) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119310502125705) (lf 9298077846437966217268) (lf 119310502125705) (lf 119310502125705)) (node (lf 8389500973) (lf 16846323828) (lf 8389500973) (lf 8389500973)) (node (lf 3178857) (lf 7969930279830390702118) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13356032135) (lf 900827139132686376) (lf 9076870055333542608976) (lf 13356032135)) (node (lf 1071961176664260750) (lf 7527046293573482151976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 990910679573217428) (lf 9372081008709192351820) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16577880279) (lf 140746615554056) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 819754099167117364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532535) (lf 8264925065921484406828) (lf 532535) (lf 532535)) (node (lf 1826971) (lf 1130517865209397262) (lf 1826971) (lf 1826971)) (node (lf 17249067201) (lf 675621311187435540) (lf 17249067201) (lf 17249067201))) (node (node (lf 15101075613) (lf 954873077803057219) (lf 15101075613) (lf 15101075613)) (node (lf 12953575599) (lf 7527136368864564609070) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 11141341222) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 8781587010278994346006) (lf 3350935) (lf 3350935))) (node (node (lf 57727649128485) (lf 6715389547731715719196) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772246155) (lf 8265006136212335362102) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 972891879123910736) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 972891874627551280) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 774708756574732316) (lf 127556637229126) (lf 1204357)) (node (lf 11745468587) (lf 7379508363183486566428) (lf 11745468587) (lf 11745468587)) (node (lf 7449747471) (lf 9371954895824997842998) (lf 7449747471) (lf 7449747471)) (node (lf 7315726417) (lf 1071984265065775208) (lf 7315726417) (lf 7315726417))) (node (node (lf 9887797121270128132100) (lf 900814488306286627) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8929043885775664726162) (lf 7822230227550390878248) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441649815) (lf 891797947497889800) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248985321) (lf 8707601870102859120652) (lf 17248985321) (lf 17248985321))) (node (node (lf 450583) (lf 1144021519816441908) (lf 450583) (lf 450583)) (node (lf 1564851) (lf 7379562415175108132908) (lf 1564851) (lf 1564851)) (node (lf 139653010940118) (lf 891797948303196180) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178761) (lf 127553281785876) (lf 3178761) (lf 3178761))) (node (node (lf 125906229469349) (lf 1135019267223158860) (lf 125906229469349) (lf 125906229469349)) (node (lf 5839069255) (lf 9298122879135705120814) (lf 5839069255) (lf 5839069255)) (node (lf 16577798375) (lf 138001997414448) (lf 16577798375) (lf 16577798375)) (node (lf 3342675) (lf 1062939679261065252) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1409392645) (lf 900805692213452828) (lf 134154915053656) (lf 1409392645)) (node (lf 95119232770189) (lf 7896071240443822080028) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448841) (lf 9371900858127027437632) (lf 5436448841) (lf 5436448841)) (node (lf 16309182643) (lf 7674512142180183867400) (lf 16309182643) (lf 16309182643))) (node (node (lf 112711552966797) (lf 1135001672419401772) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098981675319574676) (lf 7896071247040891846696) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287348809) (lf 698140415009931276) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 7674521152677973508110) (lf 2072701) (lf 2072701))) (node (node (lf 188425) (lf 1135014320695902262) (lf 188425) (lf 188425)) (node (lf 4094074925) (lf 7896161321232462676012) (lf 4094074925) (lf 4094074925)) (node (lf 17248821465) (lf 936833944711200790) (lf 17248821465) (lf 17248821465)) (node (lf 3440927) (lf 738672805482364950) (lf 3440927) (lf 3440927))) (node (node (lf 100617059377319) (lf 1008923977362178134) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964745) (lf 8265006135112823734324) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241449) (lf 16845946950) (lf 15638241449) (lf 15638241449)) (node (lf 3318163) (lf 1153056755543883812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 1144003926019784732) (lf 9076770970644182138950) (lf 2617434119)) (node (lf 34637770711055) (lf 9371900838335818137628) (lf 34637770711055) (lf 34637770711055)) (node (lf 16309182611) (lf 9298167929425630068808) (lf 16309182611) (lf 16309182611)) (node (lf 16443416757) (lf 8707601867903835865096) (lf 16443416757) (lf 16443416757))) (node (node (lf 1155209) (lf 918829992434565166) (lf 1155209) (lf 1155209)) (node (lf 135802505322647) (lf 8265105207707556298792) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272265) (lf 698139315632504846) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902529086) (lf 108861181181966) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10537312397) (lf 963877535526600768) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 8264952088618760306734) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 891802896575283236) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 1107967979624464406) (lf 3457325) (lf 3457325))) (node (node (lf 26940786663461) (lf 6641584557038233780252) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035209) (lf 9298113875234985246772) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639757) (lf 2097275) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375473) (lf 1153052357631524902) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4899282953) (lf 963862690173468712) (lf 1153052360986968152) (lf 4899282953)) (node (lf 3288719405) (lf 9297933724652820332584) (lf 3288719405) (lf 3288719405)) (node (lf 1098999269854716052) (lf 9371954912317672259668) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 17114783927) (lf 127552476479496) (lf 17114783927) (lf 17114783927))) (node (node (lf 5704491029) (lf 900827139937992756) (lf 5704491029) (lf 5704491029)) (node (lf 434217) (lf 7084360466799689891884) (lf 434217) (lf 434217)) (node (lf 2056395) (lf 1071941932995690510) (lf 2056395) (lf 2056395)) (node (lf 141304224555201) (lf 8707538824106122330132) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 319523) (lf 1008916274136809507) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 9298023799943902789678) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 936839992360697894) (lf 15906709733) (lf 15906709733)) (node (lf 3522881) (lf 8707836062781040951318) (lf 3522881) (lf 3522881))) (node (node (lf 3288670217) (lf 7822194192156302082076) (lf 3288670217) (lf 3288670217)) (node (lf 59928820162573) (lf 8265042165009354391606) (lf 59928820162573) (lf 59928820162573)) (node (lf 909359) (lf 1130533262801600592) (lf 909359) (lf 909359)) (node (lf 3416479) (lf 1098992666072973360) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 783712101566103580) (lf 135253218738246) (lf 1204359)) (node (lf 15772016811) (lf 9297969746852769595420) (lf 15772016811) (lf 15772016811)) (node (lf 1504262754050588742) (lf 7896107289032050409536) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1657385143260479568) (lf 1130538761970434152) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 95118293049483) (lf 918828892922937388) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412517) (lf 9371756729744811786280) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804653068487) (lf 972862740790706184) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153056760913527000) (lf 140746883989516) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 5838659603) (lf 900819991971561526) (lf 5838659603) (lf 5838659603)) (node (lf 1466539) (lf 8265006130714777223212) (lf 1466539) (lf 1466539)) (node (lf 23623114840) (lf 1071941933398343700) (lf 23623114840) (lf 23623114840)) (node (lf 3178765) (lf 8707800032884510294036) (lf 3178765) (lf 3178765))) (node (node (lf 125906229436549) (lf 1144026463994478659) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 9372080992216517935150) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 138003205521456) (lf 16040911047) (lf 16040911047)) (node (lf 3473749) (lf 114360215797796) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074084997) (lf 918841536836894748) (lf 130857453863016) (lf 11074084997)) (node (lf 130304812884109) (lf 7822320292945868685340) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027432137) (lf 9298167925027583557696) (lf 14027432137) (lf 14027432137)) (node (lf 13724936101522781798452) (lf 6051207670890045292552) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 122891) (lf 1144021519279570988) (lf 122891) (lf 122891)) (node (lf 1499191) (lf 7527172394363048755240) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 85221546786828) (lf 6510288981) (lf 6510288981)) (node (lf 1711436586065690684) (lf 738668407435853838) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5972860937) (lf 900825483422728227) (lf 5972860937) (lf 5972860937)) (node (lf 8389107757) (lf 8265105209906579554348) (lf 8389107757) (lf 8389107757)) (node (lf 827459) (lf 1130531059885998102) (lf 827459) (lf 827459)) (node (lf 3178789) (lf 9076536757075279380502) (lf 3178789) (lf 3178789))) (node (node (lf 127005875314855) (lf 1144031961552699459) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874249) (lf 7822320306140008218676) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 16846094424) (lf 15906726091) (lf 15906726091)) (node (lf 3473761) (lf 1062940778772693030) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10134560903) (lf 783718705078321192) (lf 8707836094666878156880) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 9298167905236374257692) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135158293) (lf 8265096220299510841420) (lf 64327135158293) (lf 64327135158293)) (node (lf 134705544077493) (lf 8560036922513145774088) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1204243) (lf 963865983540813870) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161174) (lf 9371954888128416448552) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827037) (lf 1130494775464869902) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106302) (lf 129751902421006) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8117414155484147122316) (lf 1135012670153392192) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 7379517380278345973806) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 1130531060825522212) (lf 1925315) (lf 1925315)) (node (lf 3506479) (lf 118757322850326) (lf 3506479) (lf 3506479))) (node (node (lf 3288670247) (lf 7527028272577902870556) (lf 3288670247) (lf 3288670247)) (node (lf 1044949476249747592) (lf 9371909858729212428340) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127590573) (lf 972886381565771846) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178869) (lf 15570108464) (lf 3178869) (lf 3178869)))) (node (node (node (lf 11342520453) (lf 1008898681950724136) (lf 1153052362060709992) (lf 11342520453)) (node (lf 3288703017) (lf 7084333443002902364200) (lf 3288703017) (lf 3288703017)) (node (lf 48934106488855) (lf 9372081014206750490710) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310421719) (lf 17180983304) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117108525670547) (lf 963869287243235380) (lf 117108525670547) (lf 117108525670547)) (node (lf 499755) (lf 7896017206044386557996) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 1130538755930636302) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 8707601874500905631764) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 1135017068199903304) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702576) (lf 7896107279136445759534) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 1044926383417786406) (lf 15906676901) (lf 15906676901)) (node (lf 3457353) (lf 1153049058022850582) (lf 3457353) (lf 3457353))) (node (node (lf 92919941079177) (lf 9371720694350722990108) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495254455082893324) (lf 7896125297933001785398) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 139654017663206) (lf 140751448268880) (lf 139654017663206) (lf 139654017663206)) (node (lf 3539325) (lf 1108004263508508720) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335435) (lf 878300893853155356) (lf 129756331606096) (lf 1335435)) (node (lf 26941055131661) (lf 7527091322972686172188) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 7822338327135587500096) (lf 1712209) (lf 1712209)) (node (lf 1657384043480219696) (lf 1099009161364930670) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 11610988677) (lf 954870334929666092) (lf 11610988677) (lf 11610988677)) (node (lf 64324987297813) (lf 7822239234749645635624) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 1071941932593037320) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140753999036632) (lf 8707800028486463782924) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 100065692762246) (lf 954863182198366262) (lf 100065692762246) (lf 100065692762246)) (node (lf 2056363) (lf 7822320301741961707564) (lf 2056363) (lf 2056363)) (node (lf 15101321425) (lf 140754333892628) (lf 15101321425) (lf 15101321425)) (node (lf 3375389) (lf 1153040261795479572) (lf 3375389) (lf 3375389))) (node (node (lf 8412526037914533249156) (lf 1008922875703066708) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035937878814244998) (lf 7896026217641687826484) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 130852286480432) (lf 15503777959) (lf 15503777959)) (node (lf 3424599) (lf 8560181053094384680996) (lf 3424599) (lf 3424599)))) (node (node (node (lf 738671712145571973) (lf 963856087936163868) (lf 17181802604) (lf 738671712145571973)) (node (lf 1062952877763674252) (lf 9371846795140289593372) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728595) (lf 9298077857433082495048) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 7969669054559328321544) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222791) (lf 878301994572759086) (lf 11745222791) (lf 11745222791)) (node (lf 7986405399) (lf 9298059825442386935848) (lf 7986405399) (lf 7986405399)) (node (lf 119311441764553) (lf 891797947766325260) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445872513900345131196) (lf 9076536752677232869390) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1286299) (lf 918839888039215168) (lf 1286299) (lf 1286299)) (node (lf 12953559197) (lf 9371954890327439704108) (lf 12953559197) (lf 12953559197)) (node (lf 548899) (lf 1130538756467507222) (lf 548899) (lf 548899)) (node (lf 3162407) (lf 8781397859094644441110) (lf 3162407) (lf 3162407))) (node (node (lf 127005338427527) (lf 1135030264486920288) (lf 127005338427527) (lf 127005338427527)) (node (lf 119311039013063) (lf 9371846808334429126708) (lf 119311039013063) (lf 119311039013063)) (node (lf 9224444023324234301610) (lf 16846258284) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162467) (lf 108862791794726) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208351879) (lf 819747494782369827) (lf 8707908152260916215888) (lf 11208351879)) (node (lf 131403384938639) (lf 6641602578033813061672) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308436063486623764) (lf 9298122895628379537484) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13798732086116386390102) (lf 936823494652854280) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 12013707411) (lf 1135014320159031342) (lf 12013707411) (lf 12013707411)) (node (lf 4362526773) (lf 7084333445201925619756) (lf 4362526773) (lf 4362526773)) (node (lf 1810587) (lf 16845488142) (lf 1810587) (lf 1810587)) (node (lf 17249067261) (lf 8781623034677966864398) (lf 17249067261) (lf 17249067261))) (node (node (lf 19193643022) (lf 1144019866924638272) (lf 19193643022) (lf 19193643022)) (node (lf 516143) (lf 8264961095818015064110) (lf 516143) (lf 516143)) (node (lf 1597603) (lf 1130538757407031332) (lf 1597603) (lf 1597603)) (node (lf 3359035) (lf 7969885235038023893014) (lf 3359035) (lf 3359035))) (node (node (lf 7046766631) (lf 9297915703657241051164) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 7379562420672666271798) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598572) (lf 1130534361642156102) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3252619) (lf 1044943972181000240) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006739467) (lf 1135014319756378152) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 7895990182247599030312) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 738675560167014408) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310192311) (lf 8707800026287440527368) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117110136348821) (lf 1008905283517022260) (lf 117110136348821) (lf 117110136348821)) (node (lf 1007679) (lf 7084369473998944649260) (lf 1007679) (lf 1007679)) (node (lf 16980353237) (lf 1130485979774369812) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 936830091722620948) (lf 3293443) (lf 3293443))) (node (node (lf 29140078370853) (lf 1144024269602144328) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 7896125293534955274286) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 1130534359494672422) (lf 7047274567) (lf 7047274567)) (node (lf 3490125) (lf 7305658340891777351716) (lf 3490125) (lf 3490125))) (node (node (lf 92919873962120) (lf 7379481341585722294300) (lf 92919873962120) (lf 92919873962120)) (node (lf 1062970472298815690) (lf 7896161326730020814902) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139654017630382) (lf 1130533263338471512) (lf 139654017630382) (lf 139654017630382)) (node (lf 3473791) (lf 140753058463792) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p35547 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47de2aa85faa3eb0aec8e151f3870e16441e4839ea1cf05dc87351dba302188433191db0e9111be33a82d888d711ac26c846ea373014c8dc51f1867a08e28f7c5450bf547b627484e3093547ae1848260a3d30afc33151e7857606b28dcd1b9236e46060b79180a3cb15442a98026a3c70e0416291af238646de8db8774a3c3124c27951df8bee47763328560859b011c8dc42c985920b3419151db8ece1f8a0e4c177039147663eb87dd8fce1f728ebc01d016147560b78045230316248c051d38b6a17828e8c5b50bf5473e2c685faa39b1b442fe51cb8e421cb28e4c2170645471e0aa8108a38b16441c383c5073d470e0b7858b035947063f791bf8f6614528dec247035546ee0a7803922b546e61c0858708ea0e4a8dbc7af0e8d46d627183fea367165434085550c01128e12481aa82a305442f244a189421384251462b80ce18aa8d8c445093d469e16291a6a35f161c23f83928e2b1ebc38a51ad80ae01f216dc59b00b60e8216cc2d9061e0b6a8d3c16f234d46ae007800b023d46a60058120a34f160402781ac87370e1c1cd42b580c20e7a158c2b5060e0ac28d2c6a506c61b2c8d1d09302b9439e03390e6a343467c5d8833715dd467e196832706522bea093c4dd09ae0db436c4123824e005c09151338cde44ca8cec175007606628cdc3550dd1179606e81008bc717942a285e2a33310d427b8408a32f1fcc3a7c7d50e9d46562bf85a6a327083412b519186d60b4a8c7c0dd0241428e12b86a52145060e0b680310452060a8c6c0dd020d462e07f82ae9fd33fac7f686031fd1072e0bb859d039546261b390fca30f200c3b2c3030ee21d928c2c4470c61460e0bc8211004d460615e81aca2ff09142fd517d803215828bdc38100a60e4a8bcc73d0fb71f343ed517785060c8a8bac30b063a08e28b9c1770b3215828b8c5ff0e1d1f7e03887398e721fa4388475b8fbe1d6a8b7c5ff0f8d1dce03887730fce1c3a84fc3b70752324268dc20f04c11f9614c8d1a8f2b1f943ca47ed8d46427a316c5610d5618b427947038fda1c0c8b6c7b30a2d45ae19686b2a2d31f9c3b9516789be13c42005165857a2a6a8b1c16d03051ace35186b2a2c309842fd515f8d460ccc35946298d5618a239dc71b0e7518a631484f2a2bb1954360515b81ba040a374c6e90a2d456627e8400a2af1aa4286867f0db145561ad810f02b9454e1af80bb02bd44ae1a9912aa2a30cdc2e686b6a29f1464374c3770f721eec3b646c38d520da428586e90db216541a084f90d8616d408551498a1645228a6c6a709fe191c362514b8b8a427a8a4c6a90dd2451e1b486daa28b12148a1c7050e5d1bee28b84590295189e28186c282171a9c36086c30c4e15d42b04105820a003c08546f980121bec37c51418b760fa289fc6a90cca1b642708630a27b1464366913ba1221ec238ec7e50e3944e61b786dca26f15cc0fc85b2a26b159c0c1511b870e446a899c36d0dad44c61458322a25f193c34e512d85060b52895c32d06ed44a600e81208f3f04fc3cf46dd8d521b723aec7cd0eb9449e22284f2a24b083c11c512399e233bc27951218fd21ce288fc3c1223b164488a511b891e0efc1d0511981be0c8a88bc0dd007a0aa40834085828602123cfc4f3061a055a395c79f0e550e761c3839ca22b0e1c1cf51138b2e167c131510b82ee444a315c38722150a8e15185790c561962889c1c90b26167c1ec5101a2021caa888c5e704cd106620c90a58e0e1cc2386c70d0e551ac635186b08f0f42943c3510f8b6a17da886d0ef0fd5442e2cf839ea21316740e4510782ee072a882c0e3023d440e06e811e8f071e0c880c7fb0f6143fe07e80f7004d43f61078266a1f713f423343a3870e0e8a87cd0e30a3143de1c3859f074543d60bb859f039543ce27b8435080143c637286e70dbe30da38dc7df0e3543be3fd8782a1db13e427d8a46a1d713dc20050e98d4e1b0a873c59f03911e6e3fd879aa1cb1c843d947078e0e1e1a3a6c7ef0e991c3638687b10a31438e84e87b28f3f1fec3f547058e0a1e7a870c503080d437e19e90bea1bb16c41ee46d78d521b5a86dc5b50bbd43663fc861aa1af16542fb50d5841e098a869c20f0bb2062c11d50d18a9e15542fb50cf8a8615142fb50cd8e121fd2865c0872193170485f461d8c3a1fe63fc87fb0f9d1f4e38387d2a15f0cd485750c7a1221faa862c6a50bd61b22861c2dd062e09aa860c17902f60c8a85fc20f047d421635285eb210942f6353834b0bb61b1235ac6a30d6942ee3b587218fde1c8285cc343041e061c85b83fd047542de0c390b5868608e2859c389071613ca858c0e90c6611a2857c5c70d6d42b614190a8a1570cb41958a3ca153083c1a18322a14f42743b547bf887e13ca3b7c6a3066e171c84f473f8e6e17fe3f3873e8bfb17f42a685fe8e171c2c3b746f78dee1efc2a050a3a1461b32852c7d50ffd428e3ff87558faa1d523a8c7fb0ea1428622284688c3f07d430f509f8c361adc3e8909d8fde1fb284bc6a5212d426e3b490998ff61caa84bc5eb06c61b3484ac15f21272004399c7bb0e6542463fd87f8a11f021c11f508d860e0b52845c7f90e1a1fac35b5089868a0ab2843c343047542161ab86cd21070ddc393c7f90ff61da2384c7090e4d42062158518a0ff0cac0a5507d86aa057283dc3e307fd) (ReplayFast.packedGroup 6 0x16143e152598536496292dc065223949462c89250a4b315b40c245bf87c616fa92bc28305ad4956030911ca4a701c48b881aaa4a30f0415a524f8b3e071a38bc6f50e2e023a8b1c0310446458a926c04f057606b2925c579033d4926141836b05ad491e26b849ea48b00dc03e5243868642fa920c0a7080548fe0fe803700b2478a91ec58d0b6548d6327856aa3e715cc0ce51e38b2615cc8a4c1c9038e067c856819c9de70c4411f4ebb80b647ca204c037033107862c081e10355100e20184db08113ad62cc91069d53097c8a44ea18c7615823dccef31d423aa43dc81331d751ee677987b907a2478a750cef31d6a1ee47cb923d1d7604e491a8ea0a3c7478c7cb523d87a2478a91cc7b10a2d48d602c918ea4630d941be51db8a2e3b063c587b29d7f0a0c1554ebd8b3a071a75cc2170ac13ade2a685dc9d6b3bcc7cb87b91d6e3ad475d83d123b53ad67798eb51f2e1ee49188eb91d6e0e9430a8ebd1d821a2475f81d7237148c675b83c923b53bce7cb840d1de53e4632784649de73e5c3dc8f950792016c7c886151de53e4602d8f8d0c1242bc7c8522f8a2205aa916c36d064548868688680a40b13e435e51e78e4241fa8d7c057231d42be2cb83a29f4f013c8f34fa18f1e1c7a7cec4f508cd3dfe27b83fe9de7103c1d185971f4d1ee67cb91af0f7201647798ea91efe01f401a92309eff07ec8f14ef38f7201643fd91af1f2e3dfc0fd807d006a48e42068ef3025a48147ce4ef582563bd27bfcf970f7201643fd90ae9e6315942d347b9a45e46bc7bf8f311d6e1ee475a8ea903ae48d409982d90d1a3aea3dcc7ef1d723ad42c58ea9009e07343dc87470eea0e4c23b92209e633e5c20691af1efe1fbc7988fa10d2a48b27bfcf971efe478a91dc11307253dfe91791af1f2e48941009239081a3dfc91b5239881a3cc291bc111157548d655d8113153548ce12381aaa46304ac7504f9b9f363e5a917c4291f2d48b60998f9ca457119c914c4e90801489e13c9084a44b016c1ce47ef80b61fba911c3e5010935466a78d5109e5430e1b590c29e6f0aec15e8f368dff1bfc3a352219d761a5476051afa35e003c90fc057024148762b785b2a15f10348574f9f957a10c455b4f7f9f3e3dfc0ed8f889f373e6c7ca51f58096091c2c081aaa35f015c7cb839d23ea46bc34a921ca36f46dc8c2521da40a1034760508da11a0df2902c6951f4146be7cb91f500ae0e7403e81cd03f648148d7840d1d763ad48dc8ebf0d123b028d7c39d235d48167cb91af074e103475d51afa31e46ba8fac057073a42bc20691e39d6e476e30a8ebca37b456c89785e4a35f3e7409c8ef2a2df0b9c5d04f9b87523e6a8aec5af0d1a1a4c3188560a2a30dac16a40918122009a8a5d09d0ee1443e2c6910e9efb3df47c681d71f013df60ef81f11ef945262cc81c6a26b3e641d38f94a15f3e2430a8f9ea1170adc09147fb8b3e0e823f7c59107411fa6351908a81cb42cc07247e78d46452a3f0c58122dd1f5602192048f9b0af48ed47c3808a46f23e0c05323c51eee1c091ae8f73014c8fa47af82da44d23d6c6a322a11eae353915c8d871b0c8a4418182da06020c2c16d0309069e0b781a687270e041c941ab82de06aa0d4c16f03511b3e35286ce8d971a9436546c98d4a1b223b8c6a3215d1ade35186b68d9b1a9436647358ee21cd2394c7710e511e363dd878c8eff1eec3dc47678f761dfa380c7670e011d8e3d787628dff1ebc37f47758f5e1dd23bec7d50ef91dde3ea87768f171fbc3c546fd8fde1bf23bdc7ef0ef51e3e3fd878e8ec31f343b047a98f9a1f8238cc7e90e311bd63f386f48a831f0c2a047a78f82150226ac7ad09a91e963d384d48f471ea426a478f8f4613523c6c7ab09a91e2e3d284d488871e3c22147638f1a110a3b0c78b08850c0e3b183028dfb1d8418140098dfa002237ac6f500111bfe37f80088e031c04004521b8aaa177a8e1c5970735461602991c2859b0ebc16642b5870e0ad22b5c6ab2309060e2b58182a2830e248a046278d4e189a8a3c6a9228d446e032911aa26f164c89b50ed89ee43b2073c14101cd18c63558630843705e410d46d58d521b5236cc6a90db11b6e35486da838f05dc0e341c582ee07121f4c38907d1055e09f8156834305d40d0419f82ea067a0cdc175033506760ba819c838705dc0e145bf8d5a16fa360c6a70d811afe35386be8d7b1a9c35e43a1870e0e82147c17b051d11461c58450833305d40cc46c58d4e1b1290cc3390d6944260319108a3ff166c8ff515786da455a87ac06721e942f628190bca42f0c5c18882d4a42b009c2a881c6854f111424d4151854e0542121c6470de508f611e83090485484e2cd9114a423016c88a520f8b2e445216dc3c7070e123416d520d8b6a1772856c36b21591d263b38748a3cf077c8f3520b8a1a44e28b7c1df230245bc2d3510982ee0b448845209857e11fc5f647938fde1e4a072c62909e6039422841ad82de06b28f3c16f0b02479a903c14f0201128e0b784a2a40b16048de520380c20e8a8e0d1c10f2548062da86d10bed47862db84f2a1ef019c87b4497892e47823e2c7490a821d9c3e2439f8b220e1c1cf51ff870e019424c83a0873f0e941cf51db83ba01142c491daa3fb00d403e475f8ff61d7c18151fb8b5e15828dec16f03b246f28fcc56f23a5)) (q (ReplayFast.packedGroup 6 0x4d829c3d39f0f960e949d18c9307524e1c64753a38f964e7c1d283b707624e1c6e953a199160edc6d8539fa73a36223e5cd890f964e763058dc0a7271a942f5836322791f2e9c9939d0f964d866da93611b551f2e6458d89272632ec01581f3008e01c438a87cb1b6a46542b28dc50d2237329cecd890c2a36c29c3cea901a934a66859387025234a29cdc0cd19254e662388120a72f1b642fb539583ce122a9c9c13b191516762ce85990b2a360a2cece210b3a35f29c8c04707254e3e0a0813f007a040a9c6c5b522e54e2e06983d2a71315342f053878282123c0905385832608e29c1c23927054de63499378a707459c2f051e58282050c8f25381886e16ca9bfccd9082a367a9bdc41519b145762da915d0b654de634a86c0a6df0af45434c8399063622684c1351a11320e6418dbca6c30efc907535980fe023a641c30b063a08fc9ac8c83191632ec27884df080e034c01a8d0b044e4d8409f89ed006a00dc185831905564dba641cc8319754dae02381430182097c65a935783b2162c9294c8399064d5a704c3a5076e3aa46ec4d61875636c2641cc8306163584113831d047e371426f830b0d8a05f42788319055a0a6c9bd840715e53586347869302763822641d35926f2320c6b0803d26d54df631a80f31a314dee2e28afa9ac301ac0ff4c83a6f2089c035830b063a08fc9bd8c8326fa1a3c6b0537d89e20c2c26f86c514de17142038a66a6f74d64185831d047e00f493b830b06324dea9bcd35906160c7411f831926f2352c01e927726f70abc3478dcca6f307e46a553778192099a9bac1351a1d4dce09d8d10a6e30304891536f81da2bca9b6c593038d4dae09a8d0aa6d303341335367a6ce092c1238d7ca6cf13c427384df09da33541249122a6cb050c0605359a6b236229b1cd67048e33729afc14102864d7a9accdbd26b2089c65d5253828603041229252a6bf06740ba8549004d4d66185831d047e4d646de84df09e2101c9af9363019a4d829b1c1410286225c44d8026a6c336c41f78cbaa6bf0c741898261110e02ec66e4c83a6be073c0f28c82a6bf350c0ec8c7ea6bb4d740f381db1a854d766aa81cf1aed4d6e2d18206a6b305040a18177004e36f49ac84df09e2101c112889b044a0c2c26f86111b7217146e688b10d1e1b129acc5491a9606740fc93578c2236e2443c1410286221c4428026a6ab04440ad47ab89fe0d1c3d55353811a05321fcc423011a0fe40a653518aea11929a7c6ad269b16ec279534b82f205dc13053498c9e11aa9a3c21504cd4d161c483fe8ca7190c3298560a6870f741ea859107454d06880851a815702ac0ab533f89d2138c24f533d82be4cee8808516a67314043758647266d4c963519324a66f0d343605335888212b422f533384de17b480052fd8a0e4bf2998c1af03fd4af6184830503624af2997c06109494cb62bc81a0a657134c22e532986de09a6336850d0db10996134831104c94c9e0d782d8a64b4b5c35b532386d606bc990d21704c54c7e37590e8a5e7171c13c92f2a63b15cc0d0531b884a4bca98cc50b0dca4c5e1b786da8e4f1c9c365531586ce098a0e2c59d03894c4e22680e6a6230d04874530f89b2127a12bc20d0176095a978d2f10fe14c362f6930b86c61b32954c0e9255149a61069268a22302cc88853098ebe1d2c11553078eae095a982c57703354c0e33786d88eaf1ccc3ab53018af215dc36252ff841a09bc11652fd869a43a297dc3e107e94be637592f78c921b0297ac57523a54bce1ab90d8a5e31e5422f52ef8cb60b62976c1bb23214bae1ab86caa5d30ccc31a86b4a58713e41a5850b0dc20db487486d90db6174496152df813e4b7a973c20f06de099a972c36325714b8e14192e1830e0aaa96fc093004d4b760c381fea5b70a0c15752d98c8e4b3a96bc78d0fe94b5632d92d3821a0b62968d0a70d6d43662f590d8880b11a42748404a59f0d2c37592cd89f21b02965c5c525930f8435b92c78ece0fc2962c3e107e11fe63fc8616a587165408552c1a1221b3295fc1bb257b02fc13052bb8e521e6295cc5eb0d994ade05d8160a56b08e4959c577033d4ac619c92af8b821ada956c18705594aae222849ca55318cc157441b87c2106a953c05f004d49f62a3927ca54b029c11f52a380ca440a86cd0d90d994a86852841aa4431654910529f8b8e1dc48cb822aa53b166c1cd47878f0e105a94dc0ed02954a6618b823aa52f11142325295862208ea949c78d10014a3e046928ea5231974365528fa51e0fe694483f8a51f0cbc04680f3028d0eee1c783baa51b433c91e528b8b260712944c77d0e494a1e2cd92108ecf1d9c3fa52858af2066a941c3e909e54a0611c927f8426177293ec5550bb949ee086865b05ad49e60d78260a4ef15cc0cd527580ca0e72939c57324e300dc0ce47ef87921fba937c58b03551f7e3ef91628227044c8c2526d805a1f7c245526b8a161b62754c061241d1f5602f8ea8849f01fc0d38115822a1be2126c567005a160402187110e1e44842ff87af030a1f540f081ad05020cbc126824f24d31d7c3a5822ca3ef153c8fb526783f2067a8e3c039238d49960e390ad0391498e01e82a503320d242f25261807a15e4154819e8917159c8b1408381064502244c48b091213ca92fc3f50efa1e8a8f1c1f923c5128e2c284a2a4bb) (q (ReplayFast.packedGroup 6 0x8e47cb8223039e03241308ce5048e297403b8886873f35bc0848d89073e075c66081091b12320c2c580530286030467292330e8210548908df10b6a17ec2c691e51bd200dc2458f96873f0c7418980c904c10426084839f1b611d6e6d58047081610346e08cdd0b6a16342fd825f26ae359a1cfc425190636243e581091b7213c426f8859073e31fc200875b0b1a05d42b785b50bee177418c84ed0856329c35c92010dc218c44c68560873f0c2c18e817d0472216464187cb02120e7c6dc88bf191e327e2058c9e9bcf15bc6f34859873e21641d58daa9bcf16d466185de90b30e7c42c8cbf1b12381c3068cc9081a4dac65548598f9604241cf8db9190613c418e830b09be21640be8239080236ac8fc8d0f8816370242cc1090f960e7c6dc8c8309e20c7418584e709be13b442c82391aa2102c6f3485990b200ac6c4810919061f2c1cf8db909e2137c200917f1a1e07340fc8d6b008a01c4388870f0e3217fc9ac84a322e1343e0a1814102ea04fc0f78a6713ae21b4013803d0326343c0768a8ca2ff011c278810909be100442c802b1b121f2c6dc8c8303de01c420587110e324d648bf917183f205d40a0814322e247e40c480270b6225928bfc4f10212137c200839f156e0f5421584cf158d45c6278831d09ce0c4c26f84ed0286098c9b848598212320c3e5839f1b7221646d54de79ab622fe8b391f890b3102c10e84f109be10048fc8dc0873f1f2c6dc839f0212320c18e830b0ade21642da88bf03f24e0a462c63b0c6122fe2b783870b6a45cc27884df063213b48738669080218c431d85dc917704fc0b54859991644741e2810910b204ec6f34859991644741e28d8902761834700439f873e322a3adc60d193d0e7e6c481ef073d1c4e038917109450e7e65d8713073e362408487130b22320c2b7838709e20c7418584df063213b4200875b0b6a17842ee823902ea158431d86310d121b023adcd6700560114038870f0bfe128c6e041098f9636e4645830b063a1d6c11c8c830ade04246c48313019a099c45f8859079622ec89b85b326ce16449be8a7890b33624066831d02120c4c1338e0709e2139c26f84ed10b215ec2c985910b1e4d9c9bc93650dba07648bf8a850bd6448a42cc8bf1b12033418e81090626099c0a1814106161d6c11c8e0702ea320c2b7813f09be13b44629365038e4d9c42c8027032600f4233937903b201144e68a7300e229f438780f30bfe345c92e8cce90b34d9c42c937d83b24de66be8d6b26d3105466a53658212033445f8d89063a0c4c133814302820c2c3ad823902ea06240fc802726ce4a3e2d888cc918b05d40a08143070e0f0446248bf82860504185831d0eb608e40ba8c830ade0e9445f8dd7070e1644462c027031216ca45fc1091b120334185831d0eb608e464183a5226e4d9c18982670ade0c6445d85b30b1e479434a82d503260df40f78a7714e60b7c53a48bb86160c743ad823902123624066913726ce0c4c133817502820c640a18189030e009c45d86950d1a0df416a88c505be22fa710c26326c9387e2b7830b09be16cc2a686930d2a1b042ee4e07805632ea3adc109063a0c4c9b48e0726ca04246458d89223e387c0f793670eb5387e0a0830b09ce0c4c18c84ed0b26441c1be86890d2a4e923adcc8b0eb610dc21c911f1c42387c6eb81ff14f138860a0813f09da050c0ba8e1f1bae23344ff8b7914f2009c0c6803d168e43ec0768b75096e344270fc30b06261a541be4e078eb604fc21c816a8eb7320c2f184df061638843608143028215bc2f085570ab2009c084841f1b12170418e813f06260c6427693791c0e00f43ad818d04c611b434486ed019a0b549b38e1f15be2d9c5a28b69251e27f270fc27915ba0b7c56d4de1827636d2679cde11c3e1054679537986160c6471082ad1906050c0a0856f0bc2155c2ac8027007e178c26f813f09da330c23281049c430c4c7108c830bc61ae4185813f08760df40b54e219906178c35c8143028215bc2f085570ab2009c014854d027e16cc34981cd0d0a19243238e211c0e041401f4e21991604246c480cd26f238846be8cef0b1245fa9bccd870b0a33e48bfc0430f861d1c38a911f1bae01c23adc30b063249dc3ad935e9c0f0c2c18c81f924ee4d7c324875b807a0aba084cc830b6a04243ad87129baf36ac1d78db499870c2c26f93788f9f00b40158cb08ee717dc36f93028eb715bc2ef858d0616139c18984df0bee1b7c36086850db11c4e3e58db882131f2c0848db886eb011c3b982cc8213322c3e59387043a04241ba868d26f90dd688f8c830b6a107c6c485c109ce0c4c9c086d90d2a16346618dd71c0e00ac02381ef00e21c3c38991690eb61eec8bf85e704fa185c3e7909906ea05729c0c58d0bed04262c687cb190616d49c384e70626129c9be939709da129c2c6830b063a08e4641857702ea16d426f83190d1e119431885610bee004c347858d19060c2c18e82390aee16d436f81090bb94df62c687cb190616d4185831d047215dc9c38143028205d426f84ed0d121a1423286c10bba4e9c0138109821242dc9c04109828204fc0cf81090b6225a44bd88ef26fa20c29d3c58d02ea004c8ef53a58936048416b5387874a483c9c38c8aa7471a5465353879b5636e41d78db50d2a37323e5c7cb273e4e1c64583b90762) (ReplayFast.packedGroup 6 0xac03887110e1e1c648b487df19b216743058cee8b3b018c66885e70b391f7e08480631b7a15dc00c800b00360c64276807f082a167469c85b50b3245cc2fd85f70362067c0ce821d011e0fac2ee8d410ca61b44318459d80821eec0d1859d1b7a37046e492011b991f3e0978cae8df3381c035810900d215fc1d8804118fe01c438785ff22d20e4c23886f90f9e335237accf50b2a1bd467c46f9876215fc084804118fe01c43879169072611c42ff806b00d21be46b187cfa116461237ccc7f23ea359a29ac109008231fc6cc8cc519d600ac9cb80710e1e17fc29a8d3500c635dc2c587c28a6b33ac6628109022e0efc035810d0a6a01a237ac5b50da217e229acdbd00164e5c20a8e0f0b3216d402085770032006c29a821d033a06c42fd45359b7a16d403f802b18fe0c2c26f80710e221c3c38c9169011e1eec1f58e151982177208bc3bf0212010463f831d06261f3c52e80710e221c3c8909169102a0e0442c82610376018c0d886f51b3235546628ceb1a6a05b43ef807f0df214d408b83928deb0e04084804118fe1f3c038870f22d215fc1c988bf19a632c4690807f022e046442f86f4917f04240208c7f00e21c3c8b4857f07260e04388816d117e336465b8d2700fe045c37c48bf98fe49b465d48159bb2363440a87af1a9d2166084885900d6080c0dc804118fe0efc52e8db91aa2356c9bf926d117d35468e88dbc94bb4e5c6d54859a2ea0efc63f885926fe35449cb881519c202ec52e5397876236e26a8cc7f077e216427884e700d603548ba813f09be13b49d293971ab635429d2c9cd14ba29e421d8437066a4e929cbc10900821f3c038871122424dfc2f7826f0f5e383a6adccd3082a356a9bfd37f1b1921666c4806b077e03548ba85e718fe4e5c42c8a5ca74b2a041fc8a7aa72f107c8ba827304de298c1af816914da139c27685190f624264848915502ba4c2c530810d022229c4535867f09490efe035810900ce0efc101831300c20c741308c7f1b7a4e0c6b38dc122ea33741288a5d10b236229c3c585094606ac1288cd8877f0424033806b040e0efa87ccd770c1635f270cc06101a90efe6c48109001636f42bb819d033e0c4c030831d00ce0984032806b18fe04fc2738319270e4d9c4e680d5272e386454185d1077e0e642cd8a7f05ba1b7453a924f1509386620f813f18fe273419c8481150214b421d853114f2479470c4481a1f21ada1dfcc7f083e0e3400c801b1b7a0c2c26f831909da15842ee86430d8214c4318843d1502196c28c8397077e1ec453f84650f3629f422084a909014e5e2ed843915062a0419c908121c61ada9c3c3130212018418e806704c236f49c1c5b526e3165c2fd4c7f98fe36f265fc1f503de366263fccbf191631fc0f7812f1a4d31fe65f81cd18fe351c645810900c607740f78d629a8f00ec9b84c7f997e351c64381e318fd351e0f481ef1a8d4dc62bb8235033932fe65f8057073d365603a839e997f4e1c0e693831b2a034c1e8807d00aa016402d8cbf019e4dc40eb93789b2b033c08480591b2a04cc69181d71a4d36566ca81d71ae54e1e9cb93871b32075c6bb5397a70e07c40ef8d62a70f01641cf40c3818604229c1c00b006604229c0c1410286155c2ac8026873f034c067839ea6fb16542fd53718212015402d8d9119b210346c6536b81a204229b2c141028605dc0338026a6c702fc0844e09875638229afc03d26bd4d766c88df1094635ba9abc3390d6d49766c8840b1b19493e08c865d1a7947961dc8db4a39f02ec53c517f9c42103c8b3c40d1bb94576033924e9c4313c427384df09da3394891840b19c1343e296816a998348040854cbf8ade006400d831909da16348ae4cab81660352641c6e70db1233e336849a8ee714c43604109873e034c084439f9b6204241cf8d890ee607ec30a8db8910f0ea46d547739b121854641839f09e2137c20088870b3207246dc85990b6a139c189856f0ee6177245fc60b1991221e2788109073e137c0bb8401110e0c2c18e81f70472320c03b88ce910f22fc6c488871be2182c6f4488782120e7c18e8313195600dc8f28886995704241cf84f109be05dc2008c83063a0c2c11c88cf1956167c03c91149957343c6d548cf8282050c01385490aae178245fc109073e0c7418981fb0b26221e9bb81c690b322fc65d47cb8cea0b5a1cfc7cb073d205627884e709be13b465f82231aa10e7e6c49363073d122e2da91ce873f32ac189831d04c20c2c4438239027e0e7c4428815011a459c467439f873e36246558313063a098442c830b110e08e408481410286388424583a5004e33049ae88bf00ee2972660c4f109ce137c276925d198138866c48313063a098442c8887021213c40a084e709be13b40a1848b004e38849ae9357079245fa9abd35d09e2139c26f84ed24bb44748bfcd67039e3542710c07900ee29e2655c313063a098442c8887073e04246c48cbf196a32ac65881cf048e38828b8c6df0d8138861c38141028633048f28027222a01ec42b4cc189e2137c200807900ee29e42108a7a90b31f2c42c839e994f0c741898e20917f088c6a54887873e04240a0814302ea00dc013848b0f9621662068cdc8f970324084448b870e36aa1cfc1090282050c1cf8dd3070e122c0ba8037004d122e6b78cc10212362418e830b0626)))) (q (q (ReplayFast.packedGroup 6 0x129402340438052322a020c0291b7a04240218033077e0102021cdbd021215bc0149381198617741fe804280e3321c6c68d9f00e2329c9bd40719b1a367c02a937a808f2a1453f924f14e9010e08480cf0083323c64f8c92805301040148dd7008200a414f8047008500a603580290212018406a80431bc2011e18583130d2a0df409f8d0e805303146de838700524d94021831d062609841268041074a010c92d80d11b82044c2078cdc808336240148dbd008631fc18e81410626050c05880c7008e0e1c9b283c124a209849c193671192009c020806501a20c4c18e826126ce231c465831900e21c4438785ff03564e1c65a8cd51a4604541698b56835713c427384df09da33246be9123049e34e2023c0471b5502c60238dab01620314189838700524d9418e82611b120dd49c080430b2217ec0d54375808636f41c3802926ca362418e831300c209840d5824d8b2247420d5cdc10c1a36c2058c047021202c46e98065022704bc69740b1821201ac70c8109008e36240218dbd022e18346ee4047808e381c023802d1a9636f4014813f028608d40588713081a031466e40c7805a04fc0a18e071a960ff437c4047808e044c0d580c719ba10546e041ab8226011c1c680c51c4245fc20a8df08227011c6de80430ade16d408985dd014e177a089c0430b1a36f42da856f022606ac02380d11b12010c1c68dbd0eb636c20d5c01b22f9044e2c685b50ab6157429a4047821236f40218029022606ac02e805f0b1a16d40238c7f00e21c3c8b485ff0bf617dc122926f1a461eec6c186d11b0d06ae2c685b5063a0c4c8b08109003215bc2c6801b0b6a158418c84ed035618c431f863b24ce45d42ef41ab803215bc2c6801b0b6a477a08ac07f0229044e126804718fe01c438785ff0212362402181130356018c1ba85830e310dd602380710e1e45a427884e709be13b41c98375224634e420684771be20f2c7004375881610546728cd1079611dc6744113808e01c438791690bfe042402f805d06ea0e4c089840b094635bc69183cb08ee35ca089c04700e21c3c8b4810900be0dd41c9805d0bfe35f40898d3886eb160c2c58d7c849b011c63f80710e1e17fc084804300d636f408b824d01aa017c02e935d081645a42ff80471afa34e42c5859c849b36f40218109022e011c63f80710e1e17fc6c480cd0356011c03891371ab61c44890838d24b233cc34986851b920dd46da41ab871a4de49b3926e822f006400d856f0b6a16342b085f709ce0c4c18c84ed0cca1b6434786308053002c08480391a12002c0848039022e00a40d59375026a002c08480391a2e105466741ab8016011606281088053010c0148593001604240098dbd0ade16d41269172805300a408b800b021200440098dbd008615bc39f800b1ad635f465393688053045c005804318fe36f40d180450e2a375c39c8ca726ce00a438785ff094606ac2c58ddc805300a403847af89ce0c4c37086da8e73002c0848011002615bc39f47158346045c00581090022004c6de80430ade01ac63f8715077e1ce439fc5b50b1a1584126c24d0b6a004400985358616137c2fb8cc10a691ce60d180290016329c7108045034601c438785ff0946459c9ae43bf8016042401d83fd07960efa38ac00b021200ec03583a5053e0ff41dfc1ff1c3d0a7e6b08daa849b177405685de822f04d4021800b021200e49b9800b2389010e0358dbd022e010c6c48db907620edc9d091e50e2636ac126800b007234a2126c38718fe36f409f814326ca02c46b380c7043a08d42c08cdd1a961f0c016873f0f5d010e0218db883c305d401d8026830b10346754043822e01ac6de8043070e0784014802d26ca06120f0c1e10086045c6de824d273e0a7c1268387071a4d9401c8db11a1604dc9b0424d9b7a1c4c0438c7f027e050c005804100ce018405882351a9601c463d8d67049a337214fc3bf1ade011414f43bf863a0c4c9c180c704c10a7e2c08c7f1b7a0c74189938324a609820f0c6151b1106160f08d4a8087045c1df8d89008600a401686151b7a04fc0a18713016208d46a540438c2a06146de80430e2631fc02380710e2244846de813f028602c410e82350f5e352a021cc7f1b7a04fc0a18dd307fa031c0588ce1043a08d40218d4f00e21ce43d741859b7a16d404f80a1007600e463f81850e2201c40239374830b31fc6de91211a16352c2b381850bc20a7c2ba8dc4877f4e741df471387fa36c21dfc1171b3e0efc9bf46f9846a02c21dfc0c724b907861038d46822f042408b805f0e2a078487c8d6283c331fc084811700be1c541df8a5d0e26017437c8109008231fc038870f0bfe07842f7810900ba1c660978d388e2704240208d99198a35dc707802b0e251c5608b80cd1b7a16d4084811700ba017c1df8c7f0f9e4d8c38a8dd91aee34d43e0937d1c291c561df81170f9e04240208c7f0e321d1c38a8e0700e11c6663f83bf022e1f3c9b18dbd0b6a042402e805f26fa1c646b58d2d234e378a38cc109022e017402f804118fe1c6401580710e1e45a43ef86151ade34bc3e08df48fbf349c3dd8da48f9f38246f483b11ba51c666628caf196a33341d887c08df300ac3e7459da476461208bc3bf022e36aa29ac4e706260c6427686310d721b6208bc117077e04240208c7f0a6a0ec437c80630f9e) (ReplayFast.packedGroup 6 0x18cc75c4e1586c642648488e14a6070db498153a1855615e4157539f841a4d8a9cec2ad064605f4105822a8df312b437c539781fe4da29c3c5c50d650c0e3998302a6ff0ab42bb8d62a6fb2004367537b8a0a101a9bccda504594dd61ab8376a6e7017408f536989824282704c0e91c114d9e33782d6a14f429c1bb536589fa0ffa9b1c5ef1a714d863848800a6bb07ac7da53378e52499a983ce4703d6395a956c32b255303bc0a552a780aa01641305295a52a0df294fc5510aae17da8eec3430326477294dc013004a040a94cc36305060b549398e198cb6043470c52918bce4c2a93dc593041149e60878eb2a347112c333863f1acd1be622086f89ca30d8c8d1930a99333a1c0f38e50990f32fc64c81f1190d471e1b191c6a4e70a0c1695201810e4802937ce671e1204a47a8526da13245526fac3391be936ae6d58a5ca4cf1fdc359525da4a607c464d5253991207d46cd525180ae047a927c3170471333e2808ccea4771ccc40090c4a46f0d8c63d8119234548ce1508322a4171fd43848718a4031c2452e51f58d961ce43fe51ef9ee604bc74151e5850619bc16a51df80ae04928eec0330471471e107826121aa02cc2f391c702bd3af602c8ebca3af099c1308599239f01640e44eb58412080402c8eb4a38f424c9854d4186de35028e2c2f110f133d62808cf4a34f0fbc35b41c5838a43d40e18063094145161418de1215a1aac8a2516181d24582202c4fd0809462e17882e7154545e68bc8638a2ff0a1406e82aaa2fb0cb435a51758cfe1b728b3c10d02b945860438146a28b0a0c856836b0d5a331289ec187047944462fa91389a8317d42f98d40a1f31b7c33781270d814366326818f0561422e859810a9d7305f41564e21835e0b5270fc10d05a538668d190c49c2b431493d815c9c1f136427484069c1305f41584e0782f6353a700d30b2222057a6fac6b7219a29726f4c5c12485379e18782aa9bc71ab410983229bc30d0c0ca8dd98c9a0ab26e9c5c7041a08aa677c0af19dd37266c6814a9b8b427435b4dc182820a148544db9867236ac0a54db58b5a193434e40ab81f602aa6d5d0cd243136963a787249b3f018c0e34d9981ea03ec0134d9589ae055a6c8c31704c5363685d83769b13426c1bb4d8788820f426c1c5b5047535f61a18317054208e26bbc54323dd35ce18b8309063a349a6b7c31706120ab26b5c111180d359e14386309ac70ab4157803d0339358645388ab0ac1356e2e38b2a9aab0a1c31f913e9aa319b49054d4f850a009a6a5c64d0d3135061a190a921820a1c2b04cd189fa33442324d39a2a60d7c9834cef8a0a055a33ec67d19dd34a61318d1704cd349e8608eb90645345e02f81c89a1f0a1c191424184820aca685c3232182084c2b04d09832a08f21d1c3dd07a6016c1d14cf9832608f267ac0ff02ad33ce2fa856099df19e42b04ceb888e1192674c2130b7d3396266846a99c34864074863308d533761aa815e99b30d24057823e99ab1cd41e84cd382320572668c4e907fd333e1a180ff015e055a666c5c50d6d33260c78208998b158466081bd05a9330e1418ca684830c5c1204cc18cd219cc2b04cbb830e082265bc20f047532d619c929e99631a9489e43f9866a0fe23adc64f0eb501c60388db8995f0cc494d4ca786864ab264fc04b24651d8e1c287628ec30e143b04443870a110a63fc33526a531ee1ae929087970d1c1e54a5d86720532465c05324dd22fe0ed91f48f7701443dd48878a0e4cda42fc1fd24e51fee03387fa902b0d8c84c909110292166972913b21012056862815d0cb6043424f47df86de17d40d990d48f9f10c428c47c3885643623e0c0fd02ad1d6e141918a8e7f1fac3fb909921221c2c0af930b049644aa39cc3390e4242740a592a924311c6607787158672052a389c1af23211c46285836d0db11c3e087907c8b0710ac2c146f9a28a057237ac311060a08ea2cec11102b9160e258851a8a6b1a9428c913d0f62179c84c91890166057a278c51722761b2a1fec36b24f10f461f084d48797192435f43c1862e0c1c0c3823a8103098c1338081254d0efe1a1929905590dd61a1818725324ab214fc5db0c4d093e33591dc849b15d49c641e1895a4e420d5c41902b5061617c87a282ab00e40aa91d7238d045e0a0814303c104562cb85f68227131c34f40c38c8e1b02021c05d018101066498c870c2a3262014c0291916010402a80c28083010c1cf805b01a60104063cdab1b6a0e9c6d84043808231fc1cf831d09ce0c4c276805b00ea016402b807304c2127453c92371a4e348c1238cd08083010c020805b073d02c605385dc808300a46458041073d01c64438db08083034c02080b118fe031c03886151ba501c663f804101a60c4c02c831d00aa098427384f100ae36f426f84ed00e2339466a8cd10752102c3e086f5224501c663f80b10082034c1898059063a01541308071075236c2063c31300b20c7402a82611b1a364466c83a900e301cc8e74041808200a464c80d3008237640148c991bd201c41cf40b19b2a010a038c05503090106014804107a24e8a020cdbd0ade00a402085930b6607ec9d140419b7a15bc020858d022e379c2d98109046a011e06781fe808336f40148c7f063a139c189831909da098c03880410086015402b936700e648742c786dd05aa)) (q (ReplayFast.packedGroup 6 0x1462a6fc59f0ac1537625d8b26a9b70d8c65854d9a99239b2a6bc335029553561a386c4a5834b043d84ff19cbe3ecc7f887cd1fdd534e187830505595346327846c81c3038408154cb82ea532aa67c5070d89494e1ab8cb09f6b3ed4929525d86722c6267ac34519e948d614392349f6b07bc92e4e579cae3ed2a66c32b02995326a649028a99705e411d54c9876240327c5ce6103d23e2a9bac32d26e9039e1a28d991c0e039aa63c5c100513a7e11282231d3d53160a990b31b31530e2b885730559530625b8a4ea97f12dc2588c28a14f0d5c85354bd896e12c46354653868e194c3624e5783e207bc0eb8e56a9770d1470382af055a05d46cc54b98a0a0ffaa55c17529551c36386815aa96f334c4a540a18142009a938c57724e152d699d815aa9670d541bb54b188ce0aa42324d0b8686342aa57c3050db952b65f48cd3186552ae0bb81fe8cf30db433c9444a9530cac194832d13e9529e880815ca60f4cec0ae522d8d520a0c9164f819f0207d40ef93069f033e040e881e9260d3e067c081dd1c993ed6a538fb503ea394aa53c1dd03be398aa52c05d00be49caa51c345027e353e8608d4f0645429e19690a722f952861aa949f8a3244040af40e782ae009c26c80e6a93b0d5499e549b9cc204d478053e79e8e39840948f009c03424484c820f06d6380231ec63d27cd42ee63f90bb2749508e27f94229b4b02342e48da4a933058c50a549786be167230cc6190ffd4bd644392f525f94676982919d080552560bf82771f25524e19c8721213a297435b8087289952469f48770a91f0a04a32548da31e0b62a45c56f0aea1a626b5c10f1ad552262b790daa90f06bc90b83fca20f018c88354858a02119aa41c60f1fe552060bd80230032048416e547f8bae191435f547d85360a64783547b82fe2ac2a3cc4ff08c951de14c8f9299df0d2467747c18a020d2405487c0a80f055c93082388ecb0daca034221865e088414d82930ec951d633a8120a8e70d041b2942ea8e30d04061546f84a23ef2a36c03d04711f160b787c5035145be176916ea8d70cb435b462d8b3618b2a34c0f12669519e1ad8363181d5196106832f0df9518e84e8ccc9c330dac0d783630e26386416a4297a13a1acc3a686fd052e08aa6e2c5c7066e3712a30c67509821a6aa2fd0cf241951766ad8c630b922cf26adc5c51ab50a7e1a5829e815b0624056545b869618ec360545986960c8aa2bd3ef0e59515611c85b528a715dc2ee54298cda50a2a28d1cb195d513e3d48660a89b170411e544b81d211b2056c0ad047151261b486e706f918be317844d051d4f969f286bea88f277412cc367067a0962a22c28b05a9510e0d7836b238d51060d7836b21a9113e2278630a87f1aac1468322a87b154c2ac85f6a87742648488e00a87316c426683dca833052c90c80e9283150de1998ccca86b4fdc86692e8a8674fbc3fe526782ea05dc1004301834611ba061c4ff018509fe180827f24cd50c62f585ef172950be376837ca85b0624056823ca8570a2416b5429898246c237fc3810dfd45d62819174a65b08049968206a84f179c13551758baa191435e4ea186da45d2313c5030c4e1b042e785d51d4150962c88560a847191c35e53538b5e081a97fd0912619369697f8da526a550860d790c2a83f06bc1fe826527670c5c9d946ff80a61bfc465541d8b62081aa0dc36b035e506c3998801218a4c2c32d85e72641506e1b193cd02ba02cc0869417a82e0ff2641c36d0cde320aa0cc63326d136460ad810d264e1c4c3688d90a11b0d94373866f2119505e18b8712a7df0ce49f7532d806e4cb2933c2d50346094a3b2c76524cd50262bb9408a82b06ec1305413858e0982a08c2890645503e10790bf281b08ec01d940b8ae6067a2b5c63d0ad5502601b819ea80f42648488e15062e380212cc20f21961ff43968e0084ab096417e8254a80b15cc11e54038c0a1adaa00c5c108054ffe87d84e922b14ff6319869a8c97192c31e8cf2a7f715c432c53f98b26345a9fbc33101e6052a9fac44527e9432e19c8721213a432a700c3631c014fd632d849e99a70d6c66950cb94ba432c35b53f386ba4ae29f8c72102954fbe390909d02960a7490c53ed86ce0df29f5d21927d31fd43848caea7cf192c2b0533786724cdc52e53e5847e08ec01d924aa7c70e2c23253e1807600e415553df86ae4ae29eec329045533ce2f98cf2a7b716642fb53d98016040a9ebc34726fe1b129eac2af007a0ab29e9d09322a94f461b1815ca79f0d1c32a84ff0d894f361b1815ea79713f420384e908d94f262f589c28f9704343e5518ba3162f9c1748ab0a78f077c72d53c5872a0f6a04cc2150132488a9e1c5e7016609929e0c4bf088a43ea9dfc5750bbd065e07d819705614ece36893b2a77b05e40bb82628c331f4c30c5197a32e1aca9ddd30b06c642529dcc2ab274206729dbc5770bbd4ed6141864d0c7e33128e4c6ad23914ece12e82d4a763111425f93af89fa1192948c54d0bbd0b0e84892910d4a0d6c84c909102be0b0c059875f0416099a9d6c4fd26d10b0e1ae90c505860572687c6ab1a1d4eae13382610b3207228b8c3470c9245c2893c4fd224d4ea632486df110d02ae282834501554e9e22684f2a74b0ca41bb49899312263401353a3827e42cc282898ca72f193c28093969d73) (q (ReplayFast.packedGroup 6 0x3aa45f985f11afd553e03d81f71b16092418d831505aa02cc1c686a917e64c343ff87070c2a10726bdcd7b1b1555366d086091b2535ee0fe81f7039a1f1c6bd8dbaaa9707f46dd4e1d848a18026bdd54b070e1ab435581751af615842cb95449af715dc2bc8e1d0b0218446bd4e1d8c223cc470e554baa8a55246b48daf1e62371c35686a90bee37442ca86911b9646e46db55498afe16046b655478c16377aaa2c60b1b85550e30a8df2aa8317fc45f8d7f082a35b22b2c5651b8d1bbe1a086eeaa7f00541f4553d886254ee2e28480aa7311d42c38662a45313f4914846caa6f0d848a985f10e664df2a09c317282532c62f68cb0aa6b0d548a7539f81764e7a6a0c3370b8e12022c7c6a91a8105560aa858f0b654be61a384f925f1549e077871521ca549aa99c3432152378c2fd553180ae47f2a91d523206541e683c9018aa5b1a2434690332a5a409c0699522aa5b0e9420f906d23fe3f348194743993e4d6438d8742a86750cc74181391c6950ce09d81351e3d41b683690189e530a6414d8f28a2f704cc7225079a0660ebc73b506da0660e9c813505383a23ef2747c1331ed5356e2c5917a877f3a3c6ad83bf02aa1a2480c83a701a6409a7e6c1331eb53a3e2c783bf0b5a48426adc6890d1a40ca1dfc68d0d1240cc344952282ab356c2d7856f0ae616b43428689077e3f3460d8aa925fa0f2ca11875b0d7e45d45148ba7182a2c3c60980f302fe02342e48ef702aa3a3a7e6c3bf0b5e15bc2d6868920a62afc3ad917514ca3f3455b50538d1216b42b783bf0b5e0bac82983cb05e22afa829cbbd0eb645d45788bb51f9b172481f4f8ba7e21ff21dfcd5b0b5e15bc2b985ad0d0a1a3434483bf1f163f348298a8b05ca2e6a829cfcd0d121a3434285ad0ae615bc2d78d5b077e3e2c82982df1535414e344868d0d0a16b42b9856f0b5e356c1df82eb1f153f36344868d0d0a16b42b9856f0b5e356c1df8f8b0cb619bc8298fcd05d62b027e6c6890d1a1a142d685730ade16bc6ad83bf1f16196c3378fcd20a72efc545827b0e4d3f363938fcd04e609e413d8a7914ca0d24a074fcd8e4e4bac13d943313a93e2e5d38f8b0cde307486785eb1f5a0a6c83c4f8b95522e9c1708bde877f0efc7c58bdf05d22aa27c5caa90cea0a0c60b8de1055a2c3c7c585c720da414c7e6847722123de21dfc3bf05ce0bc4a96552fa13a4d5aa96c65b153619bc3938ac0aa570cb46e45529aa5219d43378c4caa532fb43368bf2aa4f12a428b43bf84f209ec1df8a648e4f0d5c3939374aa431c8438a507189fa101a7c5c305060e47fc3fd82d29ab715bc2b985ad0d0a1a3434490711ab63e2aa8ac4f508c9544e074846aa277146489d90c49f17544c7c5951b05de2ef27c5d2952a265484a8a951b1f1609dc1778afaaa2b034c0b492952a265454a8d952708664172a93cb3d17b2318c0bf842f1f2d5486a898169097612cc639867505d2303226dc4e909b61192a8bc4f508ca3e9627085329cb33e9472781d11cb13e960f481dd1f053a260f781e91f1d356e838856f0ae61a246ad8fa52a2e3a24a8ac0d3019e100a7d2c6890d1a356c34285ad0ae615bc7d285c72a3e46d4a908b23096212dc5909515163d548625d84b909662cc4a8a8b369ab73e942b785730b5a1a24a9081690b8e17146ad929509762c726add2951ab55486838856f0ae61a24a90552580b2071a7e6cfab03a23f32a90d00503c63eaaa8bc1e91f553e9683885730d1a1a247d281e31ff141c62d7856f0ae616b4342868d0d12545c83891b52a414f6600b93d8a52b0cf494a5523827639daa90c6890d1a1a142d685730ade16bca8b9071206640fc2e39521096e40fc2e395212a3e299453484af09fa4a5c535552194da547e053823ca0e305a483885c5207d41c655b8ac7097641b47d290710b8e0a6c53383bf1519546625c9032aa2f1a142b786890b5e16b4346951702d2544c55f8ad50976544c5648abf087a5462a8ec5c914dd5466217901aaa2f16bc2d686850ade1a24a898abf0ae61a34a8c8ad50866545ca8e8acd09fa11ac23280e909d2101c043814f13be05248728514aa3b544c55f8ad52a2e10cc0b189df0a2a1ecc39093f7152a546e19d94d306f954662b786890d1a46d621c84f7236a14caa8bc4af096a2b44566951589fa4a5aa89c3410d7d5446087835b260d1bbe37786c0a14313d425e90a084830d0c0c38240aa1f144c8719218a8031ecc390909d14ba4d5c0439400a3c34d442ee86ad23c1543638a91cba3960572a85ccaf23961672a84c2792749541e19682792a0b171c96893a4aa071bb498854d58c925352a80c61b0fa61edaa38c6ed28e153fe1b786d6a9fb16441cd54fba276146aa7cc4cd0b520f4a2dfc5cf0b7d4a8605d92a0a30f1a94106918726194d8e05d9362a5e34ba431a92f0a9ef0d84278547f9fae0ec47e8525d865649723adc34b28fd113e1a2875a851b0a3422753bd863a00a42e0830b047d14d61b1853481034ef40405325865a4c92a1fc141287d1cfe1a9873ea5834b0428b54f5866a0532726c1f103de078c72654f3860a0b5a92ec33524b953c625784b5133948560bb9214a9df472c83f54ed8e421c62a75d0cd0f5953a61aa859ca9cf018c8c754e58e4229740438343047e0c5c39c508f8e72297418b908ea9c701941d054e1a94e) (ReplayFast.packedGroup 6 0x2a7c3ae863505e518b635483ff0d5a18b49ed8dc28c5b37446db86910aca131c1e6808f0c5917fe2ff8d688c5b0c6c18a865b05aa17fc642812f024634922ffc0530fc1118e01b83cd23590ffe1ff860b1b150ffe01584150bfd00ae2b9802b086e0ffc2d481750d561ab42b985610d5217dc6e185eb08c515ee0ee91d488c71a9c3548999139217146df402b819a03440258573247a00ac6658415195900ae0258573247a0c5418f826708c6023c186802b047e47cc005936d0c5a370a015c02b009615cc91e8315063e099c04786ad09de139426e86a709d60ffc2d993b7226e0fac2bd821d0c5a36846bf912303b21d0a316c62d082a336a316c41519ae07641248a7888c7034c64643ff8d5a1a9c2ee41a7809613bc26e84011a8e0ffa047c1a7011e07dc31684631b75126624c8c8c8def427c64a83b11ba9118e0d3846307623232231c08f1b5d069e2318055011e034c00d86ad0d5605d40d386f71baa338c6ed85730ac216342078dde8def118c069805900aa0c5418f82610d5217f437b8cdb082a368237bc6a90bfa1bdc673860d19e11bde35485fd082a10346f94463874a118a0b7c16f0dfd1a066d78db3074e36da047c2cd0d0236ea003c6390fae1f6437b871b000e023a340c3a50afb15f46b48067241e16022bec1a30d0216020c8cca1190a0c7c18a82631912076c0c8446380964912166c1750ae634fa0c8c24914e9012e231804b059a363c0fc8ddb0d5a1aa430593db1bbd012e0ba82cd19da15dc2cf81f90096366c6ce86ad0d52180c2fb8da0809705d41668ced0aee167c35686a91a560b340fc804b193a05d467685770af2167c0c8818f0afa337c6f586111bdd337e26e84eb2236119466f4d2b8c22182c2fb8e1a99bf463466f4c9d859a07e46488c9d0aee36fa64ecc9d08c60b340ba8ced0c2a363a676c6ad0d560e1ca6f4c9d88c60b340fc86ad0d5605d46ed8e0d070e167c2bb85609923184c3078d9a8097118c16681f900961ab435581751936322464883870b3e15842bb86111939118e0258463059a07e464d8c890d5a1aa430593db1941118e16681f908c632a4708841519da102c0668dea99531ab435493da88c732a46e3813b026a04bc6db8d0d1a56118c88b4ca9876215fc16681cd1e621f1c8b4939108e204d40978d0d29ce34aa340c6ad063e0c5435485971d52098430045ff819a33b2166c04b040e05d42b98d3f0bfe36bc1668dcb0d123742166cd69039a47543a38775059a36dc316c6951ba117fe316804b02ea326c2b985ab1a7e1ab435585611912321435686a919521a042ff4ca983ee1a546544d3f8d5a1aac1c394249a2b04ec7024cdf827604d468a48cb8b22081a45fc5eb16f91eee354929e8d030c7c18a85e70492098c947462d80964d6a2ffc5f7194115f60978d3689330ec46d7448f8cba361415d8d3e83ef36dc64683af1b5d012e0fb804b074a552c2478499250e15f22c2c5851b6d15f6027831b062a0b4c35584e50d5213ac24e86810b2a15f4aa38d8e8afb0eb42be4499891e552c02581f709ca13ac24c9549094a032c0d38dcb1b5e0e946958d691f4e0aec23f852d0e8a04ac26887a91a1a198c23186211b8d16161d98db2893307dc06986ad063e0c5435480c904c255446d98cdf081e370a247c04b074a12642c2848f24e9161602583a5093247fc1c3954b03fa1ab435581750d3a15e42b085970b0355146c5457d9b2e182c70144a39b26182c6f94499aa96012c0d4c0d3034f36cc1d48dae819736bc1d68db6809f1a2c6e8404b83fa032c027804b1bb5013e06581fd039a35ec2ff81f71af2366c8b486a900a6162c46591851ab6128c64f8245056e556423891b31c21012e06581fd039a35ec2ff81f71af2366c0278d370d561aa40d48ced048e012c64f81a7230215ec15b84991c2d06a60fe81f70196366c1c381cd1af617fc6bc86ad09de0c8427284dd02ea554c7088585049206a42be82bd0c5a385a2bece111b3615dc3038e0c809f1ab4354804f249a0aec251857b034e387470840cb9af617fc0e688bf019616049268d2a819707dc18d8315117e0b4c6bd8d8b22d21aac3548d250afa55246b680510f760e4c6c284710d021654aa08d7f19ae102c0658d708afb22fc0fb8d2506360c541698d7b1b161f7418f857d0b36165c6c282631afe0afcaa783c716ae092caab457d8afa016c1c386ad0d5605d42b085791b0255546c282bf0c42198c238847907420f1c6ba457d8afa3614aaac2db2a9f04cc6ba48bf917e1604aaa48bf839a35ec6c585ff0d561aa4aa79555117e06b415b95592ab6166c24cc4990d01556e8b481cd0bfe128c0d682b7117e13bc35584e509ba1aa4275955b0d0216540649122aab711c41c980c919c555660e68d7b0bfe46040648cf6aaab07dc6b4554faa9e555403d91feaaab35ec6c585ff2ab20324aaa555983ee35b402695578192335aaa7c1f71af6362c2ff954f019255546b6804d19ad555645f805319c5553e064954eaaa701ec754554faa9e07dc6bd8d8b0bfe554c45f82bd19ed554e30a80d31ae1553e18d831503ee0b546bd8d8b0bfe1ab418f86a92a9e0984aa99555117e0924aa88cf0aaab1ab43548cd7049655446bf554f83ee07346bd85ff2a9e06a46b4555380f62d5aaa8c5970c01553e18d831503ee0b54354954f00f6))))) (q (q (q (ReplayFast.packedGroup 6 0x33420385b30b82177c2d2857f0c2e09c413d85e711b646244aa4ca18686061c85b83170555172e2e58714993b0a0c1a192e0992b1d8444f89a30aae15442a4855b192a1c5439487f724324d5c31985c1193a240c1ba87711ac1327638a87290fee48643198339028a009400d801307160084148810108da13f4666898899370bb44aa4c958ec2227c4d18c950c9e03b44814c9581d2155c2a88549004a006c009855b0716008423684fd131203b448182b1030e3584648d4eb18fd246619e9448913f00241d2843d12321ecc84e93570b821d84068872103060e2420384fd113e32bc47a8a9fa13a4d5c2e094e49233107c00484bb0a35233e0b881730df91d8620f80090ec212d41f6851a900f09cc8954761a86a107c2ab85510a92009400d80130ab6008448180d10ec226241f087630b8217346b0924311b61f6438f87188fb342648a94763a58e4d5a3b0c0d3019a034420f80090d5e155c2a88549070e156c3b087631ac2177c2e387711ce2404476b87f3076210543e986168ec715442ab841f00120e1c85c8187227a236c2fd94930b8217bc80987d10c2e0ec473947618a9215441d283870b6621e4311c57f0b4a07bc73745c38a5a14bc28e85251bee37ec8594569a4164d5a239c72d06760e46141873886ff18cc6dc4241870e0e2c4674089886e100a004c08904821cec004837f0ec21ecc28c8a9e86ff11cc1bf82410e760e444d1454189fa4f8a239c089086e00221bfc24106fe115e28c83eda9da1eca1c8cc8913050dfe04482410e762a7c004408984821cec0048339070e0e2c813900b0112246480d83d30d12409423a89af093614344e1929f0bd64082044c24106fe0224a00851886ff0904004876101b71ecc28c4089870e090480590270d460dfc28c87b10f661c8484e871514ba48649ab802f0ad21f6404485c307da1e3c06d862308e6115c3b18443100e15041c8870088e711ec23990250d16406a3b0c4cd0ec1322619c953c8e77322429885270e7532268138db31b62201254fc339004a006c0098021086e4b2c4c4499d8efa0fc23f0c52f204d0906004833904821f8448cc4a7098e133c26689af1346110495480ef119b1c8c3ca845c8fc3090425387e10f8e45b23f0c241094e45b420f872114ba021c84e93570b82100c1208719099a260a3ddc9a3131a13f43dd42418fc2107c38d824109ee1eea120c145004a004c12081030672233439487f726ae3334309898301de3bea466c719084a260a38dc41f06721abc2ab8549004a006c00980210e3617744c48ccd0b8a1fd4815870910cf04e438a471b8aae15442a4855b0e36268c38c87290fee4d5c3b885c124823582402c5210a5242ca3f0c41f21021ecc390909d0ec21f1c52e9357010e170420187d98e32260a3ebc4b1096e26723e3c3390e4242748d38a5c8ec31c8484e8ce10e2914ae25b8516801314ac4ba87610a32002419c87b30e42427438a921901d218cc23587c68ec314ac4ba8009083e1d843d984230a2e259438d87a7896e25a23b0c41f06721c8484e8a5d26ae021c8d385c1080625922e5d0cd26ad14ae004824112d20e1c1c58169127a1c6438f909929d225b41738509102a54a424d4241871613d412084670a4718cc0748db884830e2ca8a40098012129c291896506721abc2ab85490bba1714a9e8ccd1b7a25d43f587f50e1231fc44a824112fe14940d24241a1224c3463d88cd1c0224620d2c6a90a1642ca036c38b0e42427438a921901d218cc2364009894e148c4b288050d460dfc012801b002600844b684c512ea145c3d98721213a1c5452e8c7f24324d5c074802f010e0fb404488950c6617042e585c30f16115c31180db0ec21e9c0048caf11de09049218867242a01f403681a51ca9148e29187bb09ee25d4a0085168a471f5c4ba852b0a461cea3ebc41f0672146ca8787b30c661c8484e871514ba4d5c07480870b824f2c3e3d2a912d11eee1c49345080217043a1c0871be91cee6e68dd10a3e42ca38dc389071613f42329365080218cc2e08087266d1bfe1c383b5075e402a377cff708fe3d1a316c5b50b72099a300c543271117fe07880ed13b1169e54780ef139d1606885836b26d915fea3f8e5c83070cdc2e386b68063088c01883ef03061cec9ac456589f21bba231c7b321010f3655582e71539012e0f8804a83230b5465282bd03210b360a2816a83c3383430a8d9c822b033c65e402b805636bc1668dbb0d5a1aa408a8580834f1ab418f83150d5217dc2fe859904c1023e2cc86008097077c6b2402b8056069c35686a70096514c6df404b805636cc6488573005636cc35686ab02ea18146e1858d0f761582015c02b079a012c9308d0d01a604dc646402b8c5a15fc23183cd00560e3404785650b4e1f1c8b485ff01a6078464645ff894e13ac26e8465011e012c2ff462d805636ea2ffcab901a60f62231c02b01a63ed21e6cdb71ba20f343458dca87ff2afc55c863515150f3604786ad0d520ffc6e883cd1b6e370c348856527b617fa1e6c3cd07fe196c015838d011e012c2728315063613ac6fe8e110c5a118c69b84a505ae4822316c65b062a0c6c64d8ca91af20b540ee9164879b37441ff865b0056012c18a86a70d520c6c6db852b0d220f3437984cd06e618b47088e13193632a46bc82d503ba15ec15e8745154a) (ReplayFast.packedGroup 6 0xbac842890e8a8313e428586e10a650ef62a086a900360ef42a0850b005a1b94299863702d2150428586e50a6613dc27a8387004a0f5403d93030482477c39d899312b621fc49789b3084a09ec08c8f448e77150437f929b0aae15242ee802d0e76171421290571e2e04b47b2473b801220da37fc13f09f606922a0c5570aa217dc01686ff0e821cec4bf89650bd610946f985408e771d04016857b0dfe155c2a885f70e8a264c4e484250bd637cc6f8873a8e8b00240b485570a9217742a885f70b6205944298837105620342f585c504f640023a0c02d0dfe1c6c2a485570bbe13dc1c4873d814e100239dc80520d11bfe2ab85490dfe10e42ee46ff80361bfc1ded36b07791bfe015831f061a107c0b4843b047624f44bd897f25e622522bdc3870af61bbe9c583d88af700b42bd8169127915ee016857b0dde0ef4353897b0012059441846ef80364daa330c509093515ee016857b12fe142c31b81a50a6604fc37086168c6f13e427d861792f601b4418457b8aae154436385eb27be17dc401870b0af615022c3c42512c915ee3538df31c2225ec30a93748a8315041c3880520d21cec82a4541870e37c439d8ddc895f17142e3889a89571bbc7ee42b79fc23e241148e9282a720ac036895a824b0d9c68d402d824a00b41d285510a9212bc0a983a709560adc2d9868f039a07ec34490231f82409431080530dfd054e25584af024a00b41d285510a920e1c15b900b018e16cc34781fd03f61a2480a81531f7e405c14d82bd0866240c3e38928896b01b44df44af89560e1c83642b7870e0adc80783b320150ade1d683a72039049601682b7095e12ac09281fb1f8607f40a98fd5039a1d0481944ab81a600b2179c36d283d0ade01683a50036004c03e4153870e44d47cb4125a0360ea4814402d874a15442a4838702a6322c2d9838702a6322c44f868f0d120bcc363812503f20734120802c824b12ac0a98387056e413c8268fc50c4215ec15e858902490ade818902f1f86161c310857b057a0496a278744805b1b1c2558153004a006c25a9031205e3e642c38621005a496439b87dd0cbe198423f82b7024a3d5a25ac4ab095f0e1c80642f3913e07341c3815319161a2434784ab1bae07dc012801b00264034818902f05e63e648f18fc30f9a11c423f81211ead0bce255838702a6322c34490310d1e40bc31087a9004a006c0169259053612bc39e86af0eba1bcc1b982f3025e0adc08f8f56895f00b492c856d05361cf43ed863689570e1c0a98c8b0f520e942ab85510a920ebc2d990792a5a1a3c80b9015095e12d425586170a8217743e89010896b155c2a8838704824f242fb9012895f18840e683af070e12bc25a87cd1f7e07e47ca802d0ada496414d9178991753241d783b9201d227e1c3907890db0eb473746178c8e185a3e8c98d0b8a26fa30bc38b28f1054e0a98e5c895753c44d784ab1345054e73683871cd20eb473781530d1e41e20a9ce6d097239b43d481530976268a0a9c7d1074a15242a88e6d070e39a41d68e6f0b66185c3d48557004a004c1c594710a8211ac23285dd02a639c406881011c4a0a4411384bb10d91f461d28e6d070e39a41d68e6f20f239743d486172a5a1a3c73a847509760e1c1c58955135e09e424d88ab0a1a1bcc85e843c8483143412047a9870e07dc3d486170fa20ebc64583bc8fa31ea430b838703ee1f4464783bc8fa31ea430b838703ee375c1de47a9870e07dc3d487d1077b0e241c583bc8fa339b41c3901b075640323d4c3871bae325a3b0c35b29c11cee4bf840d08164eea38dc4f7268901b600480c700d90ef6293851f09e5031e1c3838907161cec20f83bd20da14a42908681018e13ca1dec52f0a3a14946e88dcd216501b6004806d0ec20ef425387a90f7610cc38d47c7a9a644b23ddc38720151ea60048617070e129c83681cd074e0eb480e81fb1f82014c347952d2046409431086ffa3020af43a287a92a71185e37f83870fa10ef603687c7204e0e1c805901b00120ef40678616877b01b43e39027070e402c80d8009077a185e73583b10c2d0ef63e3806d1fa601ac00487bb203e227c1de8724913f01b43e387bb203e00240358fd31d32089c3b08caf10da146c3db83bd8eee0ef2436c5570aa215242ad8d61227a240a1dec61107791eee19c86af0aae15242e085dd26ae0fac3fa87090efe146c95487ba8f8f0e1c3e3886d201e18547e8486d8f8e0e1c806869520311f1e00483ab0f8e39dc064840d1db11f1e00483a907561f1c73780c9081a3b523e3c00900da1d8434a87c6884f009400d80130042108421389888f8f0ea41d581cd070e41b4736902903fa07ec89a8fc31faa1d06029868f2a5a40bc818856d23021d048909163019e3a6a3b0c009074a006c009807d00da00241c387610f8e1f4673483a71cd51f1e73583871cee39b473483a90d2a39ba3b0c06d00120e1c3e387610f661bfc28d83ab076e40648068695201d1d860048721213a1d8452e9357010e1704201806f10d91f1e004806f10f11d8600483870f8e1bfc813900b0762406c30bc695203901b6004889f01a6325443c806d00de004c01280210036262443c83a50d5e155c2a885490b6617742e285a51d0901b644f8c9501a61d844d180090d5e13f403687d110f2107c1d285570aa215241c3838901a2)) (q (ReplayFast.packedGroup 6 0x161c4a1498d86aa54224bfc16910c90e2e2ab854907161782257c4af116217244c9497b871241c237fc6ff10c925a6051815692874a7c4a1886492b713e40d249438b862102492d5010a352456015823a92130d9c42348fb86c64b02477c34725ed23ae19a82270299236e19a8da490f31b8c1a0887890e32724036885290cb006c0044841877a1546004801b253d0fe62e483f88717140c2ef421b8a0a086a120c1351dd900861968ccc8037006c0128021023e0e2c4bf4021804224242ab8551004a006c1b6866f048209a436b81210bf64c9c42088650f7621c2420c2ef11d61eec47d42418042242436f824102a7054c492895a82a7054c420832d066623aa420c75d2a7a261c4a1415380da054c42087bb885626323aec389014a141420384010b82107c24042418dbe19bc1b6802112121aa4288850d0482130426386dd094e1a540b588db0a22155c2a8801b002617ec215843d0a2e1ecc84e875d0f7601f406494868ebb23bc4bd92e912d10086484851100420d140b540219212009400d8cbd122a1aa42ab85510a92009400d801300420db4337889b225a0a0c090824109821a4415782ad271e45243ae922c997b2424012801b197a0db448ac11f122a0e2e1c3838b0a1a19b42524cd5a13644aa65ec025003609a4090889b12ff242448ac42b122924964d9897f2202160a48ac5190f6242648aa892506aa2452484c3690dce21741b486e702c60df419e8341121210ac4098d41109932d621b83d492131b9c1b4837d0682009400d8269024232940368908995b1b9c654c36910b924968aa859d124932961b4866f05ae0c1c4e14c9b865654d264bc32d2a69270e3739230937f518c3b546178692185a46fc81900da237a3ddc7bb203a26e61d88e6a935f1b7c14f49a786e605aa4d1c77d0f6d2636258934129d1261e1aa8987131312c4088930692ff53a44d949758e424aa24aac0ff192d24be2f3841692531c1c3db8514921324bc1718908920714548728cae91b704fc28290b290ff12c4a88487986d20df242ec33b06f9211e19e837c906f108c4a147f19bce0df23e8c6490dda221a30bc0a3217d117e9fb92bb08bd157e136820d0ab702ec69c421b814a1002004c21b108e00242ad89bf065a32922adc55b12aa086c4bf455b8436211c41886a700120be409f85570aa21524012801b0026156c01083270652240c6b080a310ba33d44c489a30abe270c3e889af0c2e2004399915322aa20da3e8c00905ea086c423813f246e16744948733215a200498688da8abf14344dc89ae8013086c4238163001112d621292fa8013086c42389550012141c1a68c9b120619249d489c310fe028c0ab908504f635f465388788013255417689bf0436211c1c48009199a263428280a5255e101a004c90312aa086c42382e71252002422789a28013240c4aa82e712520a0c3f887950fd6424410d8847001212d400d889b231e1aa409f855f0036008428694c480130d1400485570a92336c15785dd0fa218cc79293350de61a4412089ae9157029467a46178a1a12d69ef89c28437185c10d806d096a26fa30bc1450436255403689bf0c2e192419580250026040c27f917113860b9c4948283238a329c43fd227115512d64aa82e705da24a44818283113d086e25a89bf0682086c481887f06fa0d941718928896b1abc25a496da6ae431c9854617804a004c0804427841a09bc65a421b84360cec0a280250026040c43f84b5113e0c3c1be421b80da51c44df400981d2269c65280090a02268c0788903068a141c4df84dd09ae4e8c09f832d01d233343f5909105ce24a414182ab050615242a885570036004c01093df138619bc31b922d06da45240d7821b2a661b72004c0090b4603a41c3816312aa32b44d180f112060d140ab80d10146033c45583d712ea09e42bf40099952004c00d896d084e01f41d280e9108e185c0768009120532a6213887902c60bc44aa49b988823354a744427884e240c0768ca9108d109e4b6807b12ea00b407489b9108e0d1466d80d3084e407434a9026992f0e2c28094d092db03a44d3896d10f2325c0b18cbd12a9336e28280a502ad32f665689a301e2240c1a2813501d239bc173869325b624a2656c0e907161404236864f120632a61768ca582c6255264bc387005a25d42d883d8992b0e2ca4249a7908e185c07689a71205323e1a68156912b0dbc86a4009912a00224dcc0e90c2e269e44a84b492ff058c423496d839a03a48e282ef05d2255448189290676058c96d88470c9e185a4b2c33b25b5253e2819170913f19241a382ae91370a0c1b69366912b0e2c32a84ff08d921fe37684b490bb0e242ed80a721c1002600489be906f236c856892890631a9c09f8507216520ae141881f86ca0b4a406c187056120162068ea68c2f03bc4d1415b8166056a063c0c70992185a3edc9a700da20f23ebc35709e11f36086865b09411ea63eb85168ebb061c0d7821a8c6f0db48f2457b821a41f20cfc1fd033d0ef62bd802d00360e241c583bd0d4e13e437592f90e820694279850902d205943ae85b10c6e26e44298961121e0d54a8546378c6e23ec176894e8c6f0d8c31b882b103e0bac4064637aa162174475827b0c6d1d764bf88ef12da20c43a2c3632a151d06273936b0a651cee823905920ce46e47e446378656) (q (ReplayFast.packedGroup 6 0x137435384eb055a11942778a9b07fe360415d8d3a89df00c4069858483ef00ac2d1820100960c3418d9531055613bc3d48a8b019647fc0fb44efaa6213ac26e846700560c6c18682ab063e13bc35584e50d4e19642ba823b235a00cc39d879f14be29a44e580f31a1920de15f8d2483ef0c6c015830d055a338c18d831505aa35a40fb8dca8f9b1f342e385c515e51f365e385c915f507de0e8936e806336ec6e880310d2a1aac6e888370d1e00ac356831f061a1f340fb856f0476362c015875d1a9a214c1128dbe90a7297c14d8dc68ebb00ac3ae41f78d561ab43e681f70aa616ca3aec1e303de32020fbc0090d561ab43e68d3f0ac2164c18f8315247a098c35481f70eba370a3e6c00929561f3241ecc810276354a41bc02b061a0c6c418c68f05591f960158d490536368a3d4c02b0f52357414e8d028f530a6c3f2473b80561ea46a48cb904523672018cdbb063e0c54018873b0b2607ec6cf80c9034e099a40ccc53147e2efca1a8c468e773744018831506361cec34482d48e771ab435591ab0012015c03e85ab0b5e1584011811e8063374434a8dd10d120c5418d82d700621a062c981fb239d00c606484eb09ca127c015803101a61ee40f181d11ac900c627284eb093e00ac06780d30f721fbc340856f00611a063f7831f061a00ac11c86ad0d4e177c018c68109ca13bc18f831504c2137435484eb034e1d746d0873b2246332c0188e1a8f9b16ac8fd41e78056079c0ed8d44839f079c0e78d788f5300ac3e687a91ab11f361128223198d1ebe06782388f53089c659475d8bde22fa38dcac1004a29e237fc445097a11920a4c0ef029117fe10783fd06d60c8c389802900ba1704292823a8b8700241b5820f050642b46e08143277a4f8401394a52829028618b830905550276004809501410246004809d0121169e2ff85a6834b52fc0d24551801215dc9c645258012045c084450f801e46a21dec0090cf233ca1c3ce7f026a3c5a10dd02b1d360fbc80d41a5985612b461841538b9227ca063d09714b100b61aa9306804b4c34849915280370a7c34890bc8027479c3d9400980121bfc0048013003605ac1de8025018d00260a980130982004c00d83bd02d6325407f80090e362582004c01b077a05ac004802d02a6069449e821b106e2064a6d41a5877a00241c381a50f6242020d2d099212241f43e692ea82a706940098153099600220a9c013003614440b5850f106225540a941a58026006c1de800902d6143c64a883101fe054a009c5510026170c1de852f0a4a14740d283130db5170e4328012804b15443d7895a802715441c3802500261d741de81650a5e149428e81030f5220f42e188f4907b0ef42a8838710a6170e2f585c3212e103482a47a99a3e3474859475d803600243ae894912c212dc28b87b121222064985475d8eba1a9c00d8009004a004c0b5813f069a141c3d489ab096e5274a888517126a1ef4385898d116e02ec05188e502ae42b408347a990e200223d3d09127bd1d76004875d003621644b0475d8012006c0b5883d0eba1ea41aa832d2a7a1e9c37493072a22234c13d810d126a220c33a93268f4f1e9c25b821b1305234e1aa832d25821ba4306860709011ea642c89c88ebb1ea43d8909913660cb4a9e875d130d20f648788d3096e20f491c490f86a609cc48789ab139212dc196919a921f10ac65848f581de26aa46fc50b0da922c6067840090e310ac426c5eb24a5086e21b821a9033006c2f589608e1b143495542c98bd641ba00dc16319da05a4004897f0a321ec4848801b10320b24438930d0a6a237a164c6a719da05a4004897f0a321ec484c82c922a620f2164cced02d200244bf85190f661c843d8909900360cf42a883672312083c2ab853501661c340af9155195e043417a8935121e052c92b82c9025203249cd483da1224b94472481999da05a4004897f0a321ec4848801b10a64c3429a8818904b0d9492b481386c232c23edcecd28de401a2abc36721a9152605182388713043c3b040db81d2052a036c6e3228d006e00d816900120e2420f87db28e2155c2a485df00da22c406d8c7f29ea264c043897a8fb705a400481630036204c1c4841f1a8251c4426401b82d2002400d81690012058c1c4841f133210dc3d388250fb620f428186ed120623bc47a482582d200240b18389083e266421b87a70a2a1ecc39087b1212235ec40988531a824fcc4269473104935ee95482f5066a4ae445b47a7894e00b43d3499982d200241c4841f1332036e39080da933305a400481630712107c9c989989aeb42449724d6d9ada3e3c0f78e4e9adb3a240f18e64936727244d98d6186c616726adcf8d03d2398a69ccf7d03c607449ae4d3786c2461a257c341285d0e2e1b486d6871333b425783890aa203148108387201610547684389871210041c584029a570cd495444af8aae15242f08ced1a5612bc80f4d2b99da1bb48134d1b8452088c7f5499990a6266463f88b699e3078c72f4ced82d210ac0044ce7818a099a671c02b1a991c0e38186b6922b0c7c48a4ce187520edc7344cdf888203c49784cbd888203bc995878e9287141c323810702ad210619d92308fd30894748471b85da243a2c3c7e9261515462c3855084370e2410d45879286107c94f858709ee1c6ca6381a48b0f210426789430852) (ReplayFast.packedGroup 6 0x15d41b385dd018a18b202fc9c9215a0d9c854820f067642dc11c819300be1b2405e93aa80bf0cec10783671a1e017c05f893c80bf462402f85568083083c4e4833b06ce01046be93bd064501c6030806704c101061b3820f0302421c19d89c905420c8c08b92a7030e0aa426f84ed2996170c01c8dc1029e03140b480d104c2040c23284c121ce0d9c19d837d099a1a540388563197e01020c0c0d11392170401490ad046a00e41b3814f1b82083c55c85430bae15bc0628261030209f40e491cf21ce018c1ec81eb02d2040c3ac85630e1a2b023accc8b29b221b4734456395362af443f8aba84fb2ae42b7827c8303083c1b3833b1572176406282610ade150c2b189c90b8200a485680391b8202041be82350bce08741488245030209f60678cba830314bc2538373239e439c1eb81eb124a09f43ac912103023e6c7cf8f96924b15fc55b8abd086224920f5ce4d1ab607ac0fa8e4895832b0455f825913a92ae61b389c90b8200a4107833b1a1e00e46e080810b6a069c062812493930cec18d802b055a193c4e44a73840234e442a49c986ce0cec1be816902c6272418d802b055a1ab418f86a70d221a3c3418a73122a02c411c4a73863600ac15580e9055a1ab418f86a7277e29cc39d93e12376033c062810324ae082400b93aa94e718cc35686a714e62ae46dc8b3d096e2cca55ccd971bfa18446ff4a73901e27bc4f9858f096e54444f349c9863600ac6ec49b38506170c355802b122a093415649ab8976240a4d1c6a30f15266639689938e424ab24c3c597087644522dfc2170b7d260e33585f529fd25fe84d915292f7165436c49618cf619dc0c8495b865a4b441bb4955a66a1f742ce493d841e24f24a4c20f21fa24f613090bf0aa208e249ac721213a5062487c0e92a4123d64d183f08dab143436a48e589f2191c37f48d38c9e1a6a45fc721213a1c5485886b4916f142c27c86d90b2a1b6a441d2a122a5117e079845e8df3044437c47dd8f2a1cba119c23104660c8a39bd2590c421cdc3ee866290cb0afc15d8fba90a73d3c15e8f388a9f1534141854f0a86123a41ed27108051d3e2e387710fe61fd43a7870927ba382438a48378696516c3ad90e90ba206422cac59521d216d408547f18cde1c421cec06107391f562da859703211f26196827b29651e7e2208482854f1424153471ba94e1452004c00929751bde0048d0a8ca7002432946c98012381a073c00901cd1b0e0048d4e8cfb0024a51464b8012366231ec0090c79189e00486268b1f00249da4585801233ca2bec0090c95159e004858e8ac3002469344ef801235ca26ec0092289128e004867c81030024040424f8012093a08bc009022d1266004938c849b0024126448f801233121ffc00919810c5600490fe83ef002496f41b380124b0a0d4c0092305069e0049172833f0024361410b8012042a0c8c0090ac1009e004802681970cec3f8408f8a1a19b436a4055806e067a027c2bd106d012e0158d5f0536388a018c0cb009e012c02a8031011e069c0d480c90dee3aa40c883b70945064601585a304020c6c18a8190835335c41db80c91909069e066804b80aa00c4047804b0196129c2d18dd100560c7c18a831b0d161a4416a820104c2069c0d9802b06360c3415681a9150e0bb454c41b3863e0c54130802b06360c3415684a70d5235146b28d8119ae0a6c2978a89152e29cc549835704964b020d3c31f062a098401585a304020c6c18682ad05aa012c37881a703ee35146c0829b152610cc0d941f780560c6c18682ad035300ac15e8da71abe388c67b829b048e29ca0d3c02b06360c3415686a7150e2a9455187e5066618443814055811e00c42d1802b040200c4047804b019637440d386a90062023c0258ac10d4e2afc06584a71ba200ac18683150636145c3d887b32122427402a865b05aa2a6c63d8abb0d22130415683fe80ab1aa4018808f00962b0406584a70a2e1ec48488055063e0c54a7b86c9284e29e202ac031011e012c2d1802b00aa08143538abf0196129c6e8831f061a031411c8a650e760cdc2e08703034f14bc55e40558062023c02580cb0b463744015830d0636015410091fd05562a2c34887a8811f00c42d1802b011e08247da81a9034e1aa438d408f8062023c069954d0c16550a047c1a7011d06a60fb80310c5606a2047c6ad0d52023a0fbc0310c5612620d9c6a914e62a5c4098a92834f06cc0fb87d5034d07de0658dd10a5e06cc018862b0b460c7c18a86a904ce03247da80cd0dee2b0442c8abc836700c42d1802b063e0c54104937700121aac35681770366158435490ce822b037490340cb9b6e032c01881f719c6159c6d781eb232a1f24890813b191a362c9ca811483ef18ac0fb43ff95164ba455c40cb83ee00c431580ca83ef00c40fb83ff191a0ee46db43ff8062168c01581f7040a012c186831b07fe0ab4545848f053620f2247cd1519450ffe01885a3005607dc10286a900962b0418d83151ba21a0c16a8a9b06ba18cc1ff82e715510ffe3548ac10d4e2afc0188dd1061a1bc455e83ff03061ac453285c112290ffe3f587f521221dfc36686090a3107de6e8803103ee00ac2d1820100960ffc341848f0afa032a247c6a915820c5418d82d315361394275849f091e2aea1ffc315063600c40fb82d30056168c100804b061a)))) (q (q (ReplayFast.packedGroup 6 0xc340bd817503ce20c41be41e7a4ce089c0e7830d0d4e05ec0ba887b02c60ab415585231011073e0bb8175039e366c6a481d51ac9073e0bb817503ce073c6ab422782f205ec11383410646137c01485c12a05089e16d839f044e0cfa416c6cd0c0a146219fc8ad067e203c19d888906fe229c9f784628fd305dc0ba8a72844f0b6c113839e8867171c2e4898e873f05e400c817b073e0c8a113c37b05b610cc06782268633171c495422782ea089c3f48e97044f05d411482271f250b6e16d833b29560c6446442db86fa05e40bd837b05b60c8a219c02921820cec219831985de0c6417488e688672354464833f06760c942ac854b06f6499c49c863306fe16c42ef88ed12ee210c219882c92ef499c2d8897727d21aca4d5d3e926ad24e693389390ab2152c1bf85b10bbe2724476c8ff11da10ce069843320c925de4dd8977086626aa4e4c011004605d408080ed136b3c8c14d8ef69273212403d8169105a210c48bc433090123560bb817503fe232619f88090676216c657871f2132455418c886090ff05e40bd833d2996531c19148398bb60d2ca65481f81da20e23a0c5eb1215157600c8023024111a6474908512150e860bb817b22a10c660bb8019004605ec1b2831902ee05ec40f437f82ca0dfc3df837f02ca05a41d080230022040400c88c901da23cc265855d024223dc08881391ee50e861bf816902ca1b9446480ed121617ac0958e5086ff05940b488c902ca05a42348023002204041d0837f05da255c4a2871509ea1c7c84c87410dca36e44ae863306c64da4a85894a8e83132c2ae887f12961fc42ce836312b9157627a844508cd147627a84cb0a650dfe1d088f311d2241427a87150e3e4264a7488f706fe4da2234c3a102ee232423488e9120a0d54a8683c1021a0444473846f11ed11a6a1a82a088a3455447343a181e6132c26284cf08d21d0400c8553074200442ae802308a2041c27c86a702ea059428e852d02d204843df8563019e03243dc810909e60f7c46488d511ee23a422092ad02221c7c67e878e91ab4fdc39182ed05361e5499a894a91932b0440d47bf81de03c440d474191da05a417689388ac738b478583ab1e1911a607984cb0e8223ca079c1650ac60044011810108d22ccc079874182d20bb44a240f381e612e4256833125521c7c84c86eb02d21efc21d80cd12720b7c8a989170e8223223dfc4f90a66150428489b522aa24849e69153016623543a0c36b269503ce37584f900321d043538559003e05a407985090a66272421c863307d21efc22f40f381e6006401181211dda0444176894a96672ccc2b144698dd613e42344b3382d22b06176882688d3191c23489c91f492ae621a853292eb09ec842487fa96e24422b1c56302ca05dc0bd89750cea21fc16a497591ce0ae41a083c090ff158c0b28305069e2b0438f9099157205dc8b3846e8ac721fc47981770032008c47b89750ac6059c1a7812107821be497788e692eb206c43f88f30dd625d4560871f2132334c47387f11ac2242a560c81b10fe23cc353817902f60b6c19192ad11d20d9455cc2b911cd25d61828325068223a41aa8ab912ea1cb255cc17702f6334c0ae8e1f11cd21fe00880232672040443f4ab787c2497a4e4c6eb09f215642a586bd259e10e42f049258c8e4da243fc64710db132c235470d8a1a50a215cc0230032047c15c43c185c60b9c47442b980460044311810105b605dc0bc817b05720f04191834f05c60b9c474836706d222e4485810f22aa3b9439982bd10023b9c12486ce8783341c15d8cfe857304ac31182db02ee05e40bd817505723494796832305320d3c40d813901de3cf41e088f285730b8c15c862305b6206c173813901de23a447983c102f205ec699832306f23dca1e0c4c1099623dc4c488fe85b705dc0088019004604fc31181010782047c386886d1036043c6918cfb057a04d409c80ef1a7a31f469888f305b6034c34684cd1a5a34bc69a83a911d921b601180190782047c0bb817510da0a6469082bb1a8521b668282bb19f51c3601180190782047c008813f0c46040418981751042239c0768d0119f60bb414d813312223464688869106f90f0618981770032008c0bd83c08c470044011817b02ea0ab4155864f0205158e09f86a7069a43022abc5c712090f061698319a8ea0b52150c90505da255a133c30505a5060633d86d4822f0dac1078267027e0d241918289051624f404b80a9004d01c6212841a80bf06bc89640458282050c0138045269501064e4836706760df4107804100be13b418c84e7277a0aac1578175030e045c2e1868f254e01c43418c8702d2029c06280d104c2018c252818104fa0a842128ac68543108c43f8a9c83032b14567842304f9017e0c0842b041e272402f8367067643046e08041019e031406881f704c2018c13ec27d1c7a04d4775427d825604bc717423584ce1264130418186ce0cec1be86ed00be0d9c4e490a9067643046e0820f06fa060484383c1032a00ec0408235247a1a5406780d103ee01c41ea4235841e017c4e483671b820cec8608235019e03440fb807107ad08d602f80c506ce083c4e490ad2152017c0c083c1210e06546e0803b0102159c0b48261275601640338163046a188c56b944715a908d66278c5104b228ea0c0c05f014e010402f82350562) (ReplayFast.packedGroup 6 0xc64178884e863305d40bc854906e605dc0088019004605ec93394ab00f600c43ae8319020217fc1d0919106960b4c3428121092211aa427c2ed0eba216a424c36f0645210e06282388a930d242a44833803e215402582f1111902c62ac854b02f205d411c80b1299520c64ae90952619208643f804a901f0d9c43f47e98a161b6a3dfd2f906fd1d3e2158c9a8e4f17b472846198c324c2a027c04f11d1188e176804e856f1c843d98582809f0b4c027872711fe24143a782b70f621ecc84c8721213a41fc8be80e90c661efca7488f6856f1fa415b86331b72188c8be47e98022008c08042b78e9e0cac15b87e902990ade3a782b70fd31c7c84c87bf0b0623da3dfc44509824da433a84d70af6127a15bc32b20fe188c15b93568c471fac84c812b20f90ade2c188f7283213f431182b68e9f0dcc18c462387de1462169c72705a60bb447982a120fe1c843d9852a85a7013c39389bb11fe50d44cf404f85a61314169872706fe188c1828343009e0cac3a787e90dca1efa3f4c2690f7f42144e2474f915a09d43a7404f8e4e0b4c1bf8623060a0d0c3f4837306fe1b9402783550f7d1fa61b9837f0a1205d4134880f009e1fa2407c80f09ee10e4299439f8c660e7a40fd30f0a65203e4ca8c9111651efe0ba87e90f7d1146372826885a70b4c372850b2606203c1bf862306860d541b9950708a1206e220845e901f0b4c37282d30fe20b9c49542d386fe188c1a182d305e21d3e00f887a85a70b4c1bf862306861c9c00f82f105ce1d3c430404f82ee05e4027943d04c51fa685393750c661dac48782b085a70dfc311830502ee0064011817b05ce0b4c49847bfaa0e1efc0bd81750fcb0ab429182aa8e9f0d5c195817702f64a643a783050cb647d23a7c17702f605d43a747bf868622ca3a7c2d905aa0434182815d05561cb407493f085a704841694741a8ae0572393c8490e9e0dfc39387410ebb0d0c311474f90920cb40bc88430e9e09ec3a088092a7a20cc05390b70eb91d3e3a7875d85da206a3a7c8490e4f05dc0bd82e70c46208418282d50c6e196c393884e8e83203c13a801f10111afe34a92668abb1a3c933429985321f322abc4390a8111a69e693c3261510ce7418f7302523c7a1e0c509097a14ca1cfc0e921410b86128824b1f650ade4198caf11e10a863df881f11e503ce2838c8e803f52ac025817702f2007c02780c904c209941b7943c803f499c079868f0d1252ac00c80230192007c08f926701e61a242d8868f2956034c06485590aa605dc0bc817b02ea0ff416a94d306da0dfc2fc82a1085210ac4b842a182ea3e5c7f68fef05361d0200fc04b02ee00440bc801902f605d400f82d903ce2444445831900120ab4a698821068e098449588bd041a1d3a079d2670b6252ac025817702f205d406482e101e6013c13083fd29a60c62079d267295616c417080c901a6012c2ac854b02ee0044011817b02ea03cc2ef85e1110e140c36088ef060a0c9418c810105aa19bc33a87b928fa11a2079d267295616c417080d3019e012c0bb80110032008c0ba801f01e61a341cf82a10632002415883cb02061304201855d0fde10cc0f38f4b056e40f423f892086330f0418c42a1a4ce1a340bb8011004605ec0ba82d505b20c14a69836d0aba1afc1bf82a128c205ac19b810719b611a4219947d1f1d0e7e0bb817b02ea223422882ed05aa534c44440f3a4ce52ac2d882e101a6033c025869b01e654b444840f388063f6421983cb01e6221c0b542e18192034c067804b0ab2152c0bb817902f61a14170839f0c46192418285df04c20b54201804f08a210cc7ec4451911a0b9c445439f80960dfc0b542e18192034c067804b02ee05e400c802302f605941708305068a098416a804f023e079c18cc8e705da2442170c04b0ab2152c18c84510bbe0e7c20182e088a300440118942873f012c2ac854b0bbe100c21988ed05420ccc17689512a7a24fa18cc04b0ab2152c32485df08060b8418c895112ae24fc19fc3372a790c66219827920090b8644688ad114e225c196953c809f013c44282791181013e13782731119012e0258365060a013c0b182b883cf2194429404f80960c14027817b02ea0d9444582ad06ce22f41b489310ab2154c2a5864903cd073e0bb817520a63e4a027c1cf009d079e2fc83190bbe4cca0f0c3370b8e245a027c04f00960da4485836505c624c2027c04b009e0d9c170404f83ce1c84352804b06ca0d3c19f804f115a523c482404fa8e2058c39086a500960d3c02781e1291e23ca0f0c1e11a56206a19fc92b11ce51c448e93f702c620820f3c17700961ff41a7872d02be02cc1a786cd06f20b6a0e7c04b06ce0d941b4834f0d46079c48588b312622384199820d05021bf40e741e780960d9c0f382e191720d941b382e31179079e0f3930c85b7179c3ed824b04923b1a113c4bb2a21079e025836510021ccc22887fd0e42012c1b293d302c632bc41041e185021a94a3281cf8e5a4552027c04b06ca2224445889d101e4fdc936871e8097079c1bf8227061a1a9c2ac854b06fa177c02581cf24ce1fa443d88750b8e07846a0404b8ab2152c35385df006205dc008817b0d1e1a242d882d505b61cec19f82e110b621843d4804b022a013a19fc6a70fca155c6ce42e1819e1d7216dc88910aa0b8444541e7844e)) (q (ReplayFast.packedGroup 6 0xffe0088960877b00442ca437f802220da18cc0110631045e0088116862b00442a742fb8022170a048c01101210276008809c85a700441de42c58022194a073c01101cd0a86008864a849f004431e41f78022189a0e7c0110b1d06ce0088584833f00442be419d802213720c8c011094505ee00882fa82f3004412741778022123a0bac01107fd042e0088314816300440fb404b802206ca023c011033d009e008810a804700440c8401f8022009a00cc23303390046150804702ee05ec00882d5039e012c37680b0802305dc00f81751a72011c34782a10032008c18294d306fe0b140e7836d05b204840b5817902ea15241bf8177003e34e4023868f039a15642a9854b0022008c2d986f3117a178466d93b1020d0b161bc8046854305dc00f81751a721a24023c01f02ee05d402381d703c63e1211bc1d703c6391a0e7c01f05e20ba4488404f825a04dc71c4047839e007e4078237058a007c0088179004605d40238809216e08e4080834b009e0a840ba94771e110a861628179003e202485b880f008e05d411c834b009e00440118101046e1afc2ae846b05420b4c78389570c6a2512404c8090589011e162817702ea011c495480f858a007c0bc81750a9120260bb8175008d08de162801f043a08da1d0c36121450b1643d86a7058a218c0258821101e20e41a7836910ae05a4434888110ea10c465842c592620b14440880906aa05dc1bb876921324244234802510ad0b1643d880906aa05dc49883770ed2426436f83a11f7a218483e82c519a64024336886e901305e40ba8329065621542a48808926309e411b43a186da0e8243dc87b1272218c1aa89312a0e215249cc87b02f205d4025892b067a021c11d85c102c637d44044931865a05d410e823712b60ddc2e0876b2996524c1a48808925705e40ba91f1009524964bf912a924302eca50491d8c8e4ec21d0d1570cde0e8248bc31309ce1b6a48ad091213224540ae47e986de1fa248ad2d52189243e22284bd093d242e28493f4920b062c65b48ff8c7a23de280831526d123ce28186c48d93064c36442cb840e00dc10042c785960b1c19148f185124c4a476c66905160b5a474c4e309c245648b090fa91cf18cc6d548c18d3654b435048bd869a533a45cc3552a0d22b60a081f72779227625887cb8856240a311c36b2696083c13081bb115a22cc45c93bd06460cf4192811721fa227445383fd0c462acc54489d30f961fc4558842b210250d4a9e84810f662ab455585c10e4215f447347cb95662ad41b180ed2a1654343e58aae8c470dac9a5820f04c243f444e88a707fa188c1b5934b041e09840dd88ad1166045c87e889d07fa22f446088e9021a4d9a474c8e90fe20d543a08a9291d30d54448907c91830d543f8866f13ba0b5c4489166917b0dac9a5820f04c206ec459811721fa22741fe88bd06d64d2c107826121fa06ec45685e71182394470a871f02561c52460c36b2696083c13090fd113a0ff446048e78e2a13f4707944a91c31c7c46ac12b0295232655a88c185da2a5a45cc36b2696083c13081bb115a22cc0fb814106460cf40538087022e43f444e88a707fa22e431188b91182171444448c1917237d445ec2ed139d22e65598aab13a622de2e28df491670dac35586a921fa1ab41078261219e069a456c36b060e0a2414581f71291229e1b5820f04c206ec353834b114e07dc0a09410914f0d2c353836b041e4ef48988948913b0d0c4d948978a1a19b436f836f0db12246196872d213242743b487b128d60ddc3098518911b04cc09c94ef20f9222e1b58317051608d2444c2ed1519221668d8e948f3f0db49d944a989521e7a119c02b046521fe187941290cb09bc9cf44ef84de13ba1e0c4f50781216e27f8924854f12f4153485386ca44b237fc4f50dfd045601c8114863f0c4418f484f805648fa3f8c6e50fe101562b98054861b0c3448a42298ba633a2110c2290441210e19c941885f71a9c845427f85f609fa247c36b091d20ce1a494068b1f0dac2c744ef866e374a18fc31f09dd20c628689610db1209e1a0836900db1b8c4bd806c8f7f1b7c061475d86d21b9c134462385da2a521d0c17729010c6637088b685730d2c2ed92a4846f20cc2ac855302ee05e40bd8175063208dc19e94cb0472170401483a1016217fc2fc836506f20ae406282db85b63b8c1238fce85730cf40bc8175117a152415c43a182f205ec3548369064502c619e80b0846f20cc0bc8175046e532c843834b0692188c0ba823d010e532c1a488270696255c52e87290fee05e4843804f243218cca1a894529261ecc1bf89510022008c0808583129613042354237863220cc0bc8175046e0e841828239019e09cc13d94ab10ad0e862e0802902f205ec1d085ff8d4e51621d0c17502f21524058834305da013a11bc5c1063220cc1d08087046e255c6fa80a3104d08de11b85c1005205e40ba8549018a05e40bd86a706460d3c4608019004605ac2ff883106da1b84488811f24f117fe05d88c087431704419817902ea08e41a583490686255c41389ab11d10c6618c883302ee05e40ba83a1067a12464218124874305d40bc8549104e17fc4ab83a109221ca449f87f7014e51349ab45ff8f7e05aa248c33907421ca43fb8ccc874305e40ba8a5d195e021c85a88e8863320cc0ba81790a92) (q (ReplayFast.packedGroup 6 0x21d48a194e89047202c19583eb10d60d541c28381070622b42968df8901721440bb882f085e0d541c08383115e09cc13d8279102e202c408836f041e106405990fd07fa179c41188d1882e42948aa48af86aa22bc2ae884a915f142c27c86e122e24c0c40e82df104513ee1c08383084a13ec95c48998d4a0e141c189108ec70e0c3b1487d81761062435c91f10d621f444c884b0f3a22bc4284899913222bc37587ab11a21a9446bc2ed121922be2a086e101a6548a44cc8990fe20b9c496489991a21a944e3487d82ee235c43e882f1096226441d487d86aa0e141c08383065621f42a086e1083e373c456c78d0f1e1e2c3b687790f0a0ddc456841690fb0d540bb8979134a10bc43e909921de057c05988ff06560d541c08383131a0ddc457827311ba24bc973487d86560e0c38f87690ef2053463f93f706ee0fc404388af120e09ec2e0913d10f9235e46b89c710961a9446848d782ee0e141c184f911ae20bc428842f0d4a1e3c3bc83f10b821724408834b263d235e46886a5135223fc0bb897d085e0cac1aa898d06ee22d413988e311ae42640af80b30a9e24cc16f92f91219235e1c1871f0ef205349fb83f1010e37a448648d186560d541c283830f1e23844a8486b923e0e141c18991106a21ac4cb86a50f1a2512435c86b130205dc4b188998dc25462435c32b06aa21ac1bb8769213242441aa815d021a235ca7491550a1246c4485867f123521ae13988d104f609e44358899069625744cb944305ce246a4aec36f0631247e0bb891f0b8a1a8c196896306aa0e141c0838308521e343c5876d0f0a0ddc3038416923f0e141c19324919b0e1407788cd255923fe4c9876a904320843198cd109b617043a1915890f718cc35b85c119a105de48f887b02ee133c21d854111fd247e0bb84cf123e255e21d854088330e041c1841902bd247e1aa843b10f605dc27c84cf123e16744db850912471bac299491f90f6059442881770e5a1c8495689a90dd61eac48680ed20fd23e6385898c91d3204440b880b2886208a46bc59d130921ee267817710f610ec27c85330a1205a40b288ef11ae20a4176881c91af0d8c352838507061e3c4a8871f022232bc47c48ad8706181c30683f090f71bac0bb486f89f64f7a3cec381070610943c3d2e509f717ac3c344e58e0e105a0bbc43b12ae13940bb84cf115a13ec27a85330a1626dc08886a312a20d5447f44fb8d460e141c184fb0f3a266c41f8fa10e311e763518385070604443ce89a90f1e254438f835b0fe2247a3cec385070612b44d1879c89f71a8c27d81670a66142c4db895f02220d544a844e592ae22b435183850706257408884e513361e3c38f871910f513964ab895d021e04444918177099e22b427a853310de235c43d84e709ca1a8c1c2838306721e3c38f8caf11d223e44c290ad18fe228a4aec363115a1a8c4a8495782ee133c284853309f613641e08509115a1a8c26783850706255c3c784d50e3e1cd48aa891f0cea127c08693d113521c64428491f90461c6448f49578a1222b43518177099e09a4336834f093e04344a8c385070613544a5c73502b922b60bb84cf070a22b44d88509087614cc1e084f709f626944c8884b01de05a44ac907f0e3e1ca484c83d122aa1a944969157138d22b642189c70a1605dc267843b02d214cc4ac816509ea53a442589991349210e08884878bd639420bbc3850702210c37289c7115a26c408886f112b253a417692371ca21cbc84c8907125a17b43828769050623742438875131a0dac32d84ad115e44b416b89a5033a3784031850f0ad64e040bb48ad908622b40b48958915b210c37289c7115a1ccc4a2c80125c922b628488430dca271c26793d122aa043449686752362269497287fd0e424ab40b2884a908705a43728843128a059442883551159252603d9438928b210c0b288289217265c4c2890b25d5210e351838507060ce43c7878b0e3e1fac3968715195e1ad48aa8633108604ac9e8815d06aa257a421c0e902564f44486896512651e763ce887488b31a8c1c2838310a21e3c38f87eb10860cb438f87eb08b21ad24a1c5c121bd24fe27b8ab8927317149924931906a4ebc41d492b86aa14f429c87fd0e5a43148f4815c88b326a442884590e29244694992b891ff05a44af48f78b8a4d5a3b1c5c50ec522b63518385070613543c693250e1620049ba86070d99229e28586e50a6522161c283810232120c3d0873519a522063d087351ac121ee0b2883e90eb0e141c08111090521be1c18869070a268a434c72d22a5218e19d917690c30d1c32490f890af053ca36810690ab05d492b41dd9d0e07747e5483986d606bc13183171c3120de6378c7914b250d45ed48318c8e11aa416c383070a1e2a413c3390901208627e8db9243203a43fa92012455203e2e7802290134ba43fa877f0a551fe674f88848fab07440f18fb28e9f07448c046bf9b1a0532036c3690682140c036465384f21d3a325ce6703ba3ef231ec2150109189e09c8e2a8b8700f4a0545958eda1dfc3b4909106ae20b44ad438b8dce0e2a2c7c6e511bd161605990968afb10949ef85eb0ff115762e2895a8ab3156407680f1146d156650780ef176d004600888fe8aa7004447b454f8022229a2a5c011115901b6008806c89bb004441344a3802220c2247c0110fa9) (ReplayFast.packedGroup 6 0x20ec2468423030a212ca3887a5105106162e28184891b1a9441d8445000a129c1c28383126218cc323864f1096207419992d70d6906b624681ad000a058c3d284b7128d12360d68005091a12dc4d4448d800a12340d68797105e21f4449c4b70962266a43ec87d0dbe023c13485b506de4dc243ec6df25f920be36f838120311e5e25b89a48cbf10ac32f886b0bce354446e41ad891a00143cb882f138e12c44d88811272e06b2417c34d0f7e191c8a685c1097612c44be89b7276221f44cb4797891a0014417879690fb0e0c21888f50f9d20be25884bb094e191ca38850110fa20bc3d2894c905f4ec4417487da52e25aa43ac43710df136c200482f8f3a1e944a047978f2e12c44d84797a72e241c0b182ed12b11e0e25b84b113521d744cd47638d461b361aa813312a11236366848d0009197e84087830cbd1236351882d0e5a1234099907c891b1a8c41687850e5a058c4af84b122aa2534489850d1d42179c24643f1870a0e0c9498762830b0e141c183f10efa1fcc0c286b68ec70d8c48d46cd8d460e141c186cd1d821462366c6a3070a0e0c1b1878b0ffa1cb441786cc883310aca7d92e4835b0bb44834005800a06b42f58796835b001420c8763035a20d60bb881712021f44324895305ce0bc449388770506329c4548e19131a236497f8768902f05dc17682e312a651cc493480b92020bb422c41ad82ee26b40bb89bd035a240417182ef124e21dc012941b11b106b60bb91a302c6254c1ab82e705e2541c4938877115219d414180a3216e44f46f085b9242e06dc011400588321d8c0bb8005035a202c4088835135a1d744a9481193621d744ac480b901626c41aa8177137a10ac28d887d0f6223748778d510bce197a405c177106a2044405898a902305dc3cc881106de2362408c0a50d5204fc0bb88b911520d24677879911b2083c1918d7d0fd30bb4480479984e624923cbc42b0fd1197e1c08383082d06b63b18419000a06b44e3445b870a0e0c8ed41ad82ee20d44e04005835a001436f81df132e26dc1a6845b13524e5c46b445b82ee27041c285170f661e4c22e80e919b500160d6850711de00144cb890d053e22d4197845b02c6257a22dc177138201b613c919a800b221c319834d018606b41c2806d000a266c4c2845b053e1e6447c88a2800b221c00292fc80db06b41a680c300da221c3198177070a116c3c890ef0cbe023c3ae85e7091a254a32fc8870c660e141a680c300da116c3c987b302ee26b4215851480db26044cd89470a1a01b20efc6ed0dbe257a0d6c34d02ee0e0c0d686df138210c432f89a9229a17040ef83f08cbf0e141c181df07e2170445e86332382116a0efc77b237d06b61a6817725fa221c06185c10c6606b400287a1135906b60bb8385070627044d4845b086226743cb40058c7615d429e80050a720e043368269011e0dbc247824d0916405c7df900f0cbe1f8c3a482bd03be06b220cc41906c6204420c448d87020e0c246481182ee21141c083830bd61b343ff8707091b10ac20b44198ec620fc0bb8845070a0e041c188510a1a106441483691022212c37186d923b637942468e0a902305dc41a8844883321441aa8177108a0e041c1842b10d6146c20c88170f621ef4059836f21de1c2c20b898d0bce43f4408483587060e1435191da8fd30e041c18929082d1e96215886e8f430e141c18dcf23b5137627f84dc8f0f0d343df4763870a0e0c08888750f421c1439a815d05fe1e9222cc16312a505de3b1845902d225343c3895f02ee24ec25988750f421cd48aa87f112251d8e262845907020e0c0b4878712be20d443588c30ec614c48ab87e91226179c468486b86be21f23b1c16908b21e1c4af854112b221ac4a08165105220d43b1486b88b205a43c3895f09ee10e4453483582d211640bb8429127520be20793cc8f0f11640bb816912760e041c184290f0d208e7d08714873f42743908715073e486231cc509121d13ee1418e1888b313ec0b28639104620bc41a88a708b2265a41ac4fb09ea13dc4498981119a20d2417c43910d5208e25384c5099622ba22cc43909ee059431c817712fa208c25c84b3135226dc1e086eb08b2271a411c35510a20cac0bb88cd115a26a44db83c10dd600c44e3893505da541c3b5890d116a201c173834311c60bec4994639905e05940bb86391256208a457c8ad133623344574639905e1b1c48f816502ee132c49c8509088a0f0437588150ed2263449786390f920b9c40388e8927322b40bb892b12d520be27d882f112705dc27a84f712c612e44c0482f82ca05dc4498639125620ba449c1770d8e247c25381651126142429986eb125f24ac4bc48938d8e13ec0bb892f128a0cac31c895d0dd60a7c49c889292bb26c42598978928b20fc259882e8c731a941c283830f1e18e438f92ac927312cc49589b6912725f49138892925f258c2598984925710a4437491f89f6107c21c886f132d246e4a884792189244632384649047208c4b3490b806213ca47fd0d1269e069a470c6eb053d21be1c0838310dd18e61968383070a1a943c687f50d6a0d5c3c5872d0a7a14dc2ce82ed1256476431c48af915a20fa411c8cd105d202e1c28383127113ee405835509f5202e0b283eb10d6202c41184a702ee23344568967097a25aa411c3eb10d610bc2978822915b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e4a7f4823896e1ba2054c0a9003d2076144801e90230d3436f888722ea07dc31d8810902f1b7c3ad837f28b620460d9866b29fd202e36f837e8fd319940d942578892095a3f3c5ef23251f962eb85d1004508ce11982ac8f8b192466147a58bde01c2350c5472435055634d88c102aa1a823d1c5c11c1d16561ab85948f43060c4f8479d8a32438c3d647978e42423a0fac1f5278d1e462e285c716511e3621a84c919a11e0e1738b068ef31aac898400380061f12380c0030e011c5e07680ef17951bee31a915e8dab0d6c08780ef2a191b0627b84350d7b133c453465f8a6214b4819465385e20bb4548459586a62e4229fc3332a7914f643d86b48a771c3c6044539944232bc5cf42f3835e0bcc0598d908a6f043432d8825169913563b287b088b72094a73885288b317bc05d9153214a01c2202c343030e0a0c3f243f18a460ab21f7c35704e6420c98643bd84e6165440343858c0e494a1c1c42b1a8102d602480b501b31c8484e80d8864b0d7c21580bb293d036600183390e2a053466680d9005e1c5a17cc33b05061ce40bb425781ee43ea0efc59526e9061632d882483030c4470a417b860a38520bbc72d0ffa43149e8865b021a2092003c32d04e61f9a002c4590045000e002818502f60604001845b0a2e1a8c17f87b10f664c1c84c8721021a05dc4ac8111195e45544d88907125a19fc4124003830a00141c28383000e077c351833909aa1e3441687290fea1ecc90c86b70df6000c3298946800f001c35181df83be05ec4d881810cbe06120efc4b10309001e0c284b1000a0e0c1c2878d0fea077c00386332432135439a818102f626c412b907d021a1c3212bc17b000a0e0c1c2878d0fea077c0038633243220440c041df800a061441687b307060e1426a8729030205ec074825720fe160c4084007894e11aa001c00507060e140c2878d0fea486441687b30a321354394814d07de052c385853f0a7a000c29c85370a76001ca59418182f606141f88005070a0e0c4e386a30672095c26a878d105a116c07487290fea1ecc253814d24321adc28c8087234e18cc37d85c1083e265c20289a882f70614002817b08b6145c17f82f90f664c1c39088d482f70c943bc844509fe129c0ef87830a1a1af49a8830b0d8219041de86d5030205ea1dec3bd091e126a185c50d060a0c2c36d934f09451af6286844509fe1a9c35e90e90ca20c1418584a3269a1b6a3c1c1df000a0fc43bc87ab121a0cc4192947110b6030c4af80e906960d546e482791169077e0ef817786e600140a2817702d5077e1f881de8ef30c940c283f1000a05140bb877908b6145c17c87b30e4205ac3ae92a913511de6002814502ee05ac329c3f10f060612192c1850ef2224c3bc84a707e20e141c194710ca6135439a8729064a257ca7489b6864b191c00287bf064a544c0a54653830a0bfc4c4947107e2061400289b7129a1efc1a5865311451de60c2845b05fe26241f88185136e1b7c3d0429d8c9e4ec2003c29d11d6001a3b1c64f12c9199e12682d887ef0a2c46242df8ce2199c0114257800a0e141c18822830b095c0bb81851132270212bc177030a0d8c4e0418582ee06144de825710f2254a12bc17706aa0b7c4d08185137a001436f83f7124e218448093f70e3e42640ae915304ae23621fbc17707ee26b416f89a1095a221216fc177030a26f4a3889530f7e0d2c45483050dbe191c183913f09fe45c4480942305be249c337913310ca2364a4581b28d9b0d0437186c087ef05dc0c289bd0dbe0fda22cc44b1acd0fde336850d02ee1b64182836f11b20fdc0bb8185137a1b04281898b084a21aa1fbc1770cda143436c836912a6455c4938185137a0b7c324890082f71aa436d8917060a05ec27985b721d10f462eb86c487031714139895a830b05dc0c2895306aa001419c86a3070a0e0c3c7878b0e3e1da43f5872d299a1c548a9808711b245f435b8377053a17044758901248622a212bc36f021a05dc13489ad0232249c337889b264e24041758876830b00143518177070a0e041c1875d0dce26b43c787a30f161c7c383872d14ba334c8a98087124e2364641866f2266049c48484e30bce22a420b8c7f083e10044c540ff8bde0d7c12b400582ee061407f89a1000a0f4425689ac87a305dc0c283d1137a1a8c00283f113821d74366895287e30d8c44c43d182ee061407f89a1108a0014253834d07a212e42568973135a10dc1f881f70b520e541e943f182ee061442286df106a27021e8c177030a03fc4d08845070a0e041c1898b07ee26b41f889c10dbe221c97e83d10c76191484c878f1b5a123c8998cd3124d0fc60bb8185000a0fdc4d686a507e10fde0c2817713160fdc36f879d13810fde07f818502ee262c4d0884507a243bc1fb89c104d2023c1b785e711b202ec03843f7870a0e0c352878e87a34bf42e088870c660e141c187790f220fdc230808701d203ca0d6c34912d103fe0c28177035a26f41c286a301fe262c1e88735108a45544938163089e1fa44a940ff82ee061442280ff19b60d1440540ff82ee061442280ff08b1123621b915881ff05dc0c2884501fe1fa20d6c177030a211400284a7106203fc40b8900830b06b400284a7096e12c441d883f088a0614428875d105212343b1884a891b13fc4884185835a0014258883f096e) (ReplayFast.packedGroup 6 0x27063d887b321321c848aa89c093930b24644875d146e272484c915514e61d9419f89f694e70cfc4f34a378eba0d9c1078041146e14fc50c4a37a87627263d887ce938f043c1ad874092031ec43d990990e4245546578ba4908f01bc724467186d2211a1e5c8ef09ae13648d1864928e20d041e5885d0ce20c3c34c89010b2212924cdcc7f011a4de2101c0770405244e50882e3143d10b62168912909b32bc57942c98592213442c8325133527165a48caf1401266e3ae8b8292f3058c524493b9276145a164c431109a266c28c87b3213a1ec484c82c912f2058c8aa89c516c125e6426875d213a0b241b281631392271c42c8979172d27261b28307067a38544de49c7850638545cb89bd0f2e282a486c90d22aa271647b89fa92f323dc29f89f8927712ec4bc490daa222d82481d511144d21d6031811e85c324ec1708ec904923b12425c5991b3d0b261648875109a51c4481884b121a12ec25b8b74920710c442686ed059221d4288843d0bfa41a40b185eb0bde240a4e0ca2718fe2c324decaeb07f2282a164c43110ea213426386ed28e226f4a3985190f62426440989c1096e0b224e0d15516b50b262fe82c8937b1bb4a3883412462266c5c584b71375240e4dd8a0b1082240c5a949bbaa222d8a49dcfed1f92091c76e48758eba2132009c12b0025186e212861a815306a4054457789fa21d200cc5770031106e211841a90f7184c49d42a5854a21ea3adc6df0eb5218e1b2886293730ca491349b7895a337a48fc327123d0fde33483f69367083c1fe405f86d6017a18ac36b062924d619c893484431a8c11040458626011217dc34305f5228e09988a2936312dca8849ad85ce2e724d1c2e717e926765d48809183d24861718ba8909b10ac490899b133a268c426851905da1ec484c91550f6642745c18b6316a62e5c141879d22fa2bac31982f1194e2a124d1c99d1336248491782ed134626a64388b5293470d5428c87b1213245543de870b21220d3432492b916c60a0ca8482ad15d6061c1788a84933b266c490885916e124864ce83551346248428c87b10f66426484e815d021a1c3c17689a916b2226c5a449a985da00844d2cb6111362d424d1c99d06aa14643d887b321321c840ae810d0e1e0bb449088cd0e1a2d0c5ad93a9255a27ea490c921133b26744cd8b670a321ec484c915516aa2dbca9e853f05ea2d140ae810d1135268628c87b12132267c3d9909d22aa1eb65f487ad15fd267e8aa8be0933b266c28c87b1213245544668b5485bb1b7c04741f3827e0db433f850d1d421aa4141922d01f603d4a9981a90b32047416e41b7830e44b40db81f2933714644ccc7d90f61265e1738b42932b0d4c13693a48c3717bc30d499389824d224c8c0ef1755186e2e4826f0c35263e2e28b409317060c633435186a20d4c5b0497fa3461934011492d8d2a08020d0c2a101e500ee0d0803d007603ca3edc4bf23611e5e84e8796812f00dc3ed4059830e32ec3ed820100b2002404b89308fb700d405091dc8c97192c0f7892c83db07b47c94797a5621e5a0f9c97f0bf507960f981e51f510b6e16d87da930b06a411c45f98b6a16342fc49818aea0aca4bfc2131b0502b610780ad041e434c0d881b3287e07d24bec50d0da212924bdc1250376045a4bcd15517e51aee35d85d1250525de02e910492e704e471749718ade50124b5ce5722ba0f6a4b4c3e7010923068e888c092cf14347504963aa222ff24b0c12f1ec5230646085fa92bf08fc49485dc91e3046c478495da81a08fa4acd25b0935254e107833d256a437a4a8d1a310a1189ea4d813b0c4d13b62a18eb689d713b4275494d9cc204cc71c49479c1e126a4a0c9411fd125161b3820f067a437c494862d0bb9250649d905f0c16418a49dc6070c22418249cc141223124ce940823c9263061c6b790b6839743d40e584a0925f3c040958f4682533c5473e81291ec524b60eb8e5a9257136444c92a3093524a611f8577047118a631493fa8c5f1de4422446f8376047423744eb89d618bc19140a9803e02a4042449d894a1a2c24e4927a1ea1a543448593220e128248fc333066228ca48dc3b91cd5244e25d871a92234ebc15490fa921f11142608f90921b10c440943ed87da14aa480c6491202227a2d0c3950b41241e141867506d6495c1578901a7aa456a47ac50d0ba2175c2b383ff227123ae08e811b03e923a68d5915a87971f941e540f981f243ea471c445093601948d848dd908a342246cc63306e9235e28182c491ab438c84048d1a762148c9e048cd8a1a1b7c98148c5982a28a49fb8ba6918705049d343d1869619141e841f583ea026c00f42bb85763f1a460c213047d2126354820f109122d611f823d007a06a2457c567010122b608e811b003d22a66b78238914714449e8872d213a45f431986f30d35226626c924685bb0a0c16e48458bb2174c01141f5908a007a0eec1f503b9101e1f184069127192485e48858d060aba43dc02b246521de042933f07ce0b7a435d01d1372402a428c5a90b5a008a425c4bb096e311a422c1a92445112e22586308153025c054483f984a307c9748ba890770e5c1ea4835847208f42b7927e9063061c85b823d0d7235ba417c0170016041a416c58d04c9037e09f820f10ae037c2ff40c38696030a3adc75b02f11afe19586be9053)) (q (ReplayFast.packedGroup 6 0x28bc6578bac845b0bf411680df048a1eec29a427586520c9c57e4245848a0bf411680df0a26134c2ca87bb05062cec13a876d0efe113c2958c6c84eb0d549d2827515a61c4c3cf810d085a31322cac5130f762cec5c88595065209b4218914e89a7037c11682fd0f76134a289c7bb0a25154e84c94e88a270bb45eb85130a6f028c0c390b7014208441508073036a4b7229ac2e71815144e1788ad289ab1c843ef44d385da2f5a242c31706120aba1fac6a705f50bf6438822c820f4634a15810685472094429850f00c6463c9dc422d81be091442c8163186a12c421885130f6a1c743db87d30f661dec3a687b10f3642641518989022254449aa82fd069e0bd45f580b32a7a22bc61d8b1b0a0e0d342e484d501d2055c043822d07ea09dc2698ab5090a196ca4344d5822212c409e806b09aa2ad40d7941d02b6081ca968c1c89ab09dc30f438987122f921fcd15516b9091628883f902d6037c26a84b1048a262448182f52a7a51cc52d424589aa12c428b82450a6a240402089c08a6b1354258826b1375091626a84b10a2e1ecc3908caf18fe427429a824511ee51cc42d453589aa14d413589bc8a6b135425885170f66427447b8721195e31fc19e826b16a6216c4c482f52552052c5c580e90caa4b6a26aca550f9e1ec43d99099213a455447b8c0b28e631da1fcc0df0a2205ac16483f908621f3c40987b1140a42648aa876514410fe626a8823096e10c43e7881307f21ec484c85370a6a455458345378aa6191a26ac53709aa1f3a29bc4310f9e204c3d887b321321c8489d93d1195e14da42dcbdd172e01045a046478c8e043c21887609047145c3d8909106c6544499e930b144202cc2f3843110260fe45ae9189160d191e6048c891441154ea388b8487ef46bc16c432180ea0352164c36313110a8e5b88c3504d70d7c4c4419d833a0c8417d40df92422ab406f82c9054609ac44b83f706aa0b9c581950717f50fde44b819706aa0bb45799507178d09ae06f8aad12420b241518a9704d60fdc4d18a910a550fde9cb82a484d70d540cb899d114609ac1fb8b2d18b609e441143f785da26e4579426b869a141c353836b027e1114260864710b645341fb80f70c024d442f0831f0b6a03f413581bb058e154c048887691470d544518c672a0e2cb2444c2f11111228e0cb88a2854b0bb44d641978cea0dac09f8345062a0a0c8d1924908de4724011811b039e4e840cb801f055a085415248a385da19d45e384d50a2e129c45142a385922ab415188971aa217cc27542a38592083c55680a312422a5c06f82a30bfe267a151c20f01461444379899f041e028c1a4823f09d616d42a68465005604fc1b58675215a5104191890505461a6434d84c72439267e17682f105ce2e7485b8a9c933b0ca41938af292430b2406f8a97155a26745f0899f21321ec42958c1f272e24824cecac11572309409f819d120a2672446d51117c1004e1aa888d0a2e004c9834ac1912e21646134a1f85ce287a55ccc2507062c42548c7b10f7a4264385899f131a2a42556ca97245d2aae37688ee952f037c42c81630eba292484087b10f6642643909155195e2ff45e4947306760a0c39c8c6692cb03a432a8964952345545814a8d973a32bc50f484d909a27b235dc5c904f21aea3ceca8d0f3a0fe45124a8daa762c2a4e4ca0d11ee2ec24d0cbe90a7e2e62104c43f0f1d06360c68208933732bc39084628fbf1ecc3e746c585ce279a35dc32921760bf44cd415b835e4c9c16a810d02b621fa33bc36b22ed13ae1a480a3217e1774251c349041e028c4944465841e15221ffc05f27ad03f607e80f7022f02f405f801e81bf1f3c08b867705921ec43d987bd21324274385915501be00844c683ff1616225c53943ff88621ecc3bd8349014642fc2e092c481bf045c3d8909922aa10c484889c90592037c4d0889707fd037e33b81170f6242648aa89c905920d2410780a3217e24a406f87b12132455484885dd0b6a35441ffd2e517d5037e164820f0a92028c079803d069242fc2e88507005624a409f885917d614341b784a30d8a0ffc27580df0d761ae49599139002a11943ef9103097e44544be41178f9e045c1aa867705921ec43de90990e1641f40af82ed021a02cc4578675264e4924a8482f114bd045e3e787b30ef60b2433b81170bfe2724466842b10b22c6c40ec5c925891e7e0d7807b283917fe2ff834d0d4e0dac09f80a3215a037c07945ff86d604fc107854f0bfe1f0420dc0bd017e207208bc67713920b2442c87cf0f621ecc84e877b21de10ac3cf8c3b0d5235442f3841b016611bc96285c9022e2c623cfc13f0f3a2a3447a8b1b068a48b4994879f1aa12a361b5813f0692083c0518779217e24a42e082350d6e02cc17a949e920b0d2410780a30f82152485f8929256617742da944091eb1e7429f8aee915f0dac09f8349041e028c30b8779125208d233bc9c9245d128e1b7850d262e17cc25186d90cee17d4353820f06961b143f2890527c91b161a5836f041e370445784df00524ef42e0809f210e1b1404081950c8606ca457c36f041e23d49219087013e065445749c982c62722539c859161928de6578c7f15f527264e482c90eba216451b836714e61bb4a39885d12021f3a539c3f90f9e2d043d980410e4232bc5ee4a3794b651c4a3994c11205) (q (ReplayFast.packedGroup 6 0xef4289816309ab160c3d890990b2a160c3d9909d0f6242641de819129d214fc26a861a8a6b14d4610461f82c60ef229cc4dd142203c452044dd81da03bc5e043bd877a144426e816b061a1b8c42044dd877a0c340c884dd14220bb451584e786821b8c91844dd8322037c26e84e70b061ec43d990990e4232bc29c44e78026308226ec3bd061a0db4354819101be1b8c1a0861f0b061ec43d990990e4232bc4c4826b26aa0bd44e280b325522f0426e84ff09ce1b3498886410ca2153c44586010ac1187e4cd8bc28c37060c58843bd877a48ba2cad4e9184914fea74826b16cd14e6a748ba8877b037c0c8830d077a160c3d9909d0a7214fc523818304d627b40208a008a7f0a0c19d85830f661c840c8873913120bd40a592a901d21d8c62c453981be064418683bd0b061ecc84e8721131209ac17a89c50a7232bc0a68bc7010e060c35b8943109914e61868191148e060c17e89ec877b317c52183ed18aa266c5e1833b05061ce43d98517094e1b9c33788d2861b06441de80df18c20c343dd8c26861b037c0c883bd18c20c342588962861b037c0c883bd061a31844bc858313121ecc17a8721255232bc0a58c5b12ca2f22186c0df03220ef46308c670b061ecc84e898b165a0cf42c187b3213a1ec484c84b10222167413594b505ea2e0c05986b70b82432c186897b149111ee23d8c20877b0b241de44d389a628aa1dec3bd0322037c4388c20877b0ef40c880df0a720b245fb9155213251c43d8852b18a914e6a3983bd8592064406f8c5f06c614e461083bd03be541c1738b7f04f62ca45fb9443158914e60b182c90322037c5218c5f0672004c610853910ce14ee38f87210e5242443d987f72616500c28c4539867223ec38185ed0f2209645bf451397860bb4289453585da2f0a289c1631841134e1768a1088f70b9c5fb41c18e3e0704391445786824c0c87c913309ae19148e99310886344cc31b884b11350e2619e923082af0a840ab422d8cba1be20e0c795197906461c480df045a06440e084310f761f3c3d887b32132427401084d308ae1b7c443863b0c8a06cc89983552a1211ea269c98d167111ee3878b0688af0bb422b93a915ee26545a64457967226545c744318382064411680df0862141c9d488170f761f3c3d882ed2132454c5a6438987121db2218c7bb01460d243e787b10f66426484e851308ae13ac85f85f30b8251ac29d86a906da19bc45780bf0861115e0108b8e886344e426b842d841e0d240518465017a055c01e8939003d0e263bf87ce85330bc453741c183220dcc9174191845a06440e093a905310cfe6698afe85330a649174191853207040c8822d01be48bc1a2833f0962145c3d9909d07120a0c44d866f0c6e143c031918f27720abc02f863308ae1714358433f962a0cfc6194299838232b411642458dce21720e0c22d0322070412282990847037c36f888725fa19142f085b52266048c258898902220d3c7b986870dad0a6612281910382058c14c4389aa221eb214cc4b10a2e1ecc3bd842b11ea207458c42458382058c06f838901be06440e08163162a08b45d6833f18661f3c1778aaf0f6e1f4c283834d0c362dac0d786df226643e487491f926590706288816b032208b443c80df045a0704135898905ea12c428b87b30e42427412284d30f6242649aa80b305fe544487783e108461e3c3ce86e70bc619bc8998ca5290e179c28785e50332105c23d8faf207a0a647954245946e32bc3e6935683830704371824487f31c5c50980f1149509160e0834124620fe20e0c7cf0f661c8484e81c111ee1e820e0ca3714a506460c881c1048a10b406f80a319ea52fc09f822d07124ea4218820f06de128c27590b70ace15346944431aa2210c2216c1c1245e0916116836906860df4373822c8383064411680df038209141c484b1085a54444d08507102d10c61358b54885b165425885170f624264171915316a90e262118388848b091425885170f661c84a888b99195e286a0e0c1910382058c216822d10f212c428b87b30e421ec484c89892a224d5417a80b3128a021c0a6953d144910b606f816307f31f3c3d887b321321c848aa85388383058c0c8822d10f2037c0e084b10a2e1ecc84e87b1213209ac48641c18f9e1ec484c915307f1064611686a90a2210b40c88041117642b20c8c42d086214dc116836d0d520d0c141813f064608440c8889b0c6e0aac6cf81c10541064629b80a306da1aa41a18283027e0c8c1088de3032a064492b912d1b3e07042cc82a11b2a1b72218c61f085a08b406f8431045a218425885170f66427422b88f704d627f222bc26b16dd10c6517843110c230ca218c43111ee115c3fa8c290e121dfc38a851b01d2129c9a444d3aa7a2822216c42d09a6058c29a84b10a2e1ec484c84d589aa22ba29ac0df175a17fc6198905101230a2269c42d01be187c12284b10a2e1ecc3d8909909a61356059935489a74274390854f09a5091626a8244885b08b406f842d02c614d43378349014614fc36f85070f7e202c0799133105e1664a46453f8a7e165229ac1630a6910b6216861f0962145c3d987210b2a09ac65789fc8c3f0bf4116442d845a037c216459584d62d1229fc26b0a7e2dba29acb6b0a2726643e744d3939232bca1b8a32885b1f3c3d98721048a0bf619e89c2848b) (ReplayFast.packedGroup 6 0x1bb44844153824e094ca3982e302a62d7a180c00b0201094e5e28459169d049e04c812704a62ebc18082c5187215342a7874c8a9b28c4059945127990c0604c85ff0e99094e0b58127013217fc8b74127824e094c3a68bae84a7049c8b7415388b22fe2093c6d9024e1b3c1b185ed07de4c341768e5105ee1ffc08681110eaa2f4c1808252824f02641a5812718722db45d787bf119a43e41af8c2b186218cc08880bb28d21f740b0412781320d2c37187bf119a1534a74872d0e42049c3bd832b25520bb45e641278cde1b7c09380990146054c07946e3972a1164632415386961efc466882f231e054a367c2ed169d15365c6845918b9094e13982528a0f454c1398d88830342640c08915279a06d4059809d2446007a273c0251871108605e934684cf0c1c1334191948a108451d417384de49a204cc19102e6026458b84af167e009457344af86ce12ba0b9c4e70a0e05cc1b386ed10b905ce28381910dc6519c27394710dda1f4447785030a9a05cc8aa872d0e621ccc390875510021d6c503826f041a17b436782bd04a515365ca8a5911b63192283c4e70682141c1b3942e8a0f1b8c27381910a0e058ca3881050f2217f42f5854d01da3c14171826f16bd05ce0b98bf88eb734ac63f8c568a0f064428346e3a8e6139a283c8651729139e0c8809918721b8c273819102d6026461c85070eb602643c244e78132064461c84e70dc71e845f344e78132064461c86e309cd1e164328b6c8dc702645d78c390cea1b8a3b6c1af290e03240ff46e390ca2db42f58e51021a4c9c1778ab089cf210c618419181321b8c43c8191013221945b684e70342308a273c099275214d451841918132064458b8af909ce0b8c5844191832202643b6878503421e423c2c8790e991db62738099032221940d08b6c832302640c886e390f22c5a0c8c1910eda1b8c29a82e317f11db629a8bc48dc7026427385351845064604c876d03221b8c0b1874d85c62f9a371c2e31445064604c874d14621b8c0c8474d81321abc3a6476da9322eba3a6d0f125ea44ca36cc6d91845199e10b90d6813302644d343ff8c920a0c0ba83fe8beb140c2e7907a8b7f057484c87692a1115364328a0683430dbc36f9175034207dc183854d036616fc011454d8dbe18ec89f41a18a9a17d4414415386da1b7c33790f911da44cc33390e8813302640a98b3f0f421d34584415381324ea43b640998f0a054c1aa95090ed24264194809922aa489c607409986aa54243b49099014a057c0ae80b3021a21943c9809905da1e9414192ed03411e96194922717b51e4e19492271729054e3c28153137231923c2c7930f0a20449d482ed0f2321945a74785828a1e12365c5d511ad054e4d381530d962cfc3c88b090f43043c243479182a61b2c59f874d8a0e1d34573875b0edb0bb457c475b8506192427d93d68e9b0d5c139930d0bda0fbc3ff8e5105ee1d54086811104a60c0459b46cb869a0fac36f93a90f7e221c97a8af9166218cc04780f106aa255459b41538f22054c13c85c926360b9c60741538d961e440a946cb8d961e441aa834d04f21724a84876b0e9a1db41418649032e0ab40be93dd041a1d6a3b6c79106aa54243b490990d9619d413c85c902ba04343b693270f3a0bbc98d8bda8f3b4c6c56b476d85da1db23add31b17291b2e3c88355069a04fc13c85c906521a9ca8487690ed642643a686cb050619249ce82ad06d605f49ee820d172a35845c646cb8f220d54a84876921224264194859d0eb631d45e993cd01661b2a3c8c7910f2614d41738a2282e705cc5114793a75245ba3c8c6df07d6218489992f50a6a1dea3c2c6df10c244cc97a877b85da28520a9c6bb02a629623adc75b17191db65a78af917b60ca41f746cb98ea1b2c9e8930b0cb604342f382ef28422b3a01dc34d0a0e4c0401d475b87de31d238bc30f0e1f0c5c143823488c31e4c22e8461094e4ff2384c6b926fd1b6622c8b6c82a7054c4f9827926351b5e2f68273200d060618b81808c8f1ca40a340718bde10942e280710f0a1dec96244df8f4a4434a1b42c58dbe191a040c34b041e08ec85f836f0d5237040ca80810bea17cc2b384df05891b362508899091e43a2343c0bb0f4919461b6912d24ae212c36e464786de205c26b93170db217cc3ad43f1832a0fc49d0461f84f609cc54041739612236c5af417182e205cc3af461b8bd6161a2cac5ed0b0d0fce1f0842107e50e862f880bb07410c661a383188b1f048c7a8453f86d606bc0ba944484131a9410488148a470ce445f40a1830e42dc498852301410e761ce839a8a6b17240468c7f251212d21cec39d0b2e18ac132451387ba16441ea42b38ae60aca26ac933062e260223dc13f0692212222bc6e52651113e336858e8847043431c419185fa115a016c02d0322037c1de847b09621eec44643bd854a32b418642a5877a00b40c880df054a00b406f8123061a064428886df084604440b59471020a3bc426e8912877b0ef401680df03220a9621184b102c60a94446442397ee0b8c5e143bd805a064406f83bd0962160c3d987212a222a321decc5f17ee290c4e38bc2805b108c1de830d2752187c21183bd061a064406f844f1136043426a8c2118aa12dc016442381be064418683bd0a26187c29a85830f624264283853f102e108a289c0df0322)))) (q (q (ReplayFast.packedGroup 6 0x192447985cf07fe1eb44a7844911561f123dec3550a5626243de88f9160d1f163e282e70f9a30144dc8b048f9b14ac3de870b131a29ca3e2c7c510b22faa3e2c10f22aa42643d8852b185e1bb472844498f5a48ba190d09b131903e622480f880d302fc03440bd886e0c8204ac215017a0f9404a80848e1f02fc3874655831e08040ff857101921952034c39d00d10a8e141833b05451efe14183670676214c41281bd0376046c2b0809d02111b2e2a185450d9519de141867700560ab23dbc5c5096901a603981b100d11e869f887b28f3b1b9c36c479b819e20f20f6d1c9039d07960f681e5193107b67ff81ed1ccd063603b818c8f2f0994130858d063d1e4e3ce87928f174aa4622475ba986358a38dc1351e391c2606988b08ddb17ac61746558d0207f432a447f9ec611fc821467d815619f2371c9df0706272a36cc33b27d91b3e1078343270919667709051081a417232acd6f04c109061208e3e8b2b0d1466d44f18b821e820c2d307021a31dca8884f1030a30222bdca5b13ee078451f453b98e21d6c52d45158a2e1ecc390951118062c2c6958a24858314ec0a5425b8582096a208c329096e466a1fad4c30d390ef619280ae85ff17b430c42a590a21a7214ec4450982238c24d911d225d094e2e383370b2901c605d807084634cec8a941a98c1a184c2c34181814e0352083c441022212dc21585150e361ec43d982ff21321e6c3c5841126a902be0578181020e2d3425881a916a2160c16495110f662d4c5a1909d03060bf456d41a98302044425880af28e22d2c2958441131252d43d882ff0f3610448ed4107830202bc3ae885916a502be0c08b4506aa02bc4c48b4c815f06045a289a903020a9400989f906aa19b40d48b51065a541c44882e715b6057c5a1834919de02bc059825306da20bc21584810b82041c00788b4835306041a687bf119a2d2c4d88b42830306a40c041f3827204cca8641a9877a1eb4656816303e612c425b81a9170a196450241a9896e12ec1de87ad02c608c419d857b053a06a43cb872d02ee45541fa429d896e12ec1de87ad06760a741fa828302ee427439c86e28af7282c5c588d116f90a7625b84bb22aa1cb436c864f09fa24d49d889fe83e708c428b81f30f661ec419d836505060e4470a8a0a83e7145c3d9951106761edc0f9423190b22e5a0f9d5110a2e1f1456e914b0f6506a64ff829d14050606917802d035222ac0c081f3096e1bb45b441f3aa22145c3d8909103e615ec11885370caa0bc49728a848cab145c3d8909125ca2dc22bdcb6f16c20bc429b8a8283e7145c3de870b0f6642740f987cf065a51ac8cd81830c0e184c9298aea83e72dbc4c68ae883030d1466d80f511561414055889311de53540f984b7030107ce5b48b8b13722b8a0c0c8932a22145c3d887bd0e161f34141870903022dc44c68aea83030d8c0c041a9805a02ac1a2813f129e336c45580f503521b3c25b8b690db207cc32a41a9aa22145c3d887b3213242742bd8231113648b431b810d00c641f40d487cf83062b7a118c5170f7a1c2c3d9909d2a222d54118946b05e245f42e088d914e915ee5b7857b13491f361188b548f8b54444fd47b78f2e27ea06dc33501b508c64c68adc845f08c411784028f5b140c55547a584de1f9a3d1c0e90f4318cc9e5479d826a04bc77844099a72102472b47939c8a04ac71a479194360ba44e9478581a6100a3bdca5d26ae021c3d144a98cde1942208c41109511d6e6958b408e9b549c59a470d81de2e22376c87117151b8e0c189e28db32e241c18ae28cb3196421b84b109762dda367c4b1096e2e1232cc4a7096220845c7465585ce2d6a321c437099a4ffa30fc437104117fe10892228a9f23740114461897612c425b8c5308c231da2a6c64f2759118614e8c7087eb2d6c14e8b56865f13f449a42cba916436a0b9c32f06be05ca071c1af06d619bc33c9487264e4c8c16a81b3017a02fc07185af0596007a1e5c21d200a4c14a4a429786be4ada14ac31f04c50a4e7cb9305080509568e8854321b508ae19986a3052d068e26681a322b108861aa912b0ed21dac84c815f016a05720d1c3e308064efc2bb4173841a171c351822b052608840b941618bde02ec12a816103464b4a129c7c111d61c32121c15d02be012605b804901b108ae3519309052a465c115422d9cda06e60dc891b203906e61d983b51cdd010e02e91290085040e8fb8d770cb1026603c8075003d006e04c81030036176c2819502803702641a58103014e176c85f8503053e42f411694d50bfa090ca18801b0d0606e44178105116a336400780dd0622041c20180d321c24cfc6b58e4302763dc20dcc0990206140c0dc422d813226bc08141b9835a05aa027d3e7009e3b9c0988e2a824f027c67c41038132040c0b18253024e0fd43d581b9079632a442e830f069e227c074846105d22b5c565822d159d11866b58c01181e301c9e886f908821cb432d846083730d2c0c3837d2a364a541888643216e06e43f243f58dda040a0dcc0cf24f64b72081c2532316049c04c8649101a329c49882850146027c08187ab279e19544188ca701620a1c03987e503724b72129c12701320fd4a39825302d5054e30f815284a702640938649117a170443087c50db2187c178879d158d054e5b682711561049e0a981270132) (ReplayFast.packedGroup 6 0x60c0cf821501c60bbc53141078b061ecc84e818304d62b7a07bc231066600b40528107033e0d2407b832508562dac0fad0c9090103de01683330a0a06b407b87c10b061ecc84e86b70b820d2401680a5217e160c3d89099033e09ac9aa84db01660bbc33781f514ee06d490b8cd88463041c3c3819f186612c4118842b16de146c3d89099295a069607182ef1565041e0cf8511034a123428b87b10f66426484e810725d230a4135935519a62da40598be3115e1182083cc2d020e30ca246c02d033e1b7c0d0849904622daa12bc48d07ca095a25fc05b01a9095e9e084bf04ae026441d810a88db06b407e88ae833f246443c80db02c61d74236819f09e2160c27087b31b8a2792278c0db07062bda270c02d08da036c0cf83ed0672160c3d98721213a29740a581830d6e1ad404380e909e22bd20cfc02d0c7611b40b180db0eba1b9c50b8afb08562f5419a85830222041c25887b30ec22f3c2958721174603a40a691330cde021c0cf82cb279511b62ed83331012266c840875d005a058c31d87b10f66426484e81830d6a27bc319915509fa279c8468ca5190606ec8c784e108d9176e0b1863b1336176a317c20f067a437c9de862e8c7721e41de81630c76266c3ae8325140918ee2c18163113a18ec37384b10f6642740c1826b13c654441c489fa8c7722740b1826b1411148e06487b88a07179c13f42058a0600ec66d882f220612942748709040a3e042918a768c4b0b8c5f445db8bb60bf407182ef0dc5176e1718a248ba70c1ca7945cf932203c607680f11459126614f85d308e2126429184da89330d3466d8787105e463c97e85cf110e15d40bc863b2266126416c45238a460b8c4328aee8a47219457f44db815e0b8c5aa447d891a13341f1824f09b5110e05385db069642fa209c43712910b2644e82c905da28d21c2c32516dd088627e8721213a1dec29141df84e608820c5c413017202dc3c7870108fa1894221415f835228641aa889102be02cc04d80a7065a083c1b792e704c210ac8408c9709021ecc13d85c1213a273c11e917d036250b40c58633003e06cc332828c83530cb40ef81a9070a1202040c6a906de19246e08081022e17042eb8717005242a20dfc573037d073e26381ce88130734204454786d64c82019c0330f0914fe2a3853e8c93027c36745ff815e2d3a2e9c2910779026e04d85fe836f017c0db42f386de0bca056c25f015915ee42b81048a9f07344b5454d89ae24aa29dcebb094114ae3d085168a2b1d943f544d18b8e319a23dc36f0cde3882230cc2d07062c4a224d30b0bce20e2181c2810606334a208c26d12490e464328b6e868f21645d9433f84f209ec52f4315949e26e44f7429382fe0a4a160cf6920b611dc824417b82f60e4215bcc3302322fa2151c98f165906a60d481de842b0cfc58a41cfa34619b46a88db5036506fe0fc879682ab1aa41b78dc10686029c0df93bd1091036e06d81550d520a441de836f1b8200b410a847b037f0d0c10780a7012a1b3c11f89290e1e007a0aac51105220ef406d8041005a05ac66780db005a0a441de8343041e029c11f85d3125242dc04a85110082224c37982150a0a33bc41981cf0542055426880bf23460b7c2a78699037e20b210ac291077a036c288804102d5073e04a8595014a0a840cbc0bf0179061617889de81b700b40c2851101b622ac2ca819705460adc07a80ab068a04fc1a38291077a0b041b582832392073c33b82ad042a007c0dd92ed0c6e44b408691af0de6196c0ba83bf03ba46940c78a7111722ad2160c2c10b0614ac5ff42c18f621ecc84c909d03062c1ca748afe856f144417381a52a210a8e0cb80db030a165407a88ab01560d1409f8347297a0a8c14883bd0a220dac14191c9039e19dc1568215003e06ec9768637225a04348d786f30cb605d41df81dd234a063c56c42a3aa222fa43de8c02832f0a441de834701b602ac0c288ab0b2a03d40cb82a32346025400f822707062bfc539832d08560dbc6a89535036609ec53081b10ca90a8e1138be918062c2c13c8410844f043c2158760830b058c06dc51102d60a441de879d06760d1c18a80db030a089c59d8b4113ee12c42c195110f660e4458642278c9e0d8c15182c913e20b04074876319ca2c1c1138b208547262459c4185830a0b245a0874d13ed061659c89f107da2cba06dc315068e036c0c2838314b631dc23085832a221ecc3248c10830b06140c187f50efe14ac2c18c6c830b31dc15b853a81b70c541a38291077a112406d941b02ee1d8c1518721213a03a432d818329ae46940888a5281b70d8c14883bd06ce036c0c181e1066e171c4c487eb0e060b0c2538a210c3e2fb206dc64f06c60a441de8367131206145298c0909760cd41618c4b0e3e036c672444985220ef41b3844902ee1d9484e87b1030652f428b444986c626242248183066e171c3f58703058612dc5ff4449a97a145218ac347062a21645a089f707da2cd432784fd27621114260852329ba45b2160c33905810c568d18291077a0d1c42c83150892193c9d8854d0af603a4a6b871f0e4242643d9893a889311240c187eb0fea42643bf91550a563012224c4610a290c5618a86750892008c35687be8c931d8c39080da889319d4141833b0c9a530c48383ff898244ba1a3c02d0a061b2c14883bd068e)) (q (ReplayFast.packedGroup 6 0x414616808d0986142421d806d08b22dbc324915b01c2067424f8be90cb619b41ad915518761ccc2f5937c811b004461b84cf002230dc619808d0876070461684f50d7907060088c3702ca30cc046843b0d7a004461984ad1466044461b84f70a5230940e084251ec5070607784ad08a6048c287871122b6196c68986f903820bd40a5408d908630ea036cc25084a2c6492e806d0bc602346f684b520ae2adc3c084550c8d08c62b7920c845b13e449142158d561ab4011420582ca08143f885b10b5a0784267843b02d2229c27a8215045a2a0c53e8a750daa2732116c22d16de2d84504870d06a2043c8e5907e845b0bc4113cb5513fa1b545b442158d82081421d84cf114e05a410a845909ea454c396872104e24d8c11382f721da4aa462c4227a2a642643b4872d0e4209c49b187c905ee28ac9548c1e842b1b042d887f1040a10ec26788a709ea116454e89d715921b545614205899e255a0f0c6e503c207da01dc4f9007507de1b7926a83c31fa498c41b9860a3bca024c04902b906a63b487c883430044584865d166d062e0088a3b286a310a0c1c01117a648dc5d0417f96fa1164620415f89ee1cf2085c3550656141a07bc27315c503ce11681b920520edc80d40df80222c5ca3d8bae81b700442738b6c815f50dc41f406d96321724612403b8dd60dfa016c5c70b8a2c42009c6751c41004606d8859002601b4231803b005a02bc0088721213a29740c19357010e250c57e406d805a004406f84b700da2f4206fc011005a2f74a8894731749004e01d802d0022004c1a3403b807600b40088859143101b60088bdd061a12ec2588bbf123a2f5a016c99b01be03dc25d84b701e60ccc01684a7007602bc036817f02be10ac1c18871090227ac0858a2882bf0ccc0af802c82ff00b401d8011147e057e21b88d50a7901b60798333005a00ec057806d08560e0c438848113de28b4085c5c1021503ce016803b0022296c25884b70976294c5268a3d09fa4ec421b815f08fa093c053907b13ea1704209836301e61b8a0afc39529f1037e05784af133603dc01d815f05da037c517415f896203da06fc0df096e12ec0d08a2c81ef106407b87cb007600441718a2682b7424484c86a506c64f349e8930b218a05c40c5410b814e437a07bc0f7015e1d9491c40f78f9600ec057801101ee296c0858a550a2e1ec433a909902b60bbc4f0410b8666004401d802d015e160c3d9909d0d6e060c2e089f7014e437c16440f7802200ec1769473146901b601d8011149e202452d403b80220c3406d803b00da03dc25884bb015e07840bf820502be0d5c085950703ed057e5ea815f1779042e0578011061a036c01d81e100da03dc25884bb02fe081405280950a0a06b407e810b017a06a45de4205888626e40fbcaf702be2bc20bfcbd702be2efa07bc1f7040a01b4008830d014a02bc282846d042a05fa036c03b01b6004403684b710b22f42036c16301b600ec10280f723420784057806d06ae1f5c96086e90cb6179c173833f26462bb4a838ba280db03dc0f0803b01b601b207bc0db040a004418680a50a0a02bc07b817f06d608562e081e10076036c28b87b3213a51aca888ba2840b004418680af088607de0f0803b01b601b443881e080db004457e827500d9078606d8163007600441a3403b85da00ea0bfc349217d03ce13b87c2807721640b180110076089c5f5403b802200ec4048c2f0d5e0c3428280af014a11b458d81e1020e307201dc42b002200ec0b182e317d500ee07980db00220c340578163014a30ec61a8443007619d40bf876d156905fe58d817f04ee07dc21b80d3108e30720adc36b02b503ce258851b0f6a1c743d8909901b6004418680af02224d540598163014a22bc61d80f3007603a409e82ef00d64cc455a41f7839a0a4a07bc465005603da0efc4cd0549068648e8a28815f21641928011015e06844cd8a0a83430c9400880af02c60bb45b8419f995e1f6438f415f814a10dc12b401181b607dc0d08011033e057c10a83552a0e08120afc1df002206840cf81f7042a00b4009815e842b004c50b419f802206840ef802d015a07dc1aa82e70f7610ac0cf8c970706527c278833f15da02cc3369486833f00440cf91a115f609e4a9a4205802627920fbc011033e077c0d08bb1005a10ac1c1908115de1ecc0538721213a02b450683ed104e486438a8bab0b821e8a056c36f0d52141405680f68343077c0d0802c83eb0d0c97184a883bf0ef4008c99b05da00440cf802d064a27f41b781a1123e28cc21588090a3212046a08a2d0f621ecc2e089e921324274053820f22aa1ad411f823d143618cc183866f01c64f2c93182d6834b449c26083e326e247b20d1c8b903bd00461768010815b0dbc28280a5069206b43e08465041e42fc07e92b304c202b497340f7869206b410789390af5004601680f7034619b4286813f0d52111489384c109360f8c1f288e30022042c2cb94af19b5068e0cf81a303ea1184404819f0c4a06941c241f5833e00b4052834903ee0ccc4048325085607d45b441f78d5200b428281ad052220bc0cf81a30c4a0e141b6842d115d068e07b866d0a1a00b4148819f0dbe0d3446682dd112e21f40fb89af0b3216341024107886e068a07bc231033e03dc08383831629041e0cf85830f621ecc84c909d020e) (q (ReplayFast.packedGroup 6 0x5942ed417b8d8a068c196835702f61c441bb417b85061da40bd876a83470a0c45081a315ca0dac27d8e15035229aa362c7830d8a1c4608894e91ca21cb4303952e8d8b0cb4842437f86fe1b140b489e88d8b1b144fb871106fe4be4a5483ef05ce278c4f384fb05e2272a388c2ed13c91b161bf850b0dca4c0c362470fa6c24b920adc36706760a0c0f682ac81d715d4156408b8ee237d42e587eb011603ac077815a8e1b150c94845c98b923bbc09a8e408b9304bc0958e3289a314b4120c241027604e471442a38546172426847098a3212e42734705817614f2381c0a701411c061c28279073d00160c780048dd31d641038e5705b91b0e1738454813f0d0c19186c30d92027c36546e38b8a172a1c0c57b067e0e0415b46df89da4872367c87b1282183430a907285931714164418b8526062c0dc46cb860e493a35ec5c708450e6e1cd87fb11951ad6012834c8cc7454c15241918976334c28b40ad82aa02b2000c2bd0c421cdc33180010fc61d243a7401180220642356c0112861054e00881528037004400d46ab802220da063c011018d19ee0088d6a8ccb0044a33465580225172323c011231518ee00890f08c7300446034625802222922edc01115cd160e0088b928afb0044631457b8022295a2bcc01118d114f60088b5e8a570044511452980222e8228dc01117f114660088bee8a2f00445f3451180223032283c011181d13c60088c4289cf004460044e1802230aa26ec011170d136e0088b3689a7004462444cd8022294225dc011186112de0088c728963004463a44af802230da24cc011184512360088c188907004447e448180222be223dc011178911a60088bcc88cf00445e9446380222eba230c01117b111760088bda88ab0044584442d80222cf2215c0111655108e0088b168833004459843f3802221ca1f6c011159d0f7e0088a92877b0044540439f802229b21c8c01115450e160088ab08707004456a437f802227ca1a8c01114610d360088a58868f004451d433f80222912192c01114290c360088ad6861700444ee42f580222b1a16ec01115790b260088b80856f004450342a580222db2149c011189d09d60088c3884d700446324257802231e2127c0111729086e0088b3e841300446284203802225ba0e0c011187906e60088bba831300445bc418180222c8a0a4c363073e1ff439690c502ba196c21140138f3e0524a20806f06920cf4183820f216e26cc0d7836b1d5207040c481b90b4608c411e847b0e260b54009868d0d0a07f42f2846b0302080c10485628303083c85b821b049e095c259818084af31b46148c6b0b8a15f2127c4b9030106e60dc81af040d082626e84d28407304c1768bb4831351040a48189047a06bc906856f0405070606689b2837303244d94181a88620620a4c0c5136501be1079455217d01b60088c3700de01b42628c3280db06045f4835b08e20adc037806d183616743978705071e05220c0c06d18360e3c0088c3700de1fc461d81111102052600884a7186e120c22084cb185901be008806d183630dc0a88c33071e10a40c08111037210e406680d30382052473d806f1565070693a839b09da165c2c88f6f1ee2180c7b641b9a08649d47b1418180da306c25384b302a230ca0a4c011186e05245b7839108b22c646128439030105260088c3702ca28cc0368c1b08520524619839d071e12cc08881b920863d7c21c8123184a26cc29a8b188373004461b8c3300da306c1c784290a5a14bc8254149802230dc0b28a3302a212f4296852f185a035404381490e3e4264848915517d2455c0d78469187505460a881b9002201b460d8c2d184a12e461b842f0cbe406a0dcc011037230dc0b28a3302a2142403684f7087210041ef84e90382002c127871f213208248a9915518762dbc5f4808d0cfe445424d424f985a01b460d8d2b27ee2c645d8864916de10a42f788828383004461b843909ee06e420083e309d2142420181651466054461680ef00da306c25c81c11a562c642ec82df0852127c8ad8f148383070438f41b9802230dc0b28a3302a230b4077806d183612e404380d102921c7c3918795037213dc0e0843f08b907060088c370a1207020dccc2d1466021c0a487250efa0fcc6124151802230dc0368c1b0dfe06e41e08151019e1a3c0794151802230dc0dc84f5088a119c284806d18360544200840307ca0f8c9a8824f05be127c153925b220603cc01a88ac82a300446128c3709ea111423386ff02ca28cc284806d08b214d45b78b19277a478411e90bf007a49840a892bd2556484c31c41b9802230dc37f844509ea05945198509087203440668531184a116429a8b6f1632083c9de91e1047a06e485f857921fa098418588fe838320540e0424f802230dc28482df11c5023633d911080db004461b8165049e04340368487187501b60088c37011a130c21d806d09ea229a127c011186e0234261843b00da13d428487db114e30ec2f586751ca2043c5f4406d946630b40368257011a093c0878be904d630ec01292e50cea2dbc3fe92490e424fdc5d8426b802230dc04684c3087613dc453424f802230dc04684c3087613dc1274257802230dc04684c3087601b427b810d049f121c0e0c8a7187501b60088a33185a03bc61b843b184a01b42128f0c80db004461b8a33184a) (ReplayFast.packedGroup 6 0x4c8c084819902b5066e28a935682b74c8c0ad8caf0e3e1ca43fb87710eca0e2c10d419982d2006c0de81bb00be0dac8c4820f067a152c06680c9018a18bc4a990bf04721704015803d01da0b1c13e85cb084a15f2084c169001e4c8c0b1810882b70bbc1c1410985de0c2a007c36b02c6017c01f8011001e0df40b4830706820b5416b81af0212056a0c5c42d06fe120410d83630e81056e086890907060e7c18583df195e03b438f872921321fdc9e8830d22ae143c8c785c70332457c31982cb136904261b5800f06fa0c1c16a825f035e242402f81088243112c146812082130df418382d705aa0d040b48109250a49dc34c4109821a04248ab90f705de12040228277059635b47c78ecb1fc2034c067840d0ff104262f382ef034d01f6728821a808b171c230400f807e00441bd800e806700cca8e8ac88067171c2e28a6680230dac95f400f82d2006c01f816300be0114007807d00660b4400881af05de0422008c1690036178c02f836b02c60b4401f8261019a03240ad820703fe1a3c2c6803d0caa0e1ca0e8695056a004423580ed0ac6062a0adc5e30212395c93b86551cb104261c1839f0616324417a403f84ba485a019c045001e0274084807d00be0dac01f826107fa06f4019819b0a8a07b2019c3fd06d609843bc81690036179c0b1805f02b6034c01a803300f21704a44824d0062031c91482c703161b9c35585a50c32078c77a8f3482b705a400d80d5086e031c0f586e72519031e1c1839f061652441ef403f808a003c04e807d02d2006c0b1805f019a032412f80c7080607fc2e09489081200fc1c187850615031e8ce82072912100a03ec1690036179c1b5816300be083c2a580b10ef242fc11c8929127a17042a882d301664eec06387df04ad01161b5816300be011418b828b0512040400f8117012a098443f83fd037a056c03e80b112a501f60b4801b05a21084067807d05f202141f381de8843178c32a85c885f3006c17c41df885a0dfca1a81df08310be617783830616324417782f482b705a400d868f2496093411d815b019e02141f381ec85a3118424087d9064907b637385f682b707ac2e48383073e173417a4045808a05a400d85e706d6058c02f82d505ae06bc12f825d021a179419187790d5200ac45981a70f5218cc347815b019e07ac18580ed0fe9069e728845c82b718cc126873b085a0dfc9f5848080bf0dac020833b0506058c4208169003607b407482d110a6209402f81bb02b6097433b863324c21a3c3fa81eb019e00d4084915b23921de432b81a682b70b4442981bb03da116c412828306760dac21088ad27c200f4084815a85a305a400d884102c6010437482d10eda10b41bf82f90dce086a33bc1af03760a0c156935f0ced1ba60f6816910820dac9398675231e46bc032868b0d121ba2292c675231d07b619d88410506221419d8283055e3afc1b58853037614940f647f5870636e418546e987b21ba23b6c7f5050620940b4816306761b9c44280e90eda37140bb476d8eda0d323fac82502d2006c3fa86e704ad1fd632d8363218a200433a87330b3a12da2e7c92f027204cc77340f18b9e03c450647e98fd204b478183ad1df91fa67a183ad1e9100062c480008fcf405c81c83a920491f963f28133027638da3f2cf33025e392a1b0c46305c6145a1a9c353054a0d8413a435386ae0d4c12746c58d8a06e23b1d4350d6f0b8c29545d58baa203a26ac6f30d5a17f43b142c984e60b2435b41938686135411e41278686049c0c984d589aa08e235bc2730d6e0ada3f1c2ed05ce14a235bc32d0d6e172c3f187f701d21c2c40382e705e214f464e83bc8fc70cb435b85cb0fee03b438588070bfd1f7e4d5845c8fbb0bb422e47db85e20e7a3eccc9108f51f5e17784628fa70bb423047d1895e0bc41c147cf8a12131411640b58bda4c3472893bb016a1ff23e6c5c50672186a3e5c44529611f161a182870c7e0ab22ecc5d9233115a62578351093213842e285688f670cb43d947c38c6e1bca3e0c2a505ce14f23cbc01b0f2d01c6257807105491efe05d89fc8f7b2aa453c8799157d057e21c815e8f631ec4670886a8f77044451743cd879a0bc41748be08f730d54a9547b596e61e6461f47b3937e1f223d8c86b1cde0eac80747ad86aa0d7c152407180e212623d1c5eb0bde2dc23d0c57b0216160a3cbc57d08b2160a3c7c211012602141f3895e8f0f13d4285844f0cda229c4718987054d1e1607485ca8f0709cc3c0c2ed0bfd1c06380827b04ee108a3b0c761084609cc2ed477f85c611523bdc4af04e6160a3b6c5c70b951d8e80387610bb6086c36b84228ec309bc13c82a48e9f4fcc28b474da00a520c7ff474983f61e5a39ec5eb06991cde138826f073d1cbe32a85e3087a10a483247179cba3f541d78fd08e23415c1d78e7e8d8b0bb42464299832624ca0f9c16513fd06a61cf8a6f25f2297a0d0c7f102460d5437281a105ce2c1c2ce81110e5a0594390837f0e3207cc58284cb1ee506860d192f902f62d043f882e7161505ee0bd81a325f22ce40d09237161613ec14c41a18342068e00d842c83434be459c8ae9261a2004399949682f705ec1bf832d07de06843e481a302ca176c27d839e8347059426d923708a9068619683ef06ae1da484c909102ba4bac086865b034649240b281a08347))))) (q (q (q (ReplayFast.packedGroup 6 0xc40a581a082cf04740c08b27023a059c0ce823a83430684018418183ca00c2024c3550092337208ec031023a26e40c0814b05f62c920c0c23b0302047419583571c021da41bb827b0b0a188a0c0c11d06560fbc0c0803116e61f3417d8b7a830306044dc811d06560d5c35285eb27be25d43fe880107de233c39990971ca202cc05c80b7021a036416e8d6116ed0b7617c8a651642505c16e42f98886188c62582dda46e07820c0c11d06561a941ab93df0ffa233c1f785eb1372425c72880b9016e043406c803106e60b9c17681e105f22ef433a924916f5047613e8030807f0594018c33f0412006c149823b06aa00c4269859d05e2426416e876901c6201c0c4403184760cfc104896706aa006c149803105da06e444d8637000a046c08e85992a0e07cc0c0803f01624ef4932433f85ce07841b9802503121b1417884fb05b90c7e34d86290d3d0c2e6098d87182d0b1612181691829090e1218169182611645b24243a5f2090c0b48ba6848707cc37584f927ee1c7c39190990f2a090c96783d1069600eca2d8169058a18cc60e82e328d24f349e881e1182e02cc0868673037a131436690c2848707cc0b4824285f70dcc17682f9808e4be45db8ba704fa4ab43d3871e808f4be496c804711ca051417c8af113722e9a17cd33903e6011c472814505da1d1460b416785da2efa0a2c2fb03e60be46298167183a08240a2823a82cf0bec0f9816704110be610492f9177e0bb417c42fb989a082417d8c5325f22efc18f8c47095a206c319856506150c7e10492f9177e51c4185c2ed18390bee10482fb02d2307217dcc4d05f62c9ca7482ed0e5a2a7c5df42fb8b8e4d5c2a987ea85f3059c60e42f389b23e92172c509103d0b4e7168f0d076e3c3a165c5a71dd204440878aa0858f0bbc1748b9885170a2c7864295852a0bc43eb4295870a0bb41ef428b9e1e0ea4785419b83363d5213ec16503e506560ca8fd0808f07943f881e1008e4be41718ba684872c3c29a8c1284770b9c0f0422190ca2bc20f9c34703e605a451441f383e628fc17381e1004a0bb44ff82f1141e13ec4ea41f3868e079617387f103c106860b289ea82970d5419681a102960dda0d0c8b9111e05ee1aa87690ed64264121414b917209ec532827315c2052c3fe872d05ce07840a28449164e0bcc8ab414b91721c8484e8a5d00424d5c0438b1d0b8210e42014145806205140a58807131a0bb40f981a115e21fc40bd8b268343059417d8a0e82971da484c94e902ca28e20a2c3552a0e0bb40a2872d0ed653a43e48b211772101455d414586aa0bb4a83814516422a7c5dc4145865a1c840a5812b05e203a484e935700420d54176950729d242643b483770c0e39440d08a9f028a2a2a0d0cb2703422bc20a2c7210d5e32740a28bb5099608820f0c51904762f7c13e8bf103c22fb4a7482ed11721cb41788b9b16022a6c0b28187292628720f0c1e104762f7c28c81e517e6115c0858b5683c3078428c427d8a3208ec5ef92f905da2e6a11dc1690a3107961768b9b05e22a6c28c92f917e20cb41ab950707de2c045ab8343030e32dc89285c1010e37d40f04145828a156438a8bbc83c3059450e41959faa0eb47eb4155830e1f12041d3f7219a1bea040c2530169018603090ae80230d0c354864906de055410780811b82045c87e82610f1e17cc037809f09d606c4008806303da05a40f0808300da28944ef8a4704f6109408780d11e89020e0aa808106de19243548dc1022e43f42f984eb041e0d0c3c7809f002207b40b481e10106287c51540838d460554040836f0c921aa46e0811721fa17cc275820f04c20d0c3c7809f036207b40b481e10a16018c03392a700de021c041827d13a617142128029156e159c21f819509e608ec27a8231145a1104517897d03c909f63db8767004107860f686490d520dbc6e08117041e02040aa834321fa01bc043827d03c237d213ec1ed02d21924354836f1b82045c1078261010205541a1878f013e00440d8806d04fa2b241728bfa84fb02040f6816900da0dbc32486a91b82045c0aa834321fa01bc04394cd0e4a1df404081ed06de083c32486a91b82045c0aa834321fa01bc04384b503c3170411d819503c107b632486a906de370408b820f04c202040aa83430f1e027c00881b121fa01bc04381ed008209f4257851105ca0e0a13ec8b705ea1264172851a83db1924354836f1b82045c0408155068643f403780870be613ac19f857b0b8a12d43be87f3004201041a8409f8a96027a0f5c32d066e108a0efd20d014e42da0ddc36f03660a5201fc0b1014100161a2813f05060db4916867f12ce485c16b8599007e16f403181c712fe0014156419b9eb20ea47a9419982d2003a09ec2610cce099202fc2150ac101160228480801f017c09e800f0cb619bc33a819908ce117491d8d608333058c177830b061a1d141f6413d833206bc1b38163001e017ca0d834d08ba03b4657871f0e4619a433986750f3e426438e84b104124d5408884b3016604f4130806b26a60c7a0ccc1af2119056e107849082133fec3028ffc818b13e400d400f801e151c0de81bb26460dac0b1805f02d2006c084832502b612048c4820f067a152c06680c9018a18bc4a9823908f600ac01e8425058e09f20adc461008a066c1c5845c821305a400d800f0a8e) (ReplayFast.packedGroup 6 0x6c336869f0d361634a61897f20da16cc2da925b02f2226483d872e8397143433686e50fe213140f981cb0a9a14ca0e5c66d0dca13140f9869f040a113c2c68451060a0c3ca6185b30d360aa432784570fe2059406988e927b2072c0ff41f38cda1b942628451061e0c1422781f30d3e08142c685b30c9a0aca0f9c66d0dca1314228830f060a1a7c155820503fa0656007819324b641e20a8c151044e09bc22c8b10809f003c0ca8597222a4844032804e83cb12e400741e1a42e44b416a830712b9017602e932e83bf1bac00d41d58a560b8c19241d3895611dc23a8f4e83833d0c25584791fc5042606e8525023d03962f5830c81871b3c4a081091282182430790008053030c0698028807701dc039801e8053006c96c801b0186147c062801b01860d2c3b9801b018614c4062801b01860d2c21c81c10076059435390e90b82174401480e503a64be408240e581ca0fa400a912883a70684268403b8036030c296801b018610ec00780c5069614c487485d10bae00ec16f869f0b2241e20e0c01b0a5a030a058c0b1130906e60dc8a34836f19046754189968a11645d44137929a04ec0978f468263062409d8960825304a4098812d026e38f2060c01d002e03020c9c1a1048104c678a8eeb026238ba079c0f307ba003a061c01b25f21bac0618165020a2384062834b21d21f3c967803b038205a40c985910d0a1a4c2d48593001e06dca0480cf0a4608e490b81230b9e078c16541b78ac603c4313419382ca04140db90f70b361a7c267800f244a064c16941b7820a06dc00784cf07a5070600d92f90dd616ac0e0869f0b3604141e981b7001d07063e792f90dd6133c082800f036e48941cd40f181e209ec2d341b981de30ba0dbc28b0a7210bc81341a1825604cc0978e308327395c2d341899cfa04cc71e418180361bcc0a980110e0105fe87b920304c105ee1a1836d226619bc0db843082f3061c18783110dea37840ef414b82960dfa0b3c38f001d055e1ef89c707210536654875d02c60bbc1928467067204440ab908d024614a41ad91550daa5434396873108d203a43908777029a021c48c84670222073400d848104ee171c43285351e723d2c2ff847b0e1a4c140838f2f001e0e7490e81d303aa10a43f483ba82af0bbc3ae84670222058c19281cd003643dc338848104ee171c43285ff0332260c09185290392345c7a18f4b0daa005c0058ead082a0e3c350846902023d34007824d19c9052e1af8740828b271c22e411d8c7e1d6a08cc3db016d036606c838482171f8c1b040d985ce0e4205cc3d70f62003a05bc759001d012e2f6930d1a6e09bc3ff875504fd00fe1a2815680630de41bd8322801f00c4007803f091a02dc60e804b182e011e25e8786807f00c4007848d016e30743f881e1182a00fc0f980470215012e018800f016e307424687f103c2003c0188cd30e5a42740258047183600fc0f9833907d60d6c9c3863302325434074873508e21a8c246830b10da3052025c031001e304c01f81f3008e306c19c848d016e3074285804b0e5a1c849548c150dca10e428e404b8062003c238804b0919011e02380b90062003c246803f058902e6018800f091a02dc60e85570062003c24684cb001e00c460a84a7091a14b405c8441098a305a05cc03f03e600c400780b9174e123405b8c1d0dc2117c31992cd22ea17d4182817924d502e6018800f091a02dc60e86e1053e2c3c18c836f10ca2d9205bc031001e02e40f0835d01b2305c32e80b70df2305205bc00f006202da06cc031001e036405bc047016e306a06cc00f0062305405c81e1007e07cc06c810b8daa306a06cc00f00623054246803f0f9e10e412140b9801e00c4246803f016e306c37592f9008e231438f909927a204346b082c5182e10e433a84c505c9011e018800f008e123205bc03f03e60ce40078031126e4b9484b85eb0ffa02e405b8e510b0e171c06c404b99a635840f087f10289003e0b4804b001e078400d8293007e07cc37382090f9a455491b81c10daa1cb4269832f09e1012e00781e106b6043c00d8293040600fc0f9810b041202040c4874106ce012a085c00f03c20d6c01f81f306d209a4269950b009721740dc400f807e07cc00d82930406003c0c4835f01020824025915709a6542c2ce84730371012e01f81f30406006c149800f031202043738208807f05940188163091900c60188165009607cc0b3803f02162dca01fc03f00624be40b3811d05da2d1a08ec031023a00fc370829f05da0882025c1f3065600c408e803f0dc2059c02586bb15c20d5413983770ed61c8483f80ed01de2bc43d58b1e809700fc08e8031009608ea01fc16702f600fc0f9814b004232442e287f7034237d42e5870b010e03a440387b305da29e46508b468297052c0b387b482f700c40b2803102ce2dec0a58c3f04e60d540f990ab11b61afc1bb8b25010e1da43b590990e4241fc074817b09ea0bb42ce8bbd1896064c25e87ca82f7059c5bd827306aa42ac1bb876b0e421e2c0f9414b807e07cc0858167006200fc0f98b7b0296231c1b9817b05da1f245a387030f7905ee1aa950702f5047608e816716fa09cc2f7817f0f32157c2ad8c53164e082c15c41678302059c0f2811d188200c429a827c83cb047401881e518a610e43e7814483cb0d54a8381668343)) (q (ReplayFast.packedGroup 6 0x9461638a9905c62a22126c1670839092e37281f6849300a42764243a36e080a0a7c0d31f2d03fe0a793d880b3016407f42418cf608ee11d82410496091c79f42419d560924758423b9e723d341288eac80330a0c1a193bd041e1924921836b003208e2119cf7f1a8e43aa115d235055e03846b342298ed252ca113c339066e0dfa110c4270c4a02d410d42198962525c127420ba02a408c0d9902e8413045c31e4203874a0e4a007c5a5001d0806214800e83eb0ed400741f38966003a0f6c3b1001d073e1d7800e83970eb400741c58756003a0dbc3a9001d06ce1d3800e834b0ee4007419b8766003a0c7c35b060506061a188a882ff444c0bf400183a200020bcc01b0f8505ce069852282e3140423640ff84de03fa0b0c4ff036d05462aa853e82274be400d410386be058207dc291079503de13781728187085437b407185e20bb41738a8680bb00a42f0404f965e31b44dc8c28808f1c3c6574017802e0c02002c05d02ca017426286e50a1a001407d8532800b013c02e84c50f0e0014082804708a20c4c188830508ae113c3f886e50a1a1d743368527087210ec06980d123ee35dc081800f241a1a5c11f858d00464d3c0618495086612e40a8827901ed013e02e8451060a113c26286e509f2150487492cd0c8a00a421c91d2808f01742288313060a115c22784c50dca0014286866d008e03ec027858d091617ec87485bb063d013e02e84c5008e113c002810500e2013a07dc05d089e1314286866d09b2226424d806500e2483a061c50d0d520174262866d23da230c250844f08ae1b9402387f1000a040c34b820524a202e683c800e808f011c02e407180ba1b94336820502250176002875d021601c4071805c80e3006c038875d000a02a6230801b05da12ba038c071000a1e043cc807180e20014286875d0cda1aa423180a912ce02e427092e90fd6426433140b9854a1304471854b034a02ec26f8498815300143ae836080e31d7403882a5084608341af800508c6006c25787610b8e023e115875301fd01c60028071011b0bb4240407186aa001400d919f00e202341369504811b006c00287d280e300143c0405d8eba001414a40598eae0a5a024d099000f455422a4005800a023403881cb000e14343ae876104e607d43e04005811a01c40e58007003600143d08355065a0ddc3b5909d00910016002805880931da484c876b065a1a8c1aa805d02e21dc4024405986aa165402c408d80e2072c003801b23461d7499481cf1aa207b400785e7036643640c087d10fb610a43b740718396001c00d91a30eba12bc0389329039e35440f6800f0bce06cc21181eb085243642e381810fd901c60e5875d000e006c04683510b2a01c2046c75d03960b3202ec799056d001e0e5875d02d6072c00384c70eba073c3368db50a1a001404686dd0622017428b810f054a1eb426391a301760a5c39887550e0e1e9434384230932028c11490b7004621440e285a0811b072c00384c70eba19b400281cf0f5a03d41a287c100ba145c08780bb052e1cc43aa87070f4a1a1c2118499014610dc46085970b1a4f1492884a080bb006c3e082e70f32144202cc7970aba0b9c28d4007800e35448d181b30eba072c047866d00b218ac02e800f0d2a16bc0bc81810e2d01760038d5100b2097412f875d0396023c315850d0cda0a74007805d08de0ff48fe81810afd0176323818d0362440c25284e9089a038400f80910c79016600381cb0a1a02346a885f312fe468c0d9866d0eba023c31b80590d3a191c0c7892c80b316bc323400783961d740b581cb011e1d74003800f0a1a19b4354800501ea141405280a901860c3c18886d300ba034c05c80590d1e1a5438b8761194e054a05cc41f0a0a0d1409f801b234618ac03283990172122407d802304521d840f385110a7a17bc3b7845481f719341fa40b9a3460fec1f1933f19b2008c34a87611992395c0f3839080bb1004274805d097e13a48f6849d0d2a494405c40c3800e1d740e580a50a0a0d14047801b000a04fc8d1850d0cda1b746bb80c30806100412a848f23da35f43488232818735dc0528505001e468c06980c300b21a5424589468187165c9c18407004501662bf87590c8e1d8434880588153029428280fb01ea003c15083e50802034c066922301520c4410c87610dba17ec907858d0afd001e0e5808f087a003c074801b0eba19b4238820307fe07cc00280f50f82080434880c30172494400340c3887a003c214801b0c56030c0cd92dd02a63fc20cdc5e30caa407a003c4290fce066c15f87970a2e146c2f780068187484427685970185080607a869d01e60aa49288647094218ac10042038396023c21e800f085203a400d850d0eba19b434a820303e6001407a892704123aec92d81308413006c25092510c8e4b742f186550e224112101d1b1088a25620f9c56906aa0e0483f832b0e421dac1bb876105921dea0bcd5310a75023e0e591a30eba19b4047932904d20c3c18281f302f2080c2c6848b004616ec21e816b01a24dea101c08f0cda4ca48ab81cb0eba1a641548eb50c8d07cea618d4a82f307cc1348305061e4ca404791570396468c3ae866d0406352c323801b02f2436c3b0874c8407003c00d86930b1a530c24580230b7616cc653872f297205aa0f9c269060a0c3c047800f0396) (q (ReplayFast.packedGroup 6 0xbe411f804302fa0bd2021c0cd018205ac051834902ae16bc17c823f25ba16ac2d8801b00861bcc2fc81ff054a09d439385ed025e3a2a0ffc01b0de61e0436b8012837f006c37982cb0f06036a021c0050cde19e416c8845008610f406a40cd82ae07fc06080cd02a20014337863705b2143c98e415180361352066c15703fe16ac2d880c100360dac0a880e3037e1bcc06682b50571055e060803d000a055c16681530ec24b7408542cd824604040ecc695026d055e060803d02ae023c0be80690ade0c62034c03d000a048c33d801b0322195404a80a50a0a00f400281230c8e042c2d88069007d06467bc8e410d2a04ec7b7417d80360c040568895094648320abc0c1059905163b887eb213222e40c840c18036058c060817d03320a74243814504ae00143738101024621747a08e45064e07641c14145818205f40cc8163011e0a7424381570a0e051434a868f06f60b8c22e80410436171c2e580e9090a0abc0c9897704c1051642e814482af066400286e7029a048c42e832702ad05f60b1808f02fa4234196868905b20434192832f10a60cfc90b80c105aa0dec347869501da172c2e0831b03c249da18dc31b0652189c01c831e86530c6c047832900720cca19fc45d0e4e17fa199c0ed0666172c2e08613047e0344717432580360c92199c0ed0b961704309813b047e034478a4329839a023c18f826f08d60ca426e94350bfd0cb6846801b10820e2432580c7063e1ab42fe8f27026a3a2a0bec0c102fa001437381010cf6048c42e8f411c8a076419383df05c60e42193c6e712320c7c3c9417d82c6023c1498327065e05f4110832c865f07fc0f481ee864f0a4c047829d05220a4c54f872d064e4f44127432785262a7c4344291811e0a741918727052217fa0f7c3f3064e0ef20d3c2cb0d5a07bc14e82e3034d03060b1808f06ce0da41b283790c960a4c0608329065b14f42ed91550e561dc2194c08f044205f40b681ff064f0204186429380360a4c192c2570e4e160a060c64b01820ef429e92dd05c617fa060c6ad0bfa0b6c0609373053a3dea137c01b034609bc2c1431980361c3435081ba85eb443ca20423780360e0c2e285c705ea547c1cf41ef88aa09bc29e41e983de07a47c341ef83de08da0f4c1d103d2394a17bc6890d1e1f1a148c741138e0d7c29e428b8cd2511210cc67b040f4f4410c41ada2aa14a2041c08f003601b4270808308c50636389841b282d043e00d82e5097503f61ba85c1052103d628090fd01fa06b2009c01305e20c32009c03d01ea093c01280131172086a009c01b0026083c05390b70fb903d6012803d05e20c3407a821b05da11741458537011d03d6208802481b3006c3798318807b00f4087848704e9007e04a8505014a165401f80f500e6007a01ec025031a09ec1398279007a03643e083250ffa20043998007041e081c2a481870215081e04790cb0686042a0c6c647004a00f408583251002200c399870b031a52cc8aa8516831b0bdc0f58339030e023c1d084650f81043e0878516820319ec2c74025803601b412b80a900360b9c1788511004a0e0c27d85828153006c054401f840e063400f403d84ea0b9c28340399272040401e80390d950c969ef874e864711741718506863f07fc103803d2639007e0d8801e8633054c165c5fd05950756379870103a9069673b865f034a40ea189c1f5036639a215cc2b9204d0c2e1aa85be8607058c04743018c2e05aa17dc3bd05de17fa17cc21302ea485a120c2410f810b962708463136e12ba0f9cde1018507960f281f30af1074e9ef85eb0c3907060e981c084a30c9c19984ae80e301c412841d783ae078c7c142dfa05640d40e5901085bb181c82041cf8cbe39dc0e7901884bf097c9f642d3a03639ac0e7900a85971ab480342c98a12124c293890a83ef237c0fb8d76858f19547b742c5821e2f92160ce0106fd04b60d98e691c5a496c0968e3a849b08041264107814a041a114d4e9065a08a215fc32b296508a684c8228857340640e28e76856f39c481581a520690ace3c882f105ce2742016c02d00d90aae195832906fd0aa6420816a853f009412b428b88ba1014186428186860fc212dc6550bc61d84802420d8b06525c25b41d58bc61954802408f82d6075415b808f0a560834192810f06ce2174373834d0e7a3942106c08f0d6d0756047852b041a0c9414081d506fe0d6400d857b0d465194434420d811e083442e86e7069a0a74393420d83aa0dfc106808f0a560d6400d857b044e1a8c1b4834d22aa1cb439886fd0eaa02ec2f8825b2a6d075619e808f0516075402082b70e4e51241a641d583aa023e00d808f03320ada047c6b5011e0bf41bf408f86be15ec3518365066e09bc106808f064a0cec141829f21321d4470a875f0b3a0d34266867f0a06259a047c20d04de15ec2e3835f011d0a7e2e3874b0fd613bc75c86b2853b04ac087828b00360a4c33d829d0a52011c0028506853b172c2e384550b82171428d80a70e2a1c7c84c9243052f454c29e4293821e1442148c74301410a2e087852a850f010400d85110b06043c48c872704ad09fe8bf887484db006c136827f08c214a436a832484ff006c136876304fb0b8c288426d89ce0b8c234426982ce3d8212fc30523d509760078ffe84ab0b0423f847908ea3d7208ec2870239) (ReplayFast.packedGroup 6 0x11412780470bfd01160478031000207e4022949310d10116047822102da020410d80f708b9010e0218031000206d40d781fb008a399c1658135000a463c78440458086043401881630712023c00081af03f209bc02f82f5008a176c0a58480808b171c0228faa80bf09bc0478001006207e400d85fd0d5a062c0228fac808700c49188001035e32942e985fd0d5a1a347bd813320dd00c600085930062010c0cc9525038e367c0b1805f002e1e4c2c98d9f2a4a015a02fc8410d122092021c0310002164c340928b27f2439c0e483670016018c02191f302c601dc02f885d0d2a1a2437384a10cf60b343f281910c0e089403e4077803615bc31685de80bf00042c981c90086018c34080310036005c063805724de09dc14e842d029a062a02bc6950325010e00085930392002c9fc928b0062006c19e80412312254ca0780a7046100c614a80010b2600c49458d9f11360362018c0010036000c38080310d1e1bcc00280430d020b32021c28302d60d143ad403180061c04000859302d636a41a28647023a0a0c1b594c300bd000e0ce80110079000602b80770c8e058c00080430192049419e8077019e015c018823d04720c441be86e70d2a1a3c2fc818100060bec14e823a8063058c047800100860324092833d00ee033c4b893bd00ae015401b8031062e0c44109885d0dce1a3c3448293045607bc0618851053a16348d6823b05d214f2018c04300aa058c04780010192049419e8077019e08fc018837d061e0da414985f90e720b6c3fe92e5049d00c60008043019e3aec02a802b02c6023c064812500ee4ef437386950d1200c41498285153e494439684a1043101de02180cf000201dc19e923106ca1a2490b912d00aa08e203bc0770002010c06789710192015c0b58349115e07fc17c823e80ef02ac02140578086015c05580050246000448c85ab0192033c0b5817d069223041204057808607f42d7800100ae00f419e8163011e033c0ad829301420a4202bc2f90a9205ac19e87ae8003010c42f800100ee015c04880ab0182058c918819906ca2104183826705aa04342f2833f0d5a17f43428f291f5903060218001012202ac03b801b0182063426a40c18086000404880ab00ee030408d867502a2045ca4340c18122015c021801b235e0304182836b04b6336c0b540c18086000404880ab0b5e0a2c0a880c90e9102ae337836d000a02ac16c409180ae00042d585af012200f400281010ec20dbc0dd8d550215024602b804310be034c064816304be024400287ef0cf6048c7b08eb3081a3daa048c1a7012218cca8d4091811e0a4c0d38db901d2032a02bc05702c6010c000868900ae0304347869500e616ac2d885af00361bcc00287ef0cf6048c072876103760a34048836f019a037a072c1e7038218e206fc6890d1e1a5400d86a10ad618c40f28e0f058d033602180010d12015c060801b0de60014091867b027e1a5403985ab0b6216bc1838317019a024406f8d0f0215037e0dd828f0ec233d40f387091e8d033618b8307042a24e4a1f85cf03761d82060c01b05b2058c379836d000a02ae16a8289243d015e34480010b56010c2d78057242e05ac1b282d505160a24011803b0192033c4b44057853a010c34a8689011e217c347800300ae006c05581a304f218ec24382568157010c42f86890d2a1a3c001808f00ae02ac14e80c1008a03342e580e901da0ac424040cd8086217c34486950d1e000c0478057053a181c03e86e702d5030679b8f2c8157006c28884551172145c14e86e7090e141a02bc01b03ce144422a85c70f0a173a001c05722060ac4235826c800302ac04780010086006c00180c10d2a1b9c06681e307060e7c1868339044a03942c340cd8086217c0668613029d033639b808f0086217c00d80cd0ade1c34a4485df0b6616e41e793151f2e09bc127860d12d90336047801b03ae3e8c1c181390b95030642f801b01a603047cb86130c1a3eaca448fac8183006c0f18383073e011611182251be9000e05580010086217c00d8f87000615bc38694890bbe16cc2dc83cf07924c5402290071fe6102c7f24045811e006c3738fb103a207bc1c140038086217c7c380010036000c11b81d11aca3ef434786891f720a6c022833b05ee534c6b782b11272032492891d71d86079c38240038086217c7c380ab011e000400d90051f6e1a3c34486e703a2400c81e8383073e0c342b686210b120af419c858704a617a400140ab82c60006323816b0156010c05280cd000219cc1df80890b65000602180ab019a3aec42f87011f0e006c0008237018200143799052818302ac021885f01820d141fb8ebe8183010c066885f0e023e1c06080de819b1414052801b0ade1c342ef85b30b6e0f3c20040c18086217c7c3801b0fde000402282eb046d00068028fb7207a3f8434a868f1fea400c23a80008157006c0ea86370529010e00d80c102ae05ac02180cd03c249dc8f98637015607520f0c0c10086033400d87d103d20e7c45c8384819b010c060816b02ae028c4b880cd02a60ae431b81e105ea1a5417c86270b86152217ac48b2265078615c815706da19bc02181e08573010c06080cd01b107fe1a9815300361f442d185c112b60a9417f8274819b03040b5815706d605f4180910f21a9010e060816b02ae16bc06683490146)))) (q (q (ReplayFast.packedGroup 6 0x362004c0070082028c01c80030002054c00e800d00360a8401881270c4e00243488f09026a399a018c0070082028c006803f09ae00e4001800102a6006c04b80e7006212a43798fda806300e401e8005024500060038001030e32ec0678030808305ac01cc0410006001c000803910820a0c1b2925710561a2c34186690ce6329c0f98ebd22ba4ef40688118807332b40b18039011d01066568003000e04340b18325011e2a7c39682070072007400680070686006c14188ad05024f8414c4031803a001c1a1801b047a1b2c0758932803b0034001800706860004053801d216e061c18880311976058c1be803b011e24c48bf87030d062094a24829280630074003801b006200f43798537055100c600380a7003a003400080311976001404b80730246039c0b54031800e14dc0b5401d803a05ac001801d02a600c4020800d0b2a0a84021889b00c605e2021c01d0c8d01060028003000e05ec08040318006036400ec01d021a058c0478007014e4ef40188123000a00e6001800705262a7c3969155052d00c600180070686270c14183651bc2378c1928175153e07bc396875302ee093c1388102803b058c0038031062e0c44109885d1bc21b9c42a801c8063058c00380a7277a0d0c11c802b10c6512400ec0030bfa1ab4001808f00020a4c14e81ef1e9a07c47ba400d8006001c1a18001001a005400e81430422024c05890b7005600c443181630386047c04780390bfa1ab4149829d03de3d3479f81db1ee900e6018800706865122018c00704220d0c04990b70286000c06c922d0c8d007e0648e56801f026c3c74003800e01040018007801e023c018801b003e001c01c806d08460124025805904e900e600f8007001e011401c8001003606641b380690dce5124002879d061219ec091804302fe3de47bb8f610bc618542098f6b03da034c73b401f8072017c0cc801f00d3003c14e808f008a006c332815d0e5a1ccc84e880126ae4b9412b405f801e05aa02cc0050289007e37380050201001e007808f008a00e43808199003e4d5c3f59099000e09dc8aa8390803f006c0d182770705003e018801b001e058c036400f82c600c4022800f093210940f592c8801f02940f5803108461a8c01c80010036016437980050976044402f839d02ce003c1c2801f0096118c28b8123031e3d0c10f8e8c801f00c425d842304ee003a02fc0a50a0a00e404a80310036041c1728197007d003e01c8001001e0e740b38fde80b302942828039012a00c42118045000201641c2870101f6118c01f80bf017a097202cc0310072000400f8361009707ac01880450072038c30d8274808b00c400d804502c61af40364045803600e4018804500da066414e848704ae0004002863b024604043088f76808b00e401885c7084606641b3829d08aa121c171821b048a1202021c0390062020c0cc826c807300e40188043054a054400284bb02220162021c0390036010c2c185c7008a093c1818049866e171c04540458036160c1b486e702c6217404789ab0bfd010e43280398bb600c4211801b085a11648a9842b0e5a058c390909d011e089c52e935724321c5495480870b8218cc07493cb083100c602183550062001401c950700360c84106403980860d5401c801b085a176c26d8cd50b39010e0188043008a038c3ed40458062006c002835506160444a8384b680871b0c021867b0615010e0028030807309e436183730ec21c04071803186e600f400980310e021d8413c84fb011900c61b9802503d642140094001808a058c01885b1008a010c01c8001053a012402586e7000a43dc091826908cd012e021803904da012402584fd00361184047845d035a060c49a872c8097006c0218461011e011423d82d10f9a246422e404980720a740478045003603b40258caf0b961c7c39487f70b8a426402493d10caa2464135404b8072006c13e4049811e03b401c8001006207e42e587710b82547c3bf40458072042c021c0390002164c01885af042a07ec00d8043007a01140b58005059a1d840d8836f00d2178c2ef8095042e19f2022c0010b26010c01881f90b5e22ec0b580a30a921b2c18881550185010e01c803102c6010c0478287014203f404388e68087000401881f900720cec13f81fb008a546c0ec804301d200e40b1808f0096172c38a85c700921c7a025c001006207e419d80452a36534c02180e9007209fc0d1826f02c6023c19a803900361444000803103f207eca24869504ae1f9416182230e3e051a022c04301d200e40b1829d011e000401881f9067609fc3198db90d1e1b641378f508087000401881f900720cec13f81fb00ae032a01cc031000200e402181f905060cec156868f1081010e01c8031000206bc02182a91fb614dc3b0404380720a0c000803103f21a3c844816a807300c400081af0072010c3b081fb0096399c0da812f026a3d447848045231d012e0188001035e00e40218761036a07ec00d86950de60014313918f026d010e01c8031000206d40d7859303f2006c02183490146152441a823d0622336c4228045231e23b2022c005037d010e0b580398062058c0478365000206bc2c985af042a07ec00d80430d2a1a24373804508c2095c19285830662012c08681a1085a174c16b8317007101160188163011e010c3738001035e) (ReplayFast.packedGroup 6 0x24e00681dc810b0024005408187aa03ea03ec69f0cd60e8a037cb1b146a14d4613402d805a0092034c3e1082e252c3c440138012004a02ec0cf00f2082404c40599d4a04e476f404b81620026004807d0401002600480aa809325cc73e40478116024a021c08d0106012a01fc02900d900f615782b10686217a01dc1391e3500e619c8e51261604ac7c54035a4420dac09e403396d609ec53f402d888a0382013c065032500568c781090135002e013800b002a009c0058ed3005a001c92a80fa804f00b401a80330b2200e415a8026807300b475d8033806a002c003803301f500d6016800b000e07d401a80fb24aa389a01ac1b3005a002c0648ebb1d9d00b6005800701e600b401a819b01923b5201ac00701e6002c019c0c91da100b600380f3001600560648ed28017002c003803301ce016c0168015081e483c816403380163aec0168015081a4032016c007002a406a005c0b3005a001c07980fb01aa00cc00580ff223900ce00380f329fa03ea016c193000e03cc92d80fa802b02cc003801501e6035401381f5025a001c07980fb005a04cc71d4027800e03cc07d80d5004e04c4016c59129c6002c8dd4027800e03cc07d925b025100560168015000e009a00ac02d000e00d401980e7002a47fc00e91bc802b001c01680148067001c75d81331eaa00d4003801d22b646bc0518689013500b60d9802d006a00cc75d81331ea600748ad91af0bca020448740338336001c073805b081e483c81b402d833600b40d9813302723ba492d8f0a805b04e4787402782723c3200ac1331ea9002e051868f012d001e03780070012010c00a800b223e53f404b868511c5002e0698049001201bc05c4007803a01bc003800b27b2483c02c400b80de0054004804901a60652003c01500de01a400380d1004e002c01c803f005a008c2dc800901a600740198105032900ce08990b70bc500b6034803a804f01247ed82dd207d005602e8033005a009c024801520e900ce0348039010900b60378069000e00b400580331fb6182c820403380d2483401491d2805b01bc01680d300120ada016c61100923f6a013c5970079001e00385430109005600a86030c22401a00ad0770c0e3ffa003c049000e03442d1856f0ae225c42d780df004e00c400a40278ade012481f401580d2107c0168033054609ec0e940078a8a150c03b80070092038c36d8305002a03140134015800e0124071891701a201dc36d8311060a24a4023806f077e01a42f180090029011e2a2854300d201bc94e91152a7e039200ac0eb1fb5001e024804700de35dc05b80bf00d200548a080e306de1aa4003862b2386098418e8496816f01bc9078007801235dc06583bf01a6001a042c03d00bb01bc004805c807b01bc908803c80bb034c05b40598092034c06d403b8aaa017493e400b801a0124022800b01ee15bc3448059093647b422680fb03be1b7c2ee85b9019e0324042803a80b30034005804901f6002c07b86890092003402f81df00b21a3ca2f86df0bc6082c0fe81fb01ea033c0648173106a24c4365826505360c1416a818904e6265a005c00b0092003407980392421002e022800d0d1e1a2475d94fd012e447492d800b0326127c00e80e081ef012400680e781ee039a07ac0f51fa903ee16983131cda0b4c0e2900c81ef03ec0cd80f681f740740d9900e81ef039c0e5900a819b111406640f59fa606cc7e840eb85be184481d40e7a03640340db902880031e3400040e585920002071c1f70001037e902800081b7073c00040d984660002066cf9d0001032e1258000818f43ac00040c3927e0002060c2f3000102f63e780008177176400040b5840a0002058c22d000102be0a48000815b057c00040ab8fc20002054c6c100010296453800081470f0400040a18fe2000204dc2a70001025e37f8000812b15040004093aa2e0002048d1b50001023e8798000811b1424000408b89920002041c4c30001020627a800080fb133c00040778a160002039c6e1000101be21d800080d310e40004061886a000202fc6e5000101663788000809714cc00040498a620002023c5270001011629080008087147c000404189ee000201fc039243900f60008531034900e61248600806305a400040258cc2000200dc01b0bbd00760b28000803715bc2ba869c802747bc09d917a801b14bc00040098a5a0002003c3d9016d000e131806104c100060048163011e002400681990002006c001827d08c1000e004800d0332000c000800704b20c8a006c0030002004c12785ff001a011c04740138026006c001829e802700240b1808f00060004003821d002600240b1819f011d004e24180b508b900360b18009800600f40128001000e006c004827508c605ac09f8349001a083c1b591c71c02185c0b88779037a1fac42280ae801b000c06d8009800600040df8003002600f4000800728860a52001c009000e000c17e800101510026003800305fa0014000801b00120944006801d0976043ca4b872d0e6242743838ccd093217bc05d82950826093200ec2ed0011003600482ed000e000c17e816b01460d24002836d0002006c152810f01ea02b40374009800a001c00182fd0002118c233822904e60a5407187808007001c48c810b000300e400086470006002444d80630c6d000e01c80030002)) (q (ReplayFast.packedGroup 6 0x74a7480110e5a0dfc84e80a722d618cc2bb4015801a00042e094e90e5a427400a9357006500561788014801b00bc0158017004a003463591a30036005602d8acc801b003407c864f0082001c4378097019e029c04e80811672019400a402f83be009600b802b022601040038085008631ac3278046802f0214017808b006a011401c8017012e11143418025093e0e5408a847c807300d4042808b000e190c23580cf0d1e03ca00bc0850116007400380172686021403d8652806b02140458041003a001c005804300ce005c9a1402f803a04140158031005e00d463583f900522cbc13c804f00e63c2201ac085000e020c01a809505da2f3a01ac085010600d41768bd0806b0cac00e8105010a121c4ba82ed034201ec547402f803a02140038a4b149a020c0148095062900ae00085c1005e0d540158033006200742e5895b00b603c2015c01d010a001c045882100560bb4509402b810a022c1aa80010b820074003808d0056033404b84450c661a0c8b5849f0fd604342f281152132056403c8caa805f0214020801d000e00bc045882105e200d448789da806b104c042402f805e00ce00e82f100b62762017c355000217042e593570fd604ac84c815c80030024000402786aa541c178805b14d229c407780390f72181c2e540018082001c83d80850112033c01380f312a2001c0428089019e03cc000808101224d0c07f806500ad009e0008007010a02240678081003a04140178033006a009c9a14035810a0e5c478809c806700c4038402f800e021404480cf21b9000600380850112033c07980910d1e0002016c1b90b9628d200ac279026d0046088830a801f026c008800702620054007807d019200b40998051010a001c15d8fc70222027a016c09b0022028c00a800f00d6024c03e8085000e3abc79d804d082a162c64f8f670e8e1dd4101847104aa1b4401a91cc80230054007806b0126026c03e8011005a021403a800700663f9c7e38f150b16014c06480cf1db63a7464f824700fe00bc3a3816f0eea035c9cc82028067021400381391dfe3be42c5805301923a8c20a8c9f1e321d1c3ba820308e211d4091803b0da20b3c09e91cc805b021403c8075231e0074084802c802b026c0428007002a01ec04040158066018c0588593001e026c035807d000e4db40e4910900aa539c024800720360664003813900763bfc23a803d0029015604d800723da046c040805d010900ce058800f01360214003813100f601d4340936d033200cc0038131007b03243114033810a001c04d813100f6028c007806b01261a242508255002b29ac13c8aae801f026c042800707a6003c008c09b000e0202007c06b012602ac00a808f010a001c03a8079109e015406480cf0686004405a82e1001e026436480330d1e00f2019c06b012607343448031003a026c00380dd005a028c12a8032801f00a400740b58b1a2302008c34304ca004488790be815700540e6806b012602140038f97015601d406480cf0d9608f44b88689016a083c11c8305046a4eac476868f024102d60e6800726da1f52055c00719e1005601880b101360bc40558277002a028a058c09b0dde0212055c06b012602ac0ef8b1905de2bbc1748aff05060734344868f0eb60c142e98345225a0dfc03187cd0242006c58840ab80d6024c17880b101560056035809b010a001c72f8fe700ea01e409c8eff003a00548ad4093800e024a058c2f10136028c0038131001602ae13b805f1635028e0038f4502663f9a04fc58b0485026e0358007001a024e0058e80811f0214003814302820264649406b825e01ac0038081011e00347ad408f810a022c0418007003a0034287915b0e3501f6003808f000e01f473c813b2085023e006904a80fb002c00680070126001c821808500f2002c344813302723d74788801d005a46ba005c0090016027c003800900fa4174747800700fa002482e801d001601e4051407d800e00240058079003a023c04d80ab027201f2055c0ab1e11027e1e4809e81571854790409f8016001c0648079003a19647e6809b013d028e09c809b1e39027e09c8f1d100a3c4a04dd1af0146456a047c08f01270f4c042408f810a3d6c1e183c9026601f682e906b0c2a3fe2033c08b018243ea02dc009001601ec2d8805a80c31f345d9405b800e03ca02cc0070012002c05a807c8057023404180c2803f01948c7401b810a007c004801b1969007e0038085003600ac00f403781520212015c085000e033c01580c680470444162401f80120f4a00dc085004600dc00f801b0b3e34e200dc0850046022401b801f0baa211404783e3011201840e68009074634e48738675003500de047802b87c62142011c0850046033c04980850046033c03080f2804702141e285911d76007c0308041039a16b4011907b0b7216d4015806722ba1604673402b9d7607a200fc1cd010a007c03080410b2215cc01183e320f6351c063401f8056021403081cd006202ac0588029003a029c00f80bb0a9e016c01b809b045e490495984e909c60f9404f85c1108a123c064891101860e542cd81cd22ba02dc16c8651021a46bc17887a300da01643df85cb1ca206e205bc05f06e102c63cd80f2803f021403080a7080602ec422848f0b3e007c13240ab810a0f1c049c08321ee024a04dc06101b1) (q (ReplayFast.packedGroup 5 0x740048005000e003452487b300b62782006c01d0006000400b82f100b6275a003c01d000e002405e8003000a000452d8017148d0026001801d00120034008837f0052016c0c2400d8012000c00e8a5300520034155802a8013000c000801d0012290c3d9805b13b500260018001003a53a439682f1213a016c01089d6800700540008013022200240188003090e309a001c00900260054000811108e200c400e845907c21094007838d21ee06ac059801900de2dc410782650006179c1a7806880331094007838d06c617ac034401380260056004800a802700240038013017a005200bc5eb25ca425c1f084250ffe0094272401580120004018801d00da005461385c50dc600b407480ed1326018200ac00100621f340578c1f25ca4d8438c4013800200c46108c350a6a1f3401f8b14801700c400280a100be008c0918f5a801300240028007017a002c02d800105ce0bb4178832b15b22b241f786bb0025002e02d82e705e20024002801500322a7c3b588070016067400b401986aa541c1788009004e02bc538401780022a743e68aa6802b0004178803111921f34444400b80022a143e68a7a8013000401880150012077c17882ed05ce016c005801129d21cb484c8721213a1da415f827300262974010808711120f34533801914f5004e54a8a6f154a0674541400b80022b4c56287cd15a1002600580130012002c0039433003e020200ac05f00b1003603b80070095000600d800d0062005403683390002170400b802f0d8e172c2c380ef0dd900be0068031002a01b400085c1003a0214054802c802f0034018801500da006c042808b0c3d00560048017003a005200dc00d0062007400d802f0f76002400e8031000e02542438a34805f006c00380bc804b0e34206800e8037006c006803100da00042e08041003a001c00480a5146a35d43f586b080370034018806d003a010400386330012029451a8025145a18d4506805b13a6006c8d187bb090d0096004800d0062007404293af0826111c00d89d2801b009400085c100620074178803700b600344ef82b313c251ac1ab873f2a0e1fac16089cc801b016c01b82f1004a003400085c101de4ab42e5871f0f4e2b62012c00d08a60092015c37f244e2952012c01d0012005608981df020a002ca19400d801a0054357802900220bb4178805b0351005e0008085000e022c0b085d50a26002c06786b90aed00560068015002e53a400882ed0e5a1c841788025005602b42748085011601042098f91152900ae176864f15f50096042808b00820074003846b10de03a404380a70556051c1bf4017810a022c30f80010b82) (ReplayFast.packedGroup 0 0x30002007401880051456001c00b8a34800f002c002c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35547 : (runProg 6 (evenMask 217) (s35547,get4 s35547 0) p35547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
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
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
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
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h34 h39 h46 h56 h64 h72 h76 h79 h80 h88 h98 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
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
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s35547 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R Z7678 u88 88),(R u1 Z3 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5106,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z1972 u98 98),Z5688,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2839 u103 103),Z6638,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z221 65),Z4310,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),Z5335,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2210 u47 47),Z5976,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3051,(R Z6862 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R Z506 u76 76),Z4451,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1477 29),Z5444,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),Z6178,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3327,(R Z7231 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z905,Z4595,Z905,Z905⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5554,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z6440,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3679,Z7495,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4142,(R (R Z7744 u34 34) u98 98),(R u65 Z30 65)⟩,⟨Z1101,Z5132,Z1101,Z1101⟩,⟨(R u39 Z2031 39),Z5719,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u49 Z2895 49),Z6694,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z286 72),Z4345,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1341,Z5357,Z1341,Z1341⟩,⟨Z2239,Z6016,Z2239,Z2239⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7039,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4490,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1498 93),Z5467,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2471 80),Z6238,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3452,(R Z7282 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z934,Z4655,Z934,Z934⟩,⟨Z1815,Z5593,Z1815,Z1815⟩,⟨Z2626,(R Z6480 u88 88),Z2626,Z2626⟩,⟨Z3724,(R Z7538 u64 64),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z88,Z4168,(R (R (R Z7765 u34 34) u64 64) u98 98),Z88⟩,⟨Z1146,Z5158,Z1146,Z1146⟩,⟨(R u45 Z2084 45),Z5760,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2978,Z6774,Z2978,Z2978⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4378,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1375,Z5381,Z1375,Z1375⟩,⟨(R u124 Z2271 124),Z6070,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3207,(R Z7094 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4519,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z5508,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),(R Z6290 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,(R Z7331 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z982,Z4707,Z982,Z982⟩,⟨Z1850,Z5618,Z1850,Z1850⟩,⟨Z2734,(R (R Z6554 u34 34) u98 98),Z2734,Z2734⟩,⟨Z3771,(R (R Z7589 u34 34) u98 98),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4266,Z7804,(R u65 Z127 65)⟩,⟨(R Z1195 u88 88),Z5315,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2161 u34 34) u46 46),Z5806,(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨(R Z3021 u60 60),(R Z6822 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4418,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 Z1415 28),Z5421,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 Z2318 109),Z6134,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3293,(R Z7157 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4552,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 Z1568 29),Z5530,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),(R Z6398 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3591,(R Z7369 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z999,Z5087,Z999,Z999⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5654,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2783 u120 120),Z6590,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3855,(R Z7655 u88 88),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4126,(R (R Z7687 u64 64) u88 88),(R u1 Z18 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5113,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z1976 u98 98),Z5696,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u56 Z2846 56),(R Z6650 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z256,Z4318,Z256,Z256⟩,⟨(R u93 Z1292 93),Z5341,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2217,(R Z5984 u88 88),Z2217,Z2217⟩,⟨(R u124 Z3083 124),(R Z6877 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z510,Z4464,Z510,Z510⟩,⟨(R u93 Z1486 93),Z5449,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),(R Z6186 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3337,(R (R Z7237 u64 64) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z921,Z4602,Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5570,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),(R (R (R Z6454 u34 34) u88 88) u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3688,(R Z7503 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z35,Z4147,(R (R Z7748 u34 34) u98 98),Z35⟩,⟨Z1114,Z5138,Z1114,Z1114⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5732,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2927 113),Z6748,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z290,Z4351,Z290,Z290⟩,⟨Z1353,Z5363,Z1353,Z1353⟩,⟨Z2243,(R Z6028 u64 64),Z2243,Z2243⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7054,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z567 12),Z4496,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1502 29),Z5475,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2477 80),(R (R Z6254 u34 34) u98 98),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3458,(R Z7291 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z958,Z4671,Z958,Z958⟩,⟨Z1824,Z5599,Z1824,Z1824⟩,⟨(R u124 Z2662 124),(R (R Z6490 u64 64) u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3738,(R Z7556 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4182,Z7774,(R u1 Z99 1)⟩,⟨Z1155,Z5164,Z1155,Z1155⟩,⟨(R u109 Z2116 109),Z5774,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2985 124),(R Z6794 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4382,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1401,Z5388,Z1401,Z1401⟩,⟨Z2279,Z6086,Z2279,Z2279⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7110 u88 88),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),Z4528,(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨(R u93 Z1534 93),Z5512,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),(R Z6356 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3506,(R Z7337 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z986,Z4732,Z986,Z986⟩,⟨Z1854,Z5624,Z1854,Z1854⟩,⟨(R u56 Z2750 56),(R (R Z6562 u34 34) u98 98),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3794,Z7608,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z139,Z4278,(R Z7814 u64 64),Z139⟩,⟨(R Z1199 u88 88),Z5320,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2185,Z5838,Z2185,Z2185⟩,⟨(R u124 Z3029 124),(R (R Z6839 u34 34) u98 98),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z459,Z4426,Z459,Z459⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5429,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2322 109),Z6142,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3300,(R (R Z7178 u34 34) u98 98),Z3300,Z3300⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4564,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1583 93),Z5535,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2527 49),(R (R Z6412 u34 34) u98 98),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3614,Z7375,Z3614,Z3614⟩⟩,⟨⟨(R u28 Z1003 28),Z5091,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z1920 u103 103),Z5661,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2789 56),Z6606,(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3868,(R Z7661 u88 88),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4131,(R (R Z7736 u34 34) u98 98),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z5118,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1990 39),Z5707,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 Z2853 56),Z6660,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u72 Z275 72),Z4330,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1307,Z5346,Z1307,Z1307⟩,⟨Z2225,Z5996,Z2225,Z2225⟩,⟨(R u124 Z3090 124),(R Z6958 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4470,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1490 93),Z5455,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z6206,Z2435,Z2435⟩,⟨Z3352,Z7257,Z3352,Z3352⟩⟩,⟨⟨Z925,Z4615,Z925,Z925⟩,⟨(R u39 Z1784 39),Z5576,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2604 113),(R Z6462 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3707,(R Z7508 u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4152,(R (R Z7752 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z1128,Z5143,Z1128,Z1128⟩,⟨(R u56 Z2044 56),Z5738,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2942,Z6757,Z2942,Z2942⟩⟩,⟨⟨Z298,Z4364,Z298,Z298⟩,⟨(R Z1357 u92 92),Z5368,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u12 Z2249 12),Z6046,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7064,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u12 Z574 12),Z4510,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1506 29),Z5489,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2481 80),Z6266,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3464,Z7311,Z3464,Z3464⟩⟩,⟨⟨Z968,Z4687,Z968,Z968⟩,⟨Z1828,Z5606,Z1828,Z1828⟩,⟨(R u124 Z2674 124),(R (R Z6538 u34 34) u98 98),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3758,(R (R (R Z7568 u34 34) u88 88) u98 98),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4187,(R Z7781 u64 64),(R u1 Z103 1)⟩,⟨Z1167,Z5178,Z1167,Z1167⟩,⟨Z2133,Z5782,Z2133,Z2133⟩,⟨Z2989,(R Z6805 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4387,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1406,Z5406,Z1406,Z1406⟩,⟨(R Z2290 u76 76),Z6106,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3242,(R (R Z7129 u34 34) u98 98),Z3242,Z3242⟩⟩,⟨⟨(R u80 Z709 80),Z4534,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1554 29),Z5519,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6368,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3536,(R (R Z7342 u64 64) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u28 Z991 28),Z5076,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1864,Z5637,Z1864,Z1864⟩,⟨Z2769,(R (R (R Z6568 u34 34) u64 64) u98 98),Z2769,Z2769⟩,⟨Z3827,(R (R (R Z7643 u34 34) u88 88) u98 98),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4292,(R Z7831 u64 64),(R Z164 u8 8)⟩,⟨(R u56 Z1208 56),Z5326,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2189,Z5852,Z2189,Z2189⟩,⟨(R u124 Z3033 124),(R (R Z6843 u34 34) u98 98),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u12 Z475 12),Z4434,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5433,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2326 109),Z6156,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3309 124),(R Z7187 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4570,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1604 u79 79),Z5541,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2550 113),Z6420,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3620,Z7379,Z3620,Z3620⟩⟩,⟨⟨(R u28 Z1007 28),Z5096,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R (R Z1945 u34 34) u46 46),Z5670,(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u39 Z2807 39),Z6614,(R u39 Z2807 39),(R u39 Z2807 39)⟩,⟨Z3876,(R Z7665 u88 88),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4136,(R (R (R Z7740 u34 34) u64 64) u98 98),(R u65 Z26 65)⟩,⟨(R u93 Z1088 93),Z5126,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R u39 Z1999 39) u47 47),Z5712,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z6670 u64 64),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z282,Z4335,Z282,Z282⟩,⟨(R u28 Z1321 28),Z5352,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2235,Z6006,Z2235,Z2235⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z6993 u34 34) u98 98),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4476,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1494 93),Z5462,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z6222,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3373,Z7268,Z3373,Z3373⟩⟩,⟨⟨Z930,Z4620,Z930,Z930⟩,⟨Z1811,Z5587,Z1811,Z1811⟩,⟨(R u113 Z2614 113),(R Z6470 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3715,(R (R Z7524 u34 34) u98 98),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4162,(R (R Z7757 u34 34) u98 98),(R u65 Z66 65)⟩,⟨(R Z1142 u88 88),Z5151,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u72 Z2071 72),Z5746,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2970 u60 60),(R Z6767 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4370,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u28 Z1365 28),Z5375,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u12 Z2257 12),(R Z6056 u88 88),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3195,Z7086,Z3195,Z3195⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4514,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u29 Z1510 29),Z5497,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2497 49),Z6278,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3489,(R Z7320 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z972,Z4692,Z972,Z972⟩,⟨Z1838,Z5611,Z1838,Z1838⟩,⟨(R u113 Z2714 113),(R (R Z6546 u34 34) u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3762,(R Z7575 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4260,Z7799,(R u65 Z117 65)⟩,⟨Z1173,Z5186,Z1173,Z1173⟩,⟨Z2152,Z5800,Z2152,Z2152⟩,⟨Z2997,Z6813,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z408 1),Z4403,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1410 u92 92),Z5417,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2314 109),(R Z6122 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3260,(R (R (R Z7136 u34 34) u64 64) u98 98),Z3260,Z3260⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4547,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1564 29),Z5523,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6384,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3546,(R (R Z7356 u34 34) u98 98),Z3546,Z3546⟩⟩,⟨⟨Z995,Z5081,Z995,Z995⟩,⟨(R Z1868 u98 98),Z5645,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2779,Z6578,Z2779,Z2779⟩,⟨Z3845,(R (R (R Z7647 u34 34) u88 88) u98 98),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4296,(R Z7850 u64 64),(R u72 Z180 72)⟩,⟨(R u56 Z1216 56),Z5330,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2199,Z5868,Z2199,Z2199⟩,⟨Z3038,Z6848,Z3038,Z3038⟩⟩,⟨⟨Z495,Z4447,Z495,Z495⟩,⟨(R u29 Z1472 29),Z5438,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2358 109),(R Z6166 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3319,Z7219,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4583,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1642 80),Z5546,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2557 113),Z6428,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3671,(R Z7391 u64 64),Z3671,Z3671⟩⟩,⟨⟨Z1019,Z5102,Z1019,Z1019⟩,⟨(R (R Z1950 u34 34) u46 46),Z5675,(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R Z2835 u120 120),(R Z6627 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3880,(R (R Z7672 u64 64) u88 88),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R Z7679 u88 88),(R u1 Z7 1)⟩,⟨(R Z1038 u88 88),Z5108,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1973 u98 98),Z5691,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u56 Z2841 56),Z6640,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4312,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),Z5338,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2211 u47 47),Z5978,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 Z3079 124),(R Z6868 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4452,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5445,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2363 109),Z6180,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3331,(R Z7232 u88 88),Z3331,Z3331⟩⟩,⟨⟨Z906,Z4596,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5558,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),Z6442,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3680,Z7496,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4143,(R (R Z7745 u34 34) u98 98),(R u65 Z31 65)⟩,⟨Z1107,Z5133,Z1107,Z1107⟩,⟨(R u39 Z2032 39),Z5720,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u49 Z2901 49),Z6704,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u72 Z287 72),Z4347,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1342,Z5358,Z1342,Z1342⟩,⟨Z2240,Z6020,Z2240,Z2240⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7045,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4491,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1499 93),Z5468,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2472,Z6242,Z2472,Z2472⟩,⟨Z3454,Z7284,Z3454,Z3454⟩⟩,⟨⟨Z936,Z4656,Z936,Z936⟩,⟨(R Z1817 u103 103),Z5596,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2628,(R Z6484 u88 88),Z2628,Z2628⟩,⟨Z3733,Z7547,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4170,Z7769,(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),Z5159,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2107,Z5769,Z2107,Z2107⟩,⟨Z2979,Z6775,Z2979,Z2979⟩⟩,⟨⟨(R u72 Z380 72),Z4379,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1376,Z5383,Z1376,Z1376⟩,⟨Z2273,Z6074,Z2273,Z2273⟩,⟨Z3208,(R Z7095 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4520,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5509,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6350,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3501,(R Z7334 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z983,Z4708,Z983,Z983⟩,⟨Z1851,Z5619,Z1851,Z1851⟩,⟨Z2742,(R (R Z6556 u34 34) u98 98),Z2742,Z2742⟩,⟨Z3773,(R (R Z7590 u34 34) u98 98),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4270,Z7808,(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),Z5316,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2178,Z5809,Z2178,Z2178⟩,⟨(R Z3023 u60 60),(R Z6823 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4419,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5424,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2319 109),Z6136,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3294,(R Z7169 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4555,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5531,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2522,(R Z6402 u88 88),Z2522,Z2522⟩,⟨Z3595,Z7370,Z3595,Z3595⟩⟩,⟨⟨(R u28 Z1000 28),Z5088,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u109 Z1905 109),Z5656,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2784 u120 120),Z6594,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3857,(R Z7658 u88 88),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4127,(R (R Z7733 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z1042,Z5114,Z1042,Z1042⟩,⟨(R u39 Z1983 39),Z5697,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2847 56),(R Z6651 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z264,Z4322,Z264,Z264⟩,⟨(R u93 Z1293 93),Z5342,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2220,(R (R Z5990 u34 34) u98 98),Z2220,Z2220⟩,⟨(R u124 Z3084 124),(R Z6880 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z511 u76 76),Z4466,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1487 93),Z5452,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2411 109),(R (R Z6194 u34 34) u98 98),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3339,(R (R Z7248 u34 34) u98 98),Z3339,Z3339⟩⟩,⟨⟨Z922,Z4603,Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5571,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),(R (R (R Z6456 u34 34) u88 88) u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3703,(R Z7505 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4148,(R (R Z7749 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z1117,Z5139,Z1117,Z1117⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5733,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2928 113),(R Z6752 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z291,Z4352,Z291,Z291⟩,⟨(R Z1354 u92 92),Z5364,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2244,Z6030,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7055,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4506,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1503 29),Z5476,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2478,(R (R Z6256 u34 34) u98 98),Z2478,Z2478⟩,⟨Z3460,(R Z7292 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z959,Z4672,Z959,Z959⟩,⟨Z1825,Z5601,Z1825,Z1825⟩,⟨(R u124 Z2663 124),(R (R Z6534 u34 34) u98 98),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3739,(R Z7560 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4183,(R Z7775 u64 64),(R u1 Z100 1)⟩,⟨Z1158,Z5172,Z1158,Z1158⟩,⟨(R u109 Z2121 109),Z5777,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2986 124),Z6799,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u72 Z386 72),Z4383,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1403,Z5398,Z1403,Z1403⟩,⟨(R u124 Z2280 124),Z6088,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7113 u88 88),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z4530,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u93 Z1535 93),Z5514,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),(R (R Z6362 u34 34) u98 98),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3527,(R Z7338 u88 88),Z3527,Z3527⟩⟩,⟨⟨Z988,Z5073,Z988,Z988⟩,⟨Z1861,Z5632,Z1861,Z1861⟩,⟨Z2751,(R (R Z6564 u34 34) u98 98),Z2751,Z2751⟩,⟨Z3799,(R Z7622 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,Z4279,(R Z7822 u64 64),Z141⟩,⟨Z1200,Z5321,Z1200,Z1200⟩,⟨(R Z2186 u98 98),Z5841,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u124 Z3030 124),(R (R Z6840 u34 34) u98 98),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u12 Z460 12),Z4428,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u28 Z1424 28),Z5430,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2323 109),Z6146,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3302 124),Z7180,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4567,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1590 93),Z5536,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),Z6414,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3615,(R Z7376 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u28 Z1004 28),Z5092,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1924,Z5662,Z1924,Z1924⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6608,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,⟨Z3873,(R Z7662 u88 88),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4132,(R (R Z7737 u34 34) u98 98),(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),Z5121,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1993 39),Z5708,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u56 Z2856 56),Z6664,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u72 Z276 72),Z4331,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u28 Z1309 28),Z5347,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2229,Z5998,Z2229,Z2229⟩,⟨(R u124 Z3092 124),(R Z6973 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4471,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1491 93),Z5457,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z6207,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3353,(R Z7264 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z926,Z4616,Z926,Z926⟩,⟨Z1789,Z5579,Z1789,Z1789⟩,⟨(R u113 Z2605 113),(R Z6464 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3708,(R (R Z7511 u64 64) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4154,(R (R (R Z7753 u34 34) u64 64) u98 98),(R u65 Z62 65)⟩,⟨Z1139,Z5146,Z1139,Z1139⟩,⟨(R u56 Z2047 56),Z5741,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2946,Z6759,Z2946,Z2946⟩⟩,⟨⟨Z300,Z4366,Z300,Z300⟩,⟨Z1358,Z5371,Z1358,Z1358⟩,⟨(R u12 Z2251 12),Z6048,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3180 u64 64),(R Z7067 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4511,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u29 Z1507 29),Z5492,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2482,Z6268,Z2482,Z2482⟩,⟨Z3465,Z7313,Z3465,Z3465⟩⟩,⟨⟨Z969,Z4688,Z969,Z969⟩,⟨Z1835,Z5607,Z1835,Z1835⟩,⟨(R Z2677 u120 120),(R (R Z6540 u34 34) u98 98),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3759,(R Z7570 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4188,(R Z7790 u64 64),(R u1 Z104 1)⟩,⟨Z1170,Z5181,Z1170,Z1170⟩,⟨Z2136,Z5788,Z2136,Z2136⟩,⟨Z2990,(R Z6806 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4396,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1407 u92 92),Z5407,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2306 45),Z6114,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3246,(R (R Z7130 u34 34) u98 98),Z3246,Z3246⟩⟩,⟨⟨(R u80 Z710 80),Z4535,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1555 29),Z5520,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6376,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3538,(R (R Z7353 u34 34) u98 98),Z3538,Z3538⟩⟩,⟨⟨Z992,Z5077,Z992,Z992⟩,⟨(R Z1865 u98 98),Z5638,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2770,Z6570,Z2770,Z2770⟩,⟨Z3829,(R (R (R Z7644 u34 34) u88 88) u98 98),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4293,Z7833,(R u72 Z173 72)⟩,⟨(R u56 Z1210 56),Z5327,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2191,Z5855,Z2191,Z2191⟩,⟨(R u124 Z3034 124),(R (R Z6844 u34 34) u98 98),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z478,Z4442,Z478,Z478⟩,⟨(R (R u28 Z1435 28) u60 60),Z5434,(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u109 Z2328 109),Z6158,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3314 u120 120),Z7206,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4571,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,Z5542,Z1606,Z1606⟩,⟨(R u113 Z2552 113),Z6422,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3642,(R Z7382 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z1008,Z5097,Z1008,Z1008⟩,⟨(R (R Z1946 u34 34) u46 46),Z5671,(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨Z2828,Z6616,Z2828,Z2828⟩,⟨Z3877,(R (R Z7666 u64 64) u88 88),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4138,(R (R Z7741 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z1091,Z5127,Z1091,Z1091⟩,⟨(R (R u39 Z2001 39) u47 47),Z5715,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6676,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z283,Z4336,Z283,Z283⟩,⟨(R u28 Z1322 28),Z5353,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2236,Z6008,Z2236,Z2236⟩,⟨(R u124 (R Z3101 u92 92) 124),(R (R Z6994 u34 34) u98 98),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z554,Z4479,Z554,Z554⟩,⟨(R u93 Z1495 93),Z5463,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6224,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3375,Z7270,Z3375,Z3375⟩⟩,⟨⟨Z931,Z4651,Z931,Z931⟩,⟨(R Z1812 u103 103),Z5588,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),(R Z6472 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3716,(R (R Z7525 u34 34) u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4163,(R (R (R Z7758 u34 34) u64 64) u98 98),(R u65 Z67 65)⟩,⟨(R Z1143 u88 88),Z5152,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u72 Z2074 72),Z5752,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z2973 124),(R (R Z6769 u34 34) u98 98),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4372,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u28 Z1368 28),Z5376,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u12 Z2260 12),(R (R Z6062 u34 34) u98 98),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3198,Z7088,Z3198,Z3198⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4515,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 Z1527 93),Z5498,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2500 49),Z6284,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3491,Z7324,Z3491,Z3491⟩⟩,⟨⟨Z979,Z4702,Z979,Z979⟩,⟨Z1843,Z5612,Z1843,Z1843⟩,⟨(R u113 Z2719 113),(R (R Z6548 u34 34) u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3763,(R Z7576 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4262,Z7801,(R u65 Z118 65)⟩,⟨Z1174,Z5192,Z1174,Z1174⟩,⟨(R (R Z2157 u34 34) u46 46),Z5801,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z2999,(R Z6817 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z415 1),Z4404,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1411 u92 92),Z5418,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2315 109),(R Z6124 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3261,Z7145,Z3261,Z3261⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4548,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5525,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2518 113),Z6386,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3547,(R (R (R Z7361 u34 34) u64 64) u98 98),Z3547,Z3547⟩⟩,⟨⟨Z996,Z5082,Z996,Z996⟩,⟨Z1869,Z5646,Z1869,Z1869⟩,⟨Z2780,Z6580,Z2780,Z2780⟩,⟨Z3847,(R (R (R (R Z7651 u34 34) u64 64) u88 88) u98 98),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4306,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u56 Z1219 56),Z5331,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2203,(R (R Z5915 u34 34) u98 98),Z2203,Z2203⟩,⟨Z3042,Z6849,Z3042,Z3042⟩⟩,⟨⟨Z502,Z4448,Z502,Z502⟩,⟨(R u29 Z1473 29),Z5441,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),Z6170,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3320,(R (R (R Z7228 u34 34) u88 88) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4584,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1648 80),Z5549,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2575,Z6432,Z2575,Z2575⟩,⟨Z3672,(R Z7394 u64 64),Z3672,Z3672⟩⟩,⟨⟨Z1025,Z5103,Z1025,Z1025⟩,⟨Z1953,Z5678,Z1953,Z1953⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6628 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z3881,(R Z7673 u88 88),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3934,(R (R Z7681 u64 64) u88 88),(R u1 Z11 1)⟩,⟨(R Z1039 u92 92),Z5109,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1974,Z5692,Z1974,Z1974⟩,⟨(R u56 Z2843 56),Z6644,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z244,Z4314,Z244,Z244⟩,⟨(R u93 Z1286 93),Z5339,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2212 u47 47),Z5980,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3080 124),Z6869,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z508 u76 76),Z4462,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1484 93),Z5447,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),Z6182,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3333,(R Z7234 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z907,Z4599,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5566,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z6444,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3682,(R Z7500 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4144,(R (R Z7746 u34 34) u98 98),(R u65 Z32 65)⟩,⟨Z1108,Z5136,Z1108,Z1108⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5723,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u49 Z2907 49),(R (R Z6721 u34 34) u98 98),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z288 72),Z4349,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1350,Z5361,Z1350,Z1350⟩,⟨Z2241,Z6024,Z2241,Z2241⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7049,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z562 u76 76),Z4492,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1500,Z5471,Z1500,Z1500⟩,⟨(R u80 Z2474 80),Z6244,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3455,(R Z7286 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z946,Z4667,Z946,Z946⟩,⟨Z1818,Z5597,Z1818,Z1818⟩,⟨(R u56 Z2647 56),(R Z6486 u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3735,(R Z7551 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4171,Z7771,(R u1 Z91 1)⟩,⟨Z1148,Z5160,Z1148,Z1148⟩,⟨(R u109 Z2110 109),Z5772,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2983 124),(R Z6778 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4380,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1380,Z5384,Z1380,Z1380⟩,⟨(R u124 Z2274 124),Z6078,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3209,Z7099,Z3209,Z3209⟩⟩,⟨⟨Z671,Z4526,Z671,Z671⟩,⟨(R u93 Z1532 93),Z5510,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),Z6352,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3503,(R Z7335 u88 88),Z3503,Z3503⟩⟩,⟨⟨Z984,Z4730,Z984,Z984⟩,⟨Z1852,Z5620,Z1852,Z1852⟩,⟨(R u56 Z2748 56),(R (R Z6558 u34 34) u98 98),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3774,Z7598,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4272,(R Z7811 u64 64),(R u65 Z129 65)⟩,⟨(R Z1197 u88 88),Z5317,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2183 u98 98),Z5810,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u124 Z3026 124),(R Z6824 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4420,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u28 Z1418 28),Z5425,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2320 109),Z6138,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3296 124),Z7175,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4556,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1580 93),Z5532,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),(R Z6404 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3596,Z7372,Z3596,Z3596⟩⟩,⟨⟨Z1001,Z5089,Z1001,Z1001⟩,⟨(R u109 Z1906 109),Z5657,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2786 u120 120),(R Z6599 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3861,(R (R Z7659 u64 64) u88 88),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4128,(R (R Z7734 u34 34) u98 98),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),Z5116,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1984 39),Z5700,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2850 56),Z6656,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z267,Z4326,Z267,Z267⟩,⟨(R u93 Z1299 93),Z5343,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2223,(R (R Z5992 u34 34) u98 98),Z2223,Z2223⟩,⟨(R u124 Z3086 124),Z6923,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z512,Z4467,Z512,Z512⟩,⟨(R u93 Z1488 93),Z5453,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),(R (R Z6196 u34 34) u98 98),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3341,(R (R Z7249 u34 34) u98 98),Z3341,Z3341⟩⟩,⟨⟨Z923,Z4604,Z923,Z923⟩,⟨Z1765,Z5572,Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R Z6458 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3704,(R Z7506 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4150,(R (R Z7750 u34 34) u98 98),(R u1 Z38 1)⟩,⟨Z1119,Z5141,Z1119,Z1119⟩,⟨Z2041,Z5736,Z2041,Z2041⟩,⟨(R u113 Z2933 113),(R (R Z6754 u34 34) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z292,Z4362,Z292,Z292⟩,⟨(R Z1355 u92 92),Z5366,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u12 Z2246 12),Z6032,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7056 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z569 12),Z4507,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1504 29),Z5480,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2479 80),Z6258,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3462,Z7307,Z3462,Z3462⟩⟩,⟨⟨Z960,Z4675,Z960,Z960⟩,⟨Z1826,Z5602,Z1826,Z1826⟩,⟨(R u124 Z2668 124),(R (R Z6535 u34 34) u98 98),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3741,(R Z7563 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4184,Z7779,(R u1 Z101 1)⟩,⟨Z1160,Z5176,Z1160,Z1160⟩,⟨(R u109 Z2122 109),Z5778,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2987 124),Z6800,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4384,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1404,Z5401,Z1404,Z1404⟩,⟨(R u124 Z2282 124),Z6094,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7117 u64 64) u88 88),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4531,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u93 Z1536 93),Z5515,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),(R (R Z6364 u34 34) u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3528,(R Z7339 u88 88),Z3528,Z3528⟩⟩,⟨⟨Z989,Z5074,Z989,Z989⟩,⟨Z1862,Z5633,Z1862,Z1862⟩,⟨Z2754,(R (R (R Z6566 u34 34) u64 64) u98 98),Z2754,Z2754⟩,⟨Z3823,(R Z7626 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4280,(R Z7826 u64 64),(R u12 Z149 12)⟩,⟨Z1203,Z5322,Z1203,Z1203⟩,⟨(R Z2187 u98 98),Z5842,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u124 Z3031 124),(R (R Z6841 u34 34) u98 98),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u12 Z471 12),Z4430,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5431,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2324 109),Z6148,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3303 124),Z7181,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4568,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1592 93),Z5537,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),Z6416,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3618,Z7377,Z3618,Z3618⟩⟩,⟨⟨Z1005,Z5093,Z1005,Z1005⟩,⟨Z1934,Z5666,Z1934,Z1934⟩,⟨(R u56 Z2796 56),Z6611,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3874,(R Z7663 u88 88),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4134,(R (R Z7738 u34 34) u98 98),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z5122,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1996 39),Z5710,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2859 56),Z6666,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u72 Z277 72),Z4332,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u28 Z1311 28),Z5350,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2230,Z6000,Z2230,Z2230⟩,⟨(R u124 Z3095 124),(R Z6974 u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u15 Z524 15),Z4472,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1492 93),Z5458,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6208,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3357,Z7265,Z3357,Z3357⟩⟩,⟨⟨Z927,Z4618,Z927,Z927⟩,⟨Z1799,Z5580,Z1799,Z1799⟩,⟨(R u113 Z2612 113),(R Z6466 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3710,(R (R Z7522 u34 34) u98 98),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4155,(R (R Z7754 u34 34) u98 98),(R u65 Z63 65)⟩,⟨Z1140,Z5147,Z1140,Z1140⟩,⟨Z2067,Z5742,Z2067,Z2067⟩,⟨Z2965,(R Z6763 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z314 15),Z4367,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1359 u92 92),Z5372,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2253,Z6050,Z2253,Z2253⟩,⟨(R (R Z3181 u46 46) u64 64),Z7082,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4512,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1508 29),Z5493,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),Z6270,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3467,Z7314,Z3467,Z3467⟩⟩,⟨⟨Z970,Z4690,Z970,Z970⟩,⟨Z1836,Z5608,Z1836,Z1836⟩,⟨(R u113 Z2708 113),(R (R Z6542 u34 34) u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3760,(R Z7572 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4254,(R Z7793 u64 64),(R u65 Z115 65)⟩,⟨Z1171,Z5182,Z1171,Z1171⟩,⟨Z2140,Z5796,Z2140,Z2140⟩,⟨Z2991,(R (R Z6808 u34 34) u98 98),Z2991,Z2991⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4398,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1408 u92 92),Z5410,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),Z6118,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47)⟩,⟨Z3258,(R (R Z7131 u34 34) u98 98),Z3258,Z3258⟩⟩,⟨⟨Z714,Z4536,Z714,Z714⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5521,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2515 113),Z6378,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3540,(R (R Z7354 u34 34) u98 98),Z3540,Z3540⟩⟩,⟨⟨Z993,Z5078,Z993,Z993⟩,⟨(R Z1866 u98 98),Z5641,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2777,Z6572,Z2777,Z2777⟩,⟨Z3830,(R (R (R Z7645 u34 34) u88 88) u98 98),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4294,(R Z7836 u64 64),(R u72 Z174 72)⟩,⟨Z1212,Z5328,Z1212,Z1212⟩,⟨Z2197,Z5856,Z2197,Z2197⟩,⟨(R u124 Z3035 124),(R (R Z6846 u34 34) u98 98),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z491,Z4444,Z491,Z491⟩,⟨(R u29 Z1468 29),Z5436,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2356 109),Z6162,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3317,Z7209,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4572,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u28 Z1611 28),Z5544,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u113 Z2553 113),Z6424,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3649,Z7384,Z3649,Z3649⟩⟩,⟨⟨(R u28 Z1009 28),Z5100,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R Z1948 u46 46),Z5673,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2831,Z6622,Z2831,Z2831⟩,⟨Z3878,(R Z7668 u88 88),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4139,(R (R Z7742 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z1095,Z5128,Z1095,Z1095⟩,⟨(R (R u39 Z2002 39) u47 47),Z5716,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R (R u56 Z2865 56) u64 64),Z6680,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u72 Z284 72),Z4342,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u28 Z1323 28),Z5354,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2237,Z6012,Z2237,Z2237⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7009,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z558,Z4486,Z558,Z558⟩,⟨(R u93 Z1496 93),Z5464,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2468 80),(R Z6230 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3434,(R Z7271 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z932,Z4652,Z932,Z932⟩,⟨(R Z1813 u103 103),Z5589,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2616 113),(R Z6476 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3718,Z7532,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4164,(R (R Z7761 u34 34) u98 98),(R u65 Z69 65)⟩,⟨(R Z1144 u88 88),Z5155,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5756,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2975 124),Z6771,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z329 72),Z4374,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u28 Z1369 28),Z5377,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2269,(R (R Z6064 u34 34) u98 98),Z2269,Z2269⟩,⟨Z3205,Z7089,Z3205,Z3205⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4516,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1528 93),Z5501,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2502 49),Z6286,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3493,Z7325,Z3493,Z3493⟩⟩,⟨⟨Z980,Z4703,Z980,Z980⟩,⟨(R Z1844 u34 34),Z5615,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2720 113),(R (R Z6550 u34 34) u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3764,(R (R Z7577 u64 64) u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4264,(R Z7802 u64 64),(R u65 Z125 65)⟩,⟨Z1187,Z5313,Z1187,Z1187⟩,⟨(R (R Z2158 u34 34) u46 46),Z5802,(R (R Z2158 u34 34) u46 46),(R (R Z2158 u34 34) u46 46)⟩,⟨Z3018,(R (R (R Z6819 u34 34) u88 88) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),Z4415,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,Z5419,Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R (R Z6130 u34 34) u98 98),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,Z7148,Z3263,Z3263⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4550,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1566 29),Z5526,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),Z6392,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3585,Z7362,Z3585,Z3585⟩⟩,⟨⟨(R u28 Z997 28),Z5083,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R Z1870 u98 98),Z5652,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2781 u120 120),Z6586,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3850,(R Z7653 u88 88),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4307,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1222 u8 8),Z5333,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2205,Z5966,Z2205,Z2205⟩,⟨Z3043,Z6856,Z3043,Z3043⟩⟩,⟨⟨Z503,Z4449,Z503,Z503⟩,⟨(R u29 Z1474 29),Z5442,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),Z6171,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3323,(R Z7229 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z883,Z4587,Z883,Z883⟩,⟨(R (R Z1654 u88 88) u92 92),Z5550,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2577 49),Z6434,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3675,(R Z7489 u88 88),Z3675,Z3675⟩⟩,⟨⟨Z1031,Z5104,Z1031,Z1031⟩,⟨Z1966,Z5679,Z1966,Z1966⟩,⟨(R (R Z2837 u103 103) u120 120),Z6632,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z3882,(R Z7674 u88 88),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3946,(R (R Z7684 u64 64) u88 88),(R u1 Z14 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5110,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1975 u98 98),Z5693,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u56 Z2844 56),Z6646,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z247,Z4316,Z247,Z247⟩,⟨(R u93 Z1287 93),Z5340,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2215 u47 47),(R Z5982 u88 88),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3081 124),(R Z6873 u64 64),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4463,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1485 93),Z5448,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),Z6184,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3335,(R Z7235 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z920,Z4600,Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5567,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),(R Z6446 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3684,(R (R (R Z7502 u34 34) u88 88) u98 98),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4146,(R (R (R Z7747 u34 34) u64 64) u98 98),(R u65 Z34 65)⟩,⟨Z1111,Z5137,Z1111,Z1111⟩,⟨(R u39 Z2035 39),Z5724,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2921 113),(R (R Z6738 u34 34) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4350,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1352,Z5362,Z1352,Z1352⟩,⟨Z2242,(R Z6026 u64 64),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7052 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4495,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1501 29),Z5472,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2476 80),(R Z6246 u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3456,(R Z7289 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z957,Z4668,Z957,Z957⟩,⟨Z1823,Z5598,Z1823,Z1823⟩,⟨(R Z2652 u60 60),(R Z6488 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3737,Z7553,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4172,Z7772,(R u1 Z92 1)⟩,⟨Z1154,Z5163,Z1154,Z1154⟩,⟨(R u109 Z2115 109),Z5773,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2984 124),Z6793,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u72 Z383 72),Z4381,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1400,Z5385,Z1400,Z1400⟩,⟨(R u124 Z2276 124),Z6084,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3211,(R Z7106 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4527,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1533 93),Z5511,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),(R Z6354 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3505,(R Z7336 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z985,Z4731,Z985,Z985⟩,⟨Z1853,Z5623,Z1853,Z1853⟩,⟨(R u56 Z2749 56),(R (R Z6560 u34 34) u98 98),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3793,Z7605,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4276,Z7813,(R u65 Z130 65)⟩,⟨(R Z1198 u88 88),Z5318,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2184 u98 98),Z5816,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u124 Z3028 124),(R (R Z6828 u64 64) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z455,Z4422,Z455,Z455⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5426,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2321 109),Z6140,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3297 124),(R Z7176 u88 88),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u80 Z819 80),Z4563,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1581 93),Z5533,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),(R (R Z6410 u34 34) u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3613,Z7373,Z3613,Z3613⟩⟩,⟨⟨Z1002,Z5090,Z1002,Z1002⟩,⟨(R u109 Z1917 109),Z5658,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,Z6602,Z2787,Z2787⟩,⟨Z3866,(R Z7660 u88 88),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4130,(R (R Z7735 u34 34) u98 98),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z5117,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1987 39),Z5701,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2852 56),Z6658,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z270 u8 8),Z4329,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1304,Z5345,Z1304,Z1304⟩,⟨Z2224,Z5994,Z2224,Z2224⟩,⟨(R u124 Z3089 124),Z6954,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4468,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1489 93),Z5454,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6198,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3351,(R (R Z7251 u34 34) u98 98),Z3351,Z3351⟩⟩,⟨⟨Z924,Z4614,Z924,Z924⟩,⟨(R u39 Z1770 39),Z5575,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2603 113),(R Z6460 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3706,(R Z7507 u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4151,(R (R Z7751 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z1127,Z5142,Z1127,Z1127⟩,⟨(R u56 Z2042 56),Z5737,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2939 113),Z6756,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z293,Z4363,Z293,Z293⟩,⟨(R Z1356 u92 92),Z5367,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2247,Z6038,Z2247,Z2247⟩,⟨Z3158,Z7060,Z3158,Z3158⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4508,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1505 29),Z5488,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2480 80),Z6262,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3463,(R Z7308 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z967,Z4676,Z967,Z967⟩,⟨Z1827,Z5603,Z1827,Z1827⟩,⟨(R u124 Z2669 124),(R (R Z6536 u34 34) u98 98),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3756,(R Z7566 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4186,Z7780,(R u1 Z102 1)⟩,⟨Z1165,Z5177,Z1165,Z1165⟩,⟨(R u109 Z2128 109),Z5781,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2988 124),Z6801,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4386,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1405,Z5403,Z1405,Z1405⟩,⟨(R u124 Z2285 124),Z6102,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3237 u47 47),(R (R Z7128 u34 34) u98 98),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u80 Z708 80),Z4532,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1553,Z5516,Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6366,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3531,(R Z7341 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z990,Z5075,Z990,Z990⟩,⟨Z1863,Z5636,Z1863,Z1863⟩,⟨Z2768,(R (R (R Z6567 u34 34) u64 64) u98 98),Z2768,Z2768⟩,⟨Z3826,(R Z7629 u64 64),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4290,(R Z7829 u64 64),(R u12 Z161 12)⟩,⟨(R u56 Z1205 56),Z5325,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2188 u98 98),Z5846,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u124 Z3032 124),(R (R Z6842 u34 34) u98 98),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u12 Z472 12),Z4432,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5432,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2325 109),Z6154,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3306,Z7183,Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4569,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1594 93),Z5540,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),Z6418,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3619,Z7378,Z3619,Z3619⟩⟩,⟨⟨(R u28 Z1006 28),Z5095,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1940,Z5667,Z1940,Z1940⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6612,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,⟨Z3875,(R Z7664 u88 88),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4135,(R (R Z7739 u34 34) u98 98),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),Z5125,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u39 Z1998 39) u47 47),Z5711,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6668,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z281,Z4334,Z281,Z281⟩,⟨Z1316,Z5351,Z1316,Z1316⟩,⟨Z2232,Z6002,Z2232,Z2232⟩,⟨(R u124 Z3099 124),(R (R Z6981 u64 64) u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u15 Z525 15),Z4474,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1493 93),Z5459,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z6218,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3372,Z7267,Z3372,Z3372⟩⟩,⟨⟨Z929,Z4619,Z929,Z929⟩,⟨Z1800,Z5586,Z1800,Z1800⟩,⟨(R u113 Z2613 113),(R Z6468 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3712,(R (R Z7523 u34 34) u98 98),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4156,(R (R Z7755 u34 34) u98 98),(R u65 Z64 65)⟩,⟨Z1141,Z5150,Z1141,Z1141⟩,⟨(R u72 Z2069 72),Z5745,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2968 u60 60),Z6765,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4368,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1360,Z5373,Z1360,Z1360⟩,⟨(R u12 Z2255 12),(R Z6054 u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7083 u88 88),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4513,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1509 29),Z5494,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2493 49),Z6272,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3488,Z7318,Z3488,Z3488⟩⟩,⟨⟨Z971,Z4691,Z971,Z971⟩,⟨Z1837,Z5610,Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R (R Z6544 u34 34) u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3761,(R Z7573 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4258,Z7798,(R u65 Z116 65)⟩,⟨Z1172,Z5185,Z1172,Z1172⟩,⟨Z2146,Z5797,Z2146,Z2146⟩,⟨Z2992,Z6812,Z2992,Z2992⟩⟩,⟨⟨Z406,Z4399,Z406,Z406⟩,⟨(R Z1409 u92 92),Z5411,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2313 109),Z6120,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3259,(R (R Z7132 u34 34) u98 98),Z3259,Z3259⟩⟩,⟨⟨Z722,Z4546,Z722,Z722⟩,⟨(R u29 Z1557 29),Z5522,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),Z6380,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3542,(R (R Z7355 u34 34) u98 98),Z3542,Z3542⟩⟩,⟨⟨(R u28 Z994 28),Z5079,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R Z1867 u98 98),Z5642,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2778,Z6574,Z2778,Z2778⟩,⟨Z3842,(R (R (R Z7646 u34 34) u88 88) u98 98),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4295,(R Z7839 u64 64),(R u72 Z179 72)⟩,⟨(R u56 Z1214 56),Z5329,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2198,Z5862,Z2198,Z2198⟩,⟨Z3037,(R (R (R Z6847 u34 34) u64 64) u98 98),Z3037,Z3037⟩⟩,⟨⟨Z492,Z4446,Z492,Z492⟩,⟨(R u29 Z1470 29),Z5437,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),Z6164,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3318,Z7210,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4582,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5545,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z6426,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3656,(R Z7387 u64 64),Z3656,Z3656⟩⟩,⟨⟨Z1018,Z5101,Z1018,Z1018⟩,⟨(R (R Z1949 u34 34) u46 46),Z5674,(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6626 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z3879,(R Z7671 u88 88),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4140,(R (R Z7743 u34 34) u98 98),(R u65 Z29 65)⟩,⟨Z1098,Z5129,Z1098,Z1098⟩,⟨Z2030,Z5718,Z2030,Z2030⟩,⟨(R (R u56 Z2866 56) u64 64),Z6690,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u72 Z285 72),Z4344,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1327,Z5356,Z1327,Z1327⟩,⟨Z2238,Z6014,Z2238,Z2238⟩,⟨(R u124 (R Z3103 u92 92) 124),Z7011,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4487,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1497 93),Z5466,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2470 80),(R Z6232 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3451,(R Z7277 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z933,Z4654,Z933,Z933⟩,⟨(R Z1814 u103 103),Z5592,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2617 113),(R Z6478 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3719,Z7533,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4167,(R (R (R Z7762 u34 34) u64 64) u98 98),(R Z87 u98 98)⟩,⟨(R Z1145 u88 88),Z5156,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2083,Z5759,Z2083,Z2083⟩,⟨(R u124 Z2976 124),Z6772,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4376,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u28 Z1370 28),Z5380,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2270,Z6066,Z2270,Z2270⟩,⟨Z3206,Z7093,Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4518,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),Z5502,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2504 49),Z6288,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3498,Z7328,Z3498,Z3498⟩⟩,⟨⟨Z981,Z4704,Z981,Z981⟩,⟨Z1849,Z5616,Z1849,Z1849⟩,⟨Z2731,(R (R Z6552 u34 34) u98 98),Z2731,Z2731⟩,⟨Z3765,(R (R Z7588 u34 34) u98 98),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4265,Z7803,(R u65 Z126 65)⟩,⟨Z1193,Z5314,Z1193,Z1193⟩,⟨(R Z2159 u46 46),Z5805,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3020 u60 60),(R Z6821 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4416,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1414 28),Z5420,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2317 109),(R (R Z6132 u34 34) u98 98),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3291 124),Z7154,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4551,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5527,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2520 113),Z6396,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3589,Z7363,Z3589,Z3589⟩⟩,⟨⟨(R u28 Z998 28),Z5086,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1871,Z5653,Z1871,Z1871⟩,⟨(R Z2782 u120 120),Z6588,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3854,(R Z7654 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4308,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,Z5334,Z1254,Z1254⟩,⟨Z2209,Z5974,Z2209,Z2209⟩,⟨Z3044,Z6858,Z3044,Z3044⟩⟩,⟨⟨Z504,Z4450,Z504,Z504⟩,⟨(R u29 Z1476 29),Z5443,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2361 109),Z6172,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3325,(R Z7230 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z894,Z4588,Z894,Z894⟩,⟨Z1659,Z5553,Z1659,Z1659⟩,⟨(R u49 Z2578 49),Z6436,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3677,Z7492,Z3677,Z3677⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5105,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1971 u98 98),Z5687,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6636,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z3884,(R (R Z7677 u64 64) u88 88),Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35547 ok35547)
