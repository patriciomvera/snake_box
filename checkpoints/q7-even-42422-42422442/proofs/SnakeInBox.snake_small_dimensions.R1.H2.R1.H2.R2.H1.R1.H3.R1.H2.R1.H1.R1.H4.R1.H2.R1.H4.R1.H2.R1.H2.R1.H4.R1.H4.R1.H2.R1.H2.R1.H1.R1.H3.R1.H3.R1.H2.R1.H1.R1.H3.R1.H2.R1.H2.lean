import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s35467 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 7674728322658879438870) (lf 57349)) (node (lf 1302683) (lf 1008922875703066708) (lf 1302683) (lf 1302683)) (node (lf 127008023060679) (lf 9371954882630858309662) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 12349300792) (lf 7986864231) (lf 7986864231))) (node (node (lf 7305658333200028598407) (lf 3244399) (lf 130857453863016) (lf 7305658333200028598407)) (node (lf 127555698213028) (lf 8264961079325340647440) (lf 127555698213028) (lf 127555698213028)) (node (lf 121509793800333) (lf 1080980470479093806) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584176538450182190) (lf 129752774836272) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7527046286980976582788) (lf 878301993096364056) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3288719405) (lf 7896107267041817853976) (lf 3288719405) (lf 3288719405)) (node (lf 135804116164807) (lf 139652339056726) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 1130534364192292972) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670547) (lf 131954482970668) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564851) (lf 8265060165114212745244) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 1130494775464869902) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 17181016076) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3293511) (lf 11140464678) (lf 1204363)) (node (lf 10551960982613777399822) (lf 5829855753602429288464) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874249) (lf 109962706092076) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 16375832692) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268778629) (lf 3375485) (lf 828752495148138532) (lf 10268778629)) (node (lf 59926672416811) (lf 1080980468465827856) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724066449) (lf 117659958689846) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192107217) (lf 1130534360702631992) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 783705509597364358) (lf 734173611149213724) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3825508373) (lf 9371900836136794882072) (lf 3825508373) (lf 3825508373)) (node (lf 1843413) (lf 698140414741495816) (lf 1843413) (lf 1843413)) (node (lf 17248985273) (lf 7674521149379438624776) (lf 17248985273) (lf 17248985273))) (node (node (lf 30238650327059) (lf 131953073610798) (lf 30238650327059) (lf 30238650327059)) (node (lf 516127) (lf 9371954881531346681884) (lf 516127) (lf 516127)) (node (lf 942183) (lf 1130538755930636302) (lf 942183) (lf 942183)) (node (lf 3326231) (lf 127552879132686) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 16375513136) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 8264843985735028801552) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638012101) (lf 1080980470344876076) (lf 15638012101) (lf 15638012101)) (node (lf 1908937) (lf 1098968479434702884) (lf 1908937) (lf 1908937))) (node (node (lf 15944059559947) (lf 734172510832263184) (lf 891820483057057840) (lf 15944059559947)) (node (lf 846771849111306380) (lf 7379409281792660979736) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309199059) (lf 7896125307828606435400) (lf 16309199059) (lf 16309199059)) (node (lf 16443662515) (lf 1107993270875504708) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389073414974177288) (lf 1144021518205829148) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730989123407855638) (lf 1080950782456741916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 698139315498287116) (lf 1810587) (lf 1810587)) (node (lf 1720444884563640382) (lf 7674674271766769500168) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 100615985488007) (lf 13422362659) (lf 100615985488007) (lf 100615985488007)) (node (lf 175926021652528) (lf 1080959578684112926) (lf 175926021652528) (lf 175926021652528)) (node (lf 1925315) (lf 1044920335634071572) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 101165002326036) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543626759) (lf 3539297) (lf 134153572876356) (lf 1543626759)) (node (lf 15503646887) (lf 7527046280379342618640) (lf 15503646887) (lf 15503646887)) (node (lf 59928551661581) (lf 7822320302841473335342) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 1130534359494672422) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112711552835723) (lf 963849490866397200) (lf 1153035866970128452) (lf 112711552835723)) (node (lf 91276186993368266130636814) (lf 7379481339386699038744) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14295802005) (lf 16107798604) (lf 14295802005) (lf 14295802005)) (node (lf 69826975162423) (lf 140750777180230) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12013707411) (lf 1144003926154002462) (lf 12013707411) (lf 12013707411)) (node (lf 3825655833) (lf 8264925057125391384604) (lf 3825655833) (lf 3825655833)) (node (lf 14832738461) (lf 1044920335097200652) (lf 14832738461) (lf 14832738461)) (node (lf 141304291786976) (lf 1153056753664835592) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 1261038683667218440) (lf 131955086876748) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 97926681079912863791333380) (lf 7896125284738862252062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 891797948437413910) (lf 15906709733) (lf 15906709733)) (node (lf 3211569) (lf 1153035863748902932) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 1153049058022850582) (lf 286739)) (node (lf 1279038238836817932) (lf 131955624009812) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8486466154191170060422) (lf 95669054717996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 16845930564) (lf 7986798631) (lf 7986798631))) (node (node (lf 79791760533807327459983364) (lf 3342703) (lf 135255768875116) (lf 79791760533807327459983364)) (node (lf 127555698196616) (lf 7822320286348798918672) (lf 127555698196616) (lf 127555698196616)) (node (lf 8707800064226900869260) (lf 1080987067548958766) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735783) (lf 138005084799024) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 25840603766799) (lf 10939990040) (lf 25840603766799) (lf 25840603766799)) (node (lf 1369121227842879504) (lf 7822338305145354944536) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 135804116066455) (lf 8265105231896812109908) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310192311) (lf 1130538762373087342) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117108525670533) (lf 900827139535339566) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466539) (lf 117658213859356) (lf 1466539) (lf 1466539)) (node (lf 23623114832) (lf 1130511268139532302) (lf 23623114832) (lf 23623114832)) (node (lf 3162383) (lf 8707691942095406694412) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3195211) (lf 114360350015526) (lf 1597587)) (node (lf 999903581552459926) (lf 83572547584016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490512069) (lf 7822338316140471222316) (lf 13490512069) (lf 13490512069)) (node (lf 1621353597059760200) (lf 2097179) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13490069641) (lf 3473789) (lf 7305739405685070168100) (lf 13490069641)) (node (lf 59926672416805) (lf 1144046256412147728) (lf 59926672416805) (lf 59926672416805)) (node (lf 132506252353737) (lf 7896161326730020814902) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 140749837656120) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1187857) (lf 878297595318222876) (lf 1187857) (lf 1187857)) (node (lf 1387139474911428628) (lf 1080987066072563736) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1843401) (lf 747682759421771784) (lf 1843401) (lf 1843401)) (node (lf 17248886969) (lf 101164197019656) (lf 17248886969) (lf 17248886969))) (node (node (lf 84023517546408279848181778) (lf 1144021519413788718) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 8523341879) (lf 94568603549726) (lf 8523341879) (lf 8523341879)) (node (lf 942115) (lf 9932333076) (lf 942115) (lf 942115)) (node (lf 3375389) (lf 6125057700878335901710) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 108863999754296) (lf 13221568645)) (node (lf 125905692565637) (lf 6420178585559972954128) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035209) (lf 1080987067414741036) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 137999849750566) (lf 16040960235) (lf 16040960235))) (node (node (lf 24740957921293) (lf 774698305241579536) (lf 7305793459875714990136) (lf 24740957921293)) (node (lf 1062952877763625100) (lf 8264852997332330070040) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309182611) (lf 117661166649416) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 936857584546742342) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697059469) (lf 900806791725080606) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669479) (lf 7379472334386467536924) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 10403020812) (lf 1826971) (lf 1826971)) (node (lf 141304358953199) (lf 8560172030501967134728) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6715326495144419672198) (lf 963880277192015939) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 21475295280) (lf 100066161770526) (lf 21475295280) (lf 21475295280)) (node (lf 8929278100447367282850) (lf 1098963531162615828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 127553281785876) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 127556637229126) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 1080958478232944656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124496039062568972) (lf 7822338317239982850094) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057823917) (lf 1130538757541249062) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95118293082253) (lf 131954482741264) (lf 1153056757691367492) (lf 95118293082253)) (node (lf 91277957943850287122137102) (lf 8264925054926368129048) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65426781003799) (lf 9371900864724097204300) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798732086116386390070) (lf 1130534362313244752) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7748434236364146507923) (lf 819749701120606252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639129) (lf 100066027552796) (lf 12416639129) (lf 12416639129)) (node (lf 8523620447) (lf 1098963530625744908) (lf 8523620447) (lf 8523620447)) (node (lf 3219847) (lf 90169349013516) (lf 3219847) (lf 3219847))) (node (node (lf 10268893333) (lf 14362001475) (lf 10268893333) (lf 10268893333)) (node (lf 125907840344261) (lf 116558836432926) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 1130531059885998102) (lf 16443613413) (lf 16443613413)) (node (lf 3391797) (lf 101165136543766) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 107763145932836) (lf 1138821)) (node (lf 846763051944411276) (lf 1008923977362178134) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729259987013) (lf 1080959579623637036) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 13959913552) (lf 15638257863) (lf 15638257863))) (node (node (lf 9740205143287027277828) (lf 3228023) (lf 135256305746036) (lf 9740205143287027277828)) (node (lf 11745468587) (lf 8265060158517142978576) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 1080973873946099766) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 1130511270958104632) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96216999387275) (lf 963859940656201752) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282388627) (lf 116558433779736) (lf 12282388627) (lf 12282388627)) (node (lf 1761493) (lf 9371954912317672259668) (lf 1761493) (lf 1761493)) (node (lf 2023669) (lf 81372987424776) (lf 2023669) (lf 2023669))) (node (node (lf 954846693886673028) (lf 11678277678) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2056363) (lf 7896161312436369653788) (lf 2056363) (lf 2056363)) (node (lf 15101305041) (lf 1130517865209397262) (lf 15101305041) (lf 15101305041)) (node (lf 3408145) (lf 6051207674188580175886) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 17181229094) (lf 1409359877)) (node (lf 319523) (lf 9371630615761105649680) (lf 319523) (lf 319523)) (node (lf 128107132035271) (lf 9371864818334892130348) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145191) (lf 90170355744804) (lf 16175145191) (lf 16175145191))) (node (node (lf 2885804043) (lf 3383707) (lf 8560172045895129923620) (lf 2885804043)) (node (lf 11068532859376786292772) (lf 6715317487938654404632) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1008921229187940496) (lf 8265105215404137693238) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1085498367919587536) (lf 1044942876092203076) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 26939175854089) (lf 10469531676) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 6420178592157042720796) (lf 1499191) (lf 1499191)) (node (lf 778323) (lf 936833943771676680) (lf 778323) (lf 778323)) (node (lf 2089211) (lf 127552476479496) (lf 2089211) (lf 2089211))) (node (node (lf 87421443301511) (lf 954863182198366262) (lf 87421443301511) (lf 87421443301511)) (node (lf 12819292335) (lf 1080958479172468766) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 1130494775867523092) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 8560027918612425900046) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 134152767569976) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 86871082516496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328511995280900106) (lf 7527091332868290822190) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 9224444023324234301610) (lf 891803996086911014) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 819744752043212816) (lf 8560226100085774745656) (lf 42334217805837)) (node (lf 61026184060971) (lf 7379472332187444281368) (lf 61026184060971) (lf 61026184060971)) (node (lf 1531287650685304900) (lf 7896161336625625464904) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 958565) (lf 1062958374113345606) (lf 958565) (lf 958565))) (node (node (lf 936828446616682632) (lf 13087522846) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925158) (lf 1080958479038251036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 828747552983023628) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106302) (lf 8560181037701221892104) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7896026205551489900678) (lf 13691805772) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 614467) (lf 9371765731446508404766) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 16845553686) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 17181081620) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3260777) (lf 135253218738246) (lf 11208302727)) (node (lf 12416508041) (lf 7527055287578597376016) (lf 12416508041) (lf 12416508041)) (node (lf 112713566560397) (lf 9371864819434403758126) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218402152620) (lf 107762541953072) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 112710479093893) (lf 734173610880778264) (lf 1153049061244076102) (lf 112710479093893)) (node (lf 131404458746023) (lf 7527091320773662916632) (lf 131404458746023) (lf 131404458746023)) (node (lf 12618104422856248672278) (lf 9371954907919625748556) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114783987) (lf 1062977065811017832) (lf 17114783987) (lf 17114783987))) (node (node (lf 1946361877) (lf 918828892922937388) (lf 1946361877) (lf 1946361877)) (node (lf 516123) (lf 9371765730346996776988) (lf 516123) (lf 516123)) (node (lf 8523603999) (lf 140747891376140) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 107761535320076) (lf 3416479) (lf 3416479))) (node (node (lf 12416393365) (lf 15033983072) (lf 12416393365) (lf 12416393365)) (node (lf 7822338331541218279556) (lf 139648580960286) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1130537656955863062) (lf 16443547813) (lf 16443547813)) (node (lf 3408183) (lf 127553416003606) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 129753378816036) (lf 1138823)) (node (lf 8117414155484147122316) (lf 131956429054048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259986953) (lf 7896026213243641315372) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 15838961772) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490004103) (lf 3342711) (lf 7305658340891777351716) (lf 13490004103)) (node (lf 15772016811) (lf 117657408552976) (lf 15772016811) (lf 15772016811)) (node (lf 53331750363153) (lf 8265060179407863906358) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144046262788341934) (lf 1130517868027969592) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 96217938911371) (lf 131952335323160) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825623077) (lf 139648178307096) (lf 3825623077) (lf 3825623077)) (node (lf 1761481) (lf 1144046261780856928) (lf 1761481) (lf 1761481)) (node (lf 2023657) (lf 8559955857719852957704) (lf 2023657) (lf 2023657))) (node (node (lf 17044108140563) (lf 963865983540813870) (lf 17044108140563) (lf 17044108140563)) (node (lf 12684984476) (lf 8265105201110486532124) (lf 12684984476) (lf 12684984476)) (node (lf 1153045214564942032) (lf 1071941932995690510) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211543) (lf 101164599672846) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 13959299120) (lf 2483134469)) (node (lf 1368227) (lf 6715317483540607893520) (lf 1368227) (lf 1368227)) (node (lf 128106595147913) (lf 16107536428) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908965) (lf 1130512369127571492) (lf 1908965) (lf 1908965))) (node (node (lf 11476787339) (lf 3539327) (lf 1044936275599491120) (lf 11476787339)) (node (lf 103915460010125) (lf 8264843990133075312664) (lf 103915460010125) (lf 103915460010125)) (node (lf 8855446076609772716176) (lf 9371954895824997842998) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1990771) (lf 1071964473856475204) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 1008895937198424092) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258007) (lf 86871887822876) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827037) (lf 1107970729612066824) (lf 1827037) (lf 1827037)) (node (lf 3113076) (lf 891787497708060680) (lf 3113076) (lf 3113076))) (node (node (lf 118209782161559) (lf 131953610481718) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325167) (lf 95668115193886) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 891797948303196180) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 7674521155976508391444) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 114362363281476) (lf 1006706695)) (node (lf 12282355879) (lf 9371657637358869921808) (lf 12282355879) (lf 12282355879)) (node (lf 1679437) (lf 8264961095818015064110) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1044926383417786406) (lf 7315693645) (lf 7315693645))) (node (node (lf 95117487743115) (lf 9664225296) (lf 9076689904751377694788) (lf 95117487743115)) (node (lf 25841409253391) (lf 7895981166252251250712) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295916693) (lf 1080981571735568456) (lf 14295916693) (lf 14295916693)) (node (lf 134706416615636) (lf 1098987171132375110) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 114358941221000) (lf 963877533244899358) (lf 114358941221000) (lf 114358941221000)) (node (lf 9076653868811560468630) (lf 7527055294175667142684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 891797947766325260) (lf 15101305037) (lf 15101305037)) (node (lf 17249067249) (lf 9076734907762302648328) (lf 17249067249) (lf 17249067249))) (node (node (lf 31337759301653) (lf 954875284275494988) (lf 31337759301653) (lf 31337759301653)) (node (lf 1663171) (lf 7896107270340352737310) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 137998776008726) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 7674728321559367811092) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 134154378182736) (lf 13355835527)) (node (lf 15637880997) (lf 1080959577744588816) (lf 15637880997) (lf 15637880997)) (node (lf 114912724033677) (lf 16107552814) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994217999302828) (lf 114359611818032) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7526974222789667537028) (lf 783715955561054232) (lf 1153051262549065832) (lf 7526974222789667537028)) (node (lf 1071952929991475342) (lf 1080963976328036376) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14967038103) (lf 16107864148) (lf 14967038103) (lf 14967038103)) (node (lf 17114783959) (lf 1099005862830047336) (lf 17114783959) (lf 17114783959))) (node (node (lf 1946329093) (lf 13087637548) (lf 1946329093) (lf 1946329093)) (node (lf 1548467) (lf 8265042150715703230492) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 10403037198) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 129751768203276) (lf 3178761) (lf 3178761))) (node (node (lf 237595) (lf 17046683715) (lf 237595) (lf 237595)) (node (lf 1630279) (lf 8265105202209998159902) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 11141341222) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 8560027923010472411158) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 8560172038198548529174) (lf 90117)) (node (lf 1269907) (lf 1008922871206674499) (lf 1269907) (lf 1269907)) (node (lf 1035945575462789314) (lf 1144046257351671838) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 16845832248) (lf 7449927751) (lf 7449927751))) (node (node (lf 1122313) (lf 3260783) (lf 135255500439656) (lf 1122313)) (node (lf 127554490237064) (lf 9371765723749927010320) (lf 127554490237064) (lf 127554490237064)) (node (lf 130305886822541) (lf 9371900848231422787630) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648378493627318318) (lf 138004547862576) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1171471) (lf 918823944382414872) (lf 1171471) (lf 1171471)) (node (lf 26941189365777) (lf 1080973871932833816) (lf 26941189365777) (lf 26941189365777)) (node (lf 135804116164759) (lf 16107962464) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310421719) (lf 1130537662727225452) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 86321931657349) (lf 1144008874291871788) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564843) (lf 1080976071224557596) (lf 1564843) (lf 1564843)) (node (lf 193520556818512) (lf 85221681004558) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178765) (lf 6789140486433576091660) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3342663) (lf 101166210285606) (lf 1335435)) (node (lf 105014031999119) (lf 6346364587667236257808) (lf 105014031999119) (lf 105014031999119)) (node (lf 12101424440460528091144) (lf 7822320301741961707564) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1908841) (lf 16846323828) (lf 1908841) (lf 1908841))) (node (node (lf 13490004101) (lf 3391869) (lf 891802890870849572) (lf 13490004101)) (node (lf 59926403964965) (lf 9371900831738748370960) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353741) (lf 123157516910646) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363561) (lf 1098979474550980664) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 783713206245908618) (lf 774708756574732316) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7852204069) (lf 8265105198911463276568) (lf 7852204069) (lf 7852204069)) (node (lf 1745097) (lf 10402988040) (lf 1745097) (lf 1745097)) (node (lf 2007273) (lf 8559964864919107715080) (lf 2007273) (lf 2007273))) (node (node (lf 47830836371475) (lf 131953072824366) (lf 47830836371475) (lf 47830836371475)) (node (lf 1040447) (lf 1144046257217454108) (lf 1040447) (lf 1040447)) (node (lf 843843) (lf 140747018035214) (lf 843843) (lf 843843)) (node (lf 3408153) (lf 130851414065166) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 16509747248) (lf 9463472261)) (node (lf 11611185285) (lf 1080949682139791376) (lf 11611185285) (lf 11611185285)) (node (lf 13490495625) (lf 9371900847131911159852) (lf 13490495625) (lf 13490495625)) (node (lf 7449976939) (lf 1107975678689460260) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740957888523) (lf 878287698908119056) (lf 1044942872669356080) (lf 24740957888523)) (node (lf 1062952877763674276) (lf 7526983234382605828120) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14295916691) (lf 1080976074177347656) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 1130538759554515012) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389090457605750796) (lf 774708756708950046) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101717107957911) (lf 9371657643955939688476) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 1130484879725854732) (lf 1827027) (lf 1827027)) (node (lf 1720444884563509310) (lf 8560117987306438590472) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118208171532423) (lf 13423108168) (lf 118208171532423) (lf 118208171532423)) (node (lf 21475344440) (lf 9371729702649489375262) (lf 21475344440) (lf 21475344440)) (node (lf 1925283) (lf 1130533258775068692) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 107762072190996) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 135253084520516) (lf 2617368583)) (node (lf 15503515783) (lf 94567664025616) (lf 15503515783) (lf 15503515783)) (node (lf 12249124497688531386436) (lf 7896107279136445759534) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507057873069) (lf 1098969578946330662) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 86321394720901) (lf 1008913528579162128) (lf 9076843027138708570180) (lf 86321394720901)) (node (lf 91277957943850287122169894) (lf 7527055291976643887128) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704470204565) (lf 139651667968076) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975031351) (lf 140754334302278) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161191059) (lf 1144021518340046878) (lf 14161191059) (lf 14161191059)) (node (lf 466969) (lf 1080959578549895196) (lf 466969) (lf 466969)) (node (lf 1008927826794610844) (lf 1062934733606715404) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3162371) (lf 78074720927756) (lf 3162371) (lf 3162371))) (node (node (lf 1261038683667202056) (lf 1144026468625399884) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 97926681115941660810297348) (lf 8265060166213724373022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1130512368188047382) (lf 16443580645) (lf 16443580645)) (node (lf 3244337) (lf 9076897043945958047764) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 91270471270436) (lf 548883)) (node (lf 156132597514260) (lf 1144030864524427348) (lf 156132597514260) (lf 156132597514260)) (node (lf 1035945575395639430) (lf 7822203208151649861676) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 13288128539) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205138888510980100) (lf 3482023) (lf 17181802604) (lf 9740205138888510980100)) (node (lf 1400875) (lf 1080973871395962896) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 9371954891426951331886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058031) (lf 135250333057072) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81604190059559036492267526) (lf 10201096216) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1466419) (lf 7896125281440327368728) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1080981572540874836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372058511608756486326) (lf 1130538762775740532) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 702645114753925252) (lf 918829992434565166) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1466523) (lf 123155772080156) (lf 1466523) (lf 1466523)) (node (lf 15101321425) (lf 891797947900542990) (lf 15101321425) (lf 15101321425)) (node (lf 3244303) (lf 81373390077966) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 127554489745446) (lf 7158066364012550996100)) (node (lf 999903581552459918) (lf 7822104113566684741648) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 128106595147973) (lf 7896125292435443646508) (lf 128106595147973) (lf 128106595147973)) (node (lf 197919140266056) (lf 2097307) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 13490135177) (lf 3506557) (lf 8560118002699601379364) (lf 13490135177)) (node (lf 59926672416781) (lf 5829873772398985314328) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085524113) (lf 8265096208204882935862) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419347153) (lf 891820488761327684) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9346855575561) (lf 819744752848519196) (lf 9346855575561) (lf 9346855575561)) (node (lf 1387172460663029796) (lf 9371954879332323426328) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1843353) (lf 85221278351368) (lf 1843353) (lf 1843353)) (node (lf 2105529) (lf 107761266884616) (lf 2105529) (lf 2105529))) (node (node (lf 84023517546404981246148614) (lf 900827140072210486) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228243487) (lf 7822194193255813709854) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 10403086356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 6789140487533087719438) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 114361557975096) (lf 10000375941)) (node (lf 1026915284114751620) (lf 6715326490739862650896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638012041) (lf 9371954890327439704108) (lf 15638012041) (lf 15638012041)) (node (lf 15906726091) (lf 1130504672680280102) (lf 15906726091) (lf 15906726091))) (node (node (lf 42333143965709) (lf 878296495001272336) (lf 7674728341350577111096) (lf 42333143965709)) (node (lf 1433647) (lf 1080950782188306456) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 123158724870216) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 1130517868967493702) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059465) (lf 918823944785068062) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968418967) (lf 7527046286976412385308) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 738675560435449868) (lf 1728715) (lf 1728715)) (node (lf 141304358887647) (lf 9076680864566774104072) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 7895918115861830975622) (lf 131954818703432) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1597507) (lf 7822239229252087496734) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1130537656821645332) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 129752305074196) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 129755660517446) (lf 4765048839)) (node (lf 12416508069) (lf 9371720687753653223440) (lf 12416508069) (lf 12416508069)) (node (lf 114912724082885) (lf 7896125293534955274286) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057627309) (lf 140754334040102) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112710479126669) (lf 1144003925214478352) (lf 8560226107782356140102) (lf 112710479126669)) (node (lf 96218744414351) (lf 1080959578281459736) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426780905495) (lf 8265105227498765598796) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798732086116386258998) (lf 1098992668690514000) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1220629) (lf 900814494413422636) (lf 1220629) (lf 1220629)) (node (lf 1515673) (lf 7822239228152575868956) (lf 1515673) (lf 1515673)) (node (lf 6510338079) (lf 1130537656284774412) (lf 6510338079) (lf 6510338079)) (node (lf 3293443) (lf 91268860657676) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462601) (lf 14362894422) (lf 101715094462601) (lf 101715094462601)) (node (lf 125908377247941) (lf 117658348077086) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1130533258909286422) (lf 15906676933) (lf 15906676933)) (node (lf 3424565) (lf 107762206408726) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 108862657576996) (lf 1204357)) (node (lf 990878240020267148) (lf 131955757334595) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 40136939708425) (lf 9371729710346070769708) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 16846028880) (lf 15638257831) (lf 15638257831))) (node (node (lf 84122371432583) (lf 3252619) (lf 17181868148) (lf 84122371432583)) (node (lf 11611234443) (lf 1080976070419251216) (lf 11611234443) (lf 11611234443)) (node (lf 53331750395977) (lf 112162400469046) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788374758) (lf 891813891691561016) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 87420906365063) (lf 963853888912908312) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308953267) (lf 117657945423896) (lf 16308953267) (lf 16308953267)) (node (lf 14430150809) (lf 1144046260975550548) (lf 14430150809) (lf 14430150809)) (node (lf 16577896633) (lf 7231790284410349322248) (lf 16577896633) (lf 16577896633))) (node (node (lf 954848892909928580) (lf 13087653934) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 2056347) (lf 8265096193911231774748) (lf 2056347) (lf 2056347)) (node (lf 17248821469) (lf 1044920335231418382) (lf 17248821469) (lf 17248821469)) (node (lf 3457297) (lf 90169483231246) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 12348489776) (lf 2483101701)) (node (lf 352291) (lf 5829873768000938803216) (lf 352291) (lf 352291)) (node (lf 114912455614601) (lf 116559775957036) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908967) (lf 828752501791981604) (lf 1908967) (lf 1908967))) (node (node (lf 5033287691) (lf 3408255) (lf 8560181053094384680996) (lf 5033287691)) (node (lf 11068532859376786292748) (lf 7379400274593406222360) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1080978823225868432) (lf 1080981570527608886) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1153054011731837136) (lf 1130531062973005892) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 44531361898505) (lf 13087506460) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772698647) (lf 6715326497336932417564) (lf 31339772698647) (lf 31339772698647)) (node (lf 778315) (lf 1130531058946473992) (lf 778315) (lf 778315)) (node (lf 2056435) (lf 135249057988616) (lf 2056435) (lf 2056435))) (node (node (lf 100615985504407) (lf 954870335600754742) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292319) (lf 9371720695450234617886) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 1130504671472320532) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 9002749776382260445198) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 135252279214136) (lf 13221666949)) (node (lf 10847144912193109418018) (lf 7822131135164449013776) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15772262603) (lf 100067235512366) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1130512369261789222) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 900809545336029200) (lf 1153035866164822072) (lf 80999653353768227677749252)) (node (lf 26941189316623) (lf 7527046284777389129752) (lf 26941189316623) (lf 26941189316623)) (node (lf 1531270608053633044) (lf 8265096218100487585864) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 958549) (lf 1130533262130511942) (lf 958549) (lf 958549))) (node (node (lf 936828446616682632) (lf 954852741804097566) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925142) (lf 9371720694350722990108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 1130504670935449612) (lf 1663131) (lf 1663131)) (node (lf 9445881521099733975230) (lf 9076689871766028861448) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7896026205551422750854) (lf 954875276826345507) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 680003) (lf 7527172388865490616350) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 738675561106538518) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 9002758786880050085908) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 17181491270) (lf 13355786375)) (node (lf 15637880999) (lf 95667175669776) (lf 15637880999) (lf 15637880999)) (node (lf 130305886871693) (lf 116559910174766) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855504637150434525356) (lf 138001863180336) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552835717) (lf 711652308504789016) (lf 1153056757825585222) (lf 112711552835717)) (node (lf 131403384938639) (lf 100065759117336) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134471) (lf 1144046260438679628) (lf 14430134471) (lf 14430134471)) (node (lf 16577880279) (lf 1130533264412213352) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190542357) (lf 918841537910636588) (lf 46731190542357) (lf 46731190542357)) (node (lf 417835) (lf 7527172387765978988572) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 698139315632504846) (lf 15101321431) (lf 15101321431)) (node (lf 3449251) (lf 108861046964236) (lf 3449251) (lf 3449251))) (node (node (lf 12416393353) (lf 1966147) (lf 12416393353) (lf 12416393353)) (node (lf 8412634141899923931268) (lf 8265096195010743402526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 1130538756467507222) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 135249997512726) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 134151425392676) (lf 1204359)) (node (lf 1302559) (lf 139654083887171) (lf 1302559) (lf 1302559)) (node (lf 57729796874309) (lf 8264961094718503436332) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 15973179502) (lf 16577781959) (lf 16577781959))) (node (node (lf 84122371432581) (lf 3449251) (lf 8560036937906308562980) (lf 84122371432581)) (node (lf 8633859947400709554314) (lf 123154966773776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513262256791060552) (lf 1080976072969388086) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1144045712696983726) (lf 1130531062167699512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96217938911367) (lf 131951596429336) (lf 96217938911367) (lf 96217938911367)) (node (lf 3825623061) (lf 7896161310237346398232) (lf 3825623061) (lf 3825623061)) (node (lf 14430052505) (lf 698134917183275016) (lf 14430052505) (lf 14430052505)) (node (lf 2023609) (lf 82472499068936) (lf 2023609) (lf 2023609))) (node (node (lf 30238650343447) (lf 1008901984982138926) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564735) (lf 1080981568782778396) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1130534357884059662) (lf 843877) (lf 843877)) (node (lf 3227927) (lf 107761669537806) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 15570108464) (lf 4630618117)) (node (lf 1400995) (lf 7379400270195359711248) (lf 1400995) (lf 1400995)) (node (lf 14027399365) (lf 139649520484396) (lf 14027399365) (lf 14027399365)) (node (lf 16175145161) (lf 1044925283906158628) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624270987) (lf 139651063988259) (lf 1062950674377408560) (lf 13624270987)) (node (lf 130304812884133) (lf 9371648634557661675544) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728595) (lf 1144046258962284598) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 1130534361507938372) (lf 7986913395) (lf 7986913395))) (node (node (lf 44533509398541) (lf 1008913529384468508) (lf 44533509398541) (lf 44533509398541)) (node (lf 65424633159703) (lf 7822131141761518780444) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 140754333794312) (lf 1810643) (lf 1810643)) (node (lf 3113068) (lf 1044909887320358920) (lf 3113068) (lf 3113068))) (node (node (lf 100615985488019) (lf 1144014371850010678) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325151) (lf 7822203200455068467230) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 1130512368053829652) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 9002686729286012026900) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 127556503011396) (lf 1543577607)) (node (lf 11745419399) (lf 6420241635954756255760) (lf 11745419399) (lf 11745419399)) (node (lf 59928820162629) (lf 1080963977804431406) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693613) (lf 1130531060959739942) (lf 7315693613) (lf 7315693613))) (node (node (lf 112709673787531) (lf 13087408144) (lf 1153030369411907652) (lf 112709673787531)) (node (lf 61026049810471) (lf 8264916047727113371672) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832804037) (lf 116561923440716) (lf 14832804037) (lf 14832804037)) (node (lf 2023543) (lf 1130537660177088582) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1008913529518686238) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 95667980976156) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 1130512367516958732) (lf 15101304989) (lf 15101304989)) (node (lf 17249067233) (lf 1153035862943596552) (lf 17249067233) (lf 17249067233))) (node (node (lf 31337759301641) (lf 963882476215304227) (lf 31337759301641) (lf 31337759301641)) (node (lf 1728707) (lf 9371846796239801221150) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1130504671606538262) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 7674737328758622568468) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 135253889826896) (lf 11208417415)) (node (lf 15637717129) (lf 9371729694952907980816) (lf 15637717129) (lf 15637717129)) (node (lf 121510062301325) (lf 139649654702126) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 138002668585008) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 878297595049787416) (lf 1153052362060709992) (lf 7527046280383705464964)) (node (lf 1071961176664260750) (lf 9371765728147973521432) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577650887) (lf 139652204838996) (lf 16577650887) (lf 16577650887)) (node (lf 17114783927) (lf 1108013062084804712) (lf 17114783927) (lf 17114783927))) (node (node (lf 5704491029) (lf 954857689941966892) (lf 5704491029) (lf 5704491029)) (node (lf 1548459) (lf 9371846795140289593372) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 16845488142) (lf 14967038111) (lf 14967038111)) (node (lf 3211529) (lf 130851279847436) (lf 3211529) (lf 3211529))) (node (node (lf 253979) (lf 17047249022) (lf 253979) (lf 253979)) (node (lf 47833655336967) (lf 1080981568916996126) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986815079) (lf 16845684774) (lf 7986815079) (lf 7986815079)) (node (lf 3506491) (lf 828744798566744086) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90119) (lf 3440961) (lf 8560226081394077073430) (lf 90119)) (node (lf 1269899) (lf 1008922877850550356) (lf 1269899) (lf 1269899)) (node (lf 963880284776317062) (lf 6715398563727063498796) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 13153894427) (lf 7449927719) (lf 7449927719))) (node (node (lf 40133852274697) (lf 3285391) (lf 17181769832) (lf 40133852274697)) (node (lf 1044936279761125512) (lf 7527172381168909221904) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8707854109071898132676) (lf 8265105211006091182126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735787) (lf 130852286480432) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 17043571204107) (lf 918841536568459288) (lf 17043571204107) (lf 17043571204107)) (node (lf 3288719377) (lf 9371846792941266337816) (lf 3288719377) (lf 3288719377)) (node (lf 135804653068487) (lf 139653010145376) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421687) (lf 1130537662861443182) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117108525703317) (lf 1144021519279570988) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564827) (lf 9371864809538799108124) (lf 1564827) (lf 1564827)) (node (lf 23623114846) (lf 1130504671069667342) (lf 23623114846) (lf 23623114846)) (node (lf 3195149) (lf 7674584201973245181964) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3375433) (lf 107763280150566) (lf 1597579)) (node (lf 855771350710796430) (lf 6420151563962208682000) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12101532526851584983048) (lf 7896107278036934131756) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 197919140266084) (lf 16510050422) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 10268844169) (lf 3416479) (lf 1044925280483147812) (lf 10268844169)) (node (lf 59926403964941) (lf 1080987065535692816) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085556881) (lf 16107618358) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074449) (lf 1130537659237564472) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 783713206245908614) (lf 878296495806578716) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7852204053) (lf 1080981568514342936) (lf 7852204053) (lf 7852204053)) (node (lf 14295834777) (lf 16845438984) (lf 14295834777) (lf 14295834777)) (node (lf 2007225) (lf 90169080578056) (lf 2007225) (lf 2007225))) (node (node (lf 47832447049751) (lf 131954482987054) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309039) (lf 6420241643651337650206) (lf 4228309039) (lf 4228309039)) (node (lf 876611) (lf 698140415546802196) (lf 876611) (lf 876611)) (node (lf 3424537) (lf 135249460641806) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 2097200) (lf 10000343173)) (node (lf 15369347237) (lf 9371648630159615164432) (lf 15369347237) (lf 15369347237)) (node (lf 128106595131529) (lf 8265105209906579554348) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960523) (lf 140748495478820) (lf 7449960523) (lf 7449960523))) (node (node (lf 42333143932939) (lf 711647910458277904) (lf 1044943972181000240) (lf 42333143932939)) (node (lf 1062944631225090188) (lf 86871619387416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309215443) (lf 9371864833728054919240) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 140750642962500) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389090457605734408) (lf 783713201077731358) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105015777091751) (lf 6420241642551826022428) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827019) (lf 698140415009931276) (lf 1827019) (lf 1827019)) (node (lf 1720444884026638398) (lf 7305793433487435923464) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 118209782210711) (lf 13423370312) (lf 118209782210711) (lf 118209782210711)) (node (lf 21475344432) (lf 7379517371482252951582) (lf 21475344432) (lf 21475344432)) (node (lf 1990851) (lf 1071941933398343700) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 108861583835156) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 17181474884) (lf 4764852231)) (node (lf 100617059360903) (lf 7822194185559232315408) (lf 100617059360903) (lf 100617059360903)) (node (lf 12248998395249496195084) (lf 1080973873409228846) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130307900154029) (lf 1130537658029604902) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95117487743109) (lf 131951059296272) (lf 1153049061109858372) (lf 95117487743109)) (node (lf 91277957880799342247591950) (lf 95667712540696) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 9003002017000365523092) (lf 7896161338824648720460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 65427854778423) (lf 1044949473161969744) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 12013723795) (lf 783720904101576748) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 9371729701549977747484) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 1071941932861472780) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 6051171644292049518604) (lf 3187075) (lf 3187075))) (node (node (lf 84122774184073) (lf 14227767363) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681115943859833552900) (lf 1080976071358775326) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 936833944711200790) (lf 15638241477) (lf 15638241477)) (node (lf 3309873) (lf 90170020102166) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 11006246948) (lf 77978150488493595035746308)) (node (lf 156132597514252) (lf 1144030862041055299) (lf 156132597514252) (lf 156132597514252)) (node (lf 1646665) (lf 7895990184446622285868) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 13288824902) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740205143286557491204) (lf 3162487) (lf 135255903092846) (lf 9740205143286557491204)) (node (lf 3154485291) (lf 9371846788543219826704) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 109963377180726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735727) (lf 138005219033136) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9961448974183116652550) (lf 13087473688) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 450611) (lf 8265060162915189489688) (lf 450611) (lf 450611)) (node (lf 15101255893) (lf 9371909876321398472788) (lf 15101255893) (lf 15101255893)) (node (lf 17249001717) (lf 76974940848136) (lf 17249001717) (lf 17249001717))) (node (node (lf 7822122132367603810436) (lf 918841538044854318) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056371) (lf 16107405340) (lf 2056371) (lf 2056371)) (node (lf 17248821471) (lf 1130512367651176462) (lf 17248821471) (lf 17248821471)) (node (lf 3326223) (lf 6051198666989325418510) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3293515) (lf 130853024677926) (lf 1089541)) (node (lf 8191210140077751713934) (lf 7895891089861657165840) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 110514274869385) (lf 8265060173910305767468) (lf 110514274869385) (lf 110514274869385)) (node (lf 197919140249672) (lf 2097403) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 7379382255801213173892) (lf 3539325) (lf 8707691955289546227748) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 6346382606463792283672) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178546321) (lf 1080980471015964726) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419314385) (lf 1130512371275055172) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 26939175854093) (lf 918841536836894748) (lf 26939175854093) (lf 26939175854093)) (node (lf 1387172460663029780) (lf 1144046256949018648) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1646745) (lf 882790748243132424) (lf 1646745) (lf 1646745)) (node (lf 1908921) (lf 108860778528776) (lf 1908921) (lf 1908921))) (node (node (lf 87421443301523) (lf 13087719478) (lf 87421443301523) (lf 87421443301523)) (node (lf 8523341871) (lf 7895981169550786134046) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 738675560972320788) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 7231862345302922264590) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 127555697705016) (lf 11074117765)) (node (lf 1368103) (lf 7379409277394614468624) (lf 1368103) (lf 1368103)) (node (lf 8560226109437932765320) (lf 1144046258291195948) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 882796796832153638) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217707533) (lf 783705503086960656) (lf 8560172056890246201400) (lf 42334217707533)) (node (lf 26941189349415) (lf 9371657641756916432920) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 16107765832) (lf 1744981) (lf 1744981)) (node (lf 7852679253) (lf 1044943975603830854) (lf 7852679253) (lf 7852679253))) (node (node (lf 114908697043081) (lf 10940039198) (lf 114908697043081) (lf 114908697043081)) (node (lf 135801968320663) (lf 94568469331996) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 747682759690207244) (lf 2056403) (lf 2056403)) (node (lf 140203773386943) (lf 1153029265873731592) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7896026205551489900690) (lf 13691543628) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 565315) (lf 8264961087021922041886) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1130538756333289492) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 134150351650836) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 130855172161606) (lf 9597689991)) (node (lf 11208532105) (lf 6715398548333900709904) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082829) (lf 8265060175009817395246) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307497500845) (lf 101158828245019) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552868493) (lf 1144021517400522768) (lf 9076734941847163109446) (lf 112711552868493)) (node (lf 131403384971407) (lf 9371729699350954491928) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104422856248672326) (lf 1080981572004003916) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13798700558169410289718) (lf 1130537660848177232) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15944596496403) (lf 900814488306475052) (lf 15944596496403) (lf 15944596496403)) (node (lf 516147) (lf 7896026204447548293148) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 1107970729880502284) (lf 8523604055) (lf 8523604055)) (node (lf 3326211) (lf 9395634188) (lf 3326211) (lf 3326211))) (node (node (lf 10268893321) (lf 15033720928) (lf 10268893321) (lf 10268893321)) (node (lf 117111747289221) (lf 123155906297886) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 1071941933532561430) (lf 15906676901) (lf 15906676901)) (node (lf 3506485) (lf 108861718052886) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 114360215797796) (lf 1335429)) (node (lf 990895282651873428) (lf 1144031964036055126) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729796874311) (lf 100067101294636) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 15570526312) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731907719) (lf 3277175) (lf 17181884534) (lf 9731907719)) (node (lf 15772000427) (lf 9371864802941729341456) (lf 15772000427) (lf 15772000427)) (node (lf 44535388905489) (lf 7822338321638029361206) (lf 44535388905489) (lf 44535388905489)) (node (lf 1080995317913796782) (lf 1130512370469748792) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 96216999387271) (lf 1008895936929988632) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308920467) (lf 123155503644696) (lf 16308920467) (lf 16308920467)) (node (lf 1843415) (lf 9371954913417183887446) (lf 1843415) (lf 1843415)) (node (lf 2105591) (lf 7305577260705321746440) (lf 2105591) (lf 2105591))) (node (node (lf 954848893111279748) (lf 954858784151683107) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 9224227824150015983770) (lf 1080980469271134236) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345474257) (lf 1062927584632987662) (lf 141302345474257) (lf 141302345474257)) (node (lf 3490065) (lf 91268994875406) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 13153894448) (lf 4630585349)) (node (lf 417827) (lf 6346382602065745772560) (lf 417827) (lf 417827)) (node (lf 15638012103) (lf 117659287601196) (lf 15638012103) (lf 15638012103)) (node (lf 16175145189) (lf 882795697320525860) (lf 16175145189) (lf 16175145189))) (node (node (lf 9597722763) (lf 3441023) (lf 1153049058962374692) (lf 9597722763)) (node (lf 95119232770189) (lf 85772107743256) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898653840) (lf 9371909859828724056118) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1153054011731804368) (lf 1062957274601717828) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 44533509398543) (lf 954852741669879836) (lf 44533509398543) (lf 44533509398543)) (node (lf 65424767508519) (lf 7379409283991684235292) (lf 65424767508519) (lf 65424767508519)) (node (lf 679963) (lf 1062934733338279944) (lf 679963) (lf 679963)) (node (lf 2056427) (lf 17180983304) (lf 2056427) (lf 2056427))) (node (node (lf 118208171548823) (lf 963870381587324982) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114325175) (lf 6715398556030482104350) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 882790749048438804) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 1153049057485979662) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 17181376568) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 8264852992934283558928) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980235) (lf 7822239238048180518958) (lf 13758980235) (lf 13758980235)) (node (lf 7315742797) (lf 936839992360697894) (lf 7315742797) (lf 7315742797))) (node (node (lf 81000834017446539126980612) (lf 918841536031588368) (lf 7674737355146901635140) (lf 81000834017446539126980612)) (node (lf 61026184060967) (lf 94568200896536) (lf 61026184060967) (lf 61026184060967)) (node (lf 1531287650685304852) (lf 1080980472223924296) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16443662549) (lf 1071965573368102982) (lf 16443662549) (lf 16443662549))) (node (node (lf 114358941237388) (lf 954849988058832926) (lf 114358941237388) (lf 114358941237388)) (node (lf 9076626847213796245654) (lf 6715398554930970476572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956932425629850) (lf 882790748511567884) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099197104318) (lf 1153030365385375752) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1253401) (lf 954875282128011340) (lf 1253401) (lf 1253401)) (node (lf 1614019) (lf 109961766567966) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 747682760361295894) (lf 7852630117) (lf 7852630117)) (node (lf 3326251) (lf 7674674278363839266836) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134610055) (lf 3342697) (lf 127557308317776) (lf 10134610055)) (node (lf 15637733513) (lf 7822203192758487072784) (lf 15637733513) (lf 15637733513)) (node (lf 121510062301381) (lf 117659421818926) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080994218401956012) (lf 108862053597232) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 112711552966797) (lf 774708756306296856) (lf 9076843033735778336848) (lf 112711552966797)) (node (lf 855780147877691534) (lf 7896026202248525037592) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134423) (lf 117661971955796) (lf 14430134423) (lf 14430134423)) (node (lf 16577880247) (lf 1071984265065775208) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677893637) (lf 11544059948) (lf 1677893637) (lf 1677893637)) (node (lf 1414164371210584090) (lf 109961632350236) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 17114603743) (lf 698140415144149006) (lf 17114603743) (lf 17114603743)) (node (lf 3514795) (lf 114358605185036) (lf 3514795) (lf 3514795))) (node (node (lf 828746454143238280) (lf 1966275) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8412670170696942895236) (lf 1080980469405351966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 11007123492) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473719) (lf 17181098006) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 135250937036836) (lf 1335431)) (node (lf 10551816850382935736334) (lf 139654084452478) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 44535120437257) (lf 9371765739143089799212) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 16846274670) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731907717) (lf 3187075) (lf 8781397866791225835556) (lf 9731907717)) (node (lf 1417261) (lf 16107307024) (lf 1417261) (lf 1417261)) (node (lf 1513254010118275088) (lf 9371864823832450269238) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 132507192107241) (lf 1130533261190987832) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6420178585566483398790) (lf 1144003925751349272) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7852204083) (lf 8265096191712208519192) (lf 7852204083) (lf 7852204083)) (node (lf 1761433) (lf 698136016694919176) (lf 1761433) (lf 1761433)) (node (lf 17248985321) (lf 7231799291609604079624) (lf 17248985321) (lf 17248985321))) (node (node (lf 47830836387863) (lf 1008913530592428078) (lf 47830836387863) (lf 47830836387863)) (node (lf 516151) (lf 9371909845535072895004) (lf 516151) (lf 516151)) (node (lf 827459) (lf 1098963530759962638) (lf 827459) (lf 827459)) (node (lf 3277079) (lf 108861181181966) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 15838576688) (lf 2483200005)) (node (lf 1466531) (lf 85771570872336) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 7896161321232462676012) (lf 128107132035269) (lf 128107132035269)) (node (lf 1974505) (lf 1062939682415673380) (lf 1974505) (lf 1974505))) (node (node (lf 7453250302387237781643) (lf 734170311808974864) (lf 1071957873766367280) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 6346391613663047041048) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 112163608428616) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 1098986071620747332) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398537) (lf 131952335355932) (lf 44533509398537) (lf 44533509398537)) (node (lf 93694038668630720082395158) (lf 7895918118056491204636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 698136016963354636) (lf 1810635) (lf 1810635)) (node (lf 25502318700) (lf 7231952413996934955016) (lf 25502318700) (lf 25502318700))) (node (node (lf 118208171532435) (lf 1144021519950659638) (lf 118208171532435) (lf 118208171532435)) (node (lf 1144019320927797406) (lf 7895990176750040891422) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1892515) (lf 936833944576983060) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 90169885884436) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 129755526299716) (lf 2617319431)) (node (lf 15503581351) (lf 6715389541134645952528) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 9371765740242601426990) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 1062940781927301158) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293049483) (lf 954852740864573456) (lf 8560226106682844512324) (lf 95118293049483)) (node (lf 34637770711055) (lf 9371720692151699734552) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832803989) (lf 117661435084876) (lf 14832803989) (lf 14832803989)) (node (lf 69826975260759) (lf 1107994370387132486) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1543675923) (lf 131952335372318) (lf 1543675923) (lf 1543675923)) (node (lf 466999) (lf 7822203199355556839452) (lf 466999) (lf 466999)) (node (lf 14832804045) (lf 936833944040112140) (lf 14832804045) (lf 14832804045)) (node (lf 141304358904033) (lf 9076842994153359736840) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 31337759285257) (lf 1008918473160097827) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613893) (lf 112160789856286) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 882790749182656534) (lf 7852564517) (lf 7852564517)) (node (lf 3457327) (lf 8560181044298291658772) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3309933) (lf 17181573200) (lf 13355901063)) (node (lf 15637880969) (lf 100065222246416) (lf 15637880969) (lf 15637880969)) (node (lf 130306155323533) (lf 7896161322331974303790) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438324271) (lf 127553751547952) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7527046286980976582794) (lf 819744752580083736) (lf 1153056760107286632) (lf 7527046286980976582794)) (node (lf 1071961176664227982) (lf 109961363914776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430036119) (lf 123159664394326) (lf 14430036119) (lf 14430036119)) (node (lf 16577781975) (lf 1130538761970434152) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657363) (lf 954857684640227372) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548443) (lf 7822338307344378200092) (lf 1548443) (lf 1548443)) (node (lf 17114587295) (lf 738675560569667598) (lf 17114587295) (lf 17114587295)) (node (lf 3227913) (lf 134149814779916) (lf 3227913) (lf 3227913))) (node (node (lf 221195) (lf 963886879429279828) (lf 221195) (lf 221195)) (node (lf 12027736542807803314182) (lf 9371909846634584522782) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 1269808) (lf 7047274567) (lf 7047274567)) (node (lf 3522875) (lf 7305739397988488773654) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 548871) (lf 3473729) (lf 1153035863883120662) (lf 548871)) (node (lf 1286173) (lf 131955623100483) (lf 1286173) (lf 1286173)) (node (lf 1035937878814244998) (lf 7527055302971760164908) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 13154607172) (lf 7986798663) (lf 7986798663))) (node (node (lf 9739988966106397196292) (lf 3309935) (lf 134156257230956) (lf 9739988966106397196292)) (node (lf 127555698213000) (lf 109960827043856) (lf 127555698213000) (lf 127555698213000)) (node (lf 8117504253868195217548) (lf 9371909855430677545006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090799) (lf 134150821412912) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 17043571204103) (lf 10200834072) (lf 17043571204103) (lf 17043571204103)) (node (lf 3288702993) (lf 112160387203096) (lf 3288702993) (lf 3288702993)) (node (lf 122609976533143) (lf 17047617662) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310323415) (lf 1108016360619688046) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117108257235077) (lf 819750800632234030) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056383) (lf 116558702215196) (lf 2056383) (lf 2056383)) (node (lf 193520556818512) (lf 882790748645785614) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244301) (lf 828739301008605196) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3457353) (lf 108862791794726) (lf 1335443)) (node (lf 999886538786652302) (lf 6715299469142098378768) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 114912455614661) (lf 1080973873275011116) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621353597059760200) (lf 16846340214) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 110511187435657) (lf 3441021) (lf 7231952429390097743908) (lf 110511187435657)) (node (lf 26941055082509) (lf 9371954874934276915216) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 139650191573046) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363537) (lf 1130538758749208632) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 783713206178758790) (lf 783715955829489692) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7852040213) (lf 9371909843336049639448) (lf 7852040213) (lf 7852040213)) (node (lf 1745049) (lf 738675560167014408) (lf 1745049) (lf 1745049)) (node (lf 2105577) (lf 9127198728) (lf 2105577) (lf 2105577))) (node (node (lf 84022336846697872777953286) (lf 1144009973803499566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228309023) (lf 7527046288075924013086) (lf 4228309023) (lf 4228309023)) (node (lf 942147) (lf 1130485979774369812) (lf 942147) (lf 942147)) (node (lf 3490073) (lf 17181032462) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074084997) (lf 3408215) (lf 107764488110136) (lf 11074084997)) (node (lf 15369281669) (lf 6346391609265000529936) (lf 15369281669) (lf 15369281669)) (node (lf 14027399305) (lf 1080981569856520236) (lf 14027399305) (lf 14027399305)) (node (lf 13355938164705535279146) (lf 91269867372582) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 15944059559941) (lf 774708755769425936) (lf 140753058463792) (lf 15944059559941)) (node (lf 1062952877763674252) (lf 7822131139562495524888) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134419) (lf 116561655005256) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 140754334285892) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724190736521) (lf 819744752982736926) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107859607) (lf 6715389547731715719196) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 1130485979237498892) (lf 2056415) (lf 2056415)) (node (lf 14093884494345342271550) (lf 7674728314962298044424) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 118209782145159) (lf 954873085252239432) (lf 118209782145159) (lf 118209782145159)) (node (lf 175926021652528) (lf 7527091324072197799966) (lf 175926021652528) (lf 175926021652528)) (node (lf 1990819) (lf 1130534358286712852) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 114359142055956) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3228003) (lf 114362497499206) (lf 2617434119)) (node (lf 127005875364007) (lf 8264916043329066860560) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124497688531386380) (lf 112161863598126) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507057823949) (lf 1107976778201088038) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112709673787525) (lf 131952335257616) (lf 1153055658179723332) (lf 112709673787525)) (node (lf 91277957943850287122169870) (lf 7822203197156533583896) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 8265096220299510841420) (lf 1761367) (lf 1761367)) (node (lf 13798732086116386390102) (lf 1071971070926241872) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14161207443) (lf 878297596391964716) (lf 14161207443) (lf 14161207443)) (node (lf 1515703) (lf 7527091322972686172188) (lf 1515703) (lf 1515703)) (node (lf 6510338135) (lf 1130534357749841932) (lf 6510338135) (lf 6510338135)) (node (lf 3195139) (lf 81373255860236) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462613) (lf 14228676692) (lf 101715094462613) (lf 101715094462613)) (node (lf 117111747322053) (lf 9371864810638310735902) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 1044920335768289302) (lf 15638241445) (lf 15638241445)) (node (lf 3375413) (lf 10066722838) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 101166076067876) (lf 1106053)) (node (lf 103914386137229) (lf 1144030866671910996) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120453701) (lf 8264925065921484406828) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 16845946950) (lf 16577798375) (lf 16577798375))) (node (node (lf 9740205143287027277830) (lf 3211639) (lf 17181818990) (lf 9740205143287027277830)) (node (lf 90068884478223274941366282) (lf 7822338300747308433424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898083468) (lf 7896107283534492270646) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773485231) (lf 882806692436803640) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 87420906365067) (lf 954852741401444376) (lf 87420906365067) (lf 87420906365067)) (node (lf 942131) (lf 9371864807339775852568) (lf 942131) (lf 942131)) (node (lf 14430150857) (lf 1080987070099095636) (lf 14430150857) (lf 14430150857)) (node (lf 16577896681) (lf 78074452492296) (lf 16577896681) (lf 16577896681))) (node (node (lf 954848893111279762) (lf 11677319203) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1400987) (lf 139648446742556) (lf 1400987) (lf 1400987)) (node (lf 141302345490641) (lf 936833944174329870) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375377) (lf 82472901722126) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3342667) (lf 135251071254566) (lf 872488965)) (node (lf 303139) (lf 1080947483116503056) (lf 303139) (lf 303139)) (node (lf 14027399367) (lf 1080976072298299436) (lf 14027399367) (lf 14027399367)) (node (lf 16175145191) (lf 747687708499165220) (lf 16175145191) (lf 16175145191))) (node (node (lf 1006739467) (lf 3359103) (lf 7305793448880598712356) (lf 1006739467)) (node (lf 11068262641749675245580) (lf 6420169582758764707864) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 132506252353681) (lf 9371900852629469298742) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011731837160) (lf 936856485035114564) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44531361898509) (lf 10940022812) (lf 44531361898509) (lf 44531361898509)) (node (lf 1387172460662915092) (lf 6346391615862070296604) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1008923978503880856) (lf 891797947497889800) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1153056760913526968) (lf 114358336749576) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 100615582834835) (lf 954863187500105782) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523341855) (lf 8264916051025648255006) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 747682760227078164) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 7305649321597894688782) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 129754720993336) (lf 13221601413)) (node (lf 56628540203047) (lf 7526983229984559317008) (lf 56628540203047) (lf 56628540203047)) (node (lf 7181279307) (lf 7379517380278345973806) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 1130511269750145062) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143932933) (lf 783715955024183312) (lf 7674737348549831868472) (lf 42333143932933)) (node (lf 26941189349391) (lf 6715389545532692463640) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327135043605) (lf 139651399532616) (lf 64327135043605) (lf 64327135043605)) (node (lf 958579) (lf 1130531063107223622) (lf 958579) (lf 958579))) (node (node (lf 79724123619464) (lf 10603749406) (lf 79724123619464) (lf 79724123619464)) (node (lf 7010591510958326464662) (lf 7822194192156302082076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 85221546786828) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106334) (lf 7674737322161552801800) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7896026202252887867526) (lf 13690830915) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 581699) (lf 1080963976730689566) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 10403102742) (lf 7852597349) (lf 7852597349)) (node (lf 3260711) (lf 135249863294996) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134560903) (lf 3228009) (lf 134153707094086) (lf 10134560903)) (node (lf 15637733541) (lf 7379481334988652527632) (lf 15637733541) (lf 15637733541)) (node (lf 130305886871749) (lf 1080976072432517166) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152652) (lf 138001057775664) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 95118293049477) (lf 734172511369134104) (lf 1153035867104346182) (lf 95118293049477)) (node (lf 105015105872015) (lf 7379517368183718068248) (lf 105015105872015) (lf 105015105872015)) (node (lf 12617996332616565440534) (lf 9371909871923351961676) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13798732086115580952630) (lf 1130538760359821392) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1946329107) (lf 900827139401121836) (lf 1946329107) (lf 1946329107)) (node (lf 516139) (lf 8264961085922410414108) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 1130538755796418572) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 101164465455116) (lf 3350935) (lf 3350935))) (node (node (lf 10268876937) (lf 15033172035) (lf 10268876937) (lf 10268876937)) (node (lf 8412670172896167502018) (lf 16107421726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 1130534358420930582) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 114359276273686) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 127554355527716) (lf 1597573)) (node (lf 990895282651873420) (lf 1144031966183538774) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 44535120453641) (lf 7822239236948668891180) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 16846225512) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268778631) (lf 3309943) (lf 6789149506826970382372) (lf 10268778631)) (node (lf 11745452171) (lf 116557896908816) (lf 11745452171) (lf 11745452171)) (node (lf 53331750395921) (lf 7896125297933001785398) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144046262788374702) (lf 936849887965347896) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 96217938927759) (lf 1008913529116033048) (lf 96217938927759) (lf 96217938927759)) (node (lf 1089971177395601554) (lf 16107372568) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15101255833) (lf 1144046261109768278) (lf 15101255833) (lf 15101255833)) (node (lf 17249001657) (lf 7674512142180183867400) (lf 17249001657) (lf 17249001657))) (node (node (lf 1237015) (lf 954870335063883822) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 9371900838335818137628) (lf 12684992669) (lf 12684992669)) (node (lf 17248821457) (lf 1062934733740933134) (lf 17248821457) (lf 17248821457)) (node (lf 3162391) (lf 9529851918) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 13288128560) (lf 1409392645)) (node (lf 1351843) (lf 6420169578360718196752) (lf 1351843) (lf 1351843)) (node (lf 13490512009) (lf 123156845821996) (lf 13490512009) (lf 13490512009)) (node (lf 16175145189) (lf 891802896575283236) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624254603) (lf 3506559) (lf 1153049059096592422) (lf 13624254603)) (node (lf 130303739125925) (lf 7895909108658213191704) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080987069898621072) (lf 1080987068085829686) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1153054011597586640) (lf 1130533261996294212) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 26939175837705) (lf 963859940924637212) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424767508503) (lf 7526983236581629083676) (lf 65424767508503) (lf 65424767508503)) (node (lf 1558297153620230170) (lf 1071941932593037320) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 25502318700) (lf 882780298319101960) (lf 25502318700) (lf 25502318700))) (node (node (lf 100615582834823) (lf 1008913531129298998) (lf 100615582834823) (lf 100615582834823)) (node (lf 12819226783) (lf 7527055295275178770462) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 1130511268542185492) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 82473304375316) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3408225) (lf 108864805060676) (lf 1105927)) (node (lf 10847144912192639614982) (lf 1080950781651435536) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1053954476615417994) (lf 7896026214343152943150) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315742765) (lf 1130517866820010022) (lf 7315742765) (lf 7315742765))) (node (node (lf 86321394720907) (lf 10939924496) (lf 8560181070686570725444) (lf 86321394720907)) (node (lf 61026184060943) (lf 7822194189957278826520) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916741) (lf 9371900862525073948744) (lf 14295916741) (lf 14295916741)) (node (lf 16443547861) (lf 1130534361642156102) (lf 16443547861) (lf 16443547861))) (node (node (lf 114358941237384) (lf 963859941058854942) (lf 114358941237384) (lf 114358941237384)) (node (lf 9076653869361651826838) (lf 7379481341585722294300) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 1130511268005314572) (lf 15101305045) (lf 15101305045)) (node (lf 9408965512754617893054) (lf 8560226073697495678984) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 13745439023113) (lf 954875276826345539) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630403) (lf 7822320294045380313118) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 85222217875478) (lf 7315693637) (lf 7315693637)) (node (lf 3375405) (lf 7305793440084505690132) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208351879) (lf 3506539) (lf 129756331606096) (lf 11208351879)) (node (lf 12416491657) (lf 8264925050528321617936) (lf 12416491657) (lf 12416491657)) (node (lf 130306155323589) (lf 123156980039726) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 138001997414448) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6346382602072256233604) (lf 878296495538143256) (lf 1153049061915164752) (lf 6346382602072256233604)) (node (lf 1071961176664260774) (lf 8264961083723387158552) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14967038151) (lf 123159530176596) (lf 14967038151) (lf 14967038151)) (node (lf 17114783975) (lf 1130534363923857512) (lf 17114783975) (lf 17114783975))) (node (node (lf 5704458261) (lf 11543273516) (lf 5704458261) (lf 5704458261)) (node (lf 1564861) (lf 7822320292945868685340) (lf 1564861) (lf 1564861)) (node (lf 15101321375) (lf 1130485979371716622) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 127552744914956) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 17046986878) (lf 1269787) (lf 1269787)) (node (lf 8412670172895966150788) (lf 9371900839435329765406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 16845668388) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 7305649325995941199894) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3260743) (lf 17181212708) (lf 1597575)) (node (lf 10551960982613777399830) (lf 5756068777307456864272) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259970569) (lf 7527172396562072010796) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 16375513115) (lf 15503777959) (lf 15503777959))) (node (node (lf 110510650499205) (lf 3219847) (lf 1153012775078117412) (lf 110510650499205)) (node (lf 26941055131661) (lf 139647641436176) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178579145) (lf 116560447045686) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363565) (lf 1071957876786708536) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 711647915559436422) (lf 1144021517937393688) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7852154901) (lf 1080980469002698776) (lf 7852154901) (lf 7852154901)) (node (lf 15101239497) (lf 698139315229851656) (lf 15101239497) (lf 15101239497)) (node (lf 2105589) (lf 7305586267904576503816) (lf 2105589) (lf 2105589))) (node (node (lf 47832447000599) (lf 131953072652323) (lf 47832447000599) (lf 47832447000599)) (node (lf 516143) (lf 1080987066340999196) (lf 516143) (lf 516143)) (node (lf 876647) (lf 1107970730014720014) (lf 876647) (lf 876647)) (node (lf 3293463) (lf 114358739402766) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 15972810800) (lf 4630683653)) (node (lf 1351717) (lf 7822122127965194256400) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 8265096202707324796972) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145161) (lf 1071946881670430756) (lf 16175145161) (lf 16175145161))) (node (node (lf 1155085) (lf 878285499884830736) (lf 140749836845104) (lf 1155085)) (node (lf 130304812884109) (lf 6420178589958019465240) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430150867) (lf 7822338331533634011208) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 1130537660042870852) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035244958226898321416) (lf 1144003926019784732) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93696104730989123407855654) (lf 8264852999531353325596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056413) (lf 1130481581190922252) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 7305739390291907379208) (lf 2089087) (lf 2089087))) (node (node (lf 118209782145171) (lf 918844288233209928) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926021652528) (lf 8264925058224903012382) (lf 175926021652528) (lf 175926021652528)) (node (lf 1990891) (lf 1130517865612050452) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 9932505108) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 130855037943876) (lf 4764803079)) (node (lf 12282290311) (lf 7379472327789397770256) (lf 12282290311) (lf 12282290311)) (node (lf 59928820162573) (lf 109962840309806) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 1071947981182058534) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112710479093899) (lf 954870333050617872) (lf 9076734940747651481668) (lf 112710479093899)) (node (lf 61026049777679) (lf 6715398552731947221016) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443416773) (lf 123158993305676) (lf 16443416773) (lf 16443416773)) (node (lf 69826975162455) (lf 1130538759688732742) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10134659219) (lf 131951999082526) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 7895990175650529263644) (lf 3825655833) (lf 3825655833)) (node (lf 14832803997) (lf 1130517865075179532) (lf 14832803997) (lf 14832803997)) (node (lf 17248952545) (lf 1153049057083326472) (lf 17248952545) (lf 17248952545))) (node (node (lf 1261038683667218452) (lf 1008918479804039244) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 46734412161093) (lf 7822338308443889827870) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1130511268676403222) (lf 6778560549) (lf 6778560549)) (node (lf 3178801) (lf 8560226080294565445652) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13356032135) (lf 3211631) (lf 129757942218856) (lf 13356032135)) (node (lf 101166211170440) (lf 7822239221555506102288) (lf 101166211170440) (lf 101166211170440)) (node (lf 130306960629957) (lf 8265096203806836424750) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438291503) (lf 138004279394352) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7527046286980775231620) (lf 819738699561877528) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959233624260750) (lf 7822320290746845429784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650839) (lf 16107880534) (lf 16577650839) (lf 16577650839)) (node (lf 16577781943) (lf 1071986464089030764) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108257235091) (lf 131952939393068) (lf 117108257235091) (lf 117108257235091)) (node (lf 2056381) (lf 7896125283639350624284) (lf 2056381) (lf 2056381)) (node (lf 1144037465621446814) (lf 747682759824424974) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3293449) (lf 135249326424076) (lf 3293449) (lf 3293449))) (node (node (lf 1286299) (lf 963886881576763476) (lf 1286299) (lf 1286299)) (node (lf 98531217821732469624815622) (lf 1080987066475216926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 2056240) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 7674674279463350894614) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p35467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a362be822890eb21d43e9528b89c20632944d16710354a1e42987d0a50b173431452838f021ffc41183fca503185438584f98b7e1a6a27ac4f909ea155293fd1f110d549f616a8254a3f70f5c21691faa4f701fc8bf52798d7a17bc2e452778bde137c8fe511f87aa447a930c33b24c121d63ff88750c493e16019802f1f0949d630384eb07fd49ce926805f10e602343bfc8530efd0d5e30d807308110d561aa838106ad49c60218147246d49861189260a4df08c419a8257240e18aa936c6950d361d643a9526b84620b4c12a810b24d31f343c5c8930f15499e27e8408a4cb004c00781c8a4c7003c0e552618bfe019c12b440387ae100a92fc23102ba0764199825703561f3c3cec8850f39497603c8406a4b713ec20141d18b561b9c432889f111d07360e8801b039946ce37d91b2a4b3424c80f83271fa1495e1d0856b239549560af818a8cf3008406f91288ceb19e42d78674a4a703348e8865d0566494645487d991161f62927c21302be44a2926c5fd0c51492e14682e6a49317cc1255247816a03da134c3b3076e09a2922c3b1069d490e2e3802aa4831ffc43a523f8c5248f6435889d10320ff2120c22f00720ab4120523b82be064291cc0b5024148de05a80faa26308048988554a46b060491752338472187413447fd86ea20343fe5231868222d43f9c89b0fe548be2af9102842f07fc10b522d816a03e2915c20503fe03e2914c4c10d91489e05a811ea44b1d24349522384760a4c015520580be4812910c33504ad487e30583fd879e0ff290ec3cf00d60ffa90dc37d071e0b0290cc2390c32172290bc257242b1a5c3bc521382ce13d4265521181161f063e0920f913e1dea906c86f0fc7224c3f1520b8c4e482612a92078d2e21aa3efc89d0fbd20de8f88836a40b0f3c1fe808b2407206444e8778a40313448ffc8a7107f226c41f51fd87aa110c8fdc04907e947e62e487330d8615528fbc375100222c43fb48a3873e0f023b8c8a30ee247d642b858487c30f341f051f38f7e47c644e8818a3df15042a98486a3db08bc12051eb80de02b28f4c2810512096c05651e785ea1a52516ca2d144e069451051df8e66477a8f2c3cd0ba2106c1f051e38f0e1f0a8f0c69505220e528efc6bf0aa947768ee813b025a3e7a8eecf63026a3dd28edc15f031904062be83bb0ea903f607e8011020144861d99120a397472c2c251d98aba0f9c24351d78e6215e43848752a3ab07ec1d3819b043d474e1cf83c4a3a3197439d51cf8ace47362c391cb878a472642e885f101108a6100822889e313c40cac7730f71063e0c780130329471e02983f08ed300343b48766a38b193422b51c3816e11b407d440b80fa102a8e0c587237f1d148dec8af10a91e9644d87a488170f5c284861b081546ee1dc8756a37317941f751b78bf218aa8dac5d3048146561eb9194a3670ed43a851b189f610228d7c313072946b601081caa357227443551a982be073a3abc7310ead469e09b805b2352469c7f351a9826e017c81b51a7a34e017402b8139205210161eb8404a34f04dc09c90390c3e015c217918ca34b0f5411b80550055468e8cf8628a343366c6cc8554a33f466c436519d8be601541f9481590a620528cdc89f0f81101627e842f0809466621891978c2246328cac4fd085e10228c9c16107291f1e0af805103211dbe3b787c6a32300ac05ec2050179463e1eb8404a31b0f5c203518b8c2e462630f82f6a2ff0f5c8bf5187a2aa360a8bbc24300551dde3de85870eee21823dad1770f69461633d82faa307192434951818e6209a430c861d0ead45fe30f8406a2fb08e4134517b82be0722885c55b221545e61cb8214a2ef22c442a517583120604015418782fe061c015517385220bea10ac55f042945c61eb840aa2c345842c3516f87ae187c205516d8472187c134516b90261e1e449878690f7224c43d51698ab2121a8b3c89f1021459600380010bae197c1f0887b1126204a422c8b11089458e3ca8856a2c3445c42b4849908a22c445047738ee621228afc81510a61f12886c561221945763f5889b0f591d463988750a2b7001c00085d107c2456631491579022227c43651558402081408f51538c9219c28a8c7eb1136229a8a7c29105ed4536148866d048a0b0a8a5c5b90b7e1a4a8a4c5ad0b5e1a4a8a3d1071155451605f86532275450e45788a0a2830d641c482fea27f03c410b513d847608f41ca513b85220b1a89cca8b060e309a89bc4550aa944d603a811ea2470e748915133a2560f0a3d5c8030f2b22943d54775a2560f020a1c80902861dd43ca422b823608aa898c167045144be19688030fd322943f4512d87b20f6c2aa512ba22e200a894c1910425449e1cf839d189d449617383730681448e1868340a24308040d98228a23f17bc1fa46998f7e1a5e44e87c8824b1a5c2db86988247048c00c812490c722e41e0880b8eee202a3b2c76510c616aa3eec88b0fb91f6e45887daa23b057c015511b81e60b1a88cc2010455445e45288a2a22b2004889c8b10f69444645b87bb90be1eea457c8b1115d443e45788b1100144360ff80f522170e5c10b5109873e07e418083c50192202410691078eea1ec2882c7ab114a1e4210ac1ff030a0852881c1ff0429082e0fc820aa20307ec2b583a1043d0f1e1b0839d078d43fe328838f0aa9) (ReplayFast.packedGroup 6 0xfcc8535321a31e4c220f5c1eb201d4c7e037930fa61e4052974c06325d14c762ff8254a637174431353198c2e1022989c86b0c4922960379015231e4c4c4525287a43e4a1c94c5313a02a404c989840f202249dc2209317a0360c947de5315853e0c6c3b1531384ea4c22988c45d23c92296452806f261f463c93a50b1882a103c85853099f26404c805900d23bf01948ef51b5a36a487a961c5eb07e53246648835f160522964528f93202e404c956c065230317f48c048a580de4b748948f93202e402c80e806311494a4e31c87190e461b242e4527987620d4293ad017082a404a939c0d7005549be0528a86a4d70ecc934c5772231493e2ad8212a41704349348254a3bf487c30582d3236b208c3e98254a3030ff48f8886b0c5544fe4408682a253187c20451238c22102287fd12d23bd22c6031926a914b17fc937489f883249ca44ec1ff249d226e0ff9128912b17fc90548938c064a4a445c2392301221639a90fe90ef0f54984486980b24ba2433c05d252d217e1ea927890bb01ac9564853879e49d2428c06b2585213e11791b4843b07ec10e422183f60882426c561227d08360fc820c841307e410443e5879a0f92406c35d2245087e0fd821e84a308c412843ff879e0ffa12ac23104a9094e118825284570edc11547bd901a1ef23d9c80d0f65210e42f885c906b217c42147ff90be20d23d3c85f0f4d0a3e3ff828e8edb1ffc3b6478d8ffe1e323c0c7ff0f011f5642987d48ed7214c3b5479f90a61e7a419c88b1065209e44588268f27222c3c947eb91361faa414c8a510511d8e452876290632294418482b916220aa3f7c8b10fdd212e44288948ff7224c3fd4839912620e23fcc89f0ff11e1644f8784801b2274006464790ee191a2d5c8690b5520be43385aa8a6f214429b482d909e14da415c84b0a6d20a6426853688a320bc22847fb905611423fcc82908a11f56416845086eb1fec1ba47638ff20dd2147c7d5051d00363b1800c8ed71dac006476d8eda003295bc1ff256d4c3630b8402a5570194955529980d64a6292ec3d724b909a611c8268a49308dc92452298e6648a2120c5d90481484e1ed9212a43f01ac90f51c587b247128e3c3d5238d101603e8404a3730f548dc519580fa4652885c1ff221505a610181688d931ccc364429b84760a6a3a7c7310e9d1d4e39887528eab1cc43aa445787b2115a108c1ff0421084e0ff8212843307fc10c424b846e092a1f8c3d507e10fde1ea83f68ca31cd4328440987ae102218bc23d062d132e1ed84ca844f0804113422d840208b2112c20104490fce1ea83f287df0f541f752dd8c364b728ebc3b523ad04063988100a2db01fc8b6519d87aa4672985c06500d63ea2984c47907e54c1e1c4838306a122360d6802a8593157c0c842578bfe08c497b8256858b0b141bd82c88ecf10b48c645a990da21ac44f889d0ece223400685a90dd94c16057810ca607008407b530180e64a2630b918ca36310dc1abc3d709f60d5a8d5d28907f91f262fe87c92356493240cc5eb23611ec63d8837510be1fea3e9c7ff0fa51f2611883cf0f92206412b83ff0662139c0e752ff88aa122a904c231236e0b5490452a78d7613ac19d92a6a41708c416a920aa5fb073c97dc021024146ee2bc91baa5f302ec09051c18ad24702953c1ab0f431bb495387a0a5ef481c31452f58ba217f491f46798ac219e292dc61b24b520f6452883ca5e71eac1df51dfa3be15540b384caa2df01fc8b752f182c615521f1c3cd07c54bbe1188256a54708c42ff92a2a5db17f41fe529384624aac16f9292a5d704ac045527d846249f2974c5ff252d4b9e05b8554a5cb17442fc8626a5c704dc04552258c924892970c6490cdd49063c092410c4d4b7e92087808a0b485404345018a0a140221ac07d0869136626c8554a5bb0f5c03e850908114b6e32188658d0616ac43f889f10c9497e033925ea5b31844203c3d700e6101a441c895110a220a004c6010c861bb44478899113e1ffc43287a10b5600240d552d78c861a0a43cc89f10f11e2644e87889103224c44052d58556175c23092b2a5a71f7c18452d18042049a967c683259b1f4c3ff88888883179422052cb8eba15d42cc52c98556118406a444189c211023fbc8b10fee0dd294bc231252d4b1e2f086490d3a19ca962c5bf0d294b0e1999298a58307bc02280aca57f190405652bd87ae184421c8406a5771c041aa43f587aa0fd295cc3fd0f1704343c5881ca56f157c10947df8fbe1f2295ac37b05e91e5e44e8796a5470ccc12b51b187aa013c8d8482190424a8c376460984621822959c6430cbd499e0ae81aa886b18441eb843524cd4ac62dd85bd00554abe1658120a35b46b408f52ad879e0cec93a9299250f4a1c41051b189060fca240c48108e21552280c5010aa9183e1eb860f086a46c2955c60307f94aa637885c8a54f1ffc44c52a5913e21942d552a390a6225a910c89d11191826304922081231924339408f811e000404852a1879a00d41f1529f8c921a5294ec1e72351483e34e860d0d2911061ea844090231a7434a46ef8f2a1eda375d20f1021168637785a10dd54a6e11886090676095a220c05308814a66118860b04ad110622083f4a42f08c40ed8333242e023a94bc2d304a94a561658126a52720849438254a523012c8ed528f8776)) (q (ReplayFast.packedGroup 6 0xd529e7c25f069d4f361e093cba2561cea9e4c0ed02b14f1e9d58738a78b1fcc3dc53c38ab6440a9e0c68d07720bdc03b82faa7770e5c9dd53bf898605a29dec11505e94eee2ad939ca77303a410847f580ee00aa3eec7dd0fe94ede4218582a76b494415853a3876e4e8a9d9c3af0e864ec68888220a75f186c20153ad82e2082a9d5d15106594ea641f84d0a74f1b8c3a153a5833e0d029d1c11724d14e8622b8554a73f22a44198466a73b03a410b539b85820a54337539980a64b0a9cbc1970db60d4a9cac25905e94e4e2ad8216a72301f48c7538f8bbe4c5a992c43926494e3602c8131010d447603a911ca71704f4047538982be46929c3c60b04a94e1698b813724214e0e0b08316a703092c07a818ea5a301dc85541d380ea4b440e9537f806604dc9089364a6fb02348d3808ea6f717fc9bcc5d30c4d4dde2ba8752a6eb01e49444f65899e3d929b9c5f3087621da3ebc5ff0c510b7601985ff00b21dec3bc919b0d2e213c434931d25de0c3416c82dd0fee1f5c15952c58b724b129b8c42907e94dbe210862aa69717cc9a5536d89fa45c27c8c5df1f214dae0ab80fca6d31b0418b4847908e13b29b3c04f07e13eae2148faa913f00c40ee889e8a0f141c8b853658ba64c5a9b1c5f300aa0fda9b0d2a3011d4d7e04592a38efe4a8a9aec80307854d6e2fe841900664d662e99348a6af00bc902535585360e52327c64f05354d4e01a808ca6a315540b184caa69f174c2fc91a3262d4bae017805925d54d3627e842922514d2e02a83f4a693490404544f389ee13cc2aa53478efe21cc8db5345884e21da9a1c4e1238d48fe2fc923ea683177c1f091ed08b20a7491b511f80a6447a43bc04f10ed4cfe2ee9316a4fb181493e533d8c0a219a218c61108614cd6302802f02564cd299dc603005e04e4902533988a6194299bc60500ba04cc99ac2df2667022c90a8254886310c492e408980b24aac9018088a663105431351eb83da47aa997c40f23bd45668ac83e0893b018c24e532d80da051c05a9180a64301b40a381ed01594c5e01c82a723d94c46033833325dd4c2627e9326893b02bc096849ca41b0c24906862aa55b187c3b352a390e618aa0ccc19900194a1e1c182c6a4eb174c8d1526f80e64af2905c0410ba6189c436916723360f848f68459053a49c27c8c04107c613340c8448f8bfe3e42244c4890a7a123a8dac60b00d60b548da51818c1601ac34b92af04a945ae33586b0a1570bcc30c917c89bb42ac7d944d989ba13620d1c1a31f2542ce2c2882910ad1e2e03292ab05ae1e2a854c3132451429614c85c88c5b455c31544e389c60fda0d1c62d034609d480b41eb8b6e19ba0d1c1eb00ca068c206918083d707ac80950a38bae02bc01d82ab01aa45ac1f0509b88b647927d8c79504153ebe1bd821686870d0c0e74fa980ce4a8a316c1a30c82068c316840d1f62426c85291df086e42ca316c62d03453e4685492e88c5b103421b8f911f5218b47d74f919f223e34851862d8c5a487a7c6cf8d25d146468f8921ea15f10343155099a43e47c4435931a9ff30eec7fbc57d22313e4695690988c5b47c43164f8d8d2e18b2647c55909092296435924c903b192442f41eb886e068e45281a3103a07ac7c848a5914a09d40f581a3103a22946478f8c9fcb173c3144fb380764c427c6c07122523fdc0328f8c9f23323c7c84f658bb60f8a647cf6515f92f165e28bd90336323a5e2c19f033a2f127b2ccc9033e06746468f6517a93eb60cf83fe9f5713841fa48a5a64e207498448398ba2225240fc0490bca0fca40ed015264e49d413e932f24ee110498b900e8f3b15142cc449d85a6482a0d1cf93264e22940d181eb093a07cc0f781d504ea404c0328fe51f7a403c805815d0666487c40f879d035613ac38c901c893b010c8098065202a405c80685fd026a0ff440e91f1107221ac24e931b0c4e116480885cb07e53e368c08ff89ecb0ecc11249c186664a1a452d0152662068c021932124e91db61888168834707ac80a926f03de07cc998932703463d947d68f911f1a3eac7d7876d1f621c8c1928fb290471584109476d80d24cb20d1cf69202a07ac93781ef266242bc99390111fca02bc01d845d079a018466489c113862a1c4e2809b012646445ea81a3202600343b6880f10462292998d327265f404c2079010a65b00ec98885fd23554cae1b48354a323089c2a191908c5b21ac315c62d0b3618aa994c577044d4c8e0ae8037015e1da2937d015215e4c8c937511f89c6447a993c073231d4c960399122a64749d402493218bca149c1fa5191844a089c1c083830a8a05a48c8530f8afa08b293ad015261e01cc93a531f88aa02f271cce371c7215528a0c3b12281481e1c48358a1631dac3e848a587c2166c1fe41eb80de22940f580450092004c0f681cb039e0ecc88c85430a7215dc297872309c92296858806f03d6004c0e781cb076640540248043114a405488c85390a8a121c65e901108ba3da2858d01503d6012402188a501362a1c857cf93025e3da2452c06f114942ae8ab931aa153481c98d48a5a31e42c4859841b215d07ae45281eb04fa403a0f5d015114a4c7c0f550a7a636174401f886d22ce0f8a0f5c06f231e07ac0568129264209c47d590ab215201942fe83fd103a47c441c886b093a189c98d84590b96) (ReplayFast.packedGroup 6 0x346c2eb89251a9a09bc6b085f92895249616a860500ba4b3c12a40cf86fa0e3c163855304060e142a082051a56033c11b823f234a24b4015848d07ae51b449282ab28a635946aa8d591a9a514417b82d51ac2269413d863f1a36104c4c4492587ae15042a9848d071e07fc1c28d631dfe3ad4768892505ee397416a898d01a224a2492c603007609b41378d351de204dc209805f28b9033e695837d071e0b1c1018385040a25cca2b944f12e2516c17b823900560f540679469124a2604a238d610d5a35c2492c3d508c2381a067d44f03fe24946b18e3d0196033c4b7545ba89e259c1028201024e080c1028e8104725192a27d45b289e358aa2bc9731a560df41c782c70aa6080c1c28541040a12341ea802b04720bdc6cb8e8112ce516ca2b8d62a8b70a9c1558e3c9d033a0416b82d31cbd3a062a985490a82153c6bf82d52341365e1028201024d25ce695837d071e0b1c2a98203070a150410282011d02353c7428e3112e60ab424683d5005608e417b8e4712ce0b7c0938d829a570df41c782c70aa6080c2a082051b2e3a046a7892d1c620ab44b99463091925ce71882ad040608144b8845f08c239e473883d5005608e42da83f3087e10f4141492d9a9e3a041be838f058e154c10181ff0a82081411b91a50056123473883d708c2175c01d8e7512e624b406488d528ee26fc1f080a9102e34ac3c0945aa8ef10442098e7d04f634aaa39ce4d05a6361aa2bcd4d1a7a352c16982a912cd365e6cb837d071e0b1ca2b855304061504102946d05520aac6a58237234a00ac246947328d22742a3ac0a90c7e1132a39c2ab07ae356410282030552352c8d28d550a82154c2468d4d071e0e14a3982f51a7a0b4c32e898ca8e701ac30594611a3600d42099471840a08040939155059604a4999546fa42a022aa36c37d071e0b1ca33546b87420f0a4b8c203040a25c44b9802aa8d351a422f845b1aa951a66ae84611d5d519e101820512ea51964bc802aa8c70f544ba802aa8c3052c8aa4d9786fa0e3c1638203040a358c6cb802b046e38f41538974a52b10b421582829b2f0df41c782c728ae39746b1820504020f541eb8eb51da200ec305806b252a38f415385df23da365c3df52958b66092a6cbc697252e095494a8d96a8b3052c08e54578aa6080c2a08205047200ac1ea83d7091a515c6b18eb51da200eca2c8e3d04da09bc69a8ef1026e107ca2fc05f0bfa51762e89348a8b30f5475a803b03fe0a9c4b98925019625be4b78ef107aa3ad42ef803b07ae3b4413a8d35082651624b7c8cb07ae3b441ea8eb50822213c4b787c501521dfc69a945b80be022aa2bc5410aa60f5424683d728a60aa42ec897328ae35546ac804128b635842fe84112347468c427545b8a82154c1ea848d055225cca2b8d5508b6516c6ae545785520f5401c846108be3abca2b8eb128b71a944c0545980be4e12a2bc2a907ae0f5475585d90bfa213ca2ad19b10da1892a29c3d707aa07fca2982ab12e62494230845f01963abc71a8eab119609b41378d2d1d6210644b784ad1301514e10181ff1aaa35646a585d704d609b41378d511a36358401a841f00be17f4313886d10e6459c3bf83e3011a13340ea81dd031a3502a23c37d071e0b1c6b186231a9e3594358944728a335946b185cd06fa0e3c1638d4f04060e141028d4d05ee0b544b382a91a9608dc8d2802b1aaa0f5c6ac806b082222524b3c203040a259c4b2802aa88f17e42e68203040a08e401583d507ae35546ac84110c4e21ac8f892ab288e513e1548d4aa557081410191a51aaa17e411c944b00560f5c6ac8411255609b43138d3d1a3621cc01a805f0efe022ca26c12922a9512e1028203234a3554016804700a2346c6a0841f0c4e21cc3bf944903ba09ac6a85449840a0804047938d0252047c69e544787ae356420892ab12de34f42569154a88b0344106544384b20d9414346618cc2199c2e45441a2661ceaa1fc39d067a0f0ca1ec7f3100950ee39a864d0aa950e611d823905e950de0de81c3005550d62b481f9105150ce14b82faa8630f541ec8484a85f0ecc2bd81c5045150b61d981b3044950ae2bd81b5044d50a62bd81b50451509e1d981c10449509612c9245050e0e2435182f6a84743ac8b18584a84343aca0fd1630b0d5076110941b8f6a1612875c0c90419437625b84889eaf43747ab841321d502463508090a833103c20e8f3ea82f096417c51ff8da61cf48ff84d4a82b1384243464b8c96115a26ac4bd09a94f9605293e4a81b0c04a0653bd86f60ddc12d93bca82702940ac54118be2092a17ec6f90af21d4a17cc2fd07060be20c2c185256d503e8b091d0a81b0a34159540b84b20d52a04c75d280f1a34a00540584b24c1c17b54038aea1d6ca00c3b90ea94ffe45a8742a7fb443c3a153fb81d6084a9fcc28d0606494a9fbc4c702d14fd60848a86a7c74f8c45353f3875e15c43a253f18d86132a8c2c10323094fbe37d8752a7db1d8c3f8833ca2a3454419548358946156496547ed82d608423f3c25905ed14d619687e70fda1fdc41a853509a94fae32e873ca7d31b4c9e353e78eb21a348d953e586d618f414453e3907e13529f0c6690cc617229efc3a30e854f7625293a0a7b71b4c39c40d981ca036401553d98a8a122a9ebc45509164f5624393d38bd60fd29e8c6db032e))) (q (q (ReplayFast.packedGroup 6 0x1146aa944f1a9603146b086eb0e3a35c2375cd411a96034e1938d68818b175c42787c523362054436909b1aba111c9448d5908224932002cd490bc6033c016837d071e0b1c09b8005018a1bac02f80d302da364c6cb82cb05e63964305825528e21f2c209919b1d62090402a8e3a82db017c2e684190bfa4d22069c05f079e04dc155802d015e1f843f28eb100aa014c71d8dc1045e09043df87c30f8a00343c3877f01a605b404347e5826e104c3f247e18b9a10642fe924125d51bae01686eb026e0aac766887d0ef61f2c3f08309059624940298db91b2e362c974938d1ca2075c0ee861922fa37844c0c3471d2524962a98541091a3aac230841f14c230bc2568c1e90fb17342a982030a9215042a7820522ce466c1208e39234a3aac230841f07c11bae09b82ab0aa6150410282010c2e46342068427091a21f4492812722aa0bcc25686eb08c230ba375ceb10dd63932492c2ab1b0e118453084ad185d21f609b87e51d6209ce95192ea818b001409b82ab0106033c016837d071e0b1c2a98541091609cc22f94691dca015480a822f26ca1efc3e187c50fc61dfc18482cb1b2e054c6c78059018a4e32139c5530a82122c09b82ab01060df41c782c704e51bae02e85ff28e110d6206842126ea3b32139c15914c100162f180cf005a09cc2ec8723086a001402f93850826105c7578eeb00a60c9c6de40058aa6150424585d9262e1f143bf87c30f0e1efc11781370556020c016837d071e0b1c492840d000a021c062815326ea21f2062c02d03fe298451a88c908be51a40628053001a05b46de4005800a016406a845f0dd524962ec93170f8a1dfc3e18787026e0aac9c292eb000a035422f94691b1e3b242159374886b09cc2ec93170f8a1dfc2f180cf005a08141009199124a4e14975805f00ba362c21a8e50924b1c8c2ec93170f8a1dfc09b802d10fa017c2098087124a3af40298dc90e5a077475149258e5a0c8c3938ea890fb1c9c77046eb9b1e4dd476442738556033c1be838f058e080c10282730dd6469402882790e461e162a08553091a07fc2a784e50f0a2d2c61486d302f637223c2c4611d1e3af41928db48dd7020c13f87291c89184e1f086eb011509ce2f1826f04e610f61028201086b0bcc093427384e6178c09b82ab0106033c0168d7d0c2602bc35284350ef61e1406a84611c6a10f443e443580b200b40458435271921f60418459029e12ca139c26f04e638ca3f2c4612145184e1be838f058e154c2a0848b02a6405422f8a608bc70e3c1c285e305f60b2c067837d058e081410086130fca00b443e89251a3601240238d55289e352c2eb830923da25c68cd87e0924b0aac18487e110f2466c96a8241124a01540248d26924b34b40238e3490fb154c2a08d651a6e0aac024848d1d7211843b2c09d14c1184e1c783850bc60bdc17d82cb019e00b43b2944f0c2617648f687c30fc60c241c78385289a0bea3b2c38f070a178c17b82fb019e081410087650fcb04a408f476580a2081410191a5059600b4100876510fa25c449282ab06121f843f288790efe4b540438db503aa075c0ee8ddd1d1e25ce1a39264924b3554209892492e3081410191a501161dec3bc877d22ce47c43f18309055635546a085d71eca35a495587231ac121f61658d651d720aac1378ef5083e48323b2c20504064694002876510fa023c3bd877d22ce1e143f189711aca4b2475c497180b6017c4b88309055635546ac85d70c3e0f848ca946890fb016c02f82050406469410081d510fa25c40e581c912e60d1c6dc81dd1d2525ce02d84fd12e3190c6a28ddd055611848b2487d9b8a07741358e9e8ecb017c206892510fa1d9476a4925881a1d946ac487d85560c243f0887925aa3aac3b2c61f24b9184e01685530a9215042a7944f1a9638fc09b861306121f843f288790efe4b5471a80531b5a21f49be8087081a017c3b2487d840608040ea81dd03ae38cc6e983470391178e43e85e31be922162b5941c886b07740ed8dad1ba6014c21a8e35082638da3b2d25d1c71184e2fb861f0c2638dc71d805f0b9a10649a446b9a5be022a2f1c5e310fa386ca2782410f861f8c49482050402049c6bc45e3924a033c43e8e1b289e15042a485530a9e22140168d4b1a3617648f687bf0d2e178c6a6860f80ba49f22f1c6431a96176401691ed233621b43df8797045e005400b89711ac2184c1398d5112e635541e6860f0eca1ae42e485e3064635a2307c6010c0635b43078d5892e735446a58053064235024b8c5f90c4e103420f84191aaa3564029934d225245b46a08d4509ce0cc402d81d724cd24964928d4892df08141009458924b15042a980cf009212341be838f058e21f470d8643289e081410089250bb209043e1887b0fc64b5432f9469125251646c3492985ae04b41844925809208141008e3508c2301c16b809d023a35f243ece1b0a82154c1028203234a1234067837d071e0b1c0288047040a080c8d2802d124a0aac43e8d2d1b6a04dc4948e4d125b0b54302805d06121f7c12a4929840a080c8d2826b04de3a3c75881dd0bf224a494292df26f924a61c2838b081a10642108eab1d5e45b4894861f232a13ec1a9487d855607fc23085d725aa301c5a5887d05aa20541f083e502f636bc68f826f083e3702492c643008e081410191a51aaa) (ReplayFast.packedGroup 6 0x6661be838f040a080c1c58769234a0b04069840d1bfa080421084190d7235747c290151d9208bc153936526ea4c643df87c502a6363c27e877f1192291c05780591bca06649c640d38716080c10280d309f646943b4c769083e108475747699a62106c69644fb81a60e2c6fe8205040213ec68d8d371a4e34c4153936502761f0c3f18929061234741658159023913ee1018205083e108420c86b91d5e35747c28ee7202a3b241ea82a726ca1f0c3e287e30efe0c2416a8e5504724d340158de500a6033c6de40d3871610346fe800509f61da420f84191302352c6aa85eb08ee4e641f78d4109be034a4c0c5a90c463bfa2d4c5530a9215042a78e390b523b523b4c4fb1bfa346c69b8d270b5317e42e9945526c913ee1c5840d040608148d284fb1a3634dc69685f9082234bc3b28d1d040a080c11b83d70056014468f80af234a34b401d85d1079a496c202918f231a34e469084e70c3e01840ae8d290c4a0cec2d444fb840a080c8d28237081a37f4002841f0832355475583d700561d9427d86ab1d891d961c78385040a0804093918924b913ee0288db5026e00bc75c838f03fe0e1417d8d87015e016416b89a316c6267c0b781710ed21dec043438b9bfa348c6e98ea9005e04dc27d838b248626021c5c4fb1a461d941c78385040a0804217838b231a187c17b8127029d06ae6cc8dc51bda21a40ae81d71cbe06ac198917c9b93016402d91951ae9260609b802f040a080c8d282011daa3aac97285d110da21cc8b3877f07c64df404584cd03aa017402d8dc91ca237846dc81c903ba260227dc765040a080c6e991a51dd63bc46918dfd1d5204dc017800509f63b842f190a30bee1864728805d28e2022c6c587790d2e21a2851c5d10c921a549128edd0bf6490401792eb0116362c02e82f31ca13b862f18ee09de3178c7554eeb9a4637f46e98ea9026e00bc1028203234a017c045877f10e63bac92685cf1d7a1c7c7624eeb9a4637f46e98ea9026e00bca2f4ea99bfa00147548ef09c7b17ac71e4dd38eca37f46918623000a374c01781371dd642ac2178effa2fe0a0a775c5fd00be3ad4045877f10e6189c98d85cb0b9e38d47208ed1887611dc26f83ee9ba737f46a585d30066374c7688ea9825245547544dd39bfa178c6b2838b0bf204a431392df1dfd1d966fe8d23000a1ae47758dfd1a46428c8db85530a82081410190a3234a121c00285ed046e13ec1eb802b1ba619243b24dd39bfa348c35c8dd3214737f469186b91c8a42ac8b28df49c8b00bc92144fb9bfa348c00284fb0d72428c0178e45236e490c855c6230aa615242a0854f1c724dfc9a7805d00b2016c76a8e511b16378485592b1868e0a22955ceab1d6a38d28dbc02f0d72188c2a982030a8208148d28487089a46dc75592438bfa48128dbc02f236e517c76451b7846e00bc10181ff040a3ecc22e84dd102e26fc5b985fd0f0200ac9be805102e236e2722c0051bfa348c27d90a30d7245947228df48187030c0064e4589f600146fe8d232146490c35c8dd3a2ca0f5c1018205046e469401580511c8a3ae46da8dd3236d3c1e2df86769ba700bc436887322ce1dfc9be80cf03aa301c6e94e4587ae00bc722886d10e6459c3bf92ab1f664df406781d5180e3792722d2e5263617dc2fd8e451e0d490e35c92a324854aae1018205046e469401580511b7a3ecc6da4dd3840608146e98de5234a3ecc6ee5243805e4df4975808b03aa017402d8c071baa10f46ba5165805e0a9c9b2937f0f861f1402c805b0fc61dfc184937d059607546038d971ae9428e35c8eeb9dd63bc46a5803325463bfea24808b03aa016c77f4ef19dd60f5c1018205046e17b48d2802b1aaa00b40288d411de2512406781d51dff301c6a24ef18ef61dfc8b388731eca4b9498d8d691aca17ec2ff86491ada353435e92189dd7080c1028d591da217f402f91a51aaa00d4a2e46b9827a04dc6ae44fb9a4637f427d86b9026e352235cc0050d4237f42a985490a82153c35c8ed11dd638e49a78ed49dd700bc02f8eb501164d1c71f4ed19a96356475ac05f26b51ae600286a1040608148d28eb51aaa35946ac803525ca017c35c4eb5840a080c8d28ed11d723b542fe8eb49da3081410191a50bf2381c75ac02f263621cc3bf8ea38116017c70644fb800a1a846fe842f1d450e2e8aa842f1bfa0e3c1be838507160bec7548a6f1d02187c8be9129232a13ec1a9826b05820c0452f4ea9826204dc69e4ea384020e3c1c28205231a187c17b81271d02317a74fc06b11293976057812d0f15391627d91709c7b11dc0484e33a33e26926e4c20303fe01440c64d638c92486269ac23704720a02695c5eb10f9301e101820109fa072a530c5d10ba639c402a8e30934b17ec314498d840608142e29242924b17ac21d887d88ee0fca3f0c203040a4ac23c2c5b70ced1d961218672800b00146fe46eb827611745304005800a38622f1c42f2511033e02d81d7010d0316057812d01a900161be838f058e033c2f180051a4603140248e070a82154c024848d008a0aac23086eb0f0a36f409d87648f0b11842a08553091a111c9448c1f1b7210446e087230e5a1e12375c7e1088e4a2460f86eb0fcb38342088e148fc30274530813b1c211bae02480450e4607fc5a585410a9e13940bd8c28818b00b468d8049008e)) (q (ReplayFast.packedGroup 6 0x29ca224c20303fe4a2a12bd36512e20c22069d2df2509028e20b933a813f0b54969927c812300146fe8d49025a04dc6bc806d1a45001600280d3013e37f46a4812d0ce5001606980910152028c6fe838f04060df41028005005608dc16088d5118d001604f80d3012210cc00287e5015602a4224840d1bfa0e3c1be81ff117e230c6a48e071c2a38342e882570582259c06888ca84af09b413b8df91c0201ac1b0825681230014069809f0fca0df41c7896b0582090c3f08245046e263404886650b920f5c13d866b0dd6272a4b5c00501a625ac2f68047049525ae00280d3013e1f947038dfd01a6027c0488d4908b200ec6fa82a7271e1f0c3c380c50ce5259e6fa8e0710fb01042ef8d2f271d19cea308d788123027c002837d071e034c3398047058221f404887e51bfa0e146a48e1b12ce0bec17b876504ea1bac4b54967808e37d4153896f1af204b416b8a5e90fb0014069809f0ce6011c6fe85e110fa1a844b3896b9c2a35246fa934f1c35259e00285e10b5a027c00280d30fca4634375487d81a619cc04f809d096519ce10182050ce61f7e2d985b5005519ce00280d3013e0e3c101837d040a21f401585c10ce61aa413d8d208ce70814101887d00561704002809f0fbe19cc3558e2a8fbf3524102820310fa00ac3f0800501a6027c3f28dfd071e0df41c2829d058209b44b387df1c9a25ac17b89cd1d71259e1c7838512ce39641c7838505ee3bd44e6c2d513251f7e1eb838f070a273417b896f1d0226242088e511b163b5497487df125127363f0896b871e0e144b3c6a128c20bd494f487d800a034c04f8dfd071e0df40ff8385046e08e42e182c10ce6024435582f712de3a044b38927131603446b847e58bd6012421f887c8dd71f94703409f81a6027c375896b04ea3b924b5c0d3013e08e44e686eb1d5e17446ae8dfd04060814138826d202a4c5c8cd886d12d600ac1eb8ec9147710442fe931a92d7405474b8045064236f2375c5530a82034c04f8239139a121c6fe838f04060df40ff82051a9204ec13a826d058234b41eb802b008a027405180a114761bac20d896b1b6a28d40b88a228dd73ac471d82a70dd534b66968eb11c763b3422e803b054e177c8f6840f1a5f457c1f04d2d8aa615242a0854f14f234b47d984dd102e17f43b793651c7134b67558e350bfa34a693a936494f3105420d8eaa92d734bc6aa476782ee47fa04fc767013e29e246acd311a91027e3b3809f22a920462169374813f1d9c6fe80d311aa0df41c782c1013e204440a80a926e920562a985490a82153c6ac82a71c71204604e94668ecf027c1be838f11aa0b0470880d31bfa00141c282f512d620447408c1f1a3e00e41538d2726ca1f0c3e28787102a1d9c7d994728ecf04ec2f58049139a231c05483f308b203146c580490fc21d9a693cd9305a6396268fce2f05a635f260fc649241d20466fe896b070a0e3c17a809f06fa235416080d303fe20442de8965124e0a9c0688e3713161d9c8f748119c2237f44b5813b070a0e3c17a809f01a6080c1028d271021297e04e8a5a939b080c10283d5009200aa4b5c385071e0bd404f8e1101a637f46ac8d4d1a7a04d416983d7040608144b587e10056463405488ce92d70274539409f9c22034c6fe838f04060e141028d2912d60bd404f8d4d1a7a04d41698991102329cc04e802a813f0e141c7896b05ea154c694837d11aa0b0470880d31bfa00142a088111a3e121c52f845d139a34b41538c1f013e1baa696c13b1c5e4c2c6be860b015e0b4c95c49cd840608144e6802a9a3f0e141c782f5102204ec1018205009200ac4e180a911ad20461018205081e297c02487e10056170c69688111d02264252fce351b0e393415382d3181125ae694837d071e23541608e1101a637f400285530a82352453c8d1f1a6e121c4b58415081e3ac24b5c13b03fe25ac051809d14772a1451d80d114bd25ae101820512d600aa69bc203040a01240158d2d12d725ac054915492d725ac698c2a71be934b6206841527a638ec26f84e11df20c9c6e04d1f800a19241be838f11aa0b042f08d1e94f30e3c1c28a789a530df41c788d5058238446fe80050aa615041ea84871a5235546a6840f0c1646d46b292c721323582694cd2d06fa0e3c46a82c10aa615041ea8487002e38440698dfd040a080408f94671a5234be1538e349a5311742078d289a5b0df41c788d5058200142a9854107aa121c7088dfd070a0bd469689931d024b1c6978e591c9a17f420a84dc9a5f182c1698d87081e13746c94d2d9a9a34f4169899291ab38441028203234a154c2a08487046e034c023802b1a4e37f46a48205040608dc023802b234a381c09d845d081e2354694c0a9137d349e1eb8e0c9a430b043394d1f8d3a19c268ec08b242a49f2282c05d0a0a49f2069c0d31a37267c70a41f1840607fc02881f1031529e617b8d96934700bc01a8d54933f1c9c715498194f223261808a688d73180c90240d5a3c6035227dc033005e352a1c5c40d08264a24766419980a25042069c005071e080c1be82050716034c0cc84fb234a0b0471e44fb881a4a2427d841f08323bc227dcd2f082234b20ccc00501a619241c5840d1bfa0e3c101837d040a1da42f591a50582066468d8d271a620a9c01c9365082a1f0c697878726ea347406284590ced) (q (ReplayFast.packedGroup 6 0xb4001803500661c4c224878b0b5201dc01583d525560af4a08810b1d7911262a981ff0a9215042a782051c721124755471383fe081475c84491c7d16a60ff82051b0e11246be44fb818638640ff82051a5610d601684fa84e705248aa4263818638640ff820504c601742ff82731cea3a144498d83086a481427dc035006639c4718844989060af407f443580ba003c016947084e7098c70d85ff00ba4822131c0c31c32394475a8e2f03e317b415e804d0495042e2e7923e818738640028091001e015c085826300ee030c0f882731a9a394472f802f2676022c72a877f10e6249469c4273800a098c03b80c31c32042c0f8827300ea015c04885ff086a00bc6a78d591a8a232c6b28e9f242e173c6a887131ad110d62ff800500ae024404587790d2e4c7421a82d5240a39d221ac5ff0122481476a4273800a015c0488e7d1ac2396477a802f1a3907c6002800f0b5207c46ce8ecc83e3106469e40c3821600140078e19018607c42d48d991a7a3b320f8c26304e63864324800500ea01dc0858057012207c421a8d591ca23784017808b0ef21a5c98e92610596355476e44358122001402b810b04c601dc03a8e190c9209cc0f88e451a9107c67668d611cb2379c017860b10ba022c77d87791a963552061c2731c321924002826300ea01dc0858435018607c47668e591bce21746aa8efa83e3042c1318435000a015c007809103e21f443bf808b011e268c017803103aa11246a041f18216098c139843501863864324800500ea01dc6aa81f11ca237849308edc83e30014131807500ee015c00780911ad9030e002807500ee015c165811501863b3472884fb2639030e002805701220f3c0618d611cb200bc30593328187001402b8091010607fc27d931d1c8e35346ea937f005e38bc4728a4301160a1c3bc877d03e21f8c6d7830902ba030a27dc00500ae02443e8877f011600bc6a44435886a3b9420c8ec884e73864324800504c601d403b810b00ae003c04886a11bae38ec13984fb059638f4048800500ae042c131807700ea09cc72e8d611a9a232c2fe931d0d7a1a5c6b4886b1fc939760028057012200bc04587790d2e0014131807700ae385498e8df89c7700141318077003a007c0418e190b9217b41414dd79c321a8430a8d6d1d9a35647288de11d923b74017842128de49826b6ce19119600bc6b68d9d1cb2379c42e8efa9adb10649af48cb9ac235146a68d6d0832217227dc2631c321a840418201119509ce7668d591d9200bc210935e84c7042c70c826309f63b346c58d5904e634f62108ec9081a107c6f68eaa89f7001402b809109f610642fe93570bfa106469e92831bad20762e883e089f7001402b800f0122386473e8d611b2600bc6ce808b0ef21a5c27d8de700f639643c4c60b10cd13ee70c8e7d1b263584002800f1b3a397477a86490122015c017808b0ef247c413185ed0216007c041819710a6020477d8619243213ec16586f10d3513ee70c800f1b3a015c017808b0ef21e2498242638216001402b80911c3213ec2d4808b0ef6466c131881c9187096c17a481d9d9a39d440a884f1c6d098e04884fb1c32042c2d49243000a020c141826300f6024402b84fb1c32042c2d4808b0ef247c43bd919b003a39f471d8d611b26379c9c793851cba214c75885dd1dea3bec40e8ef88b53486c002800f118616a471ec4191b3b366420b8ee48b533b346ac8421083e3b247558e3d0b51366620c8413124a3ac2695c8c31cea39f474285f92409042e002808300fe042c1414839884e34aa339ce7d083e39c2085c385000a01e41c7807f05ea01f402b809101063864143810b10be349c3398e851ce2391c6c18e7d1a9e107c99a46738ce636746cc8d931afe20e46c34d9d9bae1de43bf869710e634e4434933d1de934e672c8e5f25ca3932693c4271bd9217e32486170d421a52339ce19081a37b44d1867310be107c7268ddd03e221a46da87d10efe033a42fc673134635846f38e591a4e34e2339cd93083e361a085c083000a01fc143838500f20e3c17a807d00ae003c048815310be19cc0858d930842363a085c40d010638646ce84210ed237946ae8e5527a600bc05782d309c2042c6de8779019d36766b08de71cb2349c0178d39815e042c3bc81f1019e3702339c07900fa01fc02b86731ac2379c6c98e591a4e34e2339c07f00f219cc00e8e190c9217b400f86170b9201e403e807f00ae3a1c6bf8d751a7a17fc017808b0ef21dfc34b887324c2189c6cf85cf0d7a3672743c07f1bae1de434b92e91bf1375e9758d4890bf001403c807f00fa007470c8e471b0639f46a78dd71cf217fc0178421266e4bac742877b0ef21dfc324861722ce1a5c4398fb324c239c4745885f1fca3a1a6f6c4772339374e02984489b2f11f49154d71a2aa051c00247df840608143ef4d558c2a1a526a5c2cb0d2e095269cc02f25d602bc08587789a6f0b4c0ed8333271a48541284d31809e11e49154d2f88260ff2696c203040a08e403f802a9a43177c020921123d9297e0ed808e89bb017404541a188361372085c2310f121a5c12a82510216168c0d0800c939b10842ff9358931b1f848c649718ae208824b7c0791b2d10d620b843492d71da4a2e8eae92cf39e4773927d1ca9235688a83c29197056409148c39cfa106473a46739d02) (ReplayFast.packedGroup 6 0x6ae1318003018638641c781ff070a08141ee81ab0892003c02b807905ea1dbc23e885f1b2e03fc094829d057a022c6908e311a3e16a23b7ce790f163952224c1ab04c6000c0618e19089209ce1398e5500ba1dba139c38f070a217c13982f48edf1df42ff876f28e21e2e6c7813128de21a23b7ce19071e0e143b7477d9c320e3c1c28e471cf201742ff876f90be51c417a4449835617441ee826300060f5c06180830892391c73c805d0ede0134141476f9c3211f410181ff040a365c01580ff025208dc14e8d211c61112621e8e81089201642d485e98262022a2d4c7790efe1a5c439931d1a7111266bf844909f7017444a443d8106040c8aa8449025205242fc8e5500ba25aa0d5c26300060f5c061807f1a5a012c0d581291bfa04c421e91551ae510f621e81290c3e01fc09884490b5217e443990a70efe05dc046915509f510f603f843d0bc639e40988d8e8357030c00183d71a5a0134025807f0ba2098c70c876f035636b46de92e508fa371421e86a11ae60164690829d0ce906ae00183d71a5a030c025804d0ba21dbc03f8263010638640ff85e90ef61de48b3919b0d2e1e5c3e083e3035610f42f19015109e0a749b541ab80fe0f5c696804d02ee012c041838f03fe0e143be82fb22da0a241b28347035639e4217817b156506ae30f84fb00fe4b9477381ab085e139c894477d820616a22f4c3d71a5a012c2e8876f0c3e01fc045805909f610f42d4d2e5089113ee02c8dc91b1d11262a985490a82153c8d082731dcd098e00180c304c61124007804f0096013427d85a90bd210f435e85d10c561dbe007886d10e6459c3bf83e30116023c02d81d502ee301c6d246bd840238d46da85d31d7217e431388730efe0c8404780cf1d1e07544b98ddc8bd3003c02785a9009a012c1eb8e190d7a38d46da8d870ba60164045877f10e6189c19385fb0bf23af476085e91d711af600785a9009a012c24883d7010638640ff876f23ca11640ab80fd053a1df43bd877f233621cc42792e5263636b42fd8f650d791df604580591af11dbe100881722ce1e04436808b011e4c6c02c805b03aa17ec6ba8d9f069a499235ece3f1c8639042f4c6490d7a17a490c45a9840204a409e8133244e360a27dc449001e13ec094813d0266461a27dc449001e098c00184fb0116023c02e805b03aa301c6ea44fb81861124026804b009e005413180030efe21cc27d85a900ba27322d4c77f10e61dec8b383d71c32393469c8daf0c92185c7b2931b1cc617ec2f48e670d7a172227dce351c5e17443eb444984c6000c1eb80c31c32080c1028d2d0892116424184fb0efa1e2c045877b0ef2459c34b876f23ca38d4726823710d200ac03c85a88f17080c102805700ba00ac11b8e2e8efb000c1eb8d2d010608fc14144fb9c3207fc1028129027a03dc27d915f0edd112600183d71a5a030c0418e1903fe081421ac0ff057a0a0a131c00307ae030c70c81ff040a00b401a8033086a34b409e80e5090603fc14e82bd1c5e3e3490685a9059625ba072ce350bda0af4125400381863864001826301ca00b401a8033006211242418e06889307fc10280ff057a38d46d685eb09c20fda072ce1903fe0814072877d0f1604a407c8d9701ee1f0414e82bd102e112480a478b8efa0394921878a8f83116440e810a8f1738640ff82051d9211f46cb814901fe362c14e82bd00b238dc04587c1109d1df6072813d0efa1dec751477d827a38642a981ff0a9215042a7820522ce466c3be8e0723ca116407f829d057a213c9218e388efb04f470c855303fe15242a0854f040a17ac24183f701fe137c14e82bd109e38e4720805f0bfa173c04592df2661039670c800f009e012c02680e50efa1164073878b22ce2074755810b1c6a206e09e8eb481cb0134025800f053a03943c5919b109e37d23c5c78b040608043bd881b0116023409881d51c1a17f41ff84e722aa072c6b981d71ae91e2e102820100be017402c8e511b160bcc08e477d809a012c02781ff040203f4094877d0ef6022c047805f00ba016c0ea8db91c6e39446f0832112e63a4a3bed2ab22ce490c6dc8e3706423d9474987251db1098e70c81ff040a39d402f8263086a022c3bd877f22ce466c43984fb0ede03fc530924c8edf116423e84831cf2479473844fb9c320a7415e884f1c6110d60ff82050869098e02f8e1903fe08140948263005a00d407c84831ce1098e0948e1903fe081413180f91b2e03dc22c84831cf20a7415e8e7123ca38c440b84498ede213a131c1290bfa07fc0268e310892013c7388a610bfa11648d583e08007030c0418e19000604a41318e751d0a017c27d81ff040a03e46cb80f7090611343358ccc89f7298491f444981fa0a7427d4263825238642a985490a82153c098813d04c611248d08ee71b2e003c8aa44fb909e47cc1fe44498bfa38640ff8449021648ac07e802d009e013414e8e350ba6468a224c5fd00be48f497242639c3207fc76a8ec908fa365c69880fd005a0134755829d1c6e4b948cf884e8007030c10181ff0402098c11c84fb0006490c76a85f908924b942e8886d10e6459c3bf83e30116023c266805700b607546f081c9068e3a4c0ee92911b71112670c8203040a3aac1ea804f0056112402b93588e270af480a410b88fa120c75740038472386410182050002))))) (q (q (q (ReplayFast.packedGroup 6 0x3db26cec3b922e53666084822099cf2e4c2718ce69b27048c6c94d9780f6222a6c9cf971b1f31dc0848bec9b1708a488c80750241361e88a83be87ef013c1fb4d838afa0eec2d4822922321be403a92fc9aff00840e74d7d80da10d26bcc307189135d62be83bb0ead35ce34885c89ae30c148e948cb8abe232a6b6c25901560a1a69ec65d1a7935a61ce91329acb202c1e14d618ade08826aec3a1044135661cb80f5058d35560cd821c9aa31a343574d4fa3a2494c456836f10160f126a6c7d92819352e0d2856f043d352669886ae87d30fa42fa4d458d9a4a926a0c6f50dfe172269ec0cd056534e63ed88009a6f0a441614d318d0e1a2c2e44d2f80964e02696c05d1a6d34ae2ff92849a3f105491f4d1d8bfa4cc268dc41b091d301e20892f48cf3004433c49a58b9e2692464c305119129e602f8d2e819f00c40674a618ae24eca1a1c1650685287e0319296851f08cc14747fb87a21fea3fcc3d10ff111461e884508fab0f443ea48698ae221a241cc3a9107127360359386938701f4603403f807e3d92283c6170a0d268e1cb939c933f014c7d5498d80fa4d324b9c3d724b5214e034885292df180c16b92d6909b07fc426422b840208aa0fbc5ef03ed207e222881e92d701fc894496780aa4922474c3b90d2209748a748e587861eaca2248d7a33a206416048cba206085c05a9174912715c445088ad222622bc405822127e60b5c8e94869875e1d0a433c1730415217612c9244907315b49d348158dea1bfc33047f58aea0ed43a947e1860e0efa3e0c571222622bc10f83370e851e5e2b485848f170974345914e8efb03ac0c2476f833644023b4c5670b091d9634687138eb20402278c4f1043d1bae2b7819d043d1af62c28681a37a1d0a339c3b1272916a62be83bb0ea5154e0d983b3069d152617b82fb016a1fd22a0c38306ee19ac163450580ee48ca27dc561042d138e065820c88ff0ee4346875088df1bdc954443d877615f408087530d124aa221ac3bb261d0fe6237847f0aa90e2e321868084d309a411442dd80ba4c72131d1671f2107de02984e28357111496c410b80de057c0f281ce81cb080c10281aa818717ac7684099a5ee0952001c2dd000601cc21b80e51319024605681f30501000e0018d231a36026470c80e503ee024400288190186080c10289c3138a00aa061ca791d921044757409183ee039468d80991c3201c40368263012239447648d8b25d20b4c09a87cd07161f8c53c83090bd6206414e824b102902460368d790132346c0fb826300e201bc02b80e51c3207fc10283f9071602540488135103203dc07c810b1d5e0a7422c90150ba2030a1fcc3cf1c32104420a8eaf1caa37942f591fd103208c497484e11aba1f2c9918dbc871702545434263870a01c41c7806d05ea080473a8e791b06105462f8bd5012a4fd20fbc0e50132267c70c838f070a1f941c581f7000a01c403682f507f2098c6fe43f980da35e2131c0710dd637e4169809514dd02664cf8203040a103413182dd0886111c07280991cfa3b3477283f9086a396411c802b1ae2364c09a80a911b510d61fc91df1ae2364a1fcc07100da39648ef8d9281cb003c0218004813303940548098821707fc102810a813338640ff82050132042e15e80f681cb02642068e19071e07fc2a483850a9e081405480f701f20a7422c866501ca042c02b807100da01bc21e82f51aaa142c0d185d301863aac72691df1b0d042e0ff820501f2116407b829d04061f84085802b086a174406188e922aa0fe221ac8e922aa10d2085d1550215030e02080c281cb38c4738804101c9042e11c8385040250e4085899111ae253474081091b05098e0018d2304c6026604c800484c7386402180a904c51126436919b04e510f62248e1903fe081407b82bd087911262a985490a82153c72f8eb91dce3b5499791a0887b3a041c7838505ee29cc1fc843504e61efc34b927d12ce04d46bf44359d5e04d46c343f9a02a04d46be438b829a365a16ec0031a4509ce02085df23d9098e0ff820501ee19ac07c41f78252365c0484003933e000a085c38f070a479a072ce1903fe081407c80f708b20a7415e8e310bbe030e1f0915f23d9021e0bd8177143d000e0418e190186000c20688190ce6021c20c8421083e1da40858eab01ca003c0268efe81cb0f5c70c81ff040a34b46cb80ff1c9a052414e82bd0bfe361c71a886700661a6442740878006030c70c840d103219cc04181ff040a3ac4209841d1d9a3b941eb847d010e34b421a4087883a3b942098ecd006a10341c78385001e012c072838b1b823bd43b28d9305f601640fb80870a0a1de472c87970c3e44a48b6919509ce0cc49338de683ef07540eb8c071bcd06ae11b804d00550396094813122aa364a001ce15018638640ff82050006098c0d5802d006a00cc08580e501fe112438941ab84c6000c0618e19035607dc16e827303ee0f5c1fc8d2d009e3bc475742dd8186000c13181ab03ee0f5c16e8d2d009e012c0268e710d7a04a409891551b0d0b76061800304c606ac0fb8e190406081416e91a5089240547738e791caa174c27d42dd9c9a10f402e8e711b0e04c416e808a889317ac9a242dd9ce23a042d441f79c32042c05f81f703fe0814007805700fe01e407f922b0ede0af409488391c6a022c72682dd1b0d) (ReplayFast.packedGroup 6 0x200c183917f18020e841e247e187122172261d1ab0f590abe26182af17150b86146839f05c21d8c126830b0aa51ec63ac8efe855f0abc3f08e19019243ac3d787d91b8a1d946078da525ae0d743d8828d18b1371615787e11b8a38661ae8c1a9b8b43ac3ca8803060e45fc68cc35d19711f8615792eb10060f24183925b18350abe31e83671a321d643f08dc503664ae41574dc59b8a0d8c9024dc5a4a61e544018e1906c637123f0c3670c7a1f848198c0f240a09640b882811f8201440c592551af30c4442e4d1986ce18f477f8d190fc306cc3f082af90060abc60782592886217414080a1047a0e24188824b0ce616cc6fc42af9af20abc70cd17f189535e68bf8d711915346668c836707660e6410092530f6622b47168739064a0c8c7e8901f00a2062c92a824b00420c442d7885d26a934661b390548fc31e5487592750c9f149c61f44c3971634643d5864f196e0e7418692670a4e1f82260c4c309820c5a3d5c35d196d193e65b835d24b61eac92942ed85da193a68ccd7907660d9c97281b31a3215f437d875728160d5433d8e189a3335e468c917f10064bae3ca90eb186d4b966bc92530f2a200c1e4836316513fde1b19054855f096487587af0fb203241408287047e020c1578ff70516040c33942e386a2093417152d786e60c6415747b183f21ec487552d587521b8c9188838a59f1b2c39752c9862648a636a92289d7303cc070802b030e0c440d793be85d3444c4578eb907123a8a172c2e906de0b9271dc49f1c754ae63ca91172557082c954c3250e7117d61f585f4a5234a4440652978dae1b543475291a87a0efa945c3270e7149d60bd820a8fc330fc3f090eaa4cf05ec9f452659006496e1ce83c2a28b1e5488b91449d470ebc7515253a75a43ac56d4d4b874e352a8a2c20d228a1cea928c31f017e194c3fb828b058d49263d687eb0651490e0d2856f06824f1410f515da2ba0cb2920c6d70b9148fe011801501f148ce2a291189ae72ca47788d188d1f1a3c6b9522b801e0632912c2fb05ee01dc913521b8032003c07d52178ae20ebc10f47c1875e1f024b8c3af12e148462ae848d0a961392907cca306c22c523f0c7ab0fc1371655c8b2b1b8a45fa906c3c3222a3bc2904c29701be4c7a902c30715b547fe0cf819b17f147f633d810305f147ce3b090be9d933b243a250a1847608e417b4737a4a21cda7c3d0bb21420ab47c351efa7e60ebc2b893b0a3cf047ca1c51e38dc61d1a8eec1c1037600aa19cc3a90ae221a419c821ea3a715f48dec3bb1c8d46ee00781208c9f02e43274d7d9afa02b28dbc7b923571e940ef4ef987663be275cc571075e444c4578eb89b2704a46c951a1876a4fba8cfc495199546261d983509ecb0ecc7b25187a30e3662892d12522fd461e3dd83748fff0a04144807122f9119e3ff8466a30b222c142517f87460f128b6c28d055d45ae89583c49a7b4fac9288d3ca2cb15ec0e2822ca2bf0e941d68cb8a2ab093413f51338c7a1ada7fbc0c91fed44c63448750a2531eac1e144f1897a15bc278486f90f621ba892d1151b314446036807105e944162dd85c10d253b0636d81971d8142ae2a280dd0179429e0918f8ea14b444c10e4f4f88223d3a7c6c3af1f1935f60378d7ca14708a403a9118a1332284457883885bf40847cb82df207d405602180ac9fef0834882813e9d7b15bc1d78839034a3af27d9c06f039d3e3614882f5229e040c33d8f8d12e11e8e41e87a29f5710343144f9185860e5439993e09f1b44449f94f859d1617246a0826106a13d960e093ce9dff1bec2d44efb81de0b0277cc701038a0d4a77ac19704513bc62b891d49dd7117c39d4ee7873a0d841e14ee58386089a445c57d0776222a770c80323a53b762be81010b5208a488c867b0db6065c08191249b1f04a40918d8f1f4d3b6633582c4887b0404342843c9dab03247b64ed1a5e6138a766c0ab0961397e0948e5e9d93359445c4ec58c7a1ad2760c8691d7b444410f4eb990d24e5c10f4eb18f2a0c1c7554eaf8c7a1aba755c80307893aa634681009d0b0e8c7424ea3a7e646144b84e97a28e0832749c53927b13a3e71790449d171cd414a83949b3315c46cc4e878cf61ac2742c8a1115a3a063e08d64911b06c44464d619ac22d826e4c0f51b9134e61cf82e91a72474a73ec759236539e60d693be9ceb1abc35a866b0961358659f8d61173139c61d582209ccf445c39d4e639cc6082a6fcc11b1bf1358608483ab1ac1398e8a387389cbf048c6c78f989cbb2dbc2718c989cb32d842718c6c9cab127c8b54e5195d232149d28c589c9b0b6c3fb4e47a23202d46c54e458afa4482721c3952232390605c8d8a9c7f1eac1e24e3da22a0f126b6c63f1ad938ee1f384889c7344541104e37873e0e845df4e358aaa38c622a8d8a9117222c03b8ff69c5f0c146444e19849a3124644839f051a474c69c82e29c2b16a437d8d829bfb0e241bd838f1b7937e608c802a9bcf08a489881ce9bcb2bdc658819d1799378612c83508f4f1e9c4044ddd8df246ea6ebd0eb1bab451c39d4dc98ac208626e2c8030f2a43aa6e0c25b02360be26dad1031b6a085a6ded13d214a0e526dcc3a1073a2f32607c305060e303a6d2c39f1b4936d602580fa9b5f1eac1e44d4f860e353a6d6d1dd1eda40e40978f969b4b0e7462c4d9f8272)) (q (ReplayFast.packedGroup 6 0xedc3c5812904da0bcc3588651127650a472e8df9035a07d413481870a5a14e42a284b107ea123249dc11b02322dbc4db8df9061632ac0c38e788ca306a4157825d098a0de411b82430f2239d41d48651116724ec43789168ca3097415781a906f20a4468184c5046e090c3c882bb05e639d41d4811b048a08fc1db878b1bf2375413485430a8a15940b4865102d6063c2e486d50d921b6c3a188b31ef71fa4186832925723fda6eac1a9098a08dc157824304ba0de43c881971cea339e12686c7861a1b1a461cf791e1a3dbc7bb8f731ece227e2e6889e8f230a44339885d023227c48ee478fa3c634c2262c1a9076e0abc681825d0f1e0b1446182af1a0606a412e878f058a19a433586530c7a0a0412c825b051234d41db878b06f204a408c82f30f221aac26280a1015649ec1f994291baa39746fc81ad23d2061c7bd9331107222cc3ca911727b6339a7bdcf7b1ed23ddc7ba8f731ee2174c2fc8415233e456c68f4e5d875224ec95f8a109bab375472e52bfa63a20e28f4d3e123c737e42648168898b0b14094863d0f2219ac14082591a6a0edc3c58e7523c647a400b93e10de6131438f86c8a3d314648f451e384b209348f193310ada1b8c95f533199d6032c5cc52bf861a0ea43a188b3116a1e543f98b0d1fee0cfa8f1d20f1edd39d65b78af71cab0e8c43747919cea10348228f81203e423c9a790848f1f18f414483b7057e1e3c8b9867b0f2207b41124791817e0edc88c856507461d1445988b90f2a202c1e1820d1fed1e3e1448043017e020c1408259076e04a408182f3245a1ac472a849123d205043c78791115e1e548a28839285208345cc5145841a2dba892c1371f013e161db85bd0b861a4c8504d49a57e09fa461d1730d4236b2363c35d287d097615781a9076e08041488f851186097489d82c1046e090c681878b0c7a4f84399914d072a37e436286c122e60bd434f826b0e5d097615781a91f0a230c0948d030d8e0972461c93b136e0e8c8a2835d26b91b1e11b923f0cd634da12ec2911f0a0edc10088c304ba45cc17a867b0d3e096c69b8245048634c4399914d072a00ac36380e1016e352429385630aaa15947c8cf91224a2e2a7c8c7a90f6622bc45687450752478a6a4c201044a44640e7853909e909761db8201052204a408c811b1a920914121825d0056453c8a68d309a9304647c288c30c7a04a469b866b25d61cac144425d823604641db82010522091412180f90056453412e48c38c7a0edc3c58201052204a446182f51a9207c49f08f910d8a1b043978271208a3e9c0988f34918718f44618291076e1e2c100922d0486012c69b8f9127c21b0492c425d8522097417985c90cca4ce28a6c733062a0e527c2c3b705220964339914f023227c47c2913b0582192411b824504864cc27c2c2910ce604641db8259229e0d9c094933b1f0a48b43b0914d0c7a1a1c69a933186ce4cc27c2c2910ce6046c08c8103076e09648a78367040204a405f933b245a45347c2863d0cd634d435b82871186124404181410f22451449d4f85a20a452c99b8f84a677090c021827ea66f16f42e186929f0b0d9c01583111f094cd6010801301f1352631e88c3076e08041488d370d5e0914121826b1a6203e43998021072a4da4362872e91870edc1008291229a19ac89d8d4901e603843998395062a37e4461802aa66335048ee940aa65f444c4578ea2a6171b4c0bb93c6961b138c9d68b0c9c3338641054b29a75a2ca2982d3ad15ed478e9ed8caaa24b49d46734ed18ada478a0d4cd0518ee0c140d48e371da2449459f4ed19c6e0c148bf886f1002200c88992b91b3240cc1b58ac89b8b0c1476841a9835237149828b61191631641ae83c31002200c4578795107249d4642851118fd4c160d48dc523e62e2c18283c510064ae47fdc72b20653b860bb8b92861749d48a393da8353341418581a918ed21be1b19129275906a63b0839f060a06a23d0c24301420a220d4c63d06ce4c2c43781a91ae2200440188af222e1d149ed856d1dc106a60d98331260a075410d8ffb217235c44008803115e1e5488b87450e82082c39c856d0bf6057435d87a1035121be33f867d10de4c145c5486f86ce18f41578b8b21720a746b888030f2a445c27187390e761754312886f0cbd4c2e8198ff7260b4c146b84ff786c62ae2185c36707660abc185863d1a6a47cc5b0899d07463fdc0d9851d26163214357856d0cf64c8e3a2931d916622e46b2d2b91ac93fde7fb8ae8a61f202c6b8530b8cc619a46a0872f06a6149c18986d8a3e70c14822430b86162d84717917f23e64c1695c8802861738bc18591f29dc32e642898b9286172e7c95c8ee085c70dcc18582e2a2bb05ec8ae52fd848603cc16252f5831e05cc7e052eb808603e2972c19f25a94b5e18883529a13352c293851d1a111f861e787e0a59b0e741d18cb88287050c1e452538db648161b38350a3570a943fb51658c2217228afc36b206542c61d991649c3305c40bd8b1c9b8b457c62c83a919151f8603590b113990abe1578b8a8f5f1904143438b8fc219ca157cc37055e43ac3ca8803060e0e2c6dc83c487170abc6e28d0321d61e54401830722fe1ebc3ec80c906620ed470c82cb0d1a096481f82f720420a2c30282b307164b341294e19860e43ac3ca88031c6e0f126e2d0eb0f2a) (q (ReplayFast.packedGroup 6 0x6bc6bc486390c620e2718c35d27b638be89588a29c33069496a4dd5808607d26e4c3971b9136be9ed8cf69b330eb46cc4dad82e23b82174c3b105d1364e18689149b1f03c41094b9386222e4a6c1d3ab0e7935ce166833c9ac3144436c4d598c3647e2268c3df09a1352e2a28e30828b12540a244d582ee135269cc28d0ec534263358d58996f1b4c5f94c89888e4b025ffc5ad0bda1ffa27cc5b909f12e4e1b3885c8973146425c4b29876209641d7857110ba3b041a840c186c636bc9d64025818200943ac8d028f2347fc58a42af861a0e7492d943d067d06a61b18fc0804b06a415780c10f220092586c023003a479a574c67b04b9009657488e907720a4409486f1004a340a574c47f1a05009634693c10c7a367408f8d51004a42849f0493b848a0b023c8c0c103523aa42d486db0afa0ee41148eff032e32dc406835d287a496a1f4c3650aa506a63c88b61035235c440088032226445c1f48d60835306a43c880c112761d643c88b9e927716a436d857d16c20e7c18283771dfe2dbc77a88b28f231e44060893b161a1d6471b8e2f06d62ba2586c7911b1d24ee6c7893b0eb238dc71783c51002200c88987951c324c1443785111592352c591493b8eb238dc7178367078a200c95c8e5e8f23030449d8759018215f43c8912106d638bc6d28ae9878a200c95c9032936f403c4ced28b04151e4649d81a906ee0de406087910eb238bc6d283c510061e5459447918eb23fe408186fb06ce35d41a8867b049a38bc3c88d3906c62ba249dc1a906ee03042be87550ea6185415781291d1e362c01180251dfe24ec0948d8292b70914162493b887a0dac31e82450ffd22ce1ae92908a831574246854109150fa69ed88b2835306a45c542e7848a0a020d4c1a918ee0c146c941a981820abc0d482010e620eec89e82e71cb21ea43ca87ef10060fa43ac8c8887d326741dd8129020216a436d86151dfe0bf4378888b1b4a31641e2830d06ba38bc72893e10c7a0dac1f442e7860a0e7c49d83c483530abc0d48da505ce31641ae893b24b50b9e0d480c11b4a0c141e288030f2a200409492b922be0b9a49dc803222e1e5440081f9041a082c39c92510e750b9e3ed888b03f24c1470c9021061a393417346d7848a17d636b85f48ca30dac1a1c63d050d06a606082af0ca206a44ce830b18fe0d0c37d83650366080439883bb227a35d41aa835304be0e241898eb9058e19b46b1434395d20d8c1b387591c5e40ca0d4c129060a0e7c1e288010fb6200c1a181b306ca1bec0d443438afa0eec10087312572428c114942f20660d0c7214939858219242f6866e922b457493a411d8046007408e41a9886a040c0d448c38042006c09041a99aea06a41aa48b38a222e4a260c6fb0ead0b9e2ae857d077608043988ff902060b9c1458395098238d23d5c4530aa91e466d78b288ca33bfc060454187ce12da1a0c35f06810ea632982c485cb05c492493ac8353093433d82e482f3012c0c540c19a0a0abc0d480c102f20d6c1b3836b0ca224541488e7507520f0c4008803115e1e5441c8b0d24ea083446180bf0a824cba328cbff075e39d41e191151ae505e615781a901821944157879102f208fc3d588b3167e2dbc1d7835d1d0a0f0c9ed880122263422459c2af0f2205e411f87ab04120e8c81983c31002200c88988af0f2a49d445988391a12230e5fc851117e51eae3d588c3122b2cfc5b787e11571230e3d58e7507520f0c4008803115e1e547bd88391c3205c42888b2282f30abc3c8863d050209345c5817904130d74651417987460abc14e9033209a403c1e185d31002200c88987ef0f2a22cc186833f0dc21894436919b109e4c5c0bc820891672f348a2812d12e11f861d7920c8f570d7473a47918c7a34d412c83b104ba141c140878b0d0e256c12285c91a821e3e18983508ca31d8482a8bff0f56141e12c83b11f191316186832a87d31adc766828684bb09641d8914e830f0e8c76440c181820d6c68182af04ba06a41db829106ce0dac73a83a9030e45cc17a8225223219ec12681970aca1d1445a87f3057f0c3419e4187855e0dac32888b30c7a061c17983e904860a0c02182c50d3e0afc82243e985e6046c1b5863d06f20b2c09484c50d3e1c5c39083e90a0d194649c886f1229141e6fc82691a610fa61228283058a02b41f4922c898b04a48229085206217fc15f86b721161734312886b0d2e0b744e68f3520e610cc05642bf857e1a847c0813b20f9061e31e83b7229e09c4395818684d313243644187a08a1abc79a82bf2249056e1d48ed10dc6067c91840c1855e097426282b9048606a414883b701820bd412d815b044a27c411b81ad005648cc05e415b898a06a41578291076e030417a826d04b645cc12e8d03048618f415c82bb1b5a089488c86a724aa141c4619045025a3e9a060c2af035209741bc8d03098a08dc12187910c7a0ae412282bb076e046408d8269229e0a1c33d80c1015627c46fc81ad0f1e061c11483f50a7215142b2848d1f2103060d483b7055e09a48a78d030c7a0a1c08d825d06f2131411b82430f220ae415d82cb025202b44f88df902b60304353920f018f3dbc825813b2065030635b903120aa3e0421982311fee030406387e120e509a60d4811b02320abc12e83791a06131411b82430f2218f415c82450576) (ReplayFast.packedGroup 6 0x92c07682c70ca61f946bb84151d3236fc1928eec9aef3a544e6cdbb064a3b6a304c7151dc5100638a8ec687ff17342e78ebf1dda1f9478143fd84f6385a199c27704da09ec1c3838d28961a5c1fe8e9b1cb639fc1998de907fe3b3c8d884371dfa0d44a1e807c87ff0ff413d944b0d2e09b472d8e7f23e21cc403589cd2532487493e82cb0662182427392811ded0cce39a873100ce4c44199927d0bee0944a1f8ef687fb512c8f8869704ee09b41c3838d1c920ff41a783ff25d217fc2008ddb1aee36046f983352532094c6f182d5086e4dd46f74d818e6246c46f1806b139a487493e82cb09ce4a046f744018bfe1cd439880672622498412a927d1d423a9c165944887ff09b46fd43fd84da18ac436916707fa17dc2ff8d8128490ff613682772896392434b87330e6210041fe92ef066218241ff861b0a121c2a1ffd1f10d2e49f4977833104aa0b2c399873107fe1c2c30a921f1dad0ffe39a873109ce0ffc72b460984ee380ca2586970c12389a1fec40104da512c8f8930907fa394a727c4fd272136061c6838704da09dc8d8835107ae1cd43998237288e172472785f11cca00fc6d884fd02151006200840b1b01395ea248ed69b0309b46c0440184da10046c0ce0f00d637ea627ce9500d6392a200c26d04ee10046fd8e03066a389a200c38d070e09b413b83512896392434b873507221cc420082f5189e360497482d51e0a366a6c0c7350e62360416b8f051cc1313e1298c4f1b0210cc0548e57026a29b2200c26d28961a5c20082531bf5100613682772896392439a87310596100473482d51e123c1630b869a880309b46fd826d04ee512c72482d505960e341c3835100de4884a2680ab01520f5c39a87330e6208dc0908d7f09ce100437685c90d361aec2f88f04a89b09b413b838d070e0d446464e498d2e39247378fa91bb251347468335253239dc984c437261151368f891b1243e39daa25c27b10d618ac70b54498c2a1a6aa23c7350e6608dc1ea85f30b9150fe165869aa87b396c19a8391070e185c17b8ef705aa10dc6275439a50a3f9478154258bfa17fc7294e999d3a1f9474c4d7b9bf637fc9748d7a9d7f17442e78ebe8d33182c50f869904e550768f5941b808e0a02a08c2a923d9503643a92e8a7fb018c1698098a7eb019497653ef86ce4b42549c65d15254fae3068619050502662ff809885b30e8418683bf05b220029f4c7972392496a9f1c1730986219a9ecc3a10ad647329e7c809278b210c2c253b7a2c61da29d9c2a918714ec650f80c50f0e1f329d5c0eb09114e9e03680aca5c700bc97153a58066022a9cec05b01194876305921ca7330eec1145397874615b49fe917ea6774cec9ef46818ad21a02915c01b24554e560cd83a7241d4e1e2ad82188ddf082c377821ea7030c34972537da39216229b5c3b90ea1430e3088402a1834f6c36993e29cf3430c20f8419218135b61b28d6c8cf307fc33c4d7986ca35e20bfc17f1cf109a618a8268a6830e3c001865306fa0b1a941c06b25051f2603587c8a14301049a04549a1421522949c63325254a9e03592a6a6d30ec4a12514d840645328ddc39d2375224e1cf8892a37f15a48df858480fb13f403e4c5d87460e7c1ce8c5ca6bb0ddc1a9535b9d0a47429acc019001e03fa894d12904194d5e2b4856b0ace2ff2442c1091109451e8a391d0a6ab0e843754e71821239c203ec07d08114d3e00c800f01ed4d3630f85c8a18b15ac3d487952226215c11081350b0d0fde24183f6a187430c20990c4a68f15a48e653459e763cdc2088f38a67b16b4204533ba76e22da340c6810b0d4ce6182830718253dd62308f74831b058c0c65305846e4c1299bc3a323814cc63bb8970a60f02fc106530584760b0a95fd34b09112a3654a849315194a4602f8c06a5170c1c1828b44a4a317941fa5249874645aa81cca6b060229ea35ec5690d79367e81c8d9e9e0f16c478352438ac21212920c197241d3c3e11b8f0ea467032c5975231a462233c18088c6a4630c1c18289649f3f039c01547858b5a1e127b1c0a902ad3c3e11c827e9e1b17ac1f743f78bd60fda382c3b50e0a1e3a09cc1391e1a3dd40958f2e9e1b04bc0998f0c82733e7c7b181391e1d483e2b5941b043d483606680c9166d47fe1cf916aa07340e47ba81371e5d40e609d813d1e19367e81c8d9f1e4d47e62dc84caa3d3124ca0751e780e6055a816c2d705a640b28b5d16b0e71478e07584faa3770d84a20519fa33e2e941828a46a33f0c041838a48a2bf15ac1d087b58b0e1ed4110515d816a010c07d4885875622128adc53b02d145162b583a1283944ae32e944089db159c2764d7f803235fa751c8af22260a441d88ea2a24b157c4d14ff78036003c0c942d9875607ec16c46d58daa49027c8ce3f28893e3605281569ef70804764822c9edf1e5488b820d0e7602fc1d442d9a2261fbc3fb821d05b20cf277dd1430e7537960db826506a91e463c88de49deb157c10b4ee186ce096498386729da317b41254ecd92ce092c2f684849d930d2c1ca4ec184863bea75cc0ef03060842747c3bb1dfe0bf40e74e4d9186390a1a5c34b1c9922ce1ce88b29ceb00448dd4e5f8022003c08f4e5d8af21d5272cc23d004e00740e583589ca3008c08f4e4d82ca390e36283169c6b0c341d392429b1f15840c18d8e9af3)))) (q (q (ReplayFast.packedGroup 6 0x17c42848e77027a09bc767826b1d2a511c2fb9285071b21cc3bf8a5f011e378c0ea81dd1b76137c3e3403f84f2074c135826f046e0e4c01f844f0c3e1424a2385cb08ce151c313886d10e6459c3bf838d1d2239cc6ef813d14bd151e73f8eb31bd204f401a845b00b6184a233c07f0c3e4db2227c6471c1d0e3601a909a807f191c0e98237007e0cd62f985091c1d00fe227839304f2074c13584670bda091c74e8eb71d063c0ca1c813d10da21cc8b3877f066a00fc52f808f099a370c1c68dea88cf113c1c982790c8e074c39a82370a123b6c7568fe5006a06844368d5b22ce479422c84671da5142639a873307ae4d32227c64703a609bc39a8733046e3b3c77983d70c3e14221c9c2790c8e074c135826f0e6a1ccc11b85f7288e113c1c98ecf1de60f5c284c5ed0b910e4e0e9826f04d6191c13c85f7288e0ccc11b844f09221cd439985fb0bf20e4c09e85090bda17241eb844d1dae272c34f8ee28a133a74844862b10e61dfc52f87d71bd50e4e32387350aa20e4c2a3853f046e39dc7468e8307ae17b46ac444f8b363a447598e731d5a17ec09e8ec30c5621cc3bf8a5f1bbe1424227459b8bee166c01a845b07c2205c8b3878110da18ac74d8e7f1d9e04f403f808f03b64db46f447d789fe113a323c3331a4a191c385c1d304de385a323c4190c5610642fe805f2479185601a886d10e6459c3bf881d0116116409481370262354c91b8d84889f1ccc398861d069a1c2a0e9cdfb03a609e61998d2483a71f940e9869710d609e420c89cc866b174420f92a084f3074c34b886b0fa21dfc3f285ff066a1c94227862500ba17342e782791d123b6c781842125c610a440c8d6a889f0cd439281d30d2e21ac3f285ff089d119e15e8676889f3afc31241d380ba1f940e9840d0842107c20c84671ce6113c73d4467a5d249f4233844f1d5a26ac75d444f889e259a233cee91d964dd46c8444f80aa0e441bf898884f317342e78f031dda349c76d41d38fca0cd40e9844f0e423b1c01a8278889f1f940e9861508ce113c711446780ba0cd43f281d31bfe21cc3bf92e310d647c493e92e90bfe4bbc19882dd05963aec6c48d57016a119c9308ddf00ea191c756921d2302139c094929d011600c46db46478e6a1cc478244679d761cd439894491d85113e3f281d30c2a21b48b38ebf0bfe08c41e692a11a8a1f940e98dff0c2a21cc3bf803509ba04f4436916700ba207497182dd059a49f432a844f08ce191a30acebf0fad09e62e887330be21b6426683e322ae1f5a0e9cdff00ba1f9419a827924fa313c0e98ee9027a1852428c62725be137230ac05d24fa4ba46cd85f307aa17fc97787350aa20e4c2a3853f046e21447848d591dae4a8c971808f1ace07c47808d2b10d647c490e819f1bde01d430a485180ba49f49748d9b288e1b6c93086211bde01e430a8d6725464b8a30ac05d03e202d478091a51a56057c4398dc70efe00c404541d38fca18ac3f285ff00ba4bbc9748c4f288e185469982dd05964a8c69d926125c60cc4398886b23e248742738125066a09e442881d31ade34fa428cd6f1a8d074e13c83330a8e0e1c03a81d3253a21440948e471b3d214604588511adf07c46a1c72b0d6d34ee02e92e3066236847778d6f027a022c047803103aa37340f890891a5621ac8f8921d09ce067c6f98075235134cea2386150c2e4ba46c68edf1d96498409e8de3254601d402e92e30116356c01880b5271236ea627c7e500ba49f44e688730efe4b8c62782dd05960e441bf8731024a1a849b982c712cd313e9b98d66939b18ac3f249ab8e6a0e441c387310c2e4dd417a869a93134dcc49282c68fcb0cd413c8e16866b0cd44e68e16871b075491d43358c6608dc2f38c4f1a66380c39a8733288e172419a87271dc50cd61c3838d1a76104c38c83510fca19044d583350e4e39aa3f2ce691d1a0e441c3863d0c821f9417b8f0905aa262269dc7271d8d34ce4e683331a661c9c69d4c4f8e6a1ccc1eb9164939b0ccc311828690a300bc0188d428fcb1cc488247cf8bfe3f92304c46107c1178e20f9352880349fc51d43ff89c24d2a1fec5cd0c490cce136827706660ff43f285e3081a46c42009447269649dc2708d772362100493b841507fe1854a1287150c4a21ac34b86091cde392c7508c4f24f91826735806b10a2376493e8dee8803182420884008bc71f941fe8333081a09dc13685e3284a1f3c4e68e951ca6378c7568dbf1f5127362088e088f9f151c2a6850b008e17cc9a583f324ee13841258dc90f9e3a9c6e683251e151f3e1c69425070e0d3c3e78e4b1bb63a546d98ea5067613ac0ae92a702e22db23e7d4250f9e36c41928e648f9f1f3c6f883251b4d1f3e7d487cf1096360427589cc9b030cd492f86ed0d9e372a2f1c7e507fa0ccc13b826d0bc6384c7018e271ba237ec20d85fb1f52382434b927710d6388c6bdc5cf0c49178e03983d70fca0ff4199840d04da011c1c885510a8e0e1c1c6854d046e178c17b8d81258205a4114802b024602f49b98e271af638242fd8dbf8d2e17449894d8180e60f5c1c687e50666103402383910aa20dfc29f854d046e02940a5814d042e02f40158169264e14440c747e586661034727827706660ff420680471b024d2c8f584e10fc9360670484111c1d1f96206804707220dfc2f983f324ee) (ReplayFast.packedGroup 6 0x419c2089074874f0e9c0d284f08faf0f543eb90649423040438a8d74941310647a34a05873a473a4f3c7270e3216a24efc9f50f0f1d643c3852d07aa41943eb89c49397092c9f247878f0e272a4ecce8f27311e1e3ac878693971d64014801f13b246840e789cb273225424ecc57d12a2272e4e583a1241d1dde3bb9354939b067490749cb93d6067448649bf8d1a505a448c3b9112126ae8e483c293130eec17e49338aba139248bc7110a32072c1aa478785fa0eec1eb8029003e0f6c3ac91d70af21be40e4850a87b30f641ea866b0f0d121e1ec83d50ac2129c075848691c717042d983d907aa1584075848d134619c246fc19b1f6d224634682fa91131584075821890fb0eeca1448518ac24fea284c3d707aa18f4284481788263cc2409c3bb1b151dd63ba93da8faf0f5c83987e5082242123c6d1630b111e1e2b080f509191e0642b876ba22e4f6a386c4970b0d18262b493de8bb702bc444810d8f1a0432139c2a904e5176617981208b2b1c340804593876e50a228fc539220512760ce8fb6846312b42ca422f804a24ca0b7c3b7223100ee01d8529138900ee1eb803a804b0f5c28f8025007700ec117816f1c1a103c2ec422f87ae383c20887e51c2d05be2c987810bb100ee1ea8e0920ca381c2c9402587aa00941eb90570a3e1f5c3f2905b0bb6162442b879504161064795840d20b2127488b8739007600dc1ea83d720ae0f2c00f8017015a052c81a8f9b00ca02bc3c3822f02de1daa117c231045e18223c3c7d10f8a4ba49b28609a04a09b480845db804a0f541eb90570a3e1f9482d84191e56081c1858a050c12176c7e146098052005c0f7818a8bb705c42938916893b00941ea83d720ae147c3eb87e520b610647959059081a007c00b820d1ee21ecc0a688ad258202b439c8fc3007707cc1929046804b147c3eb87e5081a007c24e8413082241d47988817209a009405f814d041a4b043d98fc9115a4aa2012c51f093a10443eb87e5081a41d42098f31102e413401d92b910ae162401288e28077147c3eb87e5093a10447bb908520ea17042d9903b00760a74155907f0d5619c201dc51f093a10443eb87e508263cc483a814b1f4240ec8428f7710a200ec06287871026176c42b858913e1176e88b86090e72176c1f248518b8216cc22c846120fe1aac3374817803e005c0f980ad029a052c13b827120763ddc7d0901720560a9c34c449d8a3e10341eb87d720ce1f948349073083e3cb41eb87150e561c7c838904920de17ec1eb8323202609b481b9027093a0f5c00f92c1064a3f1224ec3d7029a052c7b9849d1f391f961eb87e50e4e41ca3f2c7e508261c9c79a87230e5a424c82a827b0646407a3f2c3d50e4e41923ebc51f0f021c9c3d6c3d707aa1eb482b841520b51eb6207841b20d11e061eb83d520ca103c83945f7883e3d3a012c207004917c68a394448b1f08cc11a87628a3f163c4f8851f0bb317dc7088e130b2641f22c7c51f138a1eb42f885d90b1e0f5442b8795222e1824105820d0e721cec0b580bf0d96194c90889e68be3163c2f888570f2a445c10684610e7517c628f87ad1389176628f85890b1e271442b86090fad163e4e285230be20c2c3c0851f0b1e271450289d90bb2161c5048857095a1e5427188de8f5b17642c345f18f02271424f830b0a4628222ecc5670a3227aa2cac3d707aa51d22c7c5f10bb20f542c785951c12381c89647818a3e17c61ea90588a3f271428f85f10a3214a429685231422245c50284bd02e5164e2c9858d225905ce43381730f5a20fc26945f18be218b43c045f18be21e0642b85190c8d17c624883d50f2a083405f91170e76194c24487d710ce14b4482451f938a1854248830b0a3e17c43c08857222e1cec1ea8795041a02fc32984890faf148c4ec47818c8e143c4f3451f8922147c3c089d88be328144ef855d0be1191e32385848f8f0e8c1e147818ab217c2385c45f20b9191e2b389ea8c5b1e5488b8eeb0419185622e845b0bc518263ca91170416133c39c45f78b2e38ac2cb858b0b2238b489645f187b20f54a1884870ca602fc2f1ce970e7517661ea90648b371aa4162455180b204cc210808a8a8f1a5c8f88fad25dd142673c934489bf117443e42798bae09e2227c5d928210f862498ce0872701041f1438d8bfe04f4428433585aa0b72199c13700ba4cca13cc03b0c11074e3768643227e224204fc063013d01fe32181d0807f074c01f840d24f6113a01fc44f066a0ccc01f827903a609ac13782370c3e14242f68245048e01fc1c68e1707c20e4c31588730efe374402d81db0bc50f867378dd900b6076c31592df0bc50e3609485510a7e0e3409b8131232a12146af92371b210e368ca8e7a80ff074c30f803f04f209ac137807f1cfe39bc73d9195071901fe11b81d30a12091c122807f0c3e0cd413c826b26da1c2c1c683939bb6016c30a862a871b18ac439877f14be374219ace090667191c0e98237066900fe13c864703a609ac1378237007e17c42848e951d9e39dc09e83331d5a0e343154333846e074c01f85f10a12191c1998ed304de3b3c13c87350726116422e8677057a356a1c9c5d1006a18b41f0433383a609bc3238237007e17c4284849106661cd42a887330a7e194c1c98485089a3ab422d89bf19864864358439384f2074c3238237007e)) (q (ReplayFast.packedGroup 6 0x87a6f1c0cb2251377e2bb81b69bb70e7c1808f909bb30e841828e3d1ce132ee1db926898b70e8c1cf8cbb1a4e316a6e8c4990b1137361db81170449204e2be88129b970e846e3c65d1b79370e37b869126d536261db8d889a7715d469d47078602228a00bc10f002d1c0e38387030b9136fe7d9801323d536f69e583c49b770324758820c9b3315a43d3c77127b5078e0f187a707853646183917e9b1b444c8804d898aee49a400b82289b0f0e848db821e906f0e8c35e42b7856e0aec1ca449b882a126c41b92ec8bb301dc2ec4613806a107402e86129af744646b7c377042d1fd637d87f49ac7192433b45e980b217a24a8c1d712a1350603c918e9a634ba490a938c826741ec7d281331e65214e3af8ec4836f15642528598835f06bc0db83d89043214c27588209a4b052491b4cd7882e4e2a00bc01722391b5600b86d49987005c8ee488d802e2232347c0170d1d2dee00b9296943b005c6fc49fb802e36f24f8c0171bf910f600b843c9197005c4654549802e1522237c01708dd205600b881493d7005c6b149e3802e4f824efc0171a61274600b8d409397005ca1b4661802e19824e3c01722e9036600b80d8938b005c94949bd802e488a4d9c0172431172600b85c88057005c01549ad8ba64bda4d4c5790df21d3a4cbc13d26c1264e2fd8d7a92c715a46c348ed897a43022ebce2d0bae00fc38f88ec92b301241f848ed91da37da4a8c0332739098e0af81e5008a098a48fc35d24b523b64768e028fc30d843f048ed8646388a471cb7b0616335a46dc05d274922fe0568045043121fe8fb83c08ff334e440147d78bfa4de2323c2f30d35175e3958e2c8b8b175c02082a923450e4e8b386d3072516ee0a690148b6704b412b4509808a01bc0f280ac89e30e841068795218a3aaa243c3631a490f866b891151b310f6e00b82c7058602d48bb4257854e095a1ecc01701b63e7a1eac01701c649ca072cfe91e52075c7e04005802e0394002422f8026498a01dc3e1198500a600b87050d1d00962498ccc802f00ec4f889df002d007e1ad82e8802f009429689c500520f5442b9117002e274400f83d9045d0f5601d8d9113e1005e01d89f1002e258c1ea83d790aa16121eac0250a3a27ec1ea89eb1d7a26b21eac01f07aa27ec1d18017007627c44b19113044222bc012851d12b23a8c05289930a110f5601d83da84970c1c1e2401f807627c46c6801f0053005c4a8401f807627c44fd858910aa22bc88983a3002e258c0fd82212202040c46d8d99020a007c01285270a3a16ec4d99417132d007e012851d13d627ec01d89f1002e009428e83a30b12215445789590c12180442d882712c60f5c1ea84bd09d642cc322868310fe1fe41ef90db08461c9c0988e78802f005c2938024802f08bc012803b13e2277c28e864710aa215c4579117002e44840144017807627c401289df0a3a14b43238857222e271c3eb87610b66005c29c801f1346272a00fc539004a00ec4f889df0a3a14b43238855115e215c88b89c70fae1d8439587270e2a13c400f85b3002e12c4886824b051247ac6c4837706a600a69ed89b2803f0094014801f0b8a0de418b9121285a06cc29c8217220605240f7936924710f6624388e280ff045ca1640259ade22fc03f89df11da247c01283d91b222616430880b11f70d8c1e443d98b760c141838a1d1352261412e83d9137a278c773849726f922fe03f83a311f622fc6dbc79712f32184480c80b09c923ee47d8979060e357a47dc3a31abe0c143cb88611016240427288fa920316ec12e83a310c2202c47b890106ba0f0a6afc3a30ad2472a507c79723921f1a486cfb110ad22ee08b87e5876e45ca301c701189d08c68a2925705ae46fa03fc231007627c44ef807f07b71d843eb43cb8af605ba03fc231081a00ec4f883db0a5e08bc2438d5f09ce277c2dd83d707960f5448688bb141e278c1ef87d70fca415c82f90590e2a1c7c82d86030d56418c83085cf20ba1aec03f490d9b6e24324e8c9d10e7536de01d89f10462103411784871abe285e2b4858311ef218440587ad874613961b183c287b708c43eb8511045e44942af803b13e2277c50b83d507b61c7c272816b0ec200ec4f882310e4e1eb42c488590f4a1cac00b85b30496121c47b8db706c6078a6dbc083051127d62ba874e8463271411889f49b673cbc82581dd1f8d36c6081902d05bd369e07482c09b3712b46cd470d8ad21c32482c16b041523de482940f11ed27fe1d786ea9367283c4ff88391365285e2b48567142d36860fd83af230d366e31d86b49b2316142b489fa9b13007c6c44d8d8932236a6c4d2c12205264e16b89929b0f1dc439d49d193a219744bc4d85882a10847a24d818ebe16626bbc4bd02ee43024acd3f30e8a15b44ac45bb8b7635be01d89f09ad7045c8584d67814a19422ddc5bb0cf60e8c8df4d5f93a2124c4e24d5b9b0e4d526acc5230961355e8b087389aa71e349d64d339e9a34cc7aa4787820647ba0b7c11702dd16ee2dd878713f5351e77d93f29a8b02fc0aa4d3f88ba116c7bc4d3b8eb61662699c4111ebd34ae82c8f7520ed2506155820c804b00944a049638ad215ac4b145c1807e0e441bf82c28b7717042dd86930076277c4f84d27822e3fe2692d355222a51aa627c3672815271e9ed89c689e31eb41eb83d520b2) (q (ReplayFast.packedGroup 6 0x255e186930a91bf08e411e83b52409234e2e185b51a6a18f43388727046e407c822905521160aa446f470f8e4a34d438e863d0e1e411482a88d31a7223724a5c97123fa4fca49fc3a1073a251a49ec68d05ed24d611c823b076e1212480c5690e8923f638d85a886ff08e400a801d046e18f4141852301590d3e1bf834f121d23be6d088e691bb0d7446e48df86c623d246ec36311f9234e4d0830112fd231e45787f705a21d123b3cd350c7a2572388c56b1ce113ee32e89e0890b045c17a43c1a15a42ec1538f88869f05ec47741c98a56170c2da8015004e171c11b81c90ab6148436c819122060e5c1a788510cee0f0424284fb0cba23d40bb897a89f7240c0bb89d4890b4064193908687833f2c7e686d31c0e19744bd434f802a009c2958521032216d42e386d90392121445e88dd069e05dc10d8900839314ac2da8015004e171c0c585210db21c440e4837f82ee05c449a41c9803a009c7e686d3127e1d6c3fa89d9039226bc46f895286df08e400e8027047a072c8c481ce869f156c00a80270a5614840c89103072e14a428a836f0ab6440c1cb801d0b7a10242da801507ea009c44d802306fe239c46e80ad11a603ec0bb84a3069d0dfe2ad910306fe171c01384cb03fe170c0118851078215dc9d043c192a6252c4ab865d0ecd0dbe4bf88c712861d7c2bb84fa856722a445687d910160acc1b783c089f7156c28a81ff0a56005401385c70a4216640c884cb09f60dfc8814485890a16d400a852b0a42009c0c885c70db21d7c484c23724b1121624281290a5608e400a801d046e1cac2948727015a0a12242c5210252242449e855b0046151429585c30b6a005401381911136440c1cb867101f6162c242852907e924f62ad851503fe14ac00a80270b8e14842cc81911136132c881837f072e470c2aa49098a5624242958027002a062c49e81711fa11c462958711121d276600e80270aee2762411c321104526de3ca9117257226da707c35d12e938262e185b5221a0e5c33793049c0708dc8229033201a1c7419190409b430c1c4bf4d4986ba329269cc239047a49e2505c30d06ba499a4c8c0a51e1d25d67b7926492cb0e741cf898692c308e400a801d046e352469a493f926a395450549378eb62622491c3a10746258248bc239047a0ecc0e2870106b124063698901122e2584490c3a3041d245e11c8fd303aa0074013875b0fea07244a38fbb033e0cec4ab86f91fc524061d0820f841e4f6a411c3231cc51c4618588ee89f7170c011858b27b9112e2b7819d1b0d0d3e1a7844b1fb610747eb444b8826105c7ec434f9e2a3c4c2078f1684a318f469a41b983724aea120c2a70255083e48088ac823b0aa47b640c786ce083c063844b1a69031e1078129002a47ac1b38239047a083c0948015003a02b42a980c7046e491408e8241129a04244c842419f320c8c7c9420f86ce3c3a063c367047208dc13f820f06ce031c0948239002a1c448f58354841f0d9c063820f076608e400e80271e1e02ac48b420f818e08e41b3823d0e220d42063c367018e04a400a823b047a08dc0118f7d1c424144711901b01ee41041208395041e0c847e64241876248c2095c8f502e2248a063c0c7132204ac063824102520c0c1288ff91f2e04244a64251803a008c090412b818e090406480cd025602fc0948251043604741a7837709f604241b38f9889f7262c27d8926869f031c094825104360474120812b06ce3e6408489a70ae20d3a3a3c56b0ae23412128c0c704820324066812b017e04a40118251129a362c2b2834f860e27dc11c823d07460efc40088af24a61d0a128c3770766248427d894a818f0ec40948b0d04a20ec4120812b017e08e411d823705fe0bdc7c286a106ce031a128c3b1048216d411c823b046e0bfc17b868d22a509061b3812b025209044b282510766250c08e81091f31094611c812b204608dc807823d06620d441a782510f7e466c34b886d2532412496e897f081a18fc9bd904c84a300e48f6884f0bba41343879050848308dc095900f0472408c2e185b5047a0cc416583b110ba0d4412887cb2336090482783190ce1094694c825304a241242ff91a725ba413421c8f28863308e411d8d350d3a0bda095c975025608dc17fc2ad20320a9c81e42ad855a0aac806412b8256380c09485c30b6a005400e80ad0ce20d6c31f8d34825704ac064835b047208f42a98921025208dc7018da1032e07940dc89370ade38241a886db06320bfc37d893e85ff24840fd823904760ebc10f87b70f7622dc3a3867b1a72249c41182fe86330c6c18c8fbc9c1336840cb892103f604a41cd83b1043e047449387b702120a343b1831b1f153686490835b025208e411e8237069e49141da811d124e24fc084828d1f260c646d04e0386b63c3a411c01d1ca104ae70180bf030a0d6c11c823d0aa60334094801d046e008c1918e0710463c94095811f1f25381e36989d4904708e411e85611046085c0f28377069d380e05f85b50b8e061436c823720360a9c8204341861a0d026fec35d1c69364e1ae8d929bf30284121827e8eaf1a343ab4df7943a3fe26f9ca871be3126454e4a93952629a26f7cdef1e423ffc0ee8fb89bdf37bc78b81db1fa937be0ec81d71e8137ae17d89eb05e9208619b88209bd3006400780f88987130c10548d591aa) (ReplayFast.packedGroup 6 0x1ae696c91eb20e209f47f989c120a5183e09e88db242a183a233c5f9027a108435c934920e2016c2338ff284c73f3c131886c919f1bd418983529183003c8c748bd844e089429c8d6e88eb0fcc1fa847508d6135c2aa47f589c20fda3e4c013001e073a3b7d3db16751d9e10180d926811d5e9db93ac8e970e8c2b493228e9305ec4764703826a45fa364c68923650ade25393aa807700fc15b4025804a00ea2fbc41b0bed171e02e92e28b870d7c9c043fd8bf20ff22dec3b90ead16d620a93f484970e0c12544ff8eb61fd221ec43326010b8618082e087cb0e9476e436fa146379a171c36d05c50abe1ae82ae859b17845ff42a580724e12125c39113e108f63ac843c847715e4381875283930c4c36441b98742092a00bd28d002e3fe20c5c2911a1103de4d58584804f03b476c4015802a04ac11b8027260a0b141cb80bf125e03dc1cf912903f202fc11c8237041a1ea43d988ad0e720c7419187f7059a402a07bc1c9125e08dc0dc4027802a04ac013839b054a194c39d88ad1016240c1e14027847608dc15280270e5224bc0e481b9047608dc394818a804f194c152866b01ee009c1cb818a81ef08f411d80031316175c07b8395072e249a152c2a513420c1447342a5846e08ec394876f125d06e64cd8e0f054a261a0c5c39f125e07e43298239046e1ceca2088a11156441c105831b06421fdc16682d1213e1a7c84e40f7919e032c2f140278ca6000c89e82391bf638b416a869f07c9005609580f709fe00541ad8960802b00541bb839b260a00763299440802b16f410384ff059608e411d82f70b6a170c00a86530e7622ac88393ad1231005611d823905ee081c0e48015003a009c11b82c5017e062c0dc820d0f6622b439c86cb24b21d84288874b0e922c34114836f06ce073a2e1c23706b219ac16280bf22520e8c4fb45b58b8616d411b923f058a19bc34e869f0d42421480f8f8120fa04ec12b45bd8b8616f42da82390476171c11e8237125e07fc1cb9305058203d4337876705ee27ec34f8e2c8ecf24bc1cb93050ca60ec41db876711e246ec4a344ff847608dc394892f046e13fc3e4946b1ede200a3e4c935129913fe1ad893504720074013823d11ba34e492284ff039503de07b812a86330ee41ca40f7863203dc49782370edf383c0e48a19054a26e218cc23b046e0e5c16080f5260a170c2da866f072e4c14329831912061d9e9e5946a86330dac4a683b706311ca61cb8da684830904a35472192e20b5c9f940d5807203548f642df9b620b7c7d182d51f291c76033927d211a4984840412f874215ac9ec83c5025e38e21acc23904760d6238bc3071da91c3e1d193468c2b0e8c1cf89a68bbb132c9d045ab89ae484a2a9c6a105f10fa619d8f9486b30ee449e42db8da21b3c2d542a5925e005401382a503aa0d8c0b8818b06ce3f02152c1b90a220d6411c823d054a1bec1da8e5906d20d42152c1b9054a149c48e42a5925e0d64491931d26ae07e411c823b047a08dc30487450db60fa4400880322261e5488b92b9041608344ce87390e760c7c05f85530fee0da4152835106aa34e484b8377032e0b0416d910117490fa698e86090db608e41e1835b25720d543db819722021d9a1acc92f07d20ecc48b834f0aa60d6436d85dd123a0e8c98e86088bbb39549d693b714290d6611c823d06a20d641ad81970f8e2474261c1710985154e40188090f2a210c9d6876912210d3e37d88de837324bc2ee830b03720d3a1f4c239047a0fa21a7c34f121e082c437879507420e7442b8953135e1da448b89fc83730c2c11c836b0aa64ae41ae8857135e06e43b489fc8aa70c2c11c823d0c2a51ac92d89530aa626ba30ac237136e200a2eec1c9125e0c2c50044fb8d4a0a0a1f2c23b047a386c70e839487271854832437f895e4b2a193c575281109064009113115e252a07bc36b04a1008e00a802301ee24ac4688ed512d104ae095836b132234d431e88ef1c0504ae11c8015003a009c11b802306fe0f944b080f7031609041c987170e520c9c14180ad081a04ac7e68fc91f7a3f3c7b385dd1c664cfa095c12b060e22f40b888c08483009c00a818b046e407c8228fd104823e021f2c37f047200540138237004604a40c584fb203e40c48228fd102560d3c01e82a7055213347c0908b01fe11f4241845920fa41942ef861306420f9479a9055101e09f40a38697210a4ba47d344fb8e561c9c69a4327864e41021c9c71d0e4234d2193c37f004e00540c58fbf046e0c9c80642ff85fe04747bc437f8472005400e8027046e1c3c46984fb12c20dfc82290212082403438b87290bba410c141903b015a10344d2886d10d60e4c34b903524c24a547f387c9206d0dfe1bf88ee89f713ec0e489ec89f713ec47a876f0e7622b440588f907862464481c35b04a123e61d0839f11f223c23b7c2370cba0474075890289f708e411b836309f618f469a828306ce020c33883c328822004402880922261e94421890912d21dbc4a193e903c216144c181970aca4e62484c653046e04740a68d42823b0ab408e4671873a0e7c49f8935130d13ee1b185c30b6a08dc33889091a6a0d9c4bf82ff09f651041ce8c5b127d13ee11b84fb01d6047608e8f6892131cb4393905491a71c3c469872b121123e649a88f892bb083c1b6930a9213009c00a81911211)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106402a80d5a0f604f49af40558122420c7e78031007a407402a908902da04dc06a405580aa2492047c5ff00ba015416a8895066617347bf908909060af469240898122420c7e78031007a40740479089011241c40b6813d026e41ec06ad3731efd02260489083026242342fc808f2112173401e901d00b23e947e7861f01aa033c313907b10e61dfc0444131811e42240489083007a407402c8fa51f9e1864135905303ba227c83880d504fa033e213925c811f0244841803d203a023c3bf8873019e4dbc83d40cfa15e37b2047c091210600f480e80551f9e0224492907a8113108409e808f03ba09ac829403d80b23e9404890831f9e00f401c85d3205e02247998131211217ac067886d23364d944278f7f053a013c2418d251ac641ec233908c819f3ccc84181ab019e41c20d5c039205e420c11f861f01aa0c2430f807704724b44179864905120d148b8929f0d361a7c11d41319e6600e48179083007a08fc22787c523361dfc43680cf20e2187c06a937912a217e47f9908d25624b4206ac40d24b9033e20c87d6811300e481790830112466c43680cf035641c2067c077255902269b2884f089e3dfc14e9089090649c202cc0912106022480e85d301aa0164799842d087e41c483d85b524fe347202cc0d5081a022480e809121063f3c01e8059026217a49bf80cf0ef61dfc7bf9089233621cc2f58483109e0a746b18309a11a17e49bc40d58112407401c902f1f9e00f406a9089089e466c436809121060a940d5c5d30bfa1892067c0912106022480e8fcf007a113c3e2877f007240bc0678eb51fe6263483840d58112407401c902f0122420c7e7803d03560b5c84686190596174c2f588191efe04b40579365054e03543e284590efe0fcc007804922fa3ccc14480cf068e3fca0d5c039205e16cc7bf81ab054b49ec83841ab8bfa174c40c908928aa113a044cfcf011200c40d54089811206ae799827720a63f3c1929277212102262f980550122420c7e78e251c4e04c404481dd03ae414c7f9826b205e4ba43e8877f0aa2137483d840d083211d483884f7272102260d5840d011241c4213827d932e41ea044c1ab081a4e343bc91f1026217cc0b680890b6a4224846907b0c9211dc350866e83574e343bc91f11a6240bc098919d24f641c40b685b5211211dc83d40918e4e425203ed043007300e4838807d1e6609f483181ab21060a947d28811211a0b540488129028e095c7bf409184fa418c03e8f33007241c40d58049085a01cc11f824d01210a9603e8f33007241c413e90630356420c152907b085a0b4c97485b3026a1f347bf87e310320c241549088854b01f4799803920e209f483181ab210617fc2e982a5281a3e92152c07d1e6600e4838827d20c606ac024842d00e608fc126814b012109f603e8f3304fa3e9421c907b02960a9221cc27d1f4a01f4799803920e211f48469375081a10e426f90831efe17fc905447d84fa3e9403e8f33007241c4302847d09be3dfc02181472416420c21c86b888fb00e4838807d1e6601cc206841b232e420a152c27d1f4a010403e8f33007241c4218843d21060a9442787bf0d2e1c74215d3091fe50a9614e82a9054e42247bf847d22b909f601c907100fa3ccc039823f049a09f47bf8043054a04a409a907b0866466404842a580fa3ccc020803920e201cc152907b1a364af484142a580fa3ccc13e8f7f00c60b4c081803920e201cc1268433087a16ec0a6908d05f249f453787cb2336113c844847d14e20f7c53a8513264d09f603185df00fa3ccc01c9071054e4e3c09680af0f7e035434b845d24fa41ec12ac43d211901f601c907100fa418c13e9083054a107483d843104aa3e92152c27d210601f483185df00ba00e483882551f4a10c483d813d0c1e184c690908d08b2116c14e92c7211109f603e90630bbe00cc02e803920e217fc20f85c504fa22541c690890596423442f907a80fb00cc02e803920e201f484185d30bfe0a9493e92e9211a3e949ba840d084e0e3483d42a580661f2c34b919b0d464d94227840d1efe2064844407d807241c421585e50c2201741528fa508624dd483d908d027a49f43e8899f00fa1dfc7e780cf1fe50a9601c907108561844019807d1fe634b4396905284ab0b4c13e8255210509f62ff841f135a0b7212ac083047e09f201cc23f0072095413ec72d22a9095601c827d20a60c8c469403980d6420c2e9803904aa3ccc019838d054a151c83d4255a10600e412a907b0d324d948c887be8073420c305823f049a103420c841508223ccc83d906300721a64024809126ca01b43df8fa50d2e287a34cd083047e09347bf8547081a10642088f3320c600e40218479012237a490d93670abe0e5c27091028a8f3dfc305806b0d323ccc01986a30d2e1e2416e8fa50596052405a812100ea3fcc2a3928301191a8e2e9886b0c4d1a662e988a5088b1a5c99692e91f49095630591df1f4a095484185d31a3a34a4435932d1efd09568ef8fa504aa3dfc021932d028e1efc40790a120c6111440c908904fa113c829803d1f9e0c8c88f909084ab46d4846860b00d608fc05f84df054e418c22286990f7e1a5c12a82cb183e0b1461386a321291a6699f88d28073182c0a6814b1efe3e941538039143e4ec434c87cb08b2418c8cd881f109e420a469c7232121) (ReplayFast.packedGroup 6 0x5433040d5802a271a069c01501b1033e00a89c4818f00542e4402b802a00aa033c0672535028e25e92008133194c743406b8422084c1bb85390451008e37c8d74802b008c00a8099025609441cb835b260a37fc329806b0736510204cce09025502462508158804724bc0118237002a0f144018f6f0255008e048809912ca0e741d186711376008c46883591b410266063834f0746248c30a893511d502464978237002a3dbc806880310460f22047d1d5222a0f1a045cd3f1ee10226164821080fb34ac69f870a80f7474432e93b480d707fc1cb913c80b322bc889857100b2087a031d16127b5017e2bb83271b150176909855480b715dc2518d8080b34f444344041848a34da01ec6b50c921ada01cc11b023200ac6618b92806b18f4018d41b050d00360ae80610019000604890830062418c000841120e2103401e85d110ea0244841803120c6000420f8f33083641ec2089071006a4074821843d007213f47f9871d00b100e604890830062418c000841f1e661044838840d264d00d601c9053000200c483180912106107c799803503de0c847e740358002103401890630122420c20d907b082241c420f8f3300e616ec7bf90430122420c01890630002107c799841b20f61044838843d211a10342e8803480730244841803120c6000420f8f33083641ec2089071087a4234039840d0ba207cc2dd90431efe09dc80e8035a62e00e415387c3205e1f8c30f892924ba3e92000d04300ba40bc0008f330062418c01a806310e61dfc2f48fa500ee017c048804120f6113409e861f00b5010602e902f00023ccc0189063006a018c439877f0bd23e9403b8091210621b48b3881d08b2466c11c8e251c4e010413c82731efe407405a8149244e013409083b7143a48b407d82eb072e0e540b2816100d3147c114404180023ccc018906300c60244841886b23e2017c84480690d420102034d08900ba40bc0008f330062418c01a806310e61dfc2f48fa50122420c43591f100be01a4020d08d0bf229e402040698c320bcc94f405b8116016c8b884fd1fe5018e048862b210501760008f330062418c01a8091210617441c6907b00be0174020c42f20e1000602f8063000242248218041205e00e480e8091210617fc0189063034207c47bf40018122420c020902f0bfe410c02f803120c6174431393fd10da21ac7d2916700da09e47bf932d028e02d4838843320f6426c00092af01310106048908300be01042fe843720e10106020805f0062418c04890830ba2189c8ac886b08b247c4034907b08b606848448f7f086e41c42da8fa5241649c415e901c808300c48318041011101a6223805e80c7111c83d405f80c6410c439877f10d61a5c03490710062418c02f8f33006a024484185e91f4a4dd492e908d0c3e0cd481740698062418c02f8f3301224a4484140638062418c04890830ba249343149071007b024484185ff0079017e048908300c641c402f902f0062418c1368271203a414c0348a3b0642098a034cff300d202448418031180e418a031c03d00bf00c483180912106410c02f848f1f49017e02f90890122420c01890630ba2410c03190711d3e4234035907b0d42052c25b8597212901ae04890830bfe00c483185d11a3a21ac0d084451efd018e821806300d63e92031c03120c6024484185d11a36018c83d889504a901ae8218091210600c483185d126ea423444a80670855017e03e901d008e024484185ff0062418c2e8862710da21ac8b3869704f23dfc13b904320a64ba47d48fa526423fca02ec03120c6024484184010122420c03592ec80ab07b46df403180623ccc02a908300ba09d4817405d80aa420c0188f3304f6017202ac0550062110c799405984da40ba018c03100b21104841405980be40bc047907100aa103404180a320f6033c80e805904d601dc03d90531f4a04cc7f985b52406297a067c08f20e2206c82140a38876015202fc0550876015405183e700be1de434b82dd0596020c0188053019e40744b39043221a4f2497481931fee4bec7d240cf80be1dfc43985ff00aa10349bc40a380be1dfc4398055081a00c40fb87cf2121017e02e8055081a00c42f990430b8e3dfc02f83e708f234bc83d81d52715017e01884e126c50166821808f20e2017c2fe823900aa10340188e251c4e17cc13590530146423402c8f7f005e04dc0b6808b21121dfc4f588731fca42440fb81990d821afc1fc803b0cd61d34178812480b341c402c8ff303b617f402a840d006210ec3fa907b2112034c66b40598062014c0af802b09c207a402c93628147017c02a803109c210ec83d8d1f014617347bf83f72111023e2148054811309b480e40558062447c848805509c24d2c191901c80bb01f480e4055806201541ff901c80ab414c018911f2122173c029805500fa40bc13890431e6600cc27091c727a61164844844f05521f0c8cd887b10da197c2cf862680b319e48ed405580aa01f4817405584e23ccc20c82a4806300c4821403da4f640ba018c03124ee424401e901d1f9e09dc1929052806300f480e80591f4a02448418fcf1c4a389c799803101120154838805d081a10849a5919d20f6136c23584f31a8101768178f3321060174067808f0c2e423202ecf33205e017406a908280ab3ccc044902f00ba02448418fcf0062)) (q (ReplayFast.packedGroup 6 0x16766af8d008aa30e8c6dd4547892e337229bc497281d147e42b8795275a2e22277c587094315a4680408f99fa2a6425084ef17d633fc589868d074215ac0478d9d0206088488988011dce13da047c56b186a0c1c04784f78d1a39f465044ef96262fac9ab8d0115321374276c3a109bf25e42c344dd8b0a2154430911310161c0c4b844db800e0ebc2c391c110aa215c457911710d21ce439d86bb0c02175432b886489432fac54c888518e9123e278812f090704b409d915e88fb4eb45b6404b8ab64e4c881804b08ef0ecc15380b524d111be099834688d31bdc4fa445b8f6e1ee43b187f31ae5108e967873c8817258c04c91be87a70a441dc868d08fe453c91286c50c3a04cc89d43d182463e9a19cc3af03f6444c45783390fed05fe3d488a112821cea0b9c0070ae20ebc1e28801115e1d143a1860122d636f436786d125b5002e30d840a800f116c4fc817f13ca05cc485800b10fa001a0bfc511000f001c21181f907a60f44859817f0845119e3d488551142083477585868017002c211445b884615a400383d307a250d48fa440ba2e2102c03c843483931cbc31a81c9018d110e37e86f3018d05ce0b9800688830a5c0f4443d88c644621e7cd75097e15f41e78434885f1c242de40a1814235e404b802a88534f2c27240df81be03c401541358ad60e842c383c5026a088210ac3bb002d05fe2b389e881af08540c2837906ee038c06b817e87f3214407585611b1e05f4217438786ba0b52035c06b2856060c0be846286e315ec25f855f03fe089c88c8d7b01f60e1c9734007800e0dc421189e907f2147448541b5872e4ee2035c1b5285250ac035838106ee044c881915b03e50fe62b4844287b7220c37643cf8a16143c9ba4371800e27e421189e90df2002c2d4875913e5002e005894e834f47441808e2e80bf1a244d4400b8ad610f2003c9310852017c21188d903aa159c2d3800b000e0f4c2d1859d0b4a0f3c21e83710b0a110442a885710c2211488b880b09da13bc39d8d71066e069c3cc879b0f3e21e444088970cbe1ba424b8683266d0f361cb821080bf116c214805f079a06121c6c0a503e905fe0bf84630356089202fc42908b60e341ed817d03060fe402f432388c622f202fc05f1406255423184651ff226c450686e306450f6e02f83d3079e0fe4501895513ae159c1e6821100d60e5c0cb897d09de21248e843cd817e03a44e78977079a0f441ed438d8ade07ec21e805f071a280a217c21706ee118c1128d7b036210bc0d544638226118a232d42d088a118e087802a88b710a4293845b13c90dc61e983d1060e42cc1b891ca88b7108c2b38d8f079a0f3c1c686d31c0a382c70f85ef26e1113e1db816d04490e361e683d307a21b4c1c6405984b20162214c4291215111e22283b30abe089488c81bb0a8a07cc0458432888b044ca13443d87a60f440fd90b28647159c1e983cf09da0c8c3b9837127fd10a627384230ace10f41e683d307a242cc22084291c0a07642708da888870d8c220c3d307a203dc1b890b2887b108c1e783d30ace13bc3b988590b0910e60ca8ff88867035495b442f8a8a022a0cac113032910ae039933d23f510a602f83cd079e382c70284290a5d108e02f89ee86470f4c1e7832283c702140f14195821e0354428405f80be273c4f9855900b6145429589e9129e065448544018c36497211cc3972216037488180ef04710fe61e683d327b60dfe369920080bf017c1fc852106fe286a02fc52b0a42017c200890a86470c8c4234401926205cc4f2405f8eb6017c2ad85750e62145422c8a13234214ac48d819512be28441dd83c7a51e0dbc6bf91c480bf14ac1398575280e145429491a100be108c1d08401122623fc2b781a5078d10061d08195139226644da88e1092a1004084819b214a2092211c2730aea501c29488f3129223144a284950845017e13983bb251e35fc02f4423860a0e7c211842786c60efa211c529079a0f4440188071062209c23184650cba02fc200910b12d910061e683cf010a108a1fcc52b0a420e8c1bf891b041e281a1bfc51508b21d7c29483cd079e41cc1fc9064832b15bc1bf819526a90ffe3ad810087f323041f843f786c64bcc9d643e7833e22ca0b9c3cd07a605ca1edd1d10cba22a4419846887b3156402d43d58aee156c2cc43c783f60f4c1e885370f7a087a1c6d3a910590dfe1e983cf033a13ba1acc2450c6e0a22116c16d04590d3e1d1828d10fd0d1e148837906220b0c89d804d00550d161d8825905ee09041c4835b16510cd619a90e5082643c219ac41f0832436a199d113115e1c82191c3d107a620a2184c3b128090bce9ed90c1115614c49e242dd872e03a489d42d59ad21ce2164c0792245022e0f98faf017901f603e808a854f15dc152c1e9045109f62b4856b17ed09e671f820c84e7156c1bf42638f1a219a12ac305239909461cb8216847b045c17c403980722acc0bd8afe807305c40bb8b76802b005401c423b802a1d9a00bc015002d06be00a81ae847300546c44237802a37da0fbc01507b507ce00a83d483df00541ec4029802a00a20f6c0150da907a600a8cc28357005444641a1802a1a3a0ccc01516f505b600a8a1c82c3005411e415f802a232a0aec01508dd04f600a8814826700544f14131802a277a095c01513a103ee00a89ca81b3) (q (ReplayFast.packedGroup 6 0x125c386933722be215442b8861020e445c4058009915e21a488991010e721ceca3586bb0baa1f0400446a3808204c20f2c497160d051628e814517e214440f243db8c021cec39c8ee70caa1b341ed41e5a21a079434cc3a31b6d079656381e5158512e625c907c828b0514288942f072e1a641488ec10c6d1a6633f868f994e186c67d467f95da2c8457d83051c610516288942f072e19fc077821100a244341cb829d0ce2051233fc6370a2219fa0a2c3a30ad21a6434789d3192a31a4584835d070e10a40c386d10d9e051234cc3a30ad2079433e862715e119fe886867f19b61a3e1d184970e1a1c3c430830510161394573467f874615a40f28b070cfb0d8c07b467185220b02330c0ad23d601b4113465f8706428c4de46378af60edc88c8229037a05b2315c49717b918a63698bde8c4f0d7436982d48c4b1a346ee461f937a0e5230ec5312181186e1af89568c2b04c417b46138036003c0c8460f84b20d943c7460b81de00aa2f4c6f10341173e0bb81de8b931b0c0b384ca8a8f49547e043d391d21a341dc863d0eb235443a886f1026504ee1d887e6812f096c04b8650817318f41b587a0801b003429580b8825b15ac1d790c5041a04ec0969330817302e41e9859d1532151c67e45b5a57251aa2a3cbeb0742120c862820d17110f4e2ce8a990bd233f454c83970b6a33fc0c581ff017200341e993570a8e161c42a88570c26445c33d873b0ca614b431e84b10d61171e742873a87a70a4439883b9072a1d641e945b58b3a171c54c44f182661aba05cc00d01722e24185852719e902e62ce8a99060e003405c8c3503cf0edc14883970b3e01a4227816d035642ac88c4069835a05f403440b9801a33fc2ce8a99060e0c146428c0d221a45e405c8c6b18fa321c0f2c7810e1902e61cb83bb0afa3fe494791bd2242362c85181ad0422222c05c81f703ce079414386a91b3d04be09784f08b3b1674295800c8b3b33f42e4800d0b3a16d42e745d3889e150c0be876c8b9f45ac29386d319e916762ce876519fd0f6e1ed86828b93495c5f545c587422faa2dac3a31a01167667e800d19fe167454c85b50b92200c88b85cf09324f6c664852519e916d61dd857d224216941e288010fb61fbc63a8ca10eb20d741f245a5873e16d22cfc3971d71167654c85ef078a20048898beb0e2231d20a2c67f0cfa1694959413fa2864f6a047c56b17d5016e34a8d7480971d7c899400d96261674006808f0096171461a8a99060e174c1e288010c2619ec8898d0117d625c42cf8103282d012e04781450b3a003454c804b186a016c09f88030f2a43ac5c4413f860e45fc5ce8dd70ca6345c3af863d09461ada02dc5770ab208ac65d81030232016c18388fb100e1e4c09f80bf0866345c4908d0a827f04fc042852919b1012e54c8c35060e012a0a2c59d028917f6341888109dd17a61838c348b3b2a64047800d0b3a17f4886860b0c1e174c12e867b1712184c3d48801041a0f1409d85e909461d7c83e4613915e34049f98bea8c1f33fc33582910ce64bf400a460b811e00342ce85fd0c1644344378b888c170e8c1ce8cb48c0b1ccc8d745fd87720c9c2ba873105221d6c27f937728021bc40d085fd03fe0e5c6e49383072917f65cd8cb306c209144ba459d8b3a023c00685c505222fac2fe88011dce34042838ca08bfb444c2cf8d0107624cba2f4cd1717f61f842838ca48ba70e8c1d08bfc8b8b0c9c67f459d801a023c2ce823905220c9c5c4886f07460e7465a867306ce096401a80148b3b023c00682390b3a345c72a8b9a8473156c11c459d95321d6c27f8ced19660d841ce8de317360f5429484b280971d6c822400d811e00340258cff18ea2a6441a859d153235c4401879509461d7c29083d50ba62e222d2c87b09dd012e025800c8b3b34041f08bea809744342d28b88801b023c0258cfe800f001c00642db800e0b6a004c007001113be003882e83c7001c95241d1800e0742025c04b028b2a6466e8d4f1869012e0258a9919ba138c3ca880318ea0e7c18283bf22fe0d8468084ff1941012e025875f1532048c0a28bbd09de3e9a0a2cd711002444c2ce84ff17d613bc2e2404b99ba17a454c814516be156c1cb804b0a52440c62b8c6302d60d840f14145860a35c440387931712442c29480bf028a33222f7c3a1073e2ef22f4c39f073a2d7c62b85df872e012a211d303039504f635b8653027a108a2e9d0eb10ce30f22e8c66b226517164b88d008b3f34047788ca08b3b2fac2778c7519420eac6aa407d80fa34aa0a2c085028913be0848c7489434d9c8e3924e811f33f4589859f011e2a6467f84ef092e128466e818b186a0c1c3b2859c89432a6424c84970b8a0c1c63a8cdd19920e7c6b88dbd10062024329911710861614250857d07764f6c67a8e471c7517266b8917f190d171624c8497092230d463a8cdd199235c433580f51b92200c4048e3b091205ac41e884319ea0f742c2853109a513be54c85c9060e17143b2898509dd17262e48c35076e08041cb82910eca13bc42b8861222e202c39d8ee709ca194c1d1913b0b8232d407783950ce60c440b645cf8e1e34022e4c5c51531171e1828c748b8b31d49be8d708b6b0e7462b45b382da48222d3c3070e1d167e67f8b13011e167c5c487650b4b31d42d1c39f10dd167e5c48e551a01) (ReplayFast.packedGroup 6 0x50bc3f6835d15e51fb60d38af316222b54369830d072e03a43f693c68fcf034c0aa43718abe15ec1b880e31af51f8e369835f061a05dc29a47d794463b9c52e46f3a2320e0c3798d7a813302640c347d39876353c671470991920c1c6084005852200121e7c1c50e120f3a3e8c71d14511c46388872e8c3f390c30f47cfa33a235c161425b8f160a44135825b0ce234dc0a2914d02651f364de82c08627222c3df400584ca0c4c002839488df0a4412d8041028a45344d943138626099c23747cb852602f23e2c20d0edd1f063e08ce88f870a0c9f5917c8f831c7458747bf848a0a0a3dec1db1e2101b603b806d050d07ae2d681ea8f6b080c8c9479ba7360b123c9c6b5007a1a6a35ccae502122b1225fc4bf0d711c0e015814501791b9e8a8873c85cf18f41b582e686770cec842467f873a0e7c536448387460e7c63d442f873a329a192c5e10505088e1ce839f18a505061b08ca4826f0c2c54b40398a3200e2096d3db170d041e1858cf88073041c01c8a3d0616144454b40e18af210ba01cc511020e050408380e1064a147401c82230b1221844058857222e1e5433f83a3266e04b46af867b026e120c10684e5156904de1828581096219ac3b7820d041602fc09b82c526961b9c148913b06ee0bec8a786d504da3cd435683cc8dcf05c455f467f8b12218440588570f3615ac2da8063170d00e6083851d031e16042eb85790df21d6417e8e2b0dce1d3c7e88377070612c435086a500720b0c1639085269611b423d906509e60cee2089072864b160408384b7044741f428e871f0e56063c83c904b064a3f1a070c51101c1070e2b4933a81c3041c070814189322dd4097c30b198d038619d8703020e1604258866b03861624430880b10b61e4ca17851d0b0212c433587a10bae19fc09793370cf63abc335857b04021c9c0708103118639d432f822304520ddc16182c7269602fc236847b028213cc04183cc844739d42bd84fd044647ac72383cd26960b120e1d2fd0c6d04be09788e281c315ec1139119037a070c1bb838322360382381c1070a3a063c38186e68f431d644c4433b8a221c2c2c084b7020e0cec3cfc76120f91c2e6f88ccc86771be44c48ff91aea4dd4a17887d0676063c8338fc700721c9c83a870b083235f479746e7831e41f43738fd08d83215c430880b0b6904be2b485870e1e215c182879515c24eb45ab412d825a0c2c3608b34825b2ddc5eb812d025d12e625c8aa28f372fdc38e8acc8e17419c83a8411083241640248f2e8dcf126401c45a180924b0a25cc30b14890f361e684b90822205a25cd069083e3cb21e6d05720b6106479540e18e1603840154087810e28fc0b88a2a8677126466a8c9112ba2c0a18cc73105220c62083c51d0a2216841e684b9020e15e437c875923ae1ae47fa80010a16146493d9031067629f22d0c3cd0972041c8868581096a15e439f84e70df2000428c8df31fde41f438f87270e5641e483a904b0d7617ec37388990fa63ea4814927b0d72142a1e6c4b9020e0f340cb875913120bf41cd910d0b02483c28c8a4d149e12c4249907c879b065c25c8581079a443425a879b0a3213f46f985090b411e6e2c0910d096a12e428c8df320fa1c0e7e3871f0e5641e4192904a879b041c4c4851913ce1cac1e68509038a06f40c886c300a24612303c5ad0c0d0f3637e83cc8c0f16c42d7831723c116868e390671e5e41642c4841310aa363452644b98a2212e229dc56b0f6912e608386f90e7e0e5c2c084e70a3212e427e910d00021c0c258907d20ce1c7c393860720f241d435d86e7109621c451d9059238e4d9c10844b98a32041c37c873f0b02139c25c927b221a000438184b1205241f47f7833b0e4e1cac2d09075209622643e98fa88973146408385810a7603d438184b126ce12e43ac907c8973160428c84b10e061be425c8fef20b2419c000871f0e4e1cac303907920ea412c35d8411104114ee2bc86f90a76142a3ccc19b1b0d06fe0e381bf00551bb62b58bdc85e70d7407b4107820e1bb4288851d05e51bb6083879b0a22139c376478d8746215474088608ddb0e8c2b48797106e46fc42a885710c2180488b880b22fe1e644b187390f1a0ccc07b83310c86175435d835b0dda0ba444788cd03c51e6e28881070f351e661d1856901ee0d743cc479b874615a41cb883712c603dc36d865306b60d743cc90b1038a3be41aa807707120c440a282c68f33366453f478da7b6294a336c39703fe0e5474582910d3514ee29d825085e728c4551817705e62a8a332c66d0cca031a385c70b00551e26221850a8ef7114c2464779892e33823b9cf570bee282486a46fd81ba1bf23b3c36306ba2bea3a6d3db164119fe62e84e50cfd1c8624c84971989092612482c4845b0edc116471d82ee0bca19ac3351a651c462d686d88e1726f498f47038932125c65e46fd81de03ea379c53d01791b0e14886c28dab49ec9ba914e8d9b0d9c13f46c581de090c16246c3872e3b02360d3db026b228445588ad2226210c40581348c17125c8af414581ba182a083c145221a14740838b19074215ac671849709bd041e0a283af0a3a15ac88684e7228a161435e91bf0212215c88b8107272a074e30087390e761aec0e9410789ce041a35cc3970a76131c128910301de0642083c107160d1aa624b8ce2820f)))) (q (q (ReplayFast.packedGroup 6 0x173e2b480f688cf0e8c1ce8c9c83a7005c30185110012005c3e083a30e020cc416584e700020d8c37683c3030e200c88b81d2879f0e8c1d08be685df4f3c3d641c5852e0dec2af8219111a045406a41c3873a0e845e34143860e30ba0a0d3ad16cd03861af85ce80130024177886501c20bbc00483cf14510386177803915aa00260e1800905de1de424b801701c2181c3eb8a7c8013070c00481c505de19247fc8103285e2a7406683070282050a0e2c1c30f4200220e1c2ef0386146443a41c38386341c23385690b0e218440588150387071417780390fa6070a0e2c1c305de1c3442b9117266e19ec2c0873b0c7a194c42286b083870bbc00480170072070c0e28a6b15061f5e32e91ba838b15a42c3885710c2445c40591d10fad070e0e28a9f0ad2070c2c386db10c2202c3e3835b2815180e0e286028c9300e461c4607892e2122233d42f00110bbe004857b02de005a107c4ad01520562004c009041e2b12004c20f162e005c312820f001200e41778a311a9e2b72177c4e710ca181a004c20f1632083c0048ad523a222844178e8515e5002600b820f0c921244148800901d20b7444c865305de228439d42efa22622bc997894b05de09b40a940098ad600242338ab4801315ac2739113115e485c4b893f300c200242c2482f802e0ebc174835b22562b52324c4e70c0d0026430880b10ae445c0048854841f19241078039002e160441e882f092e189425a867520ee19745d8483d8c92083c01c882f107a15ac24b858710c2202c0dc8c38907b189400b482f8c92083c00b882f0c4a1de2417c649041e00e400b85810c4a12d433a8a9320ed0a1612c82848c93083c41e864910f220ba324c83d041e00e442b911723a221844058648907b15ac2c2856b041e00e400b82cb09ce215442b8861222622bc88b880b23aa20f424b889f07b618240e99336913f1c04a35910106b6065ca05483d8ad6444c8ea883d0f8e0d6c17491d114b921e624b8a5087b7503c60e420f802e0f6c10788790c4a2fba44cc2910e51083e10783db10c2202c7738bc8841f0f6c00b820f17de038443c48978a222fa2324c7ad1765083e430880b10ae445c1ed820f002e474444b86491761225e07088950f5a20c244ac3b103fe0e5c14882dd110718143c58132831306240c086a98222045401543db87b61aa42b58585002e2154889888322011ebe90386728cdf0d9c12c80a90f5d19261cb829101d244ec49d866f0c9209721edc20f002e225c2b585850c4a15ac42a88572226445c8ea83db23a21cec44a8c1c87b721548898861101615ac8ea8857222e22bc16584e727e621a428883db193d225e2b58701112e161201fc03f0009225e42a91132202065c62748958ca60b72447c3b103fe0e5c14880e905ba181449d8dea911b0ec417c943304ca0352441c1970c0522068e88b2e900f47445a3420f841e201c5f7420f841e201e00b862510f621e4312885710c2202c40387ad168521ee2b5887b0b0921fe751846690f7218440583a109c9208642b87951041203e2b5880f0b0921e6416858490eb124c24b8a8690cb125c514485f89262bf242dc65d12c5212601c8a62879f03341e74847a4760842422c519096120f68e88a6a906703349194831a3a22eca417c587105b15a45f84825a3a2304a411c1f10d61208659c93ad1589207e8e88c38903b2c141ef8b208197032c0668b4c9037354c5c647218e422a32381c9bd0e05205e1b1895c8e1304a438447798ef22a72307c3b10c1d0a9e1d982a6885b00e4006442b885a10aa02fc75900bd1ff6148867287cb0eec1f242d986ba0b623f6c3a111a91dde2b787768f370e7c1ce8c508ddf0e7c1d183a1178500961cf83a314f5005e3778c67160e0e7c00b8bdd0ad619f200bc6ef0a32319c1cf8017004a12443d0840b19c51bbe00b84930a32317c1cf8afd004a1bbc5ea879b0462333a3cdc75923ae4e5464646ef892612443d08ccf073e102e31e840a841f14441d0820f19f102661b1809908511aa65f79395194914fe3548a9e89db0e7c1d18c7085a305c43774017802e139c168853f0f3613b450b8bc28f372bb455f8607874615a499b915f0b0e215442b88612226445c405821f00c20022276c56b09d9137e13682c485a3137c2b583a10a7e161c430880b09ca2bac288875923ae0b4229fc4df0a670e842b5858710c2202c42b911722be07ec9ec873928d60b3c18e87fc89bf005c5dc8017073e137c5624023873e008a1e7d40f23a21974299939e802f005c29f83cf18e2285c57143cf873e2c1c1e78ce28a7f005c3d08ce0802f005c29f8ae518124744456880b285e168e11184e48a7f005c131839f09bd098e1cf8ad500470c046e3401784c600e4892942f002e317401182d109bf4df427242d195ce189c56f4023a85e1fb41e7868e802f00e44d1853f072e03a4108942f04020eec94780170f42008c0de80510c0e1e6a131c26305a22b94241886f16b50b461cf82d10b462e3c1e7c56909bd0b461cf82d084c7205c5ad8ae504c631cc1e7822310dd205e40b87a10b462e3240bc7a1162d20567738ca490230e7c18083c485a32ad458c81f90ad24cdc387858705a2215442b88610fee1e54405820b06360f0a407c857100f1e549d647ed8af61fb41b88113021e057c219837701c61fd607d82288fdb) (ReplayFast.packedGroup 6 0xb6e0f98216855f2c1c131c26315c90a3e3ae868908d102c6165835d123e0904400824d22260ce4157897101621b8414782da8dd30e7c1ae830d0ff21c1a1a7c30106ba0c341a7467d86ba2ac22fdd18d24ba479a2d2cd41078f185c93d82f8849f2ad45798d93162107463ad8101126e156c2be83bb0e620f1a0e1c635018d050e1af84c2828300240a0814309aa00140e1800d0ace074448f822d9012210c3b441d186c603dc64d87650f3505060a184d50012070c2be81410eee4a3c0b781970286135439f8005001207442b383630f3603da0e8c9db192e30ac635835f074a51041c386c70602196c32b86cf049e0744459414182860014116876910ae21843ca880b1dce0502116c009000a050c64b8b7f275a1e544018ee68387050c0048005045a070c33e44ed833e06745e3422d992e4e545f041438b4a17ec26a800500121ba4116876910ae218488b880b028615f40b7802509d908b606a876910ae218488b880b02871cec3d8871f06c6194c1e4822d02862a4a116c57d03fe0e5c18c913b062208b238fc4e5073e31ba374c00d01aa1c7467245a5801200143748cdd0ed2215488985a48dd3135400280090dd2159c3b4885522261bec3ac847f26aa22045db46e990f62f822fdc4d5000a002466e85fb0ed221548899355166e1ec45c145fb801200143ab8cdc8b4b4d545f244ed9aee31a226ac00519c20014004869919de1da442a88612226202c9aa8be7000a3b9c64e88830f820d8c27280d5079213b454a8347060e30c2177c56705dd12d65ac88111695111e1b0879882bf2e3ca228c3a81ab1114223810f02be10cc06a837901c607cc0f493be88fb1b4c26a434787660e5c1008346800b0024002847d096a33fc40f87688b470d9c27bc67b061112d627b8759096a3bfc3b285a30ed2215c88b8ee710e9168e2d28ee7078a30641808c56896b12d427bc8031012445c42187690fa512d625a876910aa215c889911726aa47445d444b59dce13dc773808f0bde2084650447d88fa001400484b50b4617ec40488430ed233fa2fdc009000a11f425a85a319fe17ec4248814845b03bc06e81e9045917ee2b38585103621822d1c7650eb23bfc3bb800d0ace1614430880b0b4512d623e80090ee2233445280050e7e160425a877920fa1cac393871f0e2a412c83a907900020d8435d85fb0dd2212c4388992919b20048898cff26aa2fba452c0e9072e33fc2b3858510aa215c889911726aa00945e0860322751dc600280090ee122062c2839f12f11dc63b8880910861da4466477187a61dc444085670b0a21548899355177122062f784e48ee30e7c3b8867d8ace19f2410c58510ae445c3ac86fb234246cc2a186850d121ce41e186cb06b607223b8c39f011e0f0c1ad87711dce32823b8c7590df646848d985430d0a1a240e486cb0ee21ce2384c7091301206e405802518f111f623e80050012206c45285670b0a215442b88612226445c405935511023b9c4038eff0eb22e3240dc47d00121d5c45245bda3a22d121a6c57d0b7a1a3408b823d069a10d228fc689018d11f6002800908fa147c5c685670b0a215c316881a8a3f0024002847d0ace1614002851f02c21d6477f83d310c2202c7738821004a2d52410c857048a3dba28fc5670b0a215488993550ace20842c2447d99fe1d6428f81611dfe18d433486b70922162442b88610f2a202c773847c8a3f147c466c08f0b09232e34688ba919315f41dd8e411ff123163ac87651c2923060cf819d149522f612381a0914b30d42f88b88911f399c42b477781d20e5c94791250f92211a1edc1030ff900160048699000a04a424b800d0b12159c430880b111e1ddc452836107b522961e483071dce3072412c3630792496c1838c1c8eef0d8c34c8005001204a400684970eee1624430880b111e229441283c9060e110462648a5914a2eca412c88f000a125c2c488611016215c88b86991ae22092452c363113f0c1c1e4488f800a1a6444784970b12218444cc80b123e329a447c005001204a400684970eee220c34c888f10922fc2447c3630d32001409484970b12218440583c9060a160440b8c8306ce3564825442f8dde1392002c6990012001421748319dce2f42217c3631a02159c21780f6800b002434c8883000a34042b3858510aa215c4309113222e202c9aa8025106229ec52c8441155120c64478831112b045c303488f98f600961cf84e4800b34042b3858510aa444c9aa8857222e00944478a590e760014554488f912a223c08b8c02804b34042b3858510c2202c44c802509c92266272839f224a205c641488d8ace0d841ce80f69107002434c8d0110f31d5c5c74875a3a23052002c653000921961ad830888830d9c12c8035002a19cc220838a90931b0c00a87fc908b48ec96b8190868f0a44441800585220ecc1cb81ff22760b0c2e080dd000a0e5417a811b068d20f642b879504190a4e16382c507120a4c12181e906a5207e42b9117103d20be1358d368faf002467f46078766446411285390c0d1f4e8e88c348c9320e45b44607888a111c0dd81f31136053c02282128c07194c39d45cf808a0564256852e88cf0ebc4e642a1892633220e9c5671a0105fe40082a10fed005e400817f078900260048b070012005c0e9862519c1074e00481d308ce338c2e783611925)) (q (ReplayFast.packedGroup 6 0x228c2c980a51b9a045c03f81d3032e250c0ab814f092202fc41e858691cb0e741ae88e492872e5c5b58b91126f0c341ae92d491470c2c49b88a3285e2e243b48861169a202c4088b5a9147228c49bc593014a045c0e9893702ae49d4248941e926f164c03f8117014a24da49fce45127e2d345b48b5b12830d740d3493f96b22d2c4958b66927b0d743f348a3969a228c3b5c76b1005228e5ad8b6906020d7445149379712234c0ab84910b0621544578649171d24d63248ba292630e643ac8100925324a4455d3db1156210c2c1892f89220562495c3011c6124a62b38b8891a323445b1492789262f72492c4990926293a06dc85510ae22bc88b883901b513a64b1865b09d1248e14b86728e17148c38541f5a48207d248ec759280d007e1d0856b0b0a03dc48e801f10a924762b585850f1a3292482c3a3239520ce28e800c8fdb20cc9068ba6834b06943f648078f0a1aba3fdc56b105909be137891c8d7b201c5b344ef839a3fd2274c1fb0b0a21548898857075e46fc35e8971242e163c32186010dba13a427790b301661fea481c6f701b23aba22ac511188104460a08009120a240a06dcaf123a22b3a05ec2970222115406d80bc811f159c04748fd8e5623f20e9c56903a5247617c82f50c1a092a3dec1d90f791e663cc8b0683cb0794514491b991a223457e4919a00e434c0ec8fe0922f12448ec870a9227050458b46b98d7228a2488c6410511243e053839f239524165788ebd161d0e363ca89050719242e181924a92131acc35a862f01b1240e0a08b0a91ff29ac81c8dca87570eac1189257060230c247dc56b0b0a21844058811075608c461d48f990222ea222fc0bf08bd23d607682c4814f0c045d84091814e0242479c527177523c6183925691df15e43a048eb89d60002474d28f1ff2043c0d5809b035a15f41dd90a3094e07bc0ac4215894e085218bc0d5032a06041128fb302a100ee18b803a8cbf08042cf839700d2448485191bd0cbe187c10883951aea4e0c2d881612589239ea0e828691c739d49d348e1850200c4768407780ee509a46fd2d10d6123762b394231871236e24c9420842b03ac4288215008a0562191c1b51346167c0be853d06452366968882291af129c076941291ab03b433592bf004d102e1d1840a91a715a45c748d186022d42466c5671625117e180916c84f309e46de845f2399204e0a08ab48deb002458946e1894e3e32205c4a70815133e7e884cf20c91aee275907280b74a3c0d68ff910fa15f439882010ac2149c40980bb0aaa132c2d885b90b7e1bc40b0805a8c131bd496445d5954620e453f445b8a3a00342b391ca85ab15a41ce944124b60b540c385d51002190c45786090d761b842fe42cf83f6066c22d821d05a60b3c9f645d1894e1742382c3a11ab50bb612c83b106ce1bec3828ee128160c2490281a1022204540b2863900560274143410184021cc41dd81010b523fe4176928e81ff055c0a784a701fd22f625380eb02a922ce05281b308cb07d40be818308c922963ac86fb1cfa1cbc342868903d9220e3ac868d0d6921d625380eb28251cde00b9441235644a2171c7db05c50dc60ca8370854b0ecc15242b18e6e0ac2438c37902d10a6e14d839907290bb61768ec8901b05640aa8095024d1f763ee880c90c70f1c8c6484b894e20fa27dc259022e08f42228dcd0ce606ec14b802b013a053c0ab804d09f520fe1d98445044a20fc0aa448992ce122241fc1bb03dd208612780c6835f0e2c0d78234903f15bc67e481d86c21f9a40dc363225e109a40ac0a50c7a510a381c23f27c90c8e0748463064606c438147f9872e167c0748211071605f435447f58306084a3f3c3a310c51f4e31c824505111f066e68117035a06c4069838a8c1f09646bc87fd06ca1f02260c3b5098109fe1b486fb1bca029477082591af209fc3078309022222f401547c1822a04446fc802a871702940a7423586ca0e2a119c233046a1fda3cdc1a515e51e6655a80d115a91dc632e877123a11e3e84c91d080f701ec19090c08ee3353445441d187764ddc37d81d08e831d648d0473d849a0be219cc57b0fe90abe0de87e681632c6457986e31625028e58a8b17055e02c4051424f876209641b3812b0f1d02c6583824f01620ce41d1853114522b145798239156a0d746f1453188822b12058c3390a620a744838af31d0a1ce439d8655016114c62838338849f4e8c19c8ac5095e093a268c0d30589028e0518b0688d318d433486b681472c5458b80a315ca1d7c8f98a28849f1d7c89988530ca619ec6a340a3962a2c5c157875f095e012c31e88530ca619ec05183a30e76228445388ad115e20fc40587450e820f0c298856d0db60d6c39785150a4214a43658b1b09a22c02051c4af0096198c334865310a618f43af93bb01462c6433186690e6215d4147815d24da04cc1c0922916221b4c12740a389fe0d9c095872f0d96145429085290e7a2c9c590881d01450abe58a8b17055e11a4583475d86f60a5c6da446995aa11a4193875d0ee11dde371800c8ee3353c51883a31b8d1d761838a2888d311a458345a58b4a100a234c46915a91c7e78691b90d6d11a69d184690672197439d85f111422aac88988af26b6252c12c8ab088d312bc2ad83390746474445088af0ebe16642b287450cf6214a19cc3271631) (q (ReplayFast.packedGroup 6 0xc1c7b640e781ce04b40d38527091e04da0d3c12d00d6149c0d3407b873a01ea096c0e702a628f45a681b91006445c293812c8a37149c54b431f863e1cda045c58710ae21844058795041a082c0fc944501162f9a245c67b0db62192073c52701cd11ee0358ba8889f205464a439ba7ce327a03dc30d00f506961ae81a486eb2dd43378b6885c318f4441429f96520e243394235846a2ef213ec39f0bde08d64778bb484470e7c5dc40a7814e2f020d3c30b17d1054e0358b3881cf039c0d381530ad6161442b8861222e202c48f82230b6a08d40fa8811169908d69f386bc84470e842b580f724ae1614430880b123e215c3ca884303f6088c93a820b041a0c6c11a8c17188620541188c0a846b0a7c1ba4223874215ac2c288611016247c42b9117241e065c47d86bd046a07d62de8b5882a7069c073806b03ea0b84073806b166e088c2c487690926054a111c857222e1dba0fac06b044607d413e8bdf0b0a21843d99445175507d693a879510ae1da43cb851d17f9069e0d3819380d62fba073c0e703ea15ac0d384a70326113c1cd8b4c889f15ac2c2439b90ae218488b880b123e20449ed8b6b27ce2d720d3c3a10ad6069c181c0f7060616120fac0e700d607d459c82e197520e6c42b88610f2a202c93a891f10222f2c4df8bba83eb01ac0fa82e10737161428e808e85c3215c4308795101649d448f8bcb1756204413f8bba83eb01ac5a04153967a146c59a40e783ea039c24882e10ad6064c073849103ea0b841d0856b0b0a215c88b80a502a60e6c8df867b07f34f9431e882287374f6c5cb42e180d6088c170834f8f2e283c181d2b910ad0b861858bf6844701ac5978b430ad20e8c6af80f706020d745988815166507d6073849103ea15ac0c981a7874215ac92b920f01ee065c1ae81a683eb01ac6018569074620dc8df8a0f121e1b6c33d835b06ba2f041848bce8327161442b8795032506be05281528327351410640e78dc2039c0c941a791a208d465241938b021e7a073c58100d614742bf81d30bae160c42b8795222e06bc0d383690dde0e2c05f80e708f6053423687c5032607d20d7c1d30b062184405891f035e074c2c188570f2a2da4983838a834f162442a8857115e1e540d389351711069e93a834e8327064c10192f08333069c0cc8d74834f06642ca41a187d606820c1c44116e104fe95c87c681170e8c38793150f8d01ae293806a80f70d7439b406b85c201ac43e808b00b604fc7228223001a159c0d38c9f00f60d740c1407b80f629d20d3ca8f067e069a111c2e100d621f4045805b027e391400685670eca1de40d3940f1881069e5478c29192a0c1c5024183834e30ca045c22305c201ac722813f01164a3c1dd857d0306365c6b38ca506ba069c620422385c201ac02d813f19b5060e170808b18e604fe09f82e100d6016c722887d03060034181856707360c1411191ca8737159c633853718110c0e03581831c8a04fc5398a63125629f20c1c06b027e391443e818318ea22cc61a418385c201ac94781ad1ff2118c04d83bb0afa428c0f98567115504fe170806b10fa349c006856700b61d943bc806280b70fe4158805a80f7302c29b8c6880d7060c2b4806b00f604fc6198c73060624120c1c13f19f501ae09f806b152d01ee09f82e10562060c03d833f892e336a03dc13f05c20ac40358593001a33ec03d833f03a6161a19fc85510ae22bc88b88390e76325432e8c16830701ac09f82e10562164c0068a65151e474445088af00f6175209fcd99027d01ee89081b306d201ec29c81831baa084a158cd8f056206b42d981aa85630edc227822902fa01a42a18870827f01ac09f800d2852164ca17839b067e4ce43b583c4827f04fc03582b0867f29ec81c8e3115050ac62b3853f00c504fe03582e10a3a003425e81d31b1e158409f912100f6151463d839f067e40e45358775051a4f6c369806321820c8445482b109221f64329845f09150cfe99c91ca827f4f6c44c88ac80f744840d985d280d70b8403d8c330aa2022c1fc806b027e32a463e894119c904fe2a8808b07f204fc64f830106ba24f40d38ce8827f31746418c5510721b8c186835d116a1fcc640833f049a359a03dc2e100d601ec61a8551182a30ec09f883880f70b842a8806b00f61fd4459c92b19411fd6045806b18e901ee2a883f9097a1fd4180828d1256324c03d81a68feb154404583f918f6319c3c78c528aa30da4459408b82de373408b85390a8a06c40d681f301161fd401542e18a3a154447482e1001a30cc4948b87221231ca494ca7511bb08b4408455185c2147400682e10aa223a454b876511ba2e52474c51d05c2239600687a78f021da22a8c8e50f4e23a467d8551186523a63d382e1152d23963d38b8691471da400647a78616234c3d3483d873e0e8c5b242e1914620f41708d271c8a23a44728c331bb6336a472cc0b18aa239463448e99a4e39144748c7303f232b43748c4091472e1c41ec30b05c2349c49f82e11ff2043c94781ab013606b41dd857d214621f40f78928871b16141c6885685c3251c4a1883d114607e4639942d020630cc408880110061f6c1b482e0928f228c41e8943069e33ec4a3835d193d251e2b49429073603da1a7c1f9128e34346548c3d069e31f24a3ccfb193e251641c910f123d250e4518b86907b) (ReplayFast.packedGroup 6 0x1d041b486fb1cfa1b242a185650d0a0724365852d055a355a178c01711ae0bc42968c5d06450cfe3b4849319b90c8e030827f0b0a15a466780b319c50bc629680610a3a074c178831f80c20da40d9838c85e30ab4377827f0b0d0ab65ee849317a90a8618d826e84ff215c6b28860821b1b042c24061802e01840748397042202940ac849102d6043400b8061014a03a40ac8491029e040c8af832322f22fa2137c3ad118d09260b08ff9251e044c0878669035a06ac069824880c314b400b8061014a359c05c836b0fa618f446b927b07e60f345ba4061971a005c07487f9014a018463c892f0a6501865c6801722f20c8c030851d17f5096e2b391e8849f179c13741d18a56074211ac33f152d022e1b3808a8463129c46a422d8b62093a03fc07f11290016002885e83cb079405142238ad6207a110c29d002d07d60ea84d4800b1164002414183aa05020c9c57109b505f61cf823082bf0bc42374153872e096a09ec43b08e904de288800c825b1e5488b820d055a1cea086c61d00c5039e0bd801f8ad624342c240178a3a14b400f810d002e15ac0738c250926018c2938c3c81cf007c08680170a4e15ac09684930b0e039c42b412d8f4e308a00bc01f002e30ac3d385271851043600f847a8167124c2c4409186fe474200fc51d0a4e024400f810d01660034096802318e904b62b58cff0eb21a346cd82a1281d02ce05987a7004631ca059c2cb0f4e33e43ac847f0db637f4059410d81220e8400f8017021a339467686d3070e45ac64b830127ce31aa086c0170f4e336a048c06b17d601ac04840a78f4e294a048c7a717d101863d38bf4803f149c00f8129001a01ac030822d037101869ab8061060e2412030c12911ca2fda00fc06b26ae007c00680610122216c27440918742005c54a8aa911fe1974a0794410e420d740534061802e01ac5278a59128a292c52b8023281e29244928d6d1499007e293806b26ae005c048801f00c20434680940f0cba12446a3867b026d04366778ce50da64f6c1c38893192e2054635406180c2216c3d38cfa80c3043475e8061089e0eac634410d8f4e33a200fc091002e16043b086752116007c32e8cec803f19743b4886110162044679801f18dd0246035801701221da45f5409190ae445c8e886290e71016632286830faa221a00bc527012201ac00b8ba9026a0162073d11700b34f6c61940178122005c0358a4714ca016453587810ed2003453488ef0c4e297202cc797074215ac42a88610f1a444c457880b14ba0884480946b078a0d6c16b805914b502ce639839b19f1024604888f10a3a005c00687a70a35029e6b68a8280c30e842b581fb0ed212f442a914511f6483c8df882b00c202cc322810d08a1024e1d180f68123064c00b806b0122024c053849917d214945ea40a780d6064c00b809101260c1c0538897011e47341cf88f30eb21a3423f86f11205029e0358193002e0244049806b0b4e149c5fb4093860e1b4c1c3916b24922f241cf8bf127ce2ee2048c06b14a1022e1dc86fb1bc1005e00b91e306f621440be8d8f01d61df42b0806b01160e8405381030d5214ec248809102b2024c9eb8126814f4c7c0158093029d022e00b887500d6005c3be885102fa363c075808b014e2fa4369822322d5022e354838a802f039c081812d027a15ac1d082212226005c096813d0ad6039c08183a10442444c3db879510aa123c045927514ca144c451413d80d62ea4045812d01ce01ac72f92470e2e2942045c12d01ce040c045856b074208843db9113100216d2045c47b00d604b409e819301162f746ed8bb8811701ac5d4806b01164f9c312808f02a6200c3ca944517b9054e48f8153281e2f1a045c06b105a022c493849102a6200440188af0f2a445ca2283cf17ce2f4c3a2863b0cf6164a0a9c927123e2f543378bc8827b04b40c9813d02a611ec035852702be200c42b891f10221da411a415f83f21e5495c820b24ea2eec1cf8301063e45aa0a9c06b175201ac416813d279e01ac4088bb8827b064c09681a700d620b49e7891f00d60c2c2938815179504b6073810300d604f40a9812d0ad60e842c1822122261eec40088b70b2a28d43058b4a825b03f40968a3282a704f4073810302a615ac1d082210f6e444c88b880102be12d48af849304fe20440fa427f8a5a2d220afc56b02060e8411091131002057c13f915f0926247c1ba427f923e09fc5b3415f8ad60e8411087bb116e444c40087b70f2a0fe40af93f3123e19ec1a28b6887f32e14a35891f14c24fcc1ad8b670db613da09ec0e7020604f40a9856b0742088488987bb100222dc2c18595146a247c1e28b4725160fe49f38b528b2b06e4408946b146e0d7451c83f927ce29122c1c3a10442444c40083c516a214de1838a42827b039c08181530ad60e8411087b72226445c4008537094e160ca3583c506b6069c48f859506022d1c31e87590279165629393db16b9160e253856b02060e8411087bb116e444c40087b7222e160c5a6881116ca4fcc33d863d0b27180c3584583820615ac1d082212226200448f87b7222e149c40a8551a7b62daa29bc56b01ce040c1d082210f7622dc8898801123e0f14468853704fe329229bc3a1078a23445b48ba307f34fcc33d8344834f1d64253868d08fe1bc4484413787f2504a096cb2f0fda))))) (q (q (q (ReplayFast.packedGroup 6 0x44340a08527145108de0c08237063a2fba18fc30717610c7600b8b170637121c09b4237830200e4886800d0282159c11b8527159508de3bc858710c2202c48f853322be040c65287fd18f106060c085790df200e400480170ac208dc3ac89a905fa0ddc42691030c2648ec0c881630a1614649444237830200e411a82b70e3a2fd211ac235026a4f6c67c4235802e2a8440b8a2e830300340c080170f4e2fa42438b1083030604006910d07a6159c3d382350b0e2184405823714a635c45dd42378a6631ca0c0c00d0f4e33e2078c199044a03c418d8181046d0c6e49985230a9612dc9214317877615f4398801703ce197a181d10d002d0bc60b1819085df005c55e4009801200e400b42e99016227a170c10914790b7600b8b16856f005c56242ad8d720f4214dd42f001909e687592751885098e7268f7a80d308041cb90a30b3e01a430f42258a464372106c4971925070e20193af0b721c420d5c47f0d1a370c75786f101b20b8429684b083470de49ae419581b21acc35b86850385002e00585a883074c9c8c7815180f2053a097c6890d6904b6369865d0dcd042e37b9130817b02f48f180eb277a10ca062c0370167001c58b4043822e20fa01bc005094e159c021858510ae445c39d8653006d010e0218d77000a159c273858510c2202c059810b018a04b424380db106104b62b381118b0a2184405842e82170014253800700c202bc3d684e5073e320a059c0430166018e3ab82ef00c502ce02185670b0a21844058757016603144468182818b0bbc02140b3907a1392057d1e306ee2144075831680c7121c5a14043800a001c06287590ba2069c02184a70ace02bc07587a700c606945798b110eb239f43a086fb0d921a1474981ed21520362031c567000e2afc55e839f00c502be0628759000a069c02180070ace174405983a1015e495c2c283010d822aba057c007015e2ab2059c007157e0e7c05940db831618f412c8367050223844b382b6818b001c58c840b000902ce2b3800706062aaa057c567060501fe6bf834b0535018e18091ca8087001425380630085018608b88bc8087001c00284a709ce01fc693811702de37340ab8155109614e42a28197008602fc07680af00c23b340d1812d0bc6200c15483c922fe1d9a03fc00500fe129c13789308137001c572407f800e159c124858480c700148f1837b06ee21440b580eb09ce001c4768063263e08940a8810b008a07a2031c1951621018655d893715610016031856b000e00143eb81a502822be404d82ed00fd001600381410136018c03f856b00c2069400293e715e1001603f809b0d1a001c0a080630ad6069405983d30eb2366c5678005281d02ce03f93e70137001c00481411626001c0a08b0700c6001c0a0809b0f4e14cc5888523000901fe03f800702822c6203fc07f000e018c2b580b3022204bc1eb40b3800e050437a8007028201fc031856b018a02cc06d8584825f0ba41ad8a0e8167018c0a08007016619bc00240c580fe031416e865312c5031603f80631d7a15ac0a08007156a21fc57940b39d7a15ac2c38855141e0d6c1748af280ff001c0a08b1900c605f40974063800e05045628007122602cc031816f0a72268c6e681971a4e045c03f80c480c7018c0038141001206ac5718b0b11ba2b4a0d5c063000e050413140638166449403140b3800e050456281ab0166045c0a08007041a09e4346834d086a08f40cb824d0d8e2b3c55885f115e109e6003806102822c644a2844115e5083600388bb119619ec0a08ab50e962c62059c0b3000e026c13c8141156a200c3ca8799041909e60a0881115a9096e0a0891f0f622b7a059c0070166026c12d849104df1d64234816084b700240a088cd0b0e0d1440940b3800e00240a088cd0492161c55a8ae5160e2c6424182790c5a02cc40187c68493215c430880b0492096c1a28aba84b704fc55a424990c2202c42b8aaf027e2bb2110c007158906be2be84c080c7001c0a08009162606bc0038141160e001c0048141119a018c5728ad516221dc425e845d0121018e031940f15ad06be0038141036a05ac4768b108357001c489412f800e026a062c007028200240628b0b161e24dc57840c5800e050400480af025e2c4c8e888a1115e096c062412f895a3d8a062caef10722c12057cadd15b224dc567409b82822b92030c00902822c4a01bc7592265001e04d8527025e001c248801701da45140818154800f11641d080610ad607e4110915f27b2161c42a885722261e54880820d041602bc01b80c50f06163c003412f8a3a14b40d580610d820cfc09741ab80c215ac2c388570f2a083405f915f02060e2a059c1f9016609bc3d488a1255502ce18d831d1cc5026e059801701361f045f740b3802e026c059866b01da129c3078d670c7a237c0d740b3813614b403080170f820f4c3fd82ad0b0e149c185827f07462fda04dc0b304922fbc00b8ff9251e21f4722810f022606b40d580d30136056424880610a4e0bc41cf827f0b0e159c1858cf485e30bc442b827f0f2a0e7493a8c5485e3161c2b38c74849309240598bee849302cc28e824918ba074c6a480f6849350bc0e9831e8167005c17887590ba214b41788323002e09240308375055a161c37680b317a90dd6430880b123e2ed41a2c39f04fd0c8e00b82490eb2) (ReplayFast.packedGroup 6 0xe60d7800b020e07d404d80251012210c3b4803906e234020d7c10702fb1c740058cfa820f0464083817d073e0c14003845a82fb001c0058527097104460058ba2820f041c11b8118820f002c083830316424f6c456880b1022443456e410780160014004800d0ace1e9c6748aa3092e0e7c12a409b8136002c0be8bc30ad2041c0038111157d05f60d7817d0ad222020d7c107013608820bec0f30137041c0be887b013505f60be8107033215ac44041a7801634020ccc0070233002c58c4107820e04645dc41418016296456693ad0e3a1d5c3ca8bf717fa215c2878dd117b504660a08107023206bc1d681df033210b40d341df9caa28820d7c00b159a1bbc43741198232041c59c41a79b762ea20a0c1070a4e005c2168181028106661d6856703270c148e5418183261da20a0c0a7085904660838181023205042b4858510c2202c47c414182822b1208cc1810232041c2938017085a44343d38bdf0e1a064e98788608303041c07941418016060208cca51020f15ac08381190282064c0cc81a7085a00345ad8c090a1e236c62f41a7834e119c57241a780162d943ab8aec833322140c9c1190282041c0c9813708ce28a20c9c00b1462203c52241418a4e041a08cc1070232050453981990a4630244c78c5f0932064a0ccc1190181050608381190a4e10b40cc80c1221a0ebc0a08ae3026a1c320ccc00b14f6119c5124181a21a07d209ac56b03f6215442b88af0466445c3a2874312c61ce436f86dd0c861b442fe4119910a05f401c4107820e046409a8181091e2d720c0c181085a005c38e830b155d060607380f0826b221408cca970232005c3e841198f4e10b2083c107026a0464639871d15c904661818118826b22140834119801200344428119075e1e9c6348995092e04d439d873923821a0432c86550d9e18042fe4119801622143d38c82820f041c18187d1152d041e004800d020e04643d38a7482330024006876910aa0ccc92b41078012003400587a7154503ce0058bf081e31e9c5ae40c1801631ea03fc00b1a0d01ee0058b8e80732a7c005c07b0eb200e41b1800b08fe1c6c82a400b8072050403d875903aa002c39880c104020eec38987a10f6223142d4928f0d0a174403f40c180f600e40608757101e21bc1ce827c818300e438e807b0eb2002c714814101e603042e88b8911de14445b58b5d0dd22d3a060c00b001a14445c3407b80f600e40a080f10eae4eb43d988ad06c621bc060836d05ca08fc38e873b0ca60aa447a8455188d03ce2b3848711022cc203dc03906c601ec94781970986002c01c80f3001a144408340f38016160401c807b1ff2060408c8141251e065c1b18567034e06644468585194a216443086fb035e07a485487a510161a440f083c901e6290c04285370a462d22079c3ed01e6199411241a786c61da442c87a503be06860bb8b948303002c01c807b0afa0eec0a08d4b1c8e05042c081070a82245c329888f0b11041e38e8b9480f700e403d880f0eae0304216831f14ad01ee01c800b00f610b45a0831b046901ee2438b40807300e4005810703021d643d087b1118a001401b85d1156e2bd456c81f900f5060658b81078072005c08381610f621d9444582e6821b0e7413f410781e2149c08340f180162e3201cc039000e060400280370eb217440058e29162623bc55a8af3061601ec2888ad6807306043ac800b00720ab431283d327ce003407882b68073005c21680390f4e149c5f4408f8c56294201cc00b0eb2005c1e981231f4e00e4047842d0f4e0434170852716b906060598181085a0b720c0cbef001606840c0800b147906862478b8c83031b043b440f18ace0694558848f144d002e005800501e2085401b81a703020d8c0d08511011e091a0d0c1810e3a002c00280f1042a21ec5f44181801603c401b80070302002c003800501e208543ac81a70ba2068456382ef157e1b4c18091fe8343002c00380f1006e15ac1d08b1311de0bcc57940f180160014078871d034210e467c41a181e20d8c0d08511011e07942e280f6848f17bc07b41e580160684288808f01e2121c4468881179e0bb45e041a181e21c745f4887b01e106062888b1281e302cc005c18104b603c43b287a10f6200342b3800b06c61da444680f71102218460282e90cfd002e0c080f10f42003418b81610f621d643d385670c6a002c5888a2903ca148c33383eb0bea091c6be8335123503c612d8181063a0d8c38e8cf9026e05042c08769111a215c4308ca5222e202c37d81af0e721cec1e486cb0ca61c2485481a101e10c760c08317162d096e0c08317085a159c18e833f02c218d4334832314521b5c0f2c76503ca161c430880b1ae2096a19fc42d03020c5c58b83238ace05041b187691b9203d407b885702d60db43f4911706521cec11f83a8863b10b42b38181062e1e9c18e87650f622c44446888118a90c760c08317085a1e9c8868141163d08de8bc8016830308dc3ac8181063a0c8c288800d056e0d8c3b4905510c21c6c405847f233e0f22191c31d002e08dc0c0856b06360c8c4428511001a069457293e715e50c8e1d080171446144492b920f060228b49f38a24863b08dc0c0910d07a610b40a0856706460c74315858710c2202c6b88527157d0c8e0c0910d028208dc1e9831d110a149c572431d8302)) (q (ReplayFast.packedGroup 6 0x1403d80a7017601a464c8cf1185a0c1c49e4069800a028460d8c4b00d21b4c32740bb8eca01fa053c0050ade069464c8d4f183501ee00281e707a601ec6008bcd00d245e465b40a1800a08240534093800a312201cc005011e016c540830d06ba00e40498a6701762a441588a551c32028205dc0050f1e02860508aa68127001402d81e707a6295470c8aa6811f016c021808f0316024a047c05b0086007c0478005017a353c66f408f876207fc1cb82910c0a023a04dc0050136200a053c3070cba033415991d081431d640d54097880618440e140938ac20da404b8d7904b218f4a2180df050223840508967241202ec246408f84ba0964173813080f7001403bc56f034a328a034d0990e71016e295800518ee0014034801f060a024c002805b1a0901a602d801f060a010c03d91210a721594034852700ee1b6c0028cf7000a0e7c3ba93db114222a445787d927be312c04788ec80ef448429c8369285a06cc1d980a680d7001467b4069a24214e4a1688c306d206cc1d988cf221a09440a2807700d61bfc2968715026612c4899405b800a007c021807b0e62016c722928f1ff215f41dd87130eb2065c0818e470cf616a40c286db00d233dc0028305073e1b4c05e828d1a7a242c3ee8c98817b001461b40b3800a32649fc8c1a814f01ac1a9807706f248e410b409ba22e36ba04cc0051945024e49e8ca2811b1034046407b8a5601ec03f408f82d60c8422f821280ff00145f6407b8a56001463b807b0ade376203dc0050a562a6a030c005021231da021c0051a0500e60028aa4806f001463b401f800a2a6a00bc0051a09002e3808de0801305b417a400787460262002c009069e005c0038005001215a401c83a301b603da004c0170012002c03d801f275a1e5442b85850aca05bc3fd401f8332005a002c0c5002e0024005807b000a023c003800b003e1444593401f800e002c01b8b2c800b01ec00b8005000e002403f806102e2354c00f84910086026a047d3ad02e21e5400f88570b0a023c6b58bf0811f002c0e94061800e002c5908b2701ce35ac5664017811e0d3c0308137002e023c2b4858510aa22bc01c8648811f018400b8527011e04dc00587570ed2043457d408f8072002c55d83630165018e06788e6802f031400b8063011e024c006942f091e0502049c00900161d5c3b486c1165a1104566408f801628c404787570535018e2938060802f00e40058a45002e2aec5d1806316a6029c183942f01261672031c00b00720024216844100c5005e01c80090762005c088825904ba1e2c17386871041023e0058a31101e296203dc03900f5018603085690b0a215c430880b027e00e403085690b0a21844058857222e02f448f855080c302f400580f100c201fc04787b3115a1a3c079406180c2030205ec0c50072002400584b901e202f40608749091e2fdc2208d12817b03c4005807f011e1ecc45680bd01e7002c3a640f18072002c5cb871d0f4e030455d40db86c619f2062c3a3001220dc507848b237d02ce01c800b16e20e7446980f680c3159c030839d05e5029e0058a4516a623c45a1407f80161d5c03f408f885a030400593ad04f228c203fc7491641018601c800b16e21d24657403980720d8c5078009001600e40fa808f00fe0184062818b026e024e004876910c2202c22080a6811f023c01c8363001620b404980b2818b00e434c817c817b1c7467d409b80161c745fb407f8012002c01c81f5013602f403f40b3811e03ca03fc09b007201fc3d68809108615a43858586813700e434c809a814f3b9c053409b80721c7404d40a780162094541409b8016344a047c87b0073026c047803900120b2c579890706ba0b5201cc0a70136023c01c8009016614c42b484dc81670e8c004868123821b6c2d140a7811e2c5a04dc119011f00e404d80a706060304004801703ce251404787a70a4e2f2a047c3a3001204a40478ae92381029e005809b0012005c0f38bf081370c0c01c809b0166029c060809b1d7a0832059c0c1075e159c00482cb026a161a053c09b0012141c00b409b8012005c04d80c10ace002c0d287a70a4e32ba04dc129001614fc1ed915e807f0a441d8860502620a441d88605229e099c01f8133058500e60048039000e029c04d8ac507962c4a04dc0090072001c002809b0166062c0fd83a305962b54483817301b62bcc48f85c7061a05fa059c0b30071029e06280388137066401cca290012005c0f380390a4e030405380c1128a005c00487a70a0e29fa01cc0c100161e9c2938aa2801300e41d18db70012026c57280c1802e001c216409b80122b94293809b001203c43a48c728137002404d823715c9026e00487a718e500e600480c0804b465c35840098012009447b87970049002601283ad0ad2064c0048025001600e41248796807300940038569147a00e43cb406b83664caa01cc1f9075a215442b88610f2a202c10583c505420f0a004c0250072002418183051ae2200c88b93db16221c3c24c852315f9002601c8129001206040064039804a026c01c8007000a443458b84a700d602be1b880ae80d72c4456a86d30602492201cc09b00721e9c54b8237145100e6216806b1451009601c800b020e06bc01288091086148c6e88cce8073041c38e800b19f600e428881a68073041c01c800b10f1) (q (ReplayFast.packedGroup 6 0xab6290807682ff01dc66684af0ebe1484899817f0ca619ec6a380770ebe12bc1568bd907b20f54660871f16ea0e4c83e42ad80ee05fc33d84af0ebe44cc32983a30ada3bec3a2428f91160b3414382b70d6d09e64ff8cc8848f143400641e9833e0d849f1417f895e214a00cc4030b7216dc8c7801900361772072c0e50f7a0ab20bdc27902fe05ec0f4421d8c5e1bfc34582670c4101ee1d08129090e139409b809a80c301841d0812906c60744213870510020034889807b043a23bc0cd809883a30c1401b41958eb6074429584ff0a2a2f14277404b8096145400684ff191a1d6c2d4910d0db60f6489c83e6809714540068bd509fe32340cd83610a56156c0ff839d0eb615d439884e70e0a1bac0e687b90f4a1fcc1748247051e128c2018123032a012c22581e10de205ac041875306ee4e1c23985550992037c040824d057d0ba619380e7227203d4148839712750b2e358804280fb08d43ac807d075e25c4889880109c9094e19882cb081a18fc12c8f771ed617fc129869710d64de498d8f6912ce3dc2145c28b06e60a3403e833d076e0ba2192c251279a1f9c32e803e864709d417c431f80c201fa064c1290191050606d82f4819703f47b680c9819603240a04113895a02a4107863f02ae1ad435b8117022607c43e140fb84c615ec11381bd03e61bcc0a7809d01f5098e2bd81131dc9081e131839482e3075410381710a8d0c7613c8fb6863707cc0a74319878e101a170d18b231908560ce819f1791046617084ed192d044607b89fa814f029c7c340d18d3e19d2066c3b10f5d0326064821501a20442064c0cd019204620d0c17103410c5e141828906921412181d0cb219e104c7a042f387460e7c03e42ef8416138c10442af8af60abc11342eda7961c1a174c24d09090b9e21b932685bb0b743b985f71b090aa64e182a885c313b40cd8be085bb1dcc16e841d081e3d4216ecf49082e435a16cc53d0f390b562ac81b71d2615149ea42b9859e0aca123ca8b060a319207cc24710de03e215bc14b1ff105be01f823703be170c0be4121807e395411b410182de14e44d14093812602f45a681010a2a14845d68749175504062908b4d03aa063c619817102020adc1b3836302410ade0ea8515039a127460c41018da60c341af891481272d3415c80930a4205c41b18fc111fa1c947e686d31caa310a049c093169a0adc08042b983aa063c29080bc82032d341cc8e55020200fa15bc7591caa00fa159c19b05b10ac61b1817708950ab60728f1b03ba3eda155c19d033e2f3a154cdab1a46075c6e742a186be0c343698d82853702641af808a84ff18fc14342398bca17ac35b412183aa081c97a40dd872e08e488591030dfa03743098121265100160028e3684fb001468c4279800a36b2051c0050145096e002849a84ab00143c84251800a4b32124c0051b71091e0028da4848b0014658423b800a2b2211bc00515b508d60028bbe844b001466f4221800a277210ac005152108360028c58841700145b74209800a32620fcc005197107d60028bf283d3001458e41e7800a32aa0f2c00518fd077e0028c4483a7001467e41c3800a2fe20d7c005173106ae0028cea834f001468a41a5800a2cfa0ccc0051799064e0028b22830b001457b4181800a2caa0bfc005157105f60028c1a82e700145d74141800a30b209fc005187d04d60028ba0823300145c04111800a2902086c00518d903e60028b60816b0014642408b800a2c52044c00519e101f60028c8a807f00146254029801e006c0448250802b097401f80b5005204241bc87fd04b20d9c337864100da0a1c01880ab002a03e2014c03f04ba02d4014810906f20442014c03f016a09740848379005207ac0459182805300fc05a825d02120de412c80290c1e0d944739244805300fc162919d04ba043408c82910ffa04d40ac80050ffa0a4412e803f016a04241cb810d02320b14122919d026a045c051937506f2096413b8029248a01f492a813f028205cc290800517c6141c678417382e22e144908b7c82833f1c7e484151f8904fe5b98e55198904d61d88135222202b209ad375079a01f46cf8a848233097401f80b504860b1412c92e10bc20d9c018410d816a1ff412e84b3029600fc084837904b20434088c25907621c64902410d86ce0a1a07cc259248a0ec400591ac816b00fc12e83b10f161a1c41080758cd2256a01fc03f10920d9c07487fd244e01d40368719189d00fe3fe8259007e0ae436680b5028e4baa026c3a3225100fe3fe80b504ba0a441d8810d007e0b0c020804d026203e48a686a8807f194c3348003007d043612e87fd04b20a441d8810d022a08ec069831106320e548a492e10b81043605a8de9266a48b497581f704860c949704109852224e489d41078bc24b8207bc7330e6a031a079d2f310cd039e3ad80e701e30ee49bb40e78bd2500a06dc377250d03160028ba11972282c68840c180e6102205dc12900b5029e1e082a905563e0a050c0050a4e14ac0508b9f0616343a050c52b0a4e02949f28d670c7a45bc296934b079a00145bc830b19a5023e0028b8a80f71d1c6ae406980d200146074077800a332a034c00514ce0c0453b405b906600e62958005011e016c01c804300d20ac40c58db900ee2f345d7835d060e1dd42938bf280ef0014047807680d3) (ReplayFast.packedGroup 6 0x45e25684a9003e0b7424f80a3102e148c0f340f9895212b400f82dd0c7e002424f80a300c21d6408b8197060a0a6c128827d00f603e41e181c7076e20044018229115e1e542b2857b0e861ddc1774117895a12a424f801f05ba002431f80610eb2007c16e80a3060e0c1414d825100f6024c1e181c710061e5417780f905220edc67382f680c3007c05186af0ca60184462805f04aa01ec08b410b8ea2042c37884f0822f06640a181a480c3018409a83a30851018672a8016802b026414d830d02f9002625684a9093e0054004404180f608d200ac01f03a2007c1838015017900262548099095a12a400f81d1095a12a424f801f05ba028c004803f80f601fa004c68d0d0e1a2c25684a9093e007c16e80a3061a0d7c350867b076e1464006819f02b600fc2e0829105ca050c09a86c5072e19b40208061022e002201fc307007d0b96186801f05ba028c1af82c5227608fc12183970c6e0034172815b02690cc61cb8d36864b19c41bb91728283154c1488140826304c409d4039807200320c5c81903150c6e7a581fd1ea50ae686f90ed04363d6205bc0b705710c5683a827320b10c0e143828912d64d2c07942fd850e0a240d6c96b03590ba6027847924590b76094852b05a3147400680390a4e01ac3a4808e859f0bfc61c42bf8eb603c213ec251026a022413e8de2857311b422b42b3801e0fd2156d3271a82055a13fd07d20ca08f40fe827f21090a4e290852927a50a2e117934f084509fe861907284f310341f1404b884a012a139c41f009509be24a804a848f1074025423d8836012a11dc419009508c620b804a845b1054025421b8826012a105c411009507f6207804a83f70fec02541f98842012a005c3b1001500a61cb802883eb0a443ae41e9815209fa057c77d015d072ea168606820f1a74083410b8eb2042a0d7c5bf0459061628185c882fb0e94167415f87660a4a030c39702bd017e28a8511035e010c0be851d0df2000400f857900be1d6448e874105fa048c18f8377030a0184309917b22fa0fa47c740618396440c7c58561014601840bb81f4830b066403d81848397063c0bd8f8a8137026c1e241c7847621bc0d2417d82fa189402141b18c3601aa066c1c7022a0994066417d8a3a06c40d7817d0476066430d851103e906e6036809882fb05f402187590a2217440518363013651aa0bec1af006e14740dc8173046e01b40d8817c8373147401b81b9035e0014288808b061a0c0415981f50da605dc40d41b9813206c64778042835f1e8402141ada6960372053c29d0912029a0d3c5210b22162c9a84085810a012a059c0b3041906561cb82c6832704a405180bb2459062e06e93750d6905fe04e8095005501be0378fb324d6072a093c6a905f1034e06987cc820b041402540218042006c09341798a96131c3e5802a82d3012c19d9064804b4a2401240458ebe12bc07588510a52056402282d4822f0e2418a8614820b0c0ca0c8f3d082e4322081c18f02d1040611c83f481e70f3402540d1a746010c27d80f31b9a065c1e581171ff24e8c068810481e70f2c6e68117014a06b40d8831b014103469d1836303aa045c6e6819707963fe402180f3117a04040b780d1022e3fe49d183cb03aa04040b78043117a0d8c12883b7223215946e68197020608241228d7723a2079c45088af0e8a19ec6e082fb039e0dec91a41038b8606ac8e8830d114222bc3f78745067a19ec39e40d1822e3fe49d182511b9a065c1e581290436069c0fc8089061a0c9432e91d111421fbc1a0828b067a1b943fb824d03fa08f44588da301a23652079c0f3020604160c08185126e064a081c25110dd03ce09a820b126e06ba06ec44d05ba012a03bc3df009501b618683a106c60ae202dc06d284d016699a81788097016406e807700b613fc646912700962dd4079810301460d842908515001a07a45448c611b8a32fa081c52b00ed03ce0258b7500ee016c27f8c8d00b203cc29085150a56335400681e9160503ce41a80768097016c03b852b00b203cc0258835160503ce02d80770a56040a02cc0770a42016402d8ccd01ba01dc27f9127191a1d6c295827316ea145457e80dd06c203cc1df8c6119a2200438287db0fde0f945eb405980b2333c03b8ccd0a56037413984ff0a422dd4646810515c231840f4851518c5041603b84ff191a33341398b75020a1484295830102fe2b4461181e90a2a30920bfc07704e62dd406e84ff224e3234290852b04de08c40518515178a05fc5eb8cd10ade0b420bfc1e91991041603b84af1999040e0ca80a281bb01dc02d83271999016e667805982fe2a1c02c80dd00b621a445c880b0372308202dc0dd00ee2f540c58c2080b3091c5ea82bf00ee05fc1568b7500b61b6c1d181fb0ae20f841748d4f1b2220044018afd18be444c45782790fc225c490b87450ae632340818105032e19ec300914100b249ec28584bb10510ba606e8c20855b0afc06e83a31b763082123c17f150e037461080770317353c66683d91979037603b852b01ba0ab45ba818b102e2f540bf8077048e331a0c5c2bf1606028c560818b0ae2376457042ad87460ab417440dd80ee05fc1d180dd001a251464685df16ea148417440dd82fe0e8c03b82ad05d22dd42ad80dc85d321bc1858afe848f121c12342bf950e05fe0bf851500ed)))) (q (q (ReplayFast.packedGroup 6 0x3441d98051050e004c8b78845062e259c0b780dc80a3016c1d982290a7211140e580d103e6118c10b8051034618f418b4039876606cca1480bb007202941b284648177028402d40918396043c07489a3036a14e40ba405b80d6010402d8091102e0602048c9210115016e00f80bb011e0c2c0354041800a016c07080910012007c31d808b1106048c18f8f97060a0102070c00505a10246002801f00be0b74297406d88064c348618806802b1d6431e88830d6a00f4166851e800b01ac02f806d000a1d64296801501220da43a086fb1cfa1b242a1868503921c8c05ac0a506050246296809103be09141ae88750169024625e8875017a089403b8090816b09140d5830d0e0604b2002c01500be016c05a83b501161bec9f38e7d0cf601ac00280e102e6070c11a830106c605dc23e86d3051a20ec29a836705c5038615881d2816b022c00a805f00b6038412480b481c31d6402f868d1b3614ba05ac0b5037205cc0cc828d0fc62fa205ac0b503ca0ac411a406d80be016c05980a104aa07340c7808a802b065c0c9829b00b6017c1e98197011600dc0c9824904aa01b400a808b04aa070c0cc847d0f46038200ac223043e444c4008015077d01b60cb808b07a6016c0c98be903ca01b40f3418f831e0c720cbc19700be02820cbc19301d2268c0528539029e1d640cb87550e9e036c37886f70265065e9688d6683271d0429c89a30165016e0c988c50326007c05d80b30afa0eec39887590eca05842d488c91c8e01d402d41938eb203442be81610e8218f40c8c8fd051d05fe79e90c9047643320becf371e72082c79d417b8abe48d416d4175808650bc2e782a482df0024297416d8ab24bfa0afd05d20fe082c835415b84de338203dc07b21c1054e11791ea828b165c046413f99fe12bc29085290ebe0114250827e826b3cac11e8f3082573c641168f14823f04ac08f8247047a3d0a095d0cb1e8209cc868411f9e7a07e4866411ba00a091c801411780ee4162030c4a510a203ac0304103820607f41188f4c82073d5412390da81fb3cd4832821b20e503e618a8f2e81df419483e81fd20e5032e9b3895902b1023604680cb20b607f483440cb847a08b482b40c9a092411c105904c817302cc00b808f1caa022c185852700d502ce02f80b300861ec43ac93e70142007c091831f1f4d02ce05993e7008502ce39f80590156023c002886e81571ec4021409b8b7e4e0c745408da0ce4164105907480f73d6c10d90ee80c315642cc82d91d2645a4029829280b32c6402c808b00c20afc36d832709fe017c2908af915962c941d38b1e80c315d43ad80a3036e0182031c10302fd018602f800d09fe01843cd8ac480c31ae402f84ff039a429a02cc0591631016e1008399040d016604583bb0afa428c1148ff900be1cc4051855909fe14a43ad83ff039e0dbc6bf8ddf26ee17640b3816508a61c6c031403386ee4ad2017c009096100b61d18016801300b424f84a9095a00bc00480cb003d00be01684ad0952007c24f80bb014601ec019800900fe016400b8363005e02641b390be805f127c25484ad003e02ec0518009005d016600f8ea90f62017c02d80b3001a1b6c1f34033895a12a400f849f0eb2005c1d186ab0d4e18fc00480bb01460f1440088030fd20d8c017809906ce42e473690bd217642bc11985f90c861734436919b03c61b3c187832d06561d8c0ba82a3109d00be40e8519001900b60168397093e14b4017863f095212b40198291076e0d1c02c8153229e0bd4353806080b312a4004829b206500ce016808d0a5a00bc31f8009095a12a482286a70d5640ec81e85cd207e0a742fc8fab10da466c077839700b2391c29c910301360ad480680c9109e10fc0198f26813737fc3da85230321016682283b305363fea016c08d093e14b4051802f0c7e002425684a900b2411481d8fbf0d4e1aac0bd903f207a13342fc85cd1f5621b48b3802d23a6045a016c49f095a4cd40048291076e1f942a482e9005a09e481a408d805e127c29680a300ea058404684a90132186c291806a811b12a4004844105e6148c04d405b8b521a9c6ba402f801212b4254805b005e14b43fe82910536411481986a70d560bec17c8377105d00be25684a90012016c01780b9208a1a9c12e402f895a397c31f80090952007c24f81d50156064c7938f6d208a40ec01791a70d4e1aac046903f207a1dfc2fc85cd10e63eaa05cc29b1ff64112030c291023603e400986c3017207dc350806081f30a441db816d0f16453427881330d45032681d9035089242ba02dc01f02460c7c7cb4009895a12a424f800901f2016c08f801f04ba03f40648252823f007c16e80a31cfa045e179886f011d01f6163829506ce04ac0af405b895a12a424f80f90012007c16e805b00fa097409d941706f60a5c0fa8e5f023e34942af8613042101f600f82dd0146048c18f8fa7060a01f202dc4ad0952127c07c801f05ba028ca17863f001a11040348305072e35dc0f2855f246a0d9c10b805b028903e625484ad003e0c1401b84a9022e0e74256801f0c7e002424f82dd014603e43578653085103e608b830d095a12a400f82dd05360c1c07c86ab24b6200c3f48135065208fc19880bc826b12a4256801f05ba045c24f80a30c360c1c07c8135027e143c3ac816e826b05ac1cb922f0361) (ReplayFast.packedGroup 6 0x1e4a02dc69b0595011e31e80d10eb206440b0402d812608da004c02d07420e7c1ce80090eca4f9c0cc403f808e00fc0218129118a001c021808b053604a402d8099061a005c9728136809b092c098403f808e00fc0454047808604a4293805a808312940758679101900e60ad8a9c805f040c03d4029809e0562011d22b2581002611a80070419000e0018009095e00dc01180388013129c257800901a200bc014803b0a4e028a01cc4af094e0892004c4a7007200240514003895e000c05e4039895e010401c80d1005e00ee00b80990fc201fa01cc4af094e000c11280bd004600da004c51d00120dac31e80b4805f205425784a7005e01ac40b80a2805f149c01c803b095e00bc25380a3011e19cc04e8367071221741b18170807700e401783b10006129c004814f26b2218c01d80ff009e03cc35282f905f6099c1c4837b071e182431a81108077248c01cc3b1001200ec1c482eb0c7a00e42009204807704541d8800905c200e4352813a8073052c253800904b2011a017c55f005e05240c48212805f19cc2af81ff0052034425384af06f60e4414b829908ae00e40a6814901c6440c0bd8265005e15fc26c403986f63bd2017c0cd037e14040404029895e01043468029282e04ec0598149038900a631e84a700520a6425780d1000600243ac868d0772010472e806d0d5e19dc29385eb005d00a631e83b90d1a00249e082e1095e0104448814b01a21d6472e852704aa073478d8ff104763fb200ec2910daa0bd2001c0030d4212bc00e80a51ace1864293851d008200a40a7864701420a540ca402981d2028200ec0030d4a1a9c257801d0082017c3469125016600a40b082b7062500a612a84ee803b000c35286a1003a00a4004927b094e00ec00186a50d4212bc14482c506b602fc074808f009a005a014c14d09bd007600186a10b821a9435384af094e0074014814b029a025404e814102f24d0403a82c509f209dc01c82950c9a0b1c3e58379072e14442b184f500c500e622180668053007400186a50d42129c004828705061efc1ad8367233a090c01c81ff01d20e5c89289a3042200a425f80db013614e491d92890f1100e625786a50012023c0799375029e02fc02685110189007625380030d4a0024257930d003a00e4023c283007746740794039895e000c004930d094e1a9435386a1029a027403a82c507e609dc01c80b9005d00e625780070536415200ed1250a5d000e2578009000618f400e814d00ea129c04e83f3053a052c01d8129007240dc8348f7320da3e7416b809f04ae409c136901280770be41368324807300ec105903520be00e47cd403ba1023e8481d803985ae00da017c1cd04aa00867f68ff104163faa00ec63d0006129c257801d0082017c73e87130eb2042c12486af07020e0c334866302ba48a42938133053609543108099049a028c186833d0fe21fa401087290286023a010c23f04d64b3c262401d895e00bc31e802106ce1cac128801d0d5d0086017863d0006129c004802102fe00e479f820b1e8500be31e8003094e00241ad80f300430d64004919d10ee166c1444003801249ec0178343005e011c004927b06b618f432883670d5e0a0c3df824303e2000c02f818280071abc32980091bda12bc25380a324f6000c068914f05f21694093838124ba16e428886d909fa4fdc0b5802117d2079c3a3844680430a84369820900ee439a001c653000607c411f84af0012053c92e8d410b720084231810f037a0ce4288838127ee05ac39d88a70fd601ac369832e80430ef4010803a805f011c2538009095e052c0a6809d00ea0fcc20385b9264e0d5c18c926f24f6019c392851105be00bc0f286d320c1019e6b0872e808f002493d84af008e052c18c82df006d011e004927b0d5a019a01cc29d0012086c139803901060f74023806924f603ca034c08300cf1cac1434047825243ec86390f1125a49ec85b4039801204a435386a5218e43c4202897324f64dd480490fd216e3ed403382d325a500be086807703c9001e0558039000e01f4023802f00d1011e03e82f30122011c0518039010a007c06a83f7011d02160488047014601f417983670086001c094863d0072144400680bd084e200445783631a9e0434044822105da15b49cb87450cb6195c36f86dd03c621b41fe90b880fb110402140478086110401c809101b2007c2918047010a022a023c0430122001c06c863d0072007c03482f3078a200c070808f0a460d9c28883b300fa011c05d93910512259c0be40bb86ce148c2ae835506a6068c93d825f0622037c10c84e102f901f601c800701b201a4288800d0db602ea023c3670a46157402383550346097c80a88be808f0d9c291855d0c1207042849015015a08641f6804706f201f433385f481c31e54875812081b300bc01c407d87663d941a8835304c206ec06380d901be1dea003c039000e007c017c0d50171001e0218007017219ac1cb80f500ea01f2003c0390a2204a400680910086028c31e8129005e005c2b6800681774e5c00b40918a4e00e2028c363011500e602180b906ce016c222942f007201440dd81f3041e14ba028c05b088a0ecc11485430a720144109876d03e5014602d83b3045218f40e5942f00a202740a3814b0152060c04693d31d26471a028c0390c7a016c048942f0396)) (q (ReplayFast.packedGroup 6 0x232019c23b045a3c5a013d0f103f23d5200ec22d21f2431c9d990b48013484c05e4007817e3f22001c00300a2016c003803512b1001e004800700b60144033814f0006467414193ef05110026001805100b600d48dc4003803a001c001806700b6010c00480fd004e001c00e805b0006019c0288ce10086002405b402784f600da00ec051000619d402d80510006001c0f5929f23060ee40338109020e4b842f5801d005a2c5c1b180c901e609c40a58032803b49ec00e400980ce016c0044007800e000c028805b233a019c0328027012619d417f4093800630e2013c02700a6004c028805b233a134405280c324b10196001805100b6001c8ce8067258600de16282ce804f016c028800f006a0fc2003c027006e016c003804302d1001e033805b000d009e02d800300a2024c0f5803719c2009c033805b00d2060a013c067004e016c09480f302be052c062820b1f3640d47b8905f05ae01942ed896e818b3dcc2309056817f3f141058fc2816f009c839820b20c9024e2d6803507dd00de01b8093029609d400182df18f1024e033814f0862014402d80b6806f016c0288037012602de0218035237203f2049c14b0645019e036803f00b6024c05b85b700ce01a4201406780860534033805b01f9024e034809300ce053402d90c3008603f2049c0bf0a9e1534033814d00b603cc2798403231e16e400d80350995021604280932589030601a80690a9e153404f921301c902fe05e80bb808638aa033c05100b621dc9b3919d009e20642d78067016e01b426b80bb017b175c2aa40bb83fe0df41c787df05864d6205ccfef1fda07f47f540b58552028a059c3b3037610f203ecf211e3a08f47914079840201f411480791a820edc97c84f2814b018c0f580b30b4201a439380c1014902ce0598039008600d43938f0d01f102ce02181eb0bf602cc39380a4816700a496140afa64a0b240ab40418076081489b400580820012055c16d000902a609f8004814b0514002406180c20012050c293000901be0378004813f069c0024045808a001204ecc8f0009026e16a800481330b64002409581ce0012049c0f1000902462508004811f11dc002408b9a760012044c3d5000902164fa800481070a9c0024081a6ee001203fd269000901f6994800480f7493c00240758b1a0012036c58b000901ae28b800480d3145400240678aae0012031c75f0009017e2bb800480b712ac0024051894a0012026c4a30009011e2cc80048087165c002403f8b22001201ec55b000900ee2ac8004806f184493d925d05f100d62908004806300c401a8f59047a3d7201ac273048e43d2018d0e31e9607e486f402d8a560012013d07f1eee118482d401f8a52001200bc55509b20bc200ad3c30009002e31e84b28013185c003d18d00e60542002c043007e007c31e8035002a0d9c002866f035e096400585a5050208742f6804c800b00541b380350c7a00ec13088e1002a0d9c01d86ff04c20d5401f801f0c7a00c41408005004e005c00480350ca6001c15e82bb006e016c01681c68077001401f801f004e005c00a80350ca600ec33581330146182401b805b000e014201dc009006a194c6de803b000a005c03180348077001c0b983010469001600a83670c7a00fc00f88a50009005601f801f004e00ec3ac80030c7a00f40338015018e08e401a813305360014003805f04aa1ad439f80591106148c98680dd010607843d28805017a1c1c01b4015807e007c0018035004e00ec31e8759007a001403381ed002a0a6c003805f04aa1ad439f805911061cc43788523245209a4986837907020e2493685390a8a011c2e887cf01ba025404e827701a5011e01f801f1e0e011c261808e808f03aca0a8888802b1d6431e80150de21cba01ac007008e01fa005c70106ce002c12c8ee1062200d43544047807e007c00191330eb2009c31e82cb0cf6005c3c38047002d019e318812e80a3205c5f44047800e01fc0218747008e01440c34047808e19ec31e82cb00c7194c01b805b91261cea023c04700b6018c12c824080c7011c1ad829e80b7001c03f4047808600ec01f801f004f147400180a50c7a359c01393e48077022c003803a805b449442340278a4e14b40d6402580524942003c03f003e010c31e8003000e009c012815702b20a1c46c8288804b009c01f801f00b6098c021863d0006001c05480a5013a0a6c826904b047a08b482390490a224f4c0124027807e007c02d82630af6010c001836b004e089c07d82af02aa06f4047802d03de17c41124027807e007c021805b000e1464031809d04ee011c31e800301a2043c0a3833906ee0e0c39582c122661e4c3c291e3004d018e31e800302ae0564395818b2265016e01f801f0086000c003805b022602a410781570e5602a431e800303d22364488405b807e007c021863d0006001c02d80670536018a033c05b007e007c021863d014a028406b830280c7413482581f9045a3ca4993904880b7016c01f801f00860344003804705e618f4001835b055a023401483f507e602bc0478027017e44a2013c03f003e001c021836b06b6011c001815904ee009c016811d007e007c06882f3288100a604e802880b700fc00f80070086011c31e800301a216b42d78063059a016a031c5ad007e007c0038043008e18f400180d10e56) (q (ReplayFast.packedGroup 6 0x114c246914b024a01a486187190006175c021802d006a153c90984cb013e313c00d901501ca02c402d4013803e001c005804d00a218e4306871900da010c01d800500d200b401a873f012a020404280590d2a0e14229943b091a0304265801b0b750046319863901ee017c100803b02ce05943d580ce8017002c00f80690e4e001413f400b800a007c00580dd1c9e01f400b801f00d20014005802d00b21cfc06e896b275e00c41aa80b08017001400f806905ce0232003c005003e01a401680a3000e00540058011007e004c1738017823e076c09a8f2e8023001c03482e7002201b42eb80150016001c01680a3003e01a401a80191c02076c6914011800e007c03493af0022175c00a800b003e01a4003896b005a028c01a80170402017c00c401786aa0aac659819b17f50046031804700c6004400a800b003e01a4003802d0146001401a93af12d60d5408c801700e6029200bc00d033a23045f4826f022d005600f8e4f000d004e00f8069000e448c992802d006a00f401f922b015e18f405f400b80d2002c00f90c3000d004603280068017001c002801f00d200d4005807d00da00fc2eb8dcf0031002e003806905cd001e00f80070016001405c8011003e00140038727005e004401680a300261c9c003800b003e00d431e801d004600e448c401380221c9c38c8007001600b40518005003e01a401a8089002606745f4801500ee04641aa8275005d00560088007005a028c00580050e3201a40098727011200d40ce8be9033e007c5e484bd0c460d540d1801509a621044138275020a00dc0ed84eb009500560b58014802702a40064011800e001400f808c800f002c01680a3000a007c00b80f30192004400381d900410046001802d006a184c644400b800a007c00980030022002c07940118086000c00f8069005a47ac008822f0402005c01291c50c963abc25940258bae00fc036804300d200d405b4017803e000c0054013800a007c009808d0c7a00e400f808d0e4e41f2009c005003e0234393801f0c7a0072002c0c50126007c034802d006a0014001804300d6003400b8025004e004c38c8033800200a635d8ff4804f028c4ac80e4802700142eb803f00da010c0628069006a11ac2aa80270026132c9f886bf0e5d009e00285d7018a01b401f846b0aaa013401a802d00d2007c00b802500d6000c1fa85b10996006c05680e5162d00962eb803f00da08bc1fa83f10b6211ac02e4017800a175c01f806d0086031400f8069006a005c1d9822900fe009404d846b016d00962eb803f00da000c00f803524a246e42358e750aaa06bc9094017800a01b4001801f00d200b401a80170052494200bc02d003e0014001806d002e01243304017803e00d49a58288800b00b40348005004a017c00b802700531f241138229076e39d2013c035005a007c002802500be009c00b934b07ea16b4014822b0ffd00a60568288804b001402f8027002e007c01a8024804f007c01a8727013246e2012c02500920ecc03f934b050a39d2012d3d307e2020c04780aa802f001402f8029002e0ecc0598228802f001400f80352696009405085ad01a21ffa002c01f005a00d4043803d0122022c886804f07ea4f4c00b8061008a0014075871522922c5c1848ca518720d7c0534017806a007c043804f07ea16c4928803d0122175c062809300d200b4006802700c61c5403a8053003602b400b889d00e1005e049801f006a013c928802d00d203142eb809107ea16c4029801b007a11c4061801700662c5a029c04f007a226c2658480804f00d400f8087009e0fd42d785ad0b96494401e808b012600b40298693004e02b402b908520e641f468f908e80a70404027c04f00a601ea043c02d018e01a4006801f012600d404387270e2a01c411791eb060501c600080cb09d641248339069066e07e47968049015a01c41aa821515e5021e01680c70126007c01a80cd009e01240298e5f0272021c7e28f1104623f1a066c0c700d20034049801f006a49441f88459210a41cc83e81fb04b5032e7f68ff1045a3fba063c01f006a00a406381010039031e00f8035019600a49e9934b11ea175c062802d00c601d458b8c3905fe12040c681a1035103160168dd3003e00d49a58dab1bea0c84700409d800600346e788eb1c19024e0348035003e024a032c069003e430a019c03300ca37bc0eb81dd04623ff2032c033013a37bc0ec8f23045a3c7a019c06500663f741188fde8187013c23883f50fbe16c402e40bf814600e46d940b78aaa43fc0c2872e8067019401981f91fb501f603e811b04e607e48004027817e009c05b82311ebd02fe87b90ef04763d6a05bc22d004d02767a08f3f045a3d0a023c05f008d01ce039809c814b000c17e40a1800600a41fa409d80064c9498c86b4813300ec023406b8bae00fc036934300a6138423c846b027a02f42d8809902c601ac265409b807e01b41f883ef002216c42d785ab08ae02f204cc05302c6226c0c64093a31e100c2d682b280cf463c201801b23f101960958f1680b743a4879821b1ec100de15c831b048e08c486c401d806e000c01a801d0195014630685e1253e02548c1403780d2000c15680ee803b000c03482ad006a00a405083f5013618e40018099006e027407685f3000641cc00e907c806f000c31c803526ce) (ReplayFast.packedGroup 4 0x4002872b0e5a007c0348035000641f4842823d03f241942158f3480070004002872b0e5a007c83e9085045a41ca000c01f00d200b401a806d007e175c00082e7000e013458b801f000a1cb401680011c9e00d403482e7231e003c20185ad07ea002c00d803f00da175c0038067017602f4236889b2456000c006872500f21cac004400b9fe23fac1398f1a801306745f484cf2125001e8c7800f003208140ff8203016a48ac0154001800e001438d800100061cac03480290019001e00180050e5a007c034802d006a001c079800b007e01b43e481cd07ea0fc410085b108d60022005c3670009001e002801f00d20d9c02a40058016010c0038005003e01a401a809702d1001e00a801300d2007c003800b21861c64001800d00860014016800101fa00a4471801100dd005638c8069003e002c8618003001a010c002802d000203f40a9802880271c640098069003e002c86180030086001400a80fd0612015200ac00b00d2007c38c90c3000600340218032802701a400f80070016430c38c804d0bae01b4001803b000a00b43068051002604948a5869308a6123400a80bd008208041c281ff06fa027489a824f1a6e0a2a00ac0070076001400f800b009a014430680130d26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35467 : (runProg 6 (evenMask 217) (s35467,get4 s35467 0) p35467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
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
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h26 h32 h39 h46 h56 h62 h64 h80 h84 h88 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u90 := (R u26 Z1307 26)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u32 (R u29 (R u26 Z1501 26) 29) 32)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s35467 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,Z7354,(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4654,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1799,Z5306,Z1799,Z1799⟩,⟨(R u49 Z2586 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z139,Z3821,(R (R Z7475 u16 16) u80 80),Z139⟩,⟨(R (R u84 Z1037 84) u88 88),Z4844,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1968,(R Z5568 u56 56),Z1968,Z1968⟩,⟨(R Z2809 u56 56),(R Z6474 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z299,Z4076,Z299,Z299⟩,⟨(R u32 Z1203 32),Z5015,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2229,(R (R Z5827 u39 39) u103 103),Z2229,Z2229⟩,⟨(R u124 Z3035 124),Z6676,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z492,(R Z4356 u56 56),Z492,Z492⟩,⟨(R u93 Z1489 93),Z5160,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,Z6120,Z2435,Z2435⟩,⟨Z3359,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),Z4734,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1837,(R (R Z5465 u39 39) u103 103),Z1837,Z1837⟩,⟨Z2626,(R (R Z6338 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u84 Z181 84),Z3873,(R Z7501 u88 88),(R u84 Z181 84)⟩,⟨Z1099,(R Z4885 u56 56),Z1099,Z1099⟩,⟨Z2069,(R (R Z5681 u39 39) u103 103),Z2069,Z2069⟩,⟨Z2869,Z6520,Z2869,Z2869⟩⟩,⟨⟨(R Z349 u103 103),Z4122,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u26 Z1321 26),Z5041,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5966,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z3091 124),Z6771,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z524,(R Z4406 u56 56),Z524,Z524⟩,⟨(R u32 (R u29 Z1556 29) 32),Z5186,(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u49 Z2496 49),Z6164,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3430,(R (R Z7076 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u1 Z45 1)⟩,⟨(R Z906 u20 20),Z4763,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u108 Z1858 108),(R Z5490 u56 56),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6390,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z249,Z3978,(R Z7643 u88 88),Z249⟩,⟨(R Z1142 u88 88),Z4927,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2115 109),Z5755,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2928 113),Z6562,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4188,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1383,(R Z5069 u56 56),Z1383,Z1383⟩,⟨(R u109 Z2317 109),Z6034,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6831,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z555,(R (R Z4557 u39 39) u103 103),Z555,Z555⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5231 u56 56),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u113 Z2516 113),Z6210,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,(R (R Z7191 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,(R (R Z7450 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u84 Z971 84),Z4804,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1943,Z5544,Z1943,Z1943⟩,⟨Z2763,Z6436,Z2763,Z2763⟩⟩,⟨⟨Z283,Z4027,(R Z7747 u64 64),Z283⟩,⟨Z1169,Z4969,Z1169,Z1169⟩,⟨(R u108 Z2177 108),(R (R (R Z5792 u39 39) u56 56) u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3017,(R Z6598 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R u65 Z440 65),Z4250,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1419 32),Z5110,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u109 Z2364 109),Z6078,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3314 u96 96) u126 126),(R Z6883 u64 64),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4606 u56 56),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1735,Z5279,Z1735,Z1735⟩,⟨(R u113 Z2549 113),Z6258,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3546,(R Z7271 u64 64),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R Z7387 u64 64),(R u1 Z15 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4660 u56 56),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1815,(R (R Z5423 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u49 Z2590 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z163,Z3825,(R (R Z7481 u16 16) u80 80),Z163⟩,⟨(R (R u84 Z1041 84) u88 88),Z4861,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1973,(R Z5577 u56 56),Z1973,Z1973⟩,⟨Z2818,(R Z6484 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z308,(R (R Z4090 u39 39) u103 103),Z308,Z308⟩,⟨(R (R Z1224 u20 20) u56 56),Z5022,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2235,Z5838,Z2235,Z2235⟩,⟨Z3044,Z6696,Z3044,Z3044⟩⟩,⟨⟨Z503,Z4384,Z503,Z503⟩,⟨(R u93 Z1493 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z6132,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3382,Z6987,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R (R Z7415 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z773 u80 80),(R (R Z4743 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u108 Z1846 108),Z5474,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R (R Z6345 u16 16) u64 64) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u84 Z186 84),Z3877,Z7513,(R u84 Z186 84)⟩,⟨Z1108,(R Z4900 u56 56),Z1108,Z1108⟩,⟨Z2073,Z5687,Z2073,Z2073⟩,⟨Z2878,(R Z6530 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z353,Z4136,Z353,Z353⟩,⟨(R (R u26 Z1328 26) u30 30),(R Z5047 u56 56),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5978,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z3096 124),(R (R Z6782 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z535,Z4420,Z535,Z535⟩,⟨(R u29 Z1566 29),(R (R Z5214 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2503 49),(R (R Z6173 u16 16) u80 80),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3451,Z7082,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R (R Z7435 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z928,Z4770,Z928,Z928⟩,⟨Z1863,(R Z5499 u56 56),Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R Z6404 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z261,Z3991,Z7688,Z261⟩,⟨(R Z1147 u88 88),Z4932,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z5762 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,Z6570,Z2942,Z2942⟩⟩,⟨⟨Z383,Z4215,Z383,Z383⟩,⟨Z1395,Z5092,Z1395,Z1395⟩,⟨(R u109 Z2321 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3242,Z6842,Z3242,Z3242⟩⟩,⟨⟨Z559,Z4567,Z559,Z559⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R Z5250 u39 39) u103 103),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R u113 Z2521 113),Z6222,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,(R (R Z7196 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R (R Z7455 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z988,(R Z4809 u56 56),Z988,Z988⟩,⟨(R Z1949 u46 46),Z5552,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2773,Z6444,Z2773,Z2773⟩⟩,⟨⟨Z287,(R Z4036 u56 56),(R Z7768 u64 64),Z287⟩,⟨Z1173,Z4974,Z1173,Z1173⟩,⟨Z2205,Z5801,Z2205,Z2205⟩,⟨(R Z3021 u60 60),Z6616,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z455,Z4322,Z455,Z455⟩,⟨(R u124 Z1449 124),(R (R Z5130 u39 39) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2385 45),Z6090,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3320,(R (R Z6932 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4627 u39 39) u103 103),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1750,(R (R Z5285 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u113 Z2553 113),Z6272,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3564,(R (R Z7296 u16 16) u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R (R Z7401 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z718 u80 80),Z4676,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1821,(R Z5427 u56 56),Z1821,Z1821⟩,⟨(R u113 Z2604 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3853,(R (R Z7486 u16 16) u80 80),(R Z167 u20 20)⟩,⟨(R u93 Z1070 93),Z4871,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2030,(R Z5668 u56 56),Z2030,Z2030⟩,⟨Z2831,Z6496,Z2831,Z2831⟩⟩,⟨⟨Z329,Z4098,Z329,Z329⟩,⟨(R u93 Z1292 93),(R (R Z5029 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5846,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z6749 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4390 u39 39) u103 103),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u93 Z1497 93),Z5172,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u108 Z2472 108),Z6140,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3393,Z7054,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4750,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1850,Z5480,Z1850,Z1850⟩,⟨(R u84 Z2661 84),(R Z6354 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u1 Z206 1),Z3881,Z7525,(R u1 Z206 1)⟩,⟨(R Z1117 u30 30),Z4909,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R Z2078 u103 103),Z5693,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2889 u88 88),Z6546,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z359,(R (R Z4159 u39 39) u103 103),Z359,Z359⟩,⟨Z1360,Z5059,Z1360,Z1360⟩,⟨(R u45 Z2302 45),Z5998,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6787 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z543,Z4487,Z543,Z543⟩,⟨(R u93 Z1590 93),(R Z5218 u56 56),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),Z6184,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3456,Z7089,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,(R (R Z7441 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z957 u20 20),(R (R Z4776 u39 39) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1894 u39 39),Z5523,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2731,Z6414,Z2731,Z2731⟩⟩,⟨⟨Z267,Z4002,Z7706,Z267⟩,⟨Z1152,Z4956,Z1152,Z1152⟩,⟨(R (R Z2157 u44 44) u46 46),Z5768,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u62 (R u26 Z2964 26) 62),Z6582,(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4224 u39 39) u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1408,(R Z5098 u56 56),Z1408,Z1408⟩,⟨(R u109 Z2325 109),Z6058,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3259,Z6850,Z3259,Z3259⟩⟩,⟨⟨Z563,(R (R Z4592 u39 39) u103 103),Z563,Z563⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5257,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3505,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3797,(R (R Z7459 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u84 Z1023 84),Z4817,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1957,Z5558,Z1957,Z1957⟩,⟨(R Z2782 u126 126),(R Z6454 u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z291,Z4054,(R Z7786 u64 64),Z291⟩,⟨Z1192,Z4993,Z1192,Z1192⟩,⟨(R Z2212 u44 44),Z5810,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3026 124),Z6654,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u26 Z471 26),Z4334,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u29 Z1475 29),Z5137,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2398 45),(R Z6098 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3331,(R (R Z6936 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4632 u39 39) u103 103),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1760,(R (R Z5291 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u113 Z2557 113),Z6284,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3574,(R (R Z7301 u16 16) u80 80),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R (R Z7406 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z722,(R Z4694 u56 56),Z722,Z722⟩,⟨Z1828,Z5448,Z1828,Z1828⟩,⟨(R u113 Z2614 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3857,Z7492,(R u84 Z177 84)⟩,⟨(R u93 Z1083 93),(R (R Z4877 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2048,Z5675,Z2048,Z2048⟩,⟨(R Z2838 u103 103),Z6504,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z340,(R Z4106 u56 56),Z340,Z340⟩,⟨(R u26 Z1309 26),(R (R Z5035 u39 39) u103 103),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z5865 u56 56),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6758,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z513,Z4399,Z513,Z513⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),Z5178,(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨(R Z2485 u80 80),Z6154,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3424,(R (R Z7071 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R (R (R Z7426 u16 16) u80 80) u88 88),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4756,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1854,(R (R (R Z5484 u39 39) u56 56) u103 103),Z1854,Z1854⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6368,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R Z7637 u88 88),(R u65 Z232 65)⟩,⟨Z1138,Z4916,Z1138,Z1138⟩,⟨Z2082,Z5701,Z2082,Z2082⟩,⟨Z2893,Z6554,Z2893,Z2893⟩⟩,⟨⟨Z366,Z4170,Z366,Z366⟩,⟨Z1376,(R (R Z5065 u39 39) u103 103),Z1376,Z1376⟩,⟨(R u109 Z2313 109),Z6022,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R Z6820 u88 88),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z548,(R Z4498 u56 56),Z548,Z548⟩,⟨(R u93 Z1594 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2512 113),Z6198,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3463,Z7180,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R (R Z7445 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u84 Z967 84),Z4783,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1924,Z5527,Z1924,Z1924⟩,⟨(R u62 Z2751 62),Z6426,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z276,(R (R Z4019 u39 39) u103 103),Z7739,Z276⟩,⟨Z1160,Z4960,Z1160,Z1160⟩,⟨(R u108 Z2166 108),(R Z5775 u56 56),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z2997 u90 90) u126 126),Z6590,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4232,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1412,Z5106,Z1412,Z1412⟩,⟨(R u109 Z2357 109),Z6066,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3295 124),Z6861,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z568,Z4596,Z568,Z568⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5271,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6248 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3531,Z7249,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R (R Z7465 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u84 Z1030 84),(R Z4822 u56 56),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1963,(R (R (R Z5562 u39 39) u56 56) u103 103),Z1963,Z1963⟩,⟨(R Z2786 u126 126),(R Z6462 u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z295,Z4066,(R Z7836 u64 64),Z295⟩,⟨(R Z1197 u88 88),(R Z4998 u56 56),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u108 Z2222 108),(R (R (R Z5819 u39 39) u56 56) u103 103),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 Z3031 124),Z6662,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4340 u39 39) u103 103),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u93 Z1485 93),Z5152,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3351,(R (R Z6941 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4647 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1765,Z5298,Z1765,Z1765⟩,⟨(R u49 Z2576 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3591,Z7314,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,Z7356,(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4655,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1812 u103 103),(R Z5309 u56 56),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2587 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z141,Z3822,(R (R Z7477 u16 16) u80 80),Z141⟩,⟨(R (R u84 Z1038 84) u88 88),Z4848,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1969,Z5571,Z1969,Z1969⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6476 u88 88),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z300,Z4086,Z300,Z300⟩,⟨Z1204,(R Z5017 u56 56),Z1204,Z1204⟩,⟨Z2231,(R (R (R Z5828 u39 39) u56 56) u103 103),Z2231,Z2231⟩,⟨Z3037,Z6680,Z3037,Z3037⟩⟩,⟨⟨Z496,Z4366,Z496,Z496⟩,⟨(R u93 Z1490 93),(R Z5161 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z6122 u88 88),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3372,Z6948,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R (R Z7412 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z767,Z4736,Z767,Z767⟩,⟨(R Z1840 u44 44),Z5466,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2628,(R (R Z6340 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u84 Z183 84),Z3874,(R Z7503 u88 88),(R u84 Z183 84)⟩,⟨Z1102,Z4888,Z1102,Z1102⟩,⟨Z2070,(R (R Z5682 u39 39) u103 103),Z2070,Z2070⟩,⟨Z2871,Z6522,Z2871,Z2871⟩⟩,⟨⟨(R Z350 u103 103),Z4130,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u26 Z1322 26),Z5042,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z5970 u16 16) u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6773,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z525,(R Z4407 u56 56),Z525,Z525⟩,⟨(R u32 (R u29 Z1557 29) 32),(R Z5189 u56 56),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u49 Z2497 49),(R Z6165 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3433,(R (R Z7078 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z62 65)⟩,⟨(R u84 Z921 84),(R Z4764 u56 56),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u108 Z1859 108),Z5493,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2682 49),Z6394,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z255,Z3980,(R Z7646 u88 88),Z255⟩,⟨(R Z1143 u88 88),Z4928,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2116 109),(R Z5757 u56 56),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),Z6564,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4194,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1389,Z5072,Z1389,Z1389⟩,⟨(R u109 Z2318 109),Z6036,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6833,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z556,(R (R Z4558 u39 39) u103 103),Z556,Z556⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5234,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u113 Z2517 113),Z6216,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,(R (R Z7192 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R (R Z7451 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u84 Z972 84),(R (R Z4805 u39 39) u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1945 u46 46),Z5545,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2764,Z6438,Z2764,Z2764⟩⟩,⟨⟨Z284,Z4032,Z7757,Z284⟩,⟨Z1170,Z4970,Z1170,Z1170⟩,⟨Z2182,(R (R Z5795 u39 39) u103 103),Z2182,Z2182⟩,⟨Z3018,(R Z6600 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),Z4252,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 (R u26 Z1425 26) 32),(R Z5111 u56 56),(R u32 (R u26 Z1425 26) 32),(R u32 (R u26 Z1425 26) 32)⟩,⟨(R Z2381 u126 126),Z6082,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3317,(R (R Z6886 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4620,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1736,Z5280,Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z6260,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3547,Z7290,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R (R Z7398 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z4670,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R Z1817 u103 103),Z5424,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3830,(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z164 u20 20)⟩,⟨Z1042,(R Z4864 u56 56),Z1042,Z1042⟩,⟨Z1974,Z5580,Z1974,Z1974⟩,⟨Z2820,(R Z6486 u88 88),Z2820,Z2820⟩⟩,⟨⟨Z321,(R (R Z4091 u39 39) u103 103),Z321,Z321⟩,⟨Z1254,Z5023,Z1254,Z1254⟩,⟨Z2241,(R Z5839 u56 56),Z2241,Z2241⟩,⟨Z3051,Z6704,Z3051,Z3051⟩⟩,⟨⟨(R Z506 u90 90),Z4386,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u93 Z1494 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 Z2466 108),Z6134,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3385,(R (R Z7038 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R (R Z7417 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z774 u80 80),Z4744,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1847,Z5475,Z1847,Z1847⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u84 Z187 84),Z3878,Z7516,(R u84 Z187 84)⟩,⟨Z1111,Z4904,Z1111,Z1111⟩,⟨Z2074,Z5688,Z2074,Z2074⟩,⟨Z2880,Z6534,Z2880,Z2880⟩⟩,⟨⟨Z354,Z4142,Z354,Z354⟩,⟨(R (R u26 Z1329 26) u30 30),Z5050,(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z5982 u88 88),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R Z6783 u16 16) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z536,Z4476,Z536,Z536⟩,⟨(R u29 Z1567 29),Z5215,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3452,Z7084,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R (R Z7436 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z934 u90 90),Z4772,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u108 Z1864 108),Z5502,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2713 113),Z6408,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z262,Z3992,Z7689,Z262⟩,⟨Z1148,(R Z4933 u56 56),Z1148,Z1148⟩,⟨Z2133,(R (R Z5763 u39 39) u103 103),Z2133,Z2133⟩,⟨Z2946,Z6572,Z2946,Z2946⟩⟩,⟨⟨Z386,Z4218,Z386,Z386⟩,⟨Z1402,Z5093,Z1402,Z1402⟩,⟨(R u109 Z2322 109),Z6046,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3245,Z6846,Z3245,Z3245⟩⟩,⟨⟨Z560,(R Z4576 u56 56),Z560,Z560⟩,⟨Z1659,Z5251,Z1659,Z1659⟩,⟨Z2522,Z6224,Z2522,Z2522⟩,⟨Z3500,(R (R Z7197 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R (R Z7456 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u84 Z1017 84),Z4812,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1951,Z5553,Z1951,Z1951⟩,⟨Z2776,(R Z6448 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z288,Z4046,Z7770,Z288⟩,⟨Z1186,(R Z4975 u56 56),Z1186,Z1186⟩,⟨Z2209,Z5802,Z2209,Z2209⟩,⟨(R Z3022 u60 60),Z6618,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z459,Z4330,Z459,Z459⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5131,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2386 45),Z6092,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3325,(R (R Z6933 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z599,(R (R Z4628 u39 39) u103 103),Z599,Z599⟩,⟨Z1755,(R (R Z5286 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z6276,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3566,(R (R Z7297 u16 16) u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R (R Z7402 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z719 u80 80),(R Z4679 u56 56),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1822,Z5430,Z1822,Z1822⟩,⟨(R u113 Z2605 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z172,Z3854,(R (R (R Z7487 u16 16) u64 64) u80 80),Z172⟩,⟨(R u93 Z1076 93),(R Z4872 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2041,(R (R Z5672 u39 39) u103 103),Z2041,Z2041⟩,⟨(R Z2834 u103 103),Z6498,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z331,Z4099,Z331,Z331⟩,⟨(R u93 Z1293 93),(R (R Z5030 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2272 108),(R Z5849 u56 56),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u124 Z3082 124),Z6754,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4392 u39 39) u103 103),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u93 Z1498 93),Z5173,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u108 Z2473 108),Z6146,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3395,(R (R Z7068 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4751,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1851,(R (R Z5481 u39 39) u103 103),Z1851,Z1851⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6358,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u1 Z207 1),Z3882,Z7533,(R u1 Z207 1)⟩,⟨(R Z1119 u30 30),Z4911,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R Z2079 u103 103),(R Z5694 u56 56),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z2890 u88 88),Z6548,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z360,(R (R Z4160 u39 39) u103 103),Z360,Z360⟩,⟨Z1368,Z5061,Z1368,Z1368⟩,⟨(R u45 Z2303 45),Z6008,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6791 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z544,Z4488,Z544,Z544⟩,⟨(R u93 Z1591 93),Z5221,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),Z6192,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3458,Z7092,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R (R Z7442 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z958 u20 20),Z4777,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u109 Z1905 109),(R (R Z5524 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6416,Z2734,Z2734⟩⟩,⟨⟨Z268,Z4010,(R Z7711 u64 64),Z268⟩,⟨Z1154,Z4957,Z1154,Z1154⟩,⟨(R (R Z2158 u44 44) u46 46),Z5769,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u62 (R u26 Z2965 26) 62),Z6584,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R Z402 u88 88),Z4226,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1409,Z5101,Z1409,Z1409⟩,⟨(R u109 Z2326 109),Z6060,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3260,Z6854,Z3260,Z3260⟩⟩,⟨⟨Z564,Z4593,Z564,Z564⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5268,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z6238,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3506,Z7224,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨(R u84 Z1024 84),(R (R Z4818 u39 39) u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1960,(R (R Z5559 u39 39) u103 103),Z1960,Z1960⟩,⟨Z2783,(R Z6456 u88 88),Z2783,Z2783⟩⟩,⟨⟨Z292,Z4055,(R Z7796 u64 64),Z292⟩,⟨Z1193,(R (R Z4994 u39 39) u103 103),Z1193,Z1193⟩,⟨(R u108 Z2217 108),(R Z5813 u56 56),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3028 124),Z6656,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z472,Z4336,Z472,Z472⟩,⟨(R u29 Z1477 29),Z5148,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),Z6102,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3333,(R (R Z6937 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u108 Z611 108),(R (R (R Z4635 u39 39) u56 56) u103 103),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1761,Z5293,Z1761,Z1761⟩,⟨(R u113 Z2558 113),Z6288,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3575,(R (R Z7305 u16 16) u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R (R Z7408 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z724,(R Z4719 u56 56),Z724,Z724⟩,⟨Z1830,Z5449,Z1830,Z1830⟩,⟨(R u113 Z2615 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z178,Z3861,Z7495,Z178⟩,⟨Z1091,(R (R Z4878 u39 39) u103 103),Z1091,Z1091⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z5676 u56 56),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R Z2839 u103 103),Z6512,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z343,(R Z4107 u56 56),Z343,Z343⟩,⟨(R u26 Z1310 26),Z5036,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u108 Z2277 108),Z5954,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z6764 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z518,Z4402,Z518,Z518⟩,⟨Z1553,(R Z5179 u56 56),Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z6156,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3425,(R (R Z7072 u16 16) u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4758,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u108 Z1855 108),(R (R Z5487 u39 39) u103 103),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u124 Z2671 124),Z6378,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3970,(R Z7638 u88 88),(R u65 Z233 65)⟩,⟨Z1139,Z4920,Z1139,Z1139⟩,⟨Z2083,(R Z5704 u56 56),Z2083,Z2083⟩,⟨(R u49 Z2895 49),Z6556,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z369,Z4172,Z369,Z369⟩,⟨Z1380,Z5066,Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R Z6028 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R Z6823 u88 88),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z550,Z4510,Z550,Z550⟩,⟨(R u93 Z1595 93),Z5228,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2513 113),Z6200,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3465,Z7185,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R (R Z7447 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u84 Z968 84),Z4799,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1936,(R Z5528 u56 56),Z1936,Z1936⟩,⟨(R u62 Z2752 62),Z6428,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z277,(R (R Z4020 u39 39) u103 103),(R Z7740 u64 64),Z277⟩,⟨Z1161,Z4961,Z1161,Z1161⟩,⟨(R u108 Z2173 108),(R (R Z5789 u39 39) u103 103),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2999,Z6592,Z2999,Z2999⟩⟩,⟨⟨Z406,Z4236,Z406,Z406⟩,⟨Z1413,(R (R Z5107 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u109 Z2359 109),Z6068,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3296 124),(R Z6862 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z573,Z4597,Z573,Z573⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5276,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z6252,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3536,Z7257,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R (R Z7466 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u84 Z1031 84),Z4825,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1965,(R (R Z5565 u39 39) u103 103),Z1965,Z1965⟩,⟨Z2787,(R Z6464 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z296,Z4068,(R Z7839 u64 64),Z296⟩,⟨(R Z1198 u88 88),Z5001,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u108 Z2223 108),(R (R Z5822 u39 39) u103 103),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3032 124),Z6666,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u26 Z478 26),Z4342,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u93 Z1486 93),Z5156,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3352,(R (R Z6942 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4648 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1774,(R Z5299 u56 56),Z1774,Z1774⟩,⟨(R u49 Z2577 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3595,(R Z7332 u88 88),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3616,Z7371,(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4656,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1813 u103 103),Z5419,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z159,Z3823,(R (R (R Z7478 u16 16) u64 64) u80 80),Z159⟩,⟨(R u84 Z1039 84),Z4859,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1971,Z5572,Z1971,Z1971⟩,⟨Z2815,(R Z6478 u88 88),Z2815,Z2815⟩⟩,⟨⟨Z302,Z4088,Z302,Z302⟩,⟨(R u32 Z1209 32),Z5020,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2232,(R (R Z5831 u39 39) u103 103),Z2232,Z2232⟩,⟨Z3038,Z6692,Z3038,Z3038⟩⟩,⟨⟨Z498,Z4368,Z498,Z498⟩,⟨(R u93 Z1491 93),Z5164,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z6128,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3373,Z6951,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3652,(R (R Z7413 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z771 u80 80),Z4737,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1842 u44 44),Z5467,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z6342 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u84 Z184 84),Z3875,(R Z7506 u88 88),(R u84 Z184 84)⟩,⟨Z1105,(R Z4894 u56 56),Z1105,Z1105⟩,⟨Z2071,(R (R (R Z5683 u39 39) u56 56) u103 103),Z2071,Z2071⟩,⟨Z2872,Z6524,Z2872,Z2872⟩⟩,⟨⟨(R Z351 u103 103),Z4132,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u26 Z1323 26),(R Z5043 u56 56),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u108 Z2283 108),(R (R Z5972 u16 16) u80 80),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z6779 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z531,(R Z4408 u56 56),Z531,Z531⟩,⟨(R u29 Z1564 29),Z5208,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2500 49),Z6170,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3434,(R (R Z7080 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z63 65)⟩,⟨(R u84 Z922 84),Z4767,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1860,Z5494,Z1860,Z1860⟩,⟨(R u49 Z2693 49),(R Z6398 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z256,Z3983,(R Z7654 u88 88),Z256⟩,⟨(R Z1144 u88 88),(R (R Z4929 u39 39) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2121 109),Z5760,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R Z6566 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4199,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1391,Z5088,Z1391,Z1391⟩,⟨(R u109 Z2319 109),Z6038,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6839,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z557,(R (R Z4560 u39 39) u103 103),Z557,Z557⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z5248,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R u113 Z2518 113),Z6218,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3495,(R (R Z7193 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨Z979,Z4806,Z979,Z979⟩,⟨(R Z1946 u46 46),(R Z5547 u56 56),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2770,Z6440,Z2770,Z2770⟩⟩,⟨⟨Z285,(R Z4033 u56 56),(R Z7758 u64 64),Z285⟩,⟨Z1171,(R (R Z4971 u39 39) u103 103),Z1171,Z1171⟩,⟨Z2187,Z5796,Z2187,Z2187⟩,⟨Z3019,Z6606,Z3019,Z3019⟩⟩,⟨⟨(R u65 Z446 65),Z4314,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1447 84),Z5114,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2382,Z6086,Z2382,Z2382⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩,⟨⟨Z593,(R (R Z4623 u39 39) u103 103),Z593,Z593⟩,⟨Z1737,(R Z5281 u56 56),Z1737,Z1737⟩,⟨(R u113 Z2551 113),Z6262,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3550,(R (R Z7293 u16 16) u80 80),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u1 Z18 1)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z4671,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1818,Z5425,Z1818,Z1818⟩,⟨(R u113 Z2602 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3850,(R (R Z7484 u16 16) u80 80),(R Z165 u20 20)⟩,⟨(R u29 Z1044 29),Z4867,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,(R (R Z5664 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2822,(R Z6488 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4092 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 (R u26 Z1255 26) 29),Z5024,(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R u108 Z2269 108),Z5842,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3079 124),(R (R Z6716 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z507,Z4388,Z507,Z507⟩,⟨(R u93 Z1495 93),(R (R (R Z5168 u39 39) u56 56) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u108 Z2467 108),Z6136,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3390,Z7039,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3668,(R (R Z7419 u16 16) u80 80),Z35⟩,⟨Z776,Z4745,Z776,Z776⟩,⟨Z1848,Z5476,Z1848,Z1848⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z189,Z3879,Z7517,Z189⟩,⟨Z1114,Z4906,Z1114,Z1114⟩,⟨Z2075,(R Z5689 u56 56),Z2075,Z2075⟩,⟨Z2883,Z6536,Z2883,Z2883⟩⟩,⟨⟨Z356,Z4156,Z356,Z356⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z5053 u56 56),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5990,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R Z6784 u16 16) u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z539,(R (R Z4484 u39 39) u103 103),Z539,Z539⟩,⟨(R u29 Z1568 29),Z5216,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),Z6178,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,Z7085,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R (R Z7438 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z936,Z4774,Z936,Z936⟩,⟨Z1867,(R Z5505 u56 56),Z1867,Z1867⟩,⟨(R u113 Z2719 113),Z6410,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z263,Z3993,Z7691,Z263⟩,⟨Z1149,Z4936,Z1149,Z1149⟩,⟨Z2136,(R (R (R Z5764 u39 39) u56 56) u103 103),Z2136,Z2136⟩,⟨(R u62 Z2952 62),Z6578,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z392,(R (R Z4222 u39 39) u103 103),Z392,Z392⟩,⟨Z1406,(R (R Z5094 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u109 Z2323 109),Z6050,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3257,(R Z6847 u64 64),Z3257,Z3257⟩⟩,⟨⟨Z561,(R (R Z4590 u39 39) u103 103),Z561,Z561⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5253,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z6228,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3501,(R (R Z7199 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R (R Z7457 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u84 Z1018 84),Z4814,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1954,Z5554,Z1954,Z1954⟩,⟨Z2779,(R Z6449 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z289,Z4048,Z7774,Z289⟩,⟨Z1190,Z4978,Z1190,Z1190⟩,⟨(R Z2210 u44 44),(R Z5803 u56 56),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3023 u60 60),Z6620,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z460,Z4331,Z460,Z460⟩,⟨(R u29 Z1473 29),Z5132,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),Z6094,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3327,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4630 u39 39) u103 103),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1756,(R (R Z5287 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z6278,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3569,(R (R Z7298 u16 16) u80 80),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R (R Z7403 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z720 u80 80),Z4690,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1824,(R (R Z5446 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2612 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3855,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u84 Z173 84)⟩,⟨(R u93 Z1077 93),Z4875,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2043,Z5673,Z2043,Z2043⟩,⟨(R Z2836 u103 103),Z6500,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z332,Z4102,Z332,Z332⟩,⟨(R u93 Z1299 93),(R (R Z5031 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5856,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6755,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R Z511 u90 90),Z4393,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u93 Z1499 93),(R Z5174 u56 56),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2475,Z6149,Z2475,Z2475⟩,⟨Z3397,(R (R Z7069 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4753,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u108 Z1852 108),(R (R Z5482 u39 39) u103 103),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u124 Z2665 124),Z6362,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R Z7556 u64 64),(R u65 Z221 65)⟩,⟨Z1127,(R (R Z4913 u39 39) u103 103),Z1127,Z1127⟩,⟨(R Z2080 u103 103),Z5697,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2891 u88 88),Z6550,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z363,Z4162,Z363,Z363⟩,⟨Z1369,Z5063,Z1369,Z1369⟩,⟨(R u45 Z2308 45),Z6010,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z545,Z4491,Z545,Z545⟩,⟨(R u93 Z1592 93),Z5223,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2510 113),Z6194,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3460,(R Z7162 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨(R Z959 u20 20),Z4779,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z1906 109),Z5525,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2742 62),Z6418,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z270,Z4016,Z7733,Z270⟩,⟨Z1155,(R (R Z4958 u39 39) u103 103),Z1155,Z1155⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5770 u56 56),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u124 Z2975 124),Z6586,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4227,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1410,Z5103,Z1410,Z1410⟩,⟨(R u109 Z2328 109),Z6062,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3261,(R Z6855 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z565,Z4594,Z565,Z565⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5269 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),Z6242,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3525,Z7240,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R (R Z7462 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u84 Z1025 84),Z4819,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1961,(R (R Z5560 u39 39) u103 103),Z1961,Z1961⟩,⟨(R Z2784 u126 126),(R Z6458 u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z293,Z4062,Z7806,Z293⟩,⟨(R Z1195 u88 88),Z4996,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u108 Z2219 108),(R (R Z5817 u39 39) u103 103),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z3029 124),Z6658,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4338 u39 39) u103 103),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R (R u29 Z1483 29) u30 30) u61 61),(R (R Z5149 u39 39) u103 103),(R (R (R u29 Z1483 29) u30 30) u61 61),(R (R (R u29 Z1483 29) u30 30) u61 61)⟩,⟨(R u109 Z2411 109),Z6106,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3337,(R (R Z6938 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4636 u39 39) u56 56) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1762,(R Z5294 u56 56),Z1762,Z1762⟩,⟨Z2574,(R (R Z6294 u16 16) u80 80),Z2574,Z2574⟩,⟨Z3577,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R (R Z7409 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z745 u16 16),(R Z4720 u56 56),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1831,Z5453,Z1831,Z1831⟩,⟨(R u113 Z2616 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3866,Z7497,(R u84 Z179 84)⟩,⟨Z1095,(R (R (R Z4879 u39 39) u56 56) u103 103),Z1095,Z1095⟩,⟨(R (R Z2053 u39 39) u56 56),Z5679,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2867,Z6516,Z2867,Z2867⟩⟩,⟨⟨Z347,Z4118,Z347,Z347⟩,⟨(R u26 Z1311 26),Z5037,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5958,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 Z3089 124),Z6769,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z519,Z4404,Z519,Z519⟩,⟨(R u32 (R u29 Z1554 29) 32),Z5182,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u49 Z2493 49),Z6158,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3427,(R (R Z7073 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4760 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1856,Z5488,Z1856,Z1856⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6382,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z244,Z3974,(R Z7639 u88 88),Z244⟩,⟨Z1140,Z4922,Z1140,Z1140⟩,⟨(R u45 Z2084 45),(R (R Z5753 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z6558,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z372,(R Z4174 u56 56),Z372,Z372⟩,⟨Z1381,Z5067,Z1381,Z1381⟩,⟨(R u109 Z2315 109),Z6030,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),Z6829,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨Z551,Z4512,Z551,Z551⟩,⟨(R Z1604 u96 96),Z5229,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u113 Z2514 113),Z6202,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3467,(R (R Z7188 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R (R Z7448 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u84 Z969 84),Z4801,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1937,Z5531,Z1937,Z1937⟩,⟨(R u62 Z2754 62),Z6430,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z281,Z4022,Z7742,Z281⟩,⟨Z1165,Z4965,Z1165,Z1165⟩,⟨(R u108 Z2175 108),(R (R Z5790 u39 39) u103 103),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3011,Z6594,Z3011,Z3011⟩⟩,⟨⟨(R u1 Z408 1),(R Z4238 u56 56),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u32 (R u26 Z1414 26) 32),Z5108,(R u32 (R u26 Z1414 26) 32),(R u32 (R u26 Z1414 26) 32)⟩,⟨(R u109 Z2360 109),Z6070,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3298,Z6872,Z3298,Z3298⟩⟩,⟨⟨Z579,Z4601,Z579,Z579⟩,⟨Z1712,(R (R Z5277 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z6254,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3540,Z7259,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨(R u84 Z1035 84),(R (R Z4841 u39 39) u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1966,Z5566,Z1966,Z1966⟩,⟨Z2802,(R Z6470 u88 88),Z2802,Z2802⟩⟩,⟨⟨Z297,Z4074,(R Z7842 u64 64),Z297⟩,⟨(R Z1199 u88 88),(R (R Z5013 u39 39) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2224 108),(R (R Z5823 u39 39) u103 103),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3033 124),Z6668,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z486,Z4343,Z486,Z486⟩,⟨(R u93 Z1487 93),Z5158,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2424 109),Z6114,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3353,(R (R Z6943 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4650,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1788 u39 39),Z5302,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3596,Z7344,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3617,(R Z7376 u64 64),(R u1 Z11 1)⟩,⟨Z671,(R Z4659 u56 56),Z671,Z671⟩,⟨(R Z1814 u103 103),Z5422,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3824,(R (R Z7480 u16 16) u80 80),(R Z162 u20 20)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z4860 u39 39) u103 103),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1972,Z5576,Z1972,Z1972⟩,⟨Z2817,(R Z6482 u88 88),Z2817,Z2817⟩⟩,⟨⟨Z305,(R (R Z4089 u39 39) u103 103),Z305,Z305⟩,⟨(R u32 Z1215 32),(R (R Z5021 u39 39) u103 103),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2233,(R (R (R Z5834 u39 39) u56 56) u103 103),Z2233,Z2233⟩,⟨Z3042,Z6694,Z3042,Z3042⟩⟩,⟨⟨Z500,Z4374,Z500,Z500⟩,⟨(R u93 Z1492 93),(R (R Z5165 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6130,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3375,(R Z6971 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R (R Z7414 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z772 u80 80),Z4739,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1845,(R Z5469 u56 56),Z1845,Z1845⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6344 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z185,Z3876,Z7512,Z185⟩,⟨Z1107,Z4897,Z1107,Z1107⟩,⟨Z2072,(R (R Z5686 u39 39) u103 103),Z2072,Z2072⟩,⟨Z2874,Z6528,Z2874,Z2874⟩⟩,⟨⟨(R Z352 u103 103),Z4134,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u26 Z1327 26),Z5046,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5974,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z533,Z4418,Z533,Z533⟩,⟨(R u29 Z1565 29),Z5213,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2502 49),Z6172,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3437,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R (R Z7434 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u84 Z925 84),Z4769,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u108 Z1862 108),(R Z5495 u56 56),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2705 u61 61),(R Z6402 u88 88),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z258,Z3990,(R (R Z7677 u64 64) u88 88),Z258⟩,⟨(R Z1145 u88 88),Z4930,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5761 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),(R Z6568 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z380,Z4206,Z380,Z380⟩,⟨Z1394,Z5090,Z1394,Z1394⟩,⟨(R u109 Z2320 109),Z6040,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3237 u61 61),Z6840,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z558,Z4564,Z558,Z558⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5249,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u113 Z2519 113),Z6220,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3496,(R (R Z7194 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3769,(R (R Z7453 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z980,Z4808,Z980,Z980⟩,⟨(R Z1948 u46 46),(R (R Z5551 u39 39) u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2772,Z6442,Z2772,Z2772⟩⟩,⟨⟨Z286,(R Z4034 u56 56),(R Z7767 u64 64),Z286⟩,⟨Z1172,Z4972,Z1172,Z1172⟩,⟨Z2189,Z5797,Z2189,Z2189⟩,⟨(R Z3020 u60 60),Z6614,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4316,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5129,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2383 45),Z6088,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3319,(R (R Z6902 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z594,(R (R Z4624 u39 39) u103 103),Z594,Z594⟩,⟨Z1749,Z5284,Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z6270,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3563,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R (R Z7400 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z714,Z4672,Z714,Z714⟩,⟨Z1819,Z5426,Z1819,Z1819⟩,⟨(R u113 Z2603 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3852,(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z166 u20 20)⟩,⟨Z1065,Z4869,Z1065,Z1065⟩,⟨Z1976,Z5666,Z1976,Z1976⟩,⟨Z2828,Z6494,Z2828,Z2828⟩⟩,⟨⟨Z328,Z4094,Z328,Z328⟩,⟨(R u29 (R u26 Z1261 26) 29),Z5028,(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨(R u108 Z2270 108),(R Z5843 u56 56),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3080 124),(R (R Z6733 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z508 u90 90),(R (R Z4389 u39 39) u103 103),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u93 Z1496 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2469,Z6138,Z2469,Z2469⟩,⟨Z3392,(R (R Z7053 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R (R Z7421 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4747 u56 56),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u108 Z1849 108),(R Z5477 u56 56),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u124 Z2659 124),Z6350,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3880,Z7522,(R u1 Z195 1)⟩,⟨(R Z1116 u30 30),Z4907,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2076,Z5692,Z2076,Z2076⟩,⟨(R Z2888 u88 88),Z6538,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z357,(R (R Z4158 u39 39) u103 103),Z357,Z357⟩,⟨(R (R u26 Z1333 26) u30 30),Z5058,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u108 Z2290 108),Z5994,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 Z3100 124),(R (R Z6785 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z541,Z4486,Z541,Z541⟩,⟨(R u29 Z1569 29),Z5217,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2507 113),Z6182,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3455,Z7086,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R (R Z7439 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z954,Z4775,Z954,Z954⟩,⟨(R u45 Z1879 45),Z5522,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2720 113),Z6412,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z265,Z3994,Z7697,Z265⟩,⟨Z1151,Z4954,Z1151,Z1151⟩,⟨Z2156,(R (R Z5767 u39 39) u103 103),Z2156,Z2156⟩,⟨(R u62 (R u26 Z2953 26) 62),Z6580,(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4223 u39 39) u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1407,Z5095,Z1407,Z1407⟩,⟨(R u109 Z2324 109),(R Z6054 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3258,Z6848,Z3258,Z3258⟩⟩,⟨⟨Z562,(R (R Z4591 u39 39) u103 103),Z562,Z562⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5254 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3503,(R (R Z7200 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R (R Z7458 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u84 Z1019 84),Z4816,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1956,(R Z5555 u56 56),Z1956,Z1956⟩,⟨(R Z2781 u126 126),(R Z6452 u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z290,Z4050,(R Z7775 u64 64),Z290⟩,⟨Z1191,Z4992,Z1191,Z1191⟩,⟨(R Z2211 u44 44),Z5806,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3024 u60 60),Z6624,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u26 Z465 26),Z4332,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u29 Z1474 29),Z5133,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),Z6096,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3328,(R (R Z6935 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4631 u39 39) u103 103),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1759,(R (R (R Z5288 u39 39) u56 56) u103 103),Z1759,Z1759⟩,⟨(R u113 Z2556 113),Z6280,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3572,(R (R Z7299 u16 16) u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R (R Z7405 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z721 u80 80),Z4692,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1825,Z5447,Z1825,Z1825⟩,⟨(R u113 Z2613 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3856,Z7490,(R u84 Z175 84)⟩,⟨(R u93 Z1082 93),(R (R Z4876 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2045,Z5674,Z2045,Z2045⟩,⟨(R Z2837 u103 103),Z6502,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z334,Z4104,Z334,Z334⟩,⟨(R Z1304 u90 90),(R (R (R Z5032 u39 39) u56 56) u103 103),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u108 Z2275 108),(R Z5859 u56 56),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 Z3085 124),Z6756,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z512,Z4396,Z512,Z512⟩,⟨(R u93 Z1534 93),Z5177,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u108 Z2478 108),Z6150,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3422,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4754,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u108 Z1853 108),(R (R Z5483 u39 39) u103 103),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u84 Z2667 84),Z6366,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R Z7622 u64 64),(R u65 Z227 65)⟩,⟨Z1128,Z4915,Z1128,Z1128⟩,⟨(R Z2081 u103 103),(R Z5698 u56 56),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2892 u88 88),Z6552,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z365,Z4166,Z365,Z365⟩,⟨Z1370,Z5064,Z1370,Z1370⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6014,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R Z6819 u88 88),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z546,Z4496,Z546,Z546⟩,⟨(R u93 Z1593 93),Z5226,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),Z6196,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,(R (R Z7173 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3759,(R (R Z7444 u16 16) u80 80),Z88⟩,⟨(R Z960 u20 20),(R Z4780 u56 56),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1920 u103 103),Z5526,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u62 Z2743 62),Z6420,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z275,(R (R Z4018 u39 39) u103 103),Z7735,Z275⟩,⟨Z1158,Z4959,Z1158,Z1158⟩,⟨(R u108 Z2164 108),Z5773,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z2986 124),Z6588,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4230,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1411,Z5105,Z1411,Z1411⟩,⟨(R u109 Z2356 109),Z6064,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3263,Z6857,Z3263,Z3263⟩⟩,⟨⟨Z567,Z4595,Z567,Z567⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5270,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6246 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3527,Z7248,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3808,(R (R Z7463 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u84 Z1029 84),Z4821,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1962,(R (R Z5561 u39 39) u103 103),Z1962,Z1962⟩,⟨(R Z2785 u126 126),(R Z6460 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z294,Z4064,(R Z7807 u64 64),Z294⟩,⟨(R Z1196 u88 88),Z4997,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u108 Z2220 108),(R (R Z5818 u39 39) u103 103),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3030 124),Z6660,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4339 u39 39) u103 103),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u93 Z1484 93),Z5150,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2412 109),Z6108,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3339,(R (R Z6940 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z618,(R (R Z4646 u39 39) u103 103),Z618,Z618⟩,⟨Z1763,Z5297,Z1763,Z1763⟩,⟨Z2575,(R (R Z6296 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3589,Z7311,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3647,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨(R Z747 u16 16),Z4733,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1834,Z5464,Z1834,Z1834⟩,⟨(R u113 Z2617 113),(R (R Z6337 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z180,Z3868,(R Z7500 u64 64),Z180⟩,⟨Z1098,(R (R Z4882 u39 39) u103 103),Z1098,Z1098⟩,⟨Z2068,(R (R Z5680 u39 39) u103 103),Z2068,Z2068⟩,⟨Z2868,Z6518,Z2868,Z2868⟩⟩,⟨⟨(R Z348 u103 103),Z4120,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u26 Z1317 26),(R Z5038 u56 56),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u108 Z2279 108),Z5962,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6770,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z522,(R Z4405 u56 56),Z522,Z522⟩,⟨(R u32 (R u29 Z1555 29) 32),(R Z5183 u56 56),(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u49 Z2495 49),Z6162,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3428,(R (R Z7074 u16 16) u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u1 Z44 1)⟩,⟨Z883,Z4761,Z883,Z883⟩,⟨Z1857,Z5489,Z1857,Z1857⟩,⟨(R u84 Z2673 84),Z6386,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z247,Z3976,(R (R Z7642 u64 64) u88 88),Z247⟩,⟨Z1141,Z4923,Z1141,Z1141⟩,⟨(R u109 Z2110 109),Z5754,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),Z6560,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4186,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1382,Z5068,Z1382,Z1382⟩,⟨(R u109 Z2316 109),Z6032,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,Z6830,Z3211,Z3211⟩⟩,⟨⟨Z554,Z4556,Z554,Z554⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),Z5230,(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨(R u113 Z2515 113),Z6204,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R (R Z7449 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u84 Z970 84),Z4803,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1940,(R (R Z5543 u39 39) u103 103),Z1940,Z1940⟩,⟨(R Z2757 u56 56),Z6434,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z282,Z4024,Z7746,Z282⟩,⟨Z1167,Z4967,Z1167,Z1167⟩,⟨(R u108 Z2176 108),(R (R Z5791 u39 39) u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3016,Z6596,Z3016,Z3016⟩⟩,⟨⟨(R u65 Z434 65),(R Z4239 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1416 26),Z5109,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u109 Z2362 109),Z6072,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3307 124),(R Z6873 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4604,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1723,Z5278,Z1723,Z1723⟩,⟨(R u49 Z2532 49),Z6256,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3545,Z7266,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3820,(R (R Z7474 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4842,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1967,Z5567,Z1967,Z1967⟩,⟨Z2805,(R Z6472 u88 88),Z2805,Z2805⟩⟩,⟨⟨Z298,Z4075,Z298,Z298⟩,⟨Z1200,Z5014,Z1200,Z1200⟩,⟨(R u108 Z2225 108),(R (R (R Z5824 u39 39) u56 56) u103 103),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3034 124),Z6674,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z489,(R Z4354 u56 56),Z489,Z489⟩,⟨(R u93 Z1488 93),Z5159,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2433 u103 103),Z6118,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3357,(R (R Z6944 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4652,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1789,(R Z5303 u56 56),Z1789,Z1789⟩,⟨(R u49 Z2579 49),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3613,Z7345,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35467 ok35467)
