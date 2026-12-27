import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s22489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822194189957278826520) (lf 57349) (lf 57349)) (node (lf 999903581552459926) (lf 1130538758212337712) (lf 999903581552459926) (lf 999903581552459926)) (lf 128107132035209) (lf 7852433461)) (node (node (lf 110510650499207) (lf 109961766567966) (lf 110510650499207) (lf 110510650499207)) (node (lf 7449403407) (lf 82472901722126) (lf 7449403407) (lf 7449403407)) (lf 134704470204565) (lf 17248821441)) (node (node (lf 10035389090457605750796) (lf 116560447045686) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737953558581) (lf 11811618864) (lf 35737953558581) (lf 35737953558581)) (lf 15101305045) (lf 3375425)) (node (node (lf 47832447049751) (lf 1130493676355878932) (lf 47832447049751) (lf 47832447049751)) (node (lf 11806492703664705601584) (lf 9445804919216218685488) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 15369543845) (lf 3506559))) (node (node (node (lf 4630618117) (lf 116558433779736) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682631049348) (lf 1130531063107223622) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 15906513037) (lf 17114783959)) (node (node (lf 11476770955) (lf 117659958689846) (lf 11476770955) (lf 11476770955)) (node (lf 12282405043) (lf 9932570644) (lf 12282405043) (lf 12282405043)) (lf 118211661586583) (lf 3260681)) (node (node (lf 936845489248239752) (lf 9371909869724328706120) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1564827) (lf 17180917816) (lf 1564827) (lf 1564827)) (lf 8523603999) (lf 3293521)) (node (node (lf 118209782145159) (lf 1130533258909286422) (lf 118209782145159) (lf 118209782145159)) (node (lf 14295834821) (lf 8781695123058330501190) (lf 14295834821) (lf 14295834821)) (lf 16040911047) (lf 85771570872336))) (node (node (node (lf 1006706695) (lf 7379508363183486566428) (lf 1006706695) (lf 1006706695)) (node (lf 15772000427) (lf 1130538762373087342) (lf 15772000427) (lf 15772000427)) (lf 12322848423588385046542) (lf 17181884648)) (node (node (lf 95117487743109) (lf 7822230229749414133804) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593337364) (lf 91269531746326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510256201) (lf 3359007)) (node (node (lf 29139004465157) (lf 137997836550152) (lf 29139004465157) (lf 29139004465157)) (node (lf 499757) (lf 130855843250256) (lf 499757) (lf 499757)) (lf 140752589668560) (lf 3539297)) (node (node (lf 84122774184073) (lf 16510050422) (lf 84122774184073) (lf 84122774184073)) (lf 1035945575462789254) (lf 7449976939) (lf 9371720687753653223440))) (node (node (node (lf 13355835527) (lf 139648446742556) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511141) (lf 9445471630853560107016) (lf 103915728511141) (lf 103915728511141)) (lf 14430150867) (lf 141304358953199)) (node (node (lf 79174434898054) (lf 7379562419573154644020) (lf 79174434898054) (lf 79174434898054)) (node (lf 30239992635415) (lf 11006312484) (lf 30239992635415) (lf 30239992635415)) (lf 1810587) (lf 3359023)) (node (node (lf 117108525670533) (lf 1130533258238197772) (lf 117108525670533) (lf 117108525670533)) (node (lf 8523341879) (lf 8560181053094384680996) (lf 8523341879) (lf 8523341879)) (lf 7047258149) (lf 3211639)) (node (node (lf 10478164998020038606860) (lf 1130512369261789222) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 7047028805) (lf 1040495) (lf 139647641436176)))) (node (node (node (node (lf 1138821) (lf 7379508360984463310872) (lf 1138821) (lf 1138821)) (node (lf 29140078338053) (lf 138004547862584) (lf 29140078338053) (lf 29140078338053)) (lf 1044949476249747592) (lf 16443547861)) (node (node (lf 110511187370117) (lf 139648580960286) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362477613) (lf 96766553096206) (lf 4362477613) (lf 4362477613)) (lf 1098995421161226388) (lf 3195139)) (node (node (lf 114908697059469) (lf 7822320312737077985344) (lf 114908697059469) (lf 114908697059469)) (node (lf 1405154423445291032) (lf 127555160834096) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 14832803997) (lf 3547567)) (node (node (lf 118207768879251) (lf 1130511268542185492) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115624304816) (lf 1044943972181000248) (lf 106115624304816) (lf 106115624304816)) (lf 7047274567) (lf 83572547584016))) (node (node (node (lf 9463472261) (lf 139648178307096) (lf 9463472261) (lf 9463472261)) (node (lf 1324114369164140550) (lf 1130538759688732742) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 1062970472298791108) (lf 16577650871)) (node (node (lf 7453250302387237781643) (lf 116561655005256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089971177462849682) (lf 127553281785876) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1108007568553951430) (lf 3178765)) (node (node (lf 10134659219) (lf 139652204838996) (lf 10134659219) (lf 10134659219)) (node (lf 2056363) (lf 130855037943876) (lf 2056363) (lf 2056363)) (lf 17114587351) (lf 3277145)) (node (node (lf 7896026202252887867526) (lf 11141341222) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 15369674949) (lf 15503777959) (lf 6715326490739862650896))) (node (node (node (lf 1543626759) (lf 7084369465202851627036) (lf 1543626759) (lf 1543626759)) (node (lf 26941055131685) (lf 82472499068936) (lf 26941055131685) (lf 26941055131685)) (lf 6510223433) (lf 2056427)) (node (node (lf 95118293049477) (lf 100067101294636) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322458773) (lf 114359276273686) (lf 134702322458773) (lf 134702322458773)) (lf 1549291054145634376) (lf 3490079)) (node (node (lf 99516071190675) (lf 1130531058946473992) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953559197) (lf 129757942218856) (lf 12953559197) (lf 12953559197)) (lf 1594336947366314084) (lf 3309923)) (node (node (lf 10268885128) (lf 1130500274499485732) (lf 10268885128) (lf 10268885128)) (lf 4899528773) (lf 15906726059) (lf 9371756716550672252944))) (node (node (node (lf 7305658333200028598407) (lf 1294366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 1152996279987929096) (lf 130304812884133) (lf 130304812884133)) (lf 14430134419) (lf 9445881521099734106302)) (node (node (lf 1187857) (lf 9371810779537410097204) (lf 1187857) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 127554355527716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1728715) (lf 3359031)) (node (node (lf 7822122132367603810436) (lf 1130485979371716622) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953575607) (lf 891803990382542886) (lf 12953575607) (lf 12953575607)) (lf 7852564549) (lf 3219847)) (node (node (lf 990895282651873428) (lf 1130534359494672422) (lf 990895282651873428) (lf 990895282651873428)) (lf 5436416009) (lf 17047609574) (lf 6641539518842936737816)))) (node (node (node (node (lf 1204363) (lf 100065759117336) (lf 1204363) (lf 1204363)) (node (lf 1315106069726666756) (lf 1130512371275055172) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 1663115) (lf 2023543)) (node (node (lf 900799099506311300) (lf 1409068) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751766673) (lf 114358739402766) (lf 106114751766673) (lf 106114751766673)) (lf 5839151175) (lf 3293443)) (node (node (lf 97316510998665) (lf 116561118134336) (lf 97316510998665) (lf 97316510998665)) (node (lf 417835) (lf 140749300564016) (lf 417835) (lf 417835)) (lf 794719) (lf 3342661)) (node (node (lf 100615582834823) (lf 1130534358286712852) (lf 100615582834823) (lf 100615582834823)) (node (lf 140750441922736) (lf 1153051255569743928) (lf 140750441922736) (lf 140750441922736)) (lf 7986798663) (lf 83572547584016))) (node (node (node (lf 10000375941) (lf 86871887822876) (lf 10000375941) (lf 10000375941)) (node (lf 126456052375686) (lf 1130538760359821392) (lf 126456052375686) (lf 126456052375686)) (lf 1062970471896088716) (lf 9372058511608756486326)) (node (node (lf 9887580933094851559428) (lf 1736788) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 29140480991253) (lf 8560027921910960783380) (lf 29140480991253) (lf 29140480991253)) (lf 1108007568553853078) (lf 3457297)) (node (node (lf 14161207443) (lf 1130480481410842632) (lf 14161207443) (lf 14161207443)) (node (lf 4362575925) (lf 114362497499206) (lf 4362575925) (lf 4362575925)) (lf 8657838161) (lf 3473755)) (node (node (lf 1677910037) (lf 16845930564) (lf 1677910037) (lf 1677910037)) (lf 5839069255) (lf 197919140266084) (lf 9371657637358869921808))) (node (node (node (lf 4764917767) (lf 9371810766343270563868) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416805) (lf 9127264264) (lf 59926672416805) (lf 59926672416805)) (lf 1513262256791027728) (lf 1711438234393477180)) (node (node (lf 1171471) (lf 109962706092076) (lf 1171471) (lf 1171471)) (node (lf 1098977826827436180) (lf 135249997512726) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1549291054011318296) (lf 3260709)) (node (node (lf 117110136283283) (lf 1130538755527983112) (lf 117110136283283) (lf 117110136283283)) (node (lf 864795044384964764) (lf 135255768875116) (lf 864795044384964764) (lf 864795044384964764)) (lf 1925351) (lf 3309929)) (node (node (lf 221203) (lf 1130512369127571492) (lf 221203) (lf 221203)) (lf 57729796874311) (lf 1941613) (lf 7379562399781945344016))) (node (node (node (lf 40133852274697) (lf 7084360459103108497438) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707655931444491223180) (lf 7674737322161552801800) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 7852433477) (lf 2105473)) (node (node (lf 26939175854089) (lf 116560312827956) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015642742935) (lf 140748495257636) (lf 105015642742935) (lf 105015642742935)) (lf 9224371956932425629850) (lf 3277113)) (node (node (lf 7822230220957885309060) (lf 1130511268139532302) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 17114325175) (lf 882802288551723056) (lf 17114325175) (lf 17114325175)) (lf 16443580645) (lf 3441021)) (node (node (lf 10551960965571011592206) (lf 138000520904752) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 128106595147973) (lf 16443662515) (lf 86871619387416)))) (node (node (node (node (lf 2483101701) (lf 9371810764144247308312) (lf 2483101701) (lf 2483101701)) (node (lf 98967590576260) (lf 1130534361507938372) (lf 98967590576260) (lf 98967590576260)) (lf 13624713357) (lf 13798732086116386390102)) (node (node (lf 1138699) (lf 117659824472116) (lf 1138699) (lf 1138699)) (node (lf 12886352016) (lf 140747018862606) (lf 12886352016) (lf 12886352016)) (lf 7986667543) (lf 3514795)) (node (node (lf 936828446616682632) (lf 139650862661696) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1548459) (lf 15570108472) (lf 1548459) (lf 1548459)) (lf 8523604055) (lf 3293511)) (node (node (lf 118208171532435) (lf 16845553686) (lf 118208171532435) (lf 118208171532435)) (node (lf 1459212463588810756) (lf 8560226106682844512324) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 16577798375) (lf 6715317483540607893520))) (node (node (node (lf 13221666949) (lf 6641602571436743295004) (lf 13221666949) (lf 13221666949)) (node (lf 7181017131) (lf 1130538761970434152) (lf 7181017131) (lf 7181017131)) (lf 5436399631) (lf 17248985321)) (node (node (lf 9731940491) (lf 1835104) (lf 9731940491) (lf 9731940491)) (node (lf 64325255864357) (lf 891794094777892884) (lf 64325255864357) (lf 64325255864357)) (lf 5839167513) (lf 3326231)) (node (node (lf 46731190509587) (lf 16845438984) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074925) (lf 134153707094086) (lf 4094074925) (lf 4094074925)) (lf 1153045214564942032) (lf 3408225)) (node (node (lf 31337759285257) (lf 16846225512) (lf 31337759285257) (lf 31337759285257)) (lf 127008023044231) (lf 197919140249672) (lf 1179664))) (node (node (node (lf 11208302727) (lf 9371846795140289593372) (lf 11208302727) (lf 11208302727)) (node (lf 90671650296583557193433100) (lf 127552476479496) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 123709085524113) (lf 14093889002893308969022)) (node (node (lf 253967) (lf 9371900847131911159852) (lf 253967) (lf 253967)) (node (lf 34638441930791) (lf 891795194289520662) (lf 34638441930791) (lf 34638441930791)) (lf 1827037) (lf 3211559)) (node (node (lf 99516071190661) (lf 1130500272888872972) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362592287) (lf 140753998184566) (lf 4362592287) (lf 4362592287)) (lf 1876069) (lf 3285391)) (node (node (lf 1269907) (lf 1130538757407031332) (lf 1269907) (lf 1269907)) (lf 57729259986953) (lf 130307833233580) (lf 116557896908816))) (node (node (node (lf 9740205143286557491204) (lf 9371765731446508404766) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3288686631) (lf 96766418878476) (lf 3288686631) (lf 3288686631)) (lf 134704470319301) (lf 8657838145)) (node (node (lf 44531361882121) (lf 7822284278442500816950) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220161174) (lf 114360350015526) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 6510321693) (lf 3473723)) (node (node (lf 47832447000599) (lf 1130534357884059662) (lf 47832447000599) (lf 47832447000599)) (node (lf 70922862534705) (lf 7305793455477668479024) (lf 70922862534705) (lf 70922862534705)) (lf 15906676933) (lf 3383707)) (node (node (lf 105014031999119) (lf 1130531061630828592) (lf 105014031999119) (lf 105014031999119)) (lf 128106595147913) (lf 9224480056519836713138) (lf 1245208))))) (node (node (node (node (node (lf 155653) (lf 94568200896536) (lf 155653) (lf 155653)) (node (lf 999903581552459918) (lf 138001863180344) (lf 999903581552459918) (lf 999903581552459918)) (lf 1044949476249747652) (lf 13724904574675183108148)) (node (node (lf 110511187370119) (lf 116558836432926) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142328850567661961230) (lf 7305586271203111387150) (lf 11142328850567661961230) (lf 11142328850567661961230)) (lf 1098999269653364932) (lf 141304291655872)) (node (node (lf 10035389090457605750792) (lf 9371900852629469298742) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 31339772813337) (lf 107763951239216) (lf 31339772813337) (lf 31339772813337)) (lf 1843421) (lf 3408193)) (node (node (lf 84023517546404981246148614) (lf 1130494775867523092) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11806492703664705568816) (lf 891820483057057848) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1892455) (lf 3539327))) (node (node (node (lf 2483200005) (lf 9371900836136794882072) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 1130533262130511942) (lf 1368103) (lf 1368103)) (lf 15906611397) (lf 17114783927)) (node (node (lf 13624254603) (lf 1490998) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 107762072190996) (lf 12148170899) (lf 12148170899)) (lf 135804116164759) (lf 3293449)) (node (node (lf 1204243) (lf 139651399532616) (lf 1204243) (lf 1204243)) (node (lf 2056383) (lf 108864805060676) (lf 2056383) (lf 2056383)) (lf 15101321431) (lf 3424597)) (node (node (lf 6715326495144419672198) (lf 1130534358420930582) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15369576645) (lf 9003056051943247773766) (lf 15369576645) (lf 15369576645)) (lf 16040911015) (lf 9371648630159615164432))) (node (node (node (lf 1543577607) (lf 7822230220953321111580) (lf 1543577607) (lf 1543577607)) (node (lf 15771984011) (lf 1130538762775740532) (lf 15771984011) (lf 15771984011)) (lf 12322920488879407054862) (lf 17181868264)) (node (node (lf 9731940485) (lf 98967589650476) (lf 9731940485) (lf 9731940485)) (node (lf 134702322573477) (lf 96767089967126) (lf 134702322573477) (lf 134702322573477)) (lf 6510256153) (lf 3408159)) (node (node (lf 46732801187861) (lf 1130511267736879112) (lf 46732801187861) (lf 46732801187861)) (node (lf 499741) (lf 134154378182736) (lf 499741) (lf 499741)) (lf 140752589652176) (lf 3162467)) (node (node (lf 84122707067016) (lf 16846340214) (lf 84122707067016) (lf 84122707067016)) (lf 126458200121478) (lf 7315742763) (lf 7084360451406527102992))) (node (node (node (lf 11208417415) (lf 105563719991326) (lf 11208417415) (lf 11208417415)) (node (lf 97318390243469) (lf 891787497708126216) (lf 97318390243469) (lf 97318390243469)) (lf 16309199059) (lf 140204310388927)) (node (node (lf 86871083442314) (lf 7822284277342989189172) (lf 86871083442314) (lf 86871083442314)) (node (lf 65424633258023) (lf 107763145932836) (lf 65424633258023) (lf 65424633258023)) (lf 1827027) (lf 3457327)) (node (node (lf 117110136348821) (lf 1130534357749841932) (lf 117110136348821) (lf 117110136348821)) (node (lf 516127) (lf 9445624768634053771300) (lf 516127) (lf 516127)) (lf 7852630117) (lf 3252619)) (node (node (lf 85837127663780156267462668) (lf 1130517866820010022) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 4899512329) (lf 139654017663206) (lf 6641530511643681980440)))) (node (node (node (node (lf 1204357) (lf 98966247473176) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 138004682096696) (lf 55528894341157) (lf 55528894341157)) (lf 1044949476249731208) (lf 16443547829)) (node (node (lf 110511187435657) (lf 98967589650476) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288702993) (lf 9529917454) (lf 3288702993) (lf 3288702993)) (lf 9003002017000365523092) (lf 3219847)) (node (node (lf 97316511015049) (lf 109964048269376) (lf 97316511015049) (lf 97316511015049)) (node (lf 1405158271937314840) (lf 129754184122416) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 1810589) (lf 3195205)) (node (node (lf 87421443301511) (lf 1130512368053829652) (lf 87421443301511) (lf 87421443301511)) (node (lf 1153027620231151792) (lf 1098987168514752568) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7047274535) (lf 6641512492847125954576))) (node (node (node (lf 10000343173) (lf 86871887822876) (lf 10000343173) (lf 10000343173)) (node (lf 12215181446) (lf 1130531063778312272) (lf 12215181446) (lf 12215181446)) (lf 990906280788394124) (lf 140204310421719)) (node (node (lf 1155085) (lf 117661166649416) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 134150351650836) (lf 1482805) (lf 1482805)) (lf 999917328870719638) (lf 3195149)) (node (node (lf 12013707411) (lf 139652339056726) (lf 12013707411) (lf 12013707411)) (node (lf 2056347) (lf 134153572876356) (lf 2056347) (lf 2056347)) (lf 14967038111) (lf 3293529)) (node (node (lf 7896026205551489900678) (lf 16845684774) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 14295801989) (lf 9076870068535266164902) (lf 7084261372214724771856))) (node (node (node (lf 2617368583) (lf 7822239228152575868956) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964965) (lf 7305586267904576503816) (lf 59926403964965) (lf 59926403964965)) (lf 5436416017) (lf 8658002029)) (node (node (lf 10537246853) (lf 7822284272944942678060) (lf 10537246853) (lf 10537246853)) (node (lf 846776247694688404) (lf 127553416003606) (lf 846776247694688404) (lf 846776247694688404)) (lf 1549291054145634328) (lf 3522847)) (node (node (lf 117108257235091) (lf 1130533257969762312) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685058221) (lf 130857453863016) (lf 12685058221) (lf 12685058221)) (lf 1892581) (lf 3178857)) (node (node (lf 10268868744) (lf 137999715598372) (lf 10268868744) (lf 10268868744)) (lf 57729259987013) (lf 16040943819) (lf 7822239221555506102288))) (node (node (node (lf 1122313) (lf 6641602572536254922782) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 7305793433487435923464) (lf 130303739076749) (lf 130303739076749)) (lf 1089988771796639890) (lf 9445881521099733975230)) (node (node (lf 9346855575561) (lf 7822320306140008218676) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 130852890460196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2056403) (lf 3424567)) (node (node (lf 7822230220957885309074) (lf 1130494775464869902) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953575583) (lf 7305793449980110340134) (lf 12953575583) (lf 12953575583)) (lf 7852564517) (lf 3375485)) (node (node (lf 990895282651873420) (lf 1130537658029604902) (lf 990895282651873420) (lf 990895282651873420)) (lf 57729796874249) (lf 7986913395) (lf 7084261376612771282968)))) (node (node (node (node (lf 80273610948740) (lf 7379562404179991855128) (lf 80273610948740) (lf 80273610948740)) (node (lf 1315106070263537668) (lf 1130517868833275972) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 15772246155) (lf 69826975260727)) (node (node (lf 900803497552822404) (lf 100067638165556) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12886352044) (lf 127552879132686) (lf 12886352044) (lf 12886352044)) (lf 6376054855) (lf 3350935)) (node (node (lf 114908697043081) (lf 9371900858127027437632) (lf 114908697043081) (lf 114908697043081)) (node (lf 11584834534455200006170) (lf 13153894456) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 8523620447) (lf 3162439)) (node (node (lf 118207768879239) (lf 1130537656821645332) (lf 118207768879239) (lf 118207768879239)) (node (lf 140750441906352) (lf 7674737355146901635140) (lf 140750441906352) (lf 140750441906352)) (lf 7986798631) (lf 9371630615761105649680))) (node (node (node (lf 11074117765) (lf 9371657643955939688476) (lf 11074117765) (lf 11074117765)) (node (lf 126456052375686) (lf 1130533264412213352) (lf 126456052375686) (lf 126456052375686)) (lf 1062970472298741900) (lf 17249001717)) (node (node (lf 9887652990688889487364) (lf 139652204838996) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64324987412517) (lf 7305658332095684329492) (lf 64324987412517) (lf 64324987412517)) (lf 9076798001593970114710) (lf 3490065)) (node (node (lf 7748434236364146507923) (lf 1130481580922486792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 127556637229126) (lf 4362575917) (lf 4362575917)) (lf 12987084341976450695248) (lf 3490139)) (node (node (lf 31337759301641) (lf 13288824902) (lf 31337759301641) (lf 31337759301641)) (lf 12027736550504451858438) (lf 1621353597059760200) (lf 98965710602256))) (node (node (node (lf 4765048839) (lf 7822320292945868685340) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416781) (lf 107761266884616) (lf 59926672416781) (lf 59926672416781)) (lf 15101206729) (lf 1711431637323710524)) (node (node (lf 2080514063) (lf 9371846803936382615596) (lf 2080514063) (lf 2080514063)) (node (lf 1098981675319459988) (lf 140747555733526) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 761931) (lf 3309861)) (node (node (lf 86321931657349) (lf 1130484879725854732) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564735) (lf 135255903092846) (lf 1564735) (lf 1564735)) (lf 1990887) (lf 3342697)) (node (node (lf 221195) (lf 1130533259848810532) (lf 221195) (lf 221195)) (lf 44535120453641) (lf 1639370194860933164) (lf 7822284257551779889168))) (node (node (node (lf 9739988966106397196292) (lf 98966650126366) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709976289488486540) (lf 8560181037701221892104) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 5704818709) (lf 8658083937)) (node (node (lf 44531361898505) (lf 117659824472116) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968320663) (lf 96768163708966) (lf 135801968320663) (lf 135801968320663)) (lf 1810525) (lf 3309881)) (node (node (lf 1237015) (lf 1130512367651176462) (lf 1237015) (lf 1237015)) (node (lf 17114325151) (lf 1044931877552980016) (lf 17114325151) (lf 17114325151)) (lf 15638241477) (lf 3506557)) (node (node (lf 10551960982613777399830) (lf 1130511270421233712) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 110514274869385) (lf 16577880275) (lf 109961363914776)))) (node (node (node (node (lf 4630585349) (lf 7822320290746845429784) (lf 4630585349) (lf 4630585349)) (node (lf 125356406571173) (lf 1130537660042870852) (lf 125356406571173) (lf 125356406571173)) (lf 14832771269) (lf 17114783987)) (node (node (lf 1006739467) (lf 1474612) (lf 1006739467) (lf 1006739467)) (node (lf 105564995944592) (lf 8781442890692871716878) (lf 105564995944592) (lf 105564995944592)) (lf 65426781003799) (lf 3547567)) (node (node (lf 7674638247921714299016) (lf 116561655005256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 2056381) (lf 15838576696) (lf 2056381) (lf 2056381)) (lf 6376054815) (lf 3359055)) (node (node (lf 100615985488007) (lf 1130493676490096662) (lf 100615985488007) (lf 100615985488007)) (node (lf 1459221259681832964) (lf 8560226107782356140102) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 15638257863) (lf 7084252365015470014480))) (node (node (node (lf 13221798021) (lf 7822194192156302082076) (lf 13221798021) (lf 13221798021)) (node (lf 352267) (lf 1130534364192292972) (lf 352267) (lf 352267)) (lf 7449747471) (lf 140753999134952)) (node (node (lf 10537246859) (lf 2080894) (lf 10537246859) (lf 10537246859)) (node (lf 64325255864341) (lf 936830091722686484) (lf 64325255864341) (lf 64325255864341)) (lf 6510272585) (lf 3375389)) (node (node (lf 29139004497941) (lf 1130493675550572552) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074909) (lf 135253218738246) (lf 4094074909) (lf 4094074909)) (lf 123709958095056) (lf 3473761)) (node (node (lf 1677893641) (lf 16846274670) (lf 1677893641) (lf 1677893641)) (lf 126458200129735) (lf 15638257865) (lf 6715389541134645952528))) (node (node (node (lf 13355786375) (lf 116558702215196) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307651620) (lf 130851011411976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 123159329702032) (lf 14093889002893308837950)) (node (node (lf 87420906365067) (lf 117659287601196) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339772698647) (lf 936831191234314262) (lf 31339772698647) (lf 31339772698647)) (lf 1810643) (lf 3309863)) (node (node (lf 117108257235077) (lf 137998104985612) (lf 117108257235077) (lf 117108257235077)) (node (lf 8523358271) (lf 7305658340891777351716) (lf 8523358271) (lf 8523358271)) (lf 7315726437) (lf 3482023)) (node (node (lf 1269899) (lf 1130500274633703462) (lf 1269899) (lf 1269899)) (lf 5436416069) (lf 1957999) (lf 9371900831738748370960))) (node (node (node (lf 9740205143287027277830) (lf 7822284265248361283614) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288653839) (lf 130851279847436) (lf 3288653839) (lf 3288653839)) (lf 117112149942421) (lf 17249067233)) (node (node (lf 44533509398541) (lf 105565330604086) (lf 44533509398541) (lf 44533509398541)) (node (lf 1107986125593821334) (lf 127554489745446) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 761941) (lf 3506491)) (node (node (lf 30238650327059) (lf 1130538755930636302) (lf 30238650327059) (lf 30238650327059)) (node (lf 11806208975238779568176) (lf 8560172052492199690288) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15906676901) (lf 3408255)) (node (node (lf 122606218043535) (lf 1130533260654116912) (lf 122606218043535) (lf 122606218043535)) (lf 128107132035269) (lf 2007157) (lf 139648178307096))))) (node (node (node (node (node (lf 1161938600137375748) (lf 9371720692151699734552) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8191210140077751713934) (lf 138001997414456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 936859236700815496) (lf 16443662549)) (node (node (lf 84122371432581) (lf 9371900839435329765406) (lf 84122371432581) (lf 84122371432581)) (node (lf 11142328850567259275278) (lf 90169483231246) (lf 11142328850567259275278) (lf 11142328850567259275278)) (lf 990909030104334484) (lf 3162371)) (node (node (lf 79724190736521) (lf 117659958689846) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558553) (lf 108863462883376) (lf 35737953558553) (lf 35737953558553)) (lf 15101304989) (lf 3506497)) (node (node (lf 87421443301523) (lf 1130500273425743892) (lf 87421443301523) (lf 87421443301523)) (node (lf 11806492703664571351088) (lf 1098986069003108408) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 7449944167) (lf 5756068777307456864272))) (node (node (node (lf 4630683653) (lf 117657945423896) (lf 4630683653) (lf 4630683653)) (node (lf 3691307015) (lf 1130534361642156102) (lf 3691307015) (lf 3691307015)) (lf 14832672909) (lf 16577781975)) (node (node (lf 11476787339) (lf 1572928) (lf 11476787339) (lf 11476787339)) (node (lf 16308936883) (lf 108861583835156) (lf 16308936883) (lf 16308936883)) (lf 122609976533143) (lf 3326217)) (node (node (lf 1543675923) (lf 117661971955796) (lf 1543675923) (lf 1543675923)) (node (lf 1466539) (lf 114362363281476) (lf 1466539) (lf 1466539)) (lf 17114603743) (lf 3424599)) (node (node (lf 7895918115861830975622) (lf 1130537656955863062) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 13490495621) (lf 8781695128555888640080) (lf 13490495621) (lf 13490495621)) (lf 16577781959) (lf 86871082516496))) (node (node (node (lf 2617319431) (lf 7896017197248293535772) (lf 2617319431) (lf 2617319431)) (node (lf 128654404575370) (lf 78074452492296) (lf 128654404575370) (lf 128654404575370)) (lf 12322920488879407022094) (lf 2089211)) (node (node (lf 10537279629) (lf 7822239236948668891180) (lf 10537279629) (lf 10537279629)) (node (lf 134702322573461) (lf 10066788374) (lf 134702322573461) (lf 134702322573461)) (lf 5704851481) (lf 3440927)) (node (node (lf 83418980840614172431630340) (lf 1130512367248523272) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953559221) (lf 135253889826896) (lf 12953559221) (lf 12953559221)) (lf 843877) (lf 3195235)) (node (node (lf 84122707067016) (lf 17181925504) (lf 84122707067016) (lf 84122707067016)) (lf 1646665) (lf 16040960235) (lf 7822230214356251344912))) (node (node (node (lf 13355901063) (lf 109961766567966) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577765) (lf 936823494652919816) (lf 130304007577765) (lf 130304007577765)) (lf 14295916691) (lf 140203773386943)) (node (node (lf 86871083442310) (lf 7896071253637961613364) (lf 86871083442310) (lf 86871083442310)) (node (lf 34638307581975) (lf 108862657576996) (lf 34638307581975) (lf 34638307581975)) (lf 1827019) (lf 3506479)) (node (node (lf 117110136283269) (lf 1130537656284774412) (lf 117110136283269) (lf 117110136283269)) (node (lf 1040447) (lf 9445795905419894161444) (lf 1040447) (lf 1040447)) (lf 7315693637) (lf 3449251)) (node (node (lf 846763051944411276) (lf 1130531060959739942) (lf 846763051944411276) (lf 846763051944411276)) (lf 57729259970569) (lf 16040935654) (lf 7379400274593406222360)))) (node (node (node (node (lf 1138823) (lf 7379517368183718068248) (lf 1138823) (lf 1138823)) (node (lf 1315079681447600132) (lf 138005084799032) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 614411) (lf 16443416757)) (node (node (lf 684626317392527492) (lf 105564659515436) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4362477585) (lf 107761669537806) (lf 4362477585) (lf 4362477585)) (lf 1098999269653250196) (lf 3260675)) (node (node (lf 114908697059465) (lf 9371846814931498893376) (lf 114908697059465) (lf 114908697059465)) (node (lf 516157) (lf 130853695766576) (lf 516157) (lf 516157)) (lf 1826911) (lf 3227973)) (node (node (lf 100615985504407) (lf 1130531059751780372) (lf 100615985504407) (lf 100615985504407)) (node (lf 140750441922748) (lf 1153030364848504888) (lf 140750441922748) (lf 140750441922748)) (lf 7986864231) (lf 6715299469142098378768))) (node (node (node (lf 11074084997) (lf 6641539521041959993372) (lf 11074084997) (lf 11074084997)) (node (lf 15436529831) (lf 1130534362313244752) (lf 15436529831) (lf 15436529831)) (lf 1062963874826322060) (lf 140204310323415)) (node (node (lf 15944059559947) (lf 1638472) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339638579221) (lf 135249863294996) (lf 31339638579221) (lf 31339638579221)) (lf 1108007568553951382) (lf 3375377)) (node (node (lf 14161191059) (lf 139653010145376) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150015983770) (lf 135253084520516) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 17114587295) (lf 3342681)) (node (node (lf 7896026205551422750854) (lf 16845766704) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1026937276696404100) (lf 1908841) (lf 7822131135164449013776))) (node (node (node (lf 4764852231) (lf 7822284264148849655836) (lf 4764852231) (lf 4764852231)) (node (lf 33538393350181) (lf 7674521149379438624776) (lf 33538393350181) (lf 33538393350181)) (lf 6510223377) (lf 1711438234930479196)) (node (node (lf 11610988677) (lf 105564659515436) (lf 11610988677) (lf 11610988677)) (node (lf 1098981675319574692) (lf 130851950936086) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1549285556453179416) (lf 3178789)) (node (node (lf 99516339626131) (lf 1130534357481406472) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685058205) (lf 135255500439656) (lf 12685058205) (lf 12685058205)) (lf 1925349) (lf 3211625)) (node (node (lf 237595) (lf 1130511269615927332) (lf 237595) (lf 237595)) (lf 40136939708425) (lf 16040943787) (lf 100065222246416))) (node (node (node (lf 13745036271623) (lf 94568603549726) (lf 13745036271623) (lf 13745036271623)) (node (lf 6936768500368374268044) (lf 7674728314962298044424) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1744981) (lf 9445881521099197104318)) (node (node (lf 26939175854093) (lf 7896107282434980642868) (lf 26939175854093) (lf 26939175854093)) (node (lf 100617327796375) (lf 134151425392676) (lf 100617327796375) (lf 100617327796375)) (lf 1728667) (lf 3178809)) (node (node (lf 7822230218758660702340) (lf 1130500273023090702) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 17114341567) (lf 8560181054193896308774) (lf 17114341567) (lf 17114341567)) (lf 6778560549) (lf 3391869)) (node (node (lf 8117414155484147122316) (lf 1130538757541249062) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7047028745) (lf 16577896691) (lf 7822131139562495524888)))) (node (node (node (node (lf 872488965) (lf 7822284261949826400280) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 1130531062973005892) (lf 99517413499013) (lf 99517413499013)) (lf 14027415749) (lf 69826975162423)) (node (node (lf 900803498022609030) (lf 109963242962996) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879678096) (lf 130851414065166) (lf 11879678096) (lf 11879678096)) (lf 7986667591) (lf 3449251)) (node (node (lf 114910844559497) (lf 117660629778496) (lf 114910844559497) (lf 114910844559497)) (node (lf 1564861) (lf 13288128568) (lf 1564861) (lf 1564861)) (lf 6510338079) (lf 3211591)) (node (node (lf 118209782161559) (lf 1130538756333289492) (lf 118209782161559) (lf 118209782161559)) (node (lf 1613893) (lf 8560181070686570725444) (lf 1613893) (lf 1613893)) (lf 6912794663) (lf 5829873768000938803216))) (node (node (node (lf 13221601413) (lf 94568469331996) (lf 13221601413) (lf 13221601413)) (node (lf 368683) (lf 1130534363923857512) (lf 368683) (lf 368683)) (lf 5436432455) (lf 16577896681)) (node (node (lf 86321394720907) (lf 1753174) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987412501) (lf 792714902036152340) (lf 64324987412501) (lf 64324987412501)) (lf 6510272597) (lf 3490067)) (node (node (lf 1220629) (lf 1130484879457419272) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 129755660517446) (lf 4362575901) (lf 4362575901)) (lf 141302345490641) (lf 3318163)) (node (node (lf 1677910025) (lf 16845946950) (lf 1677910025) (lf 1677910025)) (lf 127008023060679) (lf 1621353597059760200) (lf 105562780467216))) (node (node (node (lf 9597689991) (lf 7896107269240841109532) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723173) (lf 108860778528776) (lf 59927477723173) (lf 59927477723173)) (lf 14027399313) (lf 2089087)) (node (node (lf 2080514063) (lf 7896161321232462676012) (lf 2080514063) (lf 2080514063)) (node (lf 1499191) (lf 7305649325995941199894) (lf 1499191) (lf 1499191)) (lf 680011) (lf 3326245)) (node (node (lf 99516339658901) (lf 1130493675819008012) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362592311) (lf 140753461313646) (lf 4362592311) (lf 4362592311)) (lf 1990891) (lf 3195245)) (node (node (lf 1286299) (lf 1130534359360454692) (lf 1286299) (lf 1286299)) (lf 7047028807) (lf 15906726061) (lf 105562780467216))) (node (node (node (lf 79791760533807327459983364) (lf 7822239229252087496734) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 8560226073697495678984) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 7852433429) (lf 8658083905)) (node (node (lf 44533509398543) (lf 9371909858729212428340) (lf 44533509398543) (lf 44533509398543)) (node (lf 855784546461073558) (lf 107763280150566) (lf 855784546461073558) (lf 855784546461073558)) (lf 6510321749) (lf 3359035)) (node (node (lf 30238650343447) (lf 1130517865209397262) (lf 30238650343447) (lf 30238650343447)) (node (lf 1581121) (lf 1107982273275691056) (lf 1581121) (lf 1581121)) (lf 15638241445) (lf 3539325)) (node (node (lf 10551960982613777399822) (lf 1130512369932877872) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 128107132035271) (lf 16577880243) (lf 117657945423896)))) (node (node (node (node (lf 1409392645) (lf 109961363914776) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642884) (lf 1130538759554515012) (lf 125355869642884) (lf 125355869642884)) (lf 15906513093) (lf 16577880279)) (node (node (lf 80396297311661228071944203) (lf 105565330604086) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1466419) (lf 82473304375316) (lf 1466419) (lf 1466419)) (lf 65426780905495) (lf 3178761)) (node (node (lf 936845489248256140) (lf 9371900862525073948744) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1564851) (lf 15972810808) (lf 1564851) (lf 1564851)) (lf 1040479) (lf 3457359)) (node (node (lf 118208171532423) (lf 137998776074262) (lf 118208171532423) (lf 118208171532423)) (node (lf 11953940565910847266820) (lf 8781587036667273412678) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15638257831) (lf 7379400270195359711248))) (node (node (node (lf 7231862348606289805445) (lf 94568469331996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 876587) (lf 1130537662727225452) (lf 876587) (lf 876587)) (lf 7449698319) (lf 17181884660)) (node (node (lf 11610988683) (lf 7084360466799689891884) (lf 11610988683) (lf 11610988683)) (node (lf 64324987297813) (lf 1044916484390191124) (lf 64324987297813) (lf 64324987297813)) (lf 6510272537) (lf 3391773)) (node (node (lf 46731190542357) (lf 1130494775062216712) (lf 46731190542357) (lf 46731190542357)) (node (lf 499765) (lf 140750776959046) (lf 499765) (lf 499765)) (lf 140752589668572) (lf 3490145)) (node (node (lf 3825410069) (lf 16846323828) (lf 3825410069) (lf 3825410069)) (lf 117661167575174) (lf 15638241481) (lf 7822194185559232315408))) (node (node (node (lf 10134610055) (lf 9371900838335818137628) (lf 10134610055) (lf 10134610055)) (node (lf 97318390292645) (lf 135249057988616) (lf 97318390292645) (lf 97318390292645)) (lf 1728595) (lf 14093889002892771967038)) (node (node (lf 87420906365063) (lf 139649520484396) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424767508519) (lf 8560181045397803286550) (lf 65424767508519) (lf 65424767508519)) (lf 1810635) (lf 3326247)) (node (node (lf 117110136316053) (lf 1130512367516958732) (lf 117110136316053) (lf 117110136316053)) (node (lf 516151) (lf 891802890870915108) (lf 516151) (lf 516151)) (lf 7852597349) (lf 3178869)) (node (node (lf 1286173) (lf 137999849816102) (lf 1286173) (lf 1286173)) (lf 57729796874309) (lf 8523735147) (lf 117657408552976))) (node (node (node (lf 9740205143287027277828) (lf 105563719991326) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7449485351) (lf 135249326424076) (lf 7449485351) (lf 7449485351)) (lf 134705007206597) (lf 17249067201)) (node (node (lf 44533509398537) (lf 109963377180726) (lf 44533509398537) (lf 44533509398537)) (node (lf 1107989974220062870) (lf 130853024677926) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6241820701) (lf 3522875)) (node (node (lf 47832446984211) (lf 1130485979774369812) (lf 47832446984211) (lf 47832446984211)) (node (lf 96718788228421268288241712) (lf 8560181059691454447664) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16443547845) (lf 3441023)) (node (node (lf 855771350710796430) (lf 1130534360165761072) (lf 855771350710796430) (lf 855771350710796430)) (lf 114912455598217) (lf 7852679221) (lf 6641602569237720039448))))) (node (node (node (node (node (lf 1106053) (lf 7084360455804573614104) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 138004279394360) (lf 1351717) (lf 1351717)) (lf 1044945627757707400) (lf 16443662517)) (node (node (lf 110510650499205) (lf 117658348077086) (lf 110510650499205) (lf 110510650499205)) (node (lf 1450033) (lf 91268994875406) (lf 1450033) (lf 1450033)) (lf 1098999269653364884) (lf 3187075)) (node (node (lf 97316511015053) (lf 139650191573046) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737953542169) (lf 114361021104176) (lf 35737953542169) (lf 35737953542169)) (lf 1810645) (lf 3522881)) (node (node (lf 100615582834835) (lf 137998641856532) (lf 100615582834835) (lf 100615582834835)) (node (lf 141300197744817) (lf 1153029265336860728) (lf 141300197744817) (lf 141300197744817)) (lf 7986815079) (lf 5829855753602429288464))) (node (node (node (lf 4630814725) (lf 9371909843336049639448) (lf 4630814725) (lf 4630814725)) (node (lf 6912663591) (lf 1130537660177088582) (lf 6912663591) (lf 6912663591)) (lf 15906414733) (lf 16577781943)) (node (node (lf 13624270987) (lf 139650862661696) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 114359142055956) (lf 12282388627) (lf 12282388627)) (lf 135804116066455) (lf 3457291)) (node (node (lf 82814444134824463330082835) (lf 9371909876321398472788) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 2056371) (lf 127556503011396) (lf 2056371) (lf 2056371)) (lf 15101321375) (lf 3211609)) (node (node (lf 7896026205551489900690) (lf 16845668388) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 117111478853765) (lf 16577781927) (lf 6346391609265000529936))) (node (node (node (lf 4764803079) (lf 98966515908636) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 81372987424776) (lf 1417261) (lf 1417261)) (lf 1712209) (lf 2056435)) (node (node (lf 11611021453) (lf 7896026213243641315372) (lf 11611021453) (lf 11611021453)) (node (lf 134702859460757) (lf 108861718052886) (lf 134702859460757) (lf 134702859460757)) (lf 6510157849) (lf 3473695)) (node (node (lf 86321931657363) (lf 1130517864806744072) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953559213) (lf 140751448047696) (lf 12953559213) (lf 12953559213)) (lf 942183) (lf 3228003)) (node (node (lf 10268885140) (lf 1130494776941264932) (lf 10268885140) (lf 10268885140)) (lf 44535120453701) (lf 15906726091) (lf 98965710602256))) (node (node (node (lf 13356032135) (lf 117658348077086) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577741) (lf 1098953083654176776) (lf 130304007577741) (lf 130304007577741)) (lf 16309215443) (lf 9445881521099734106334)) (node (node (lf 86871016292486) (lf 105565196386356) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424633159703) (lf 114360215797796) (lf 65424633159703) (lf 65424633159703)) (lf 2056415) (lf 3424565)) (node (node (lf 6641530511650192507012) (lf 1130538755796418572) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8523341855) (lf 792724797640802342) (lf 8523341855) (lf 8523341855)) (lf 7315693605) (lf 3187075)) (node (node (lf 990878240020267148) (lf 1130533259983028262) (lf 990878240020267148) (lf 990878240020267148)) (lf 7047094345) (lf 17047609578) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 7822239225953552613400) (lf 1204359) (lf 1204359)) (node (lf 1315106070263595045) (lf 138005219033144) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 1925323) (lf 1103514964915290292)) (node (node (lf 7379382255801213173892) (lf 109962706092076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416605713) (lf 108861181181966) (lf 35737416605713) (lf 35737416605713)) (lf 1761367) (lf 3285391)) (node (node (lf 114910844559503) (lf 7896161332227578953792) (lf 114910844559503) (lf 114910844559503)) (node (lf 516147) (lf 135251742343216) (lf 516147) (lf 516147)) (lf 6510338135) (lf 3293509)) (node (node (lf 118208171548823) (lf 1130533258775068692) (lf 118208171548823) (lf 118208171548823)) (node (lf 1153027620231151792) (lf 1153035862406725688) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7449927719) (lf 7822104113566684741648))) (node (node (node (lf 13221568645) (lf 7084261378811794538524) (lf 13221568645) (lf 13221568645)) (node (lf 15436406918) (lf 1130537660848177232) (lf 15436406918) (lf 15436406918)) (lf 1062970472298791052) (lf 140204310192311)) (node (node (lf 24740957921293) (lf 139651399532616) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325255864371) (lf 7231862348601457147924) (lf 64325255864371) (lf 64325255864371)) (lf 1108003719927611542) (lf 3408145)) (node (node (lf 12013723795) (lf 138004682096667) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 140750642741316) (lf 1548349) (lf 1548349)) (lf 1843297) (lf 3359067)) (node (node (lf 1253401) (lf 2056248) (lf 1253401) (lf 1253401)) (lf 1630279) (lf 1621353597059760200) (lf 86871082516496))) (node (node (node (lf 2617434119) (lf 105563585773596) (lf 2617434119) (lf 2617434119)) (node (lf 26941055082509) (lf 96766150443016) (lf 26941055082509) (lf 26941055082509)) (lf 53331750363153) (lf 1711438234930348092)) (node (node (lf 11611119757) (lf 7896107278036934131756) (lf 11611119757) (lf 11611119757)) (node (lf 1098981675319574676) (lf 134150485868566) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1549291054145536024) (lf 3195173)) (node (node (lf 117108525670547) (lf 1130537656016338952) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 140753058660456) (lf 12684992669) (lf 12684992669)) (lf 1990885) (lf 3260777)) (node (node (lf 253979) (lf 891802896575283236) (lf 253979) (lf 253979)) (lf 5436416071) (lf 9224444023324234301610) (lf 9371765723749927010320))) (node (node (node (lf 40133315338247) (lf 9371720695450234617886) (lf 40133315338247) (lf 40133315338247)) (node (lf 8707709976289488486564) (lf 8560172030501967134728) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6241820693) (lf 9408965512754617893054)) (node (node (lf 44531361898509) (lf 109963242962996) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968418967) (lf 135250937036836) (lf 135801968418967) (lf 135801968418967)) (lf 2056395) (lf 3211577)) (node (node (lf 7822230220957683957892) (lf 137998239203342) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819292319) (lf 9002902911963730853926) (lf 12819292319) (lf 12819292319)) (lf 15906709733) (lf 3416479)) (node (node (lf 10551816850382935736334) (lf 96760781733915) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 114912455614661) (lf 16443662547) (lf 7895918115857467949080)))) (node (node (node (node (lf 1409359877) (lf 105563317338136) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 1130533261996294212) (lf 125906229502117) (lf 125906229502117)) (lf 15906463941) (lf 69826975031351)) (node (node (lf 900803498022609028) (lf 116560312827956) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 105564995944592) (lf 135249460641806) (lf 105564995944592) (lf 105564995944592)) (lf 5839052823) (lf 3482023)) (node (node (lf 792713258540826760) (lf 123158187999296) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1548467) (lf 13959299128) (lf 1548467) (lf 1548467)) (lf 778327) (lf 3260743)) (node (node (lf 100615985488019) (lf 10403102742) (lf 100615985488019) (lf 100615985488019)) (node (lf 1459221260487163973) (lf 9002902928456405270596) (lf 1459221260487163973) (lf 1459221260487163973)) (lf 16040927463) (lf 6641530507245635469328))) (node (node (node (lf 11074183301) (lf 1277980) (lf 11074183301) (lf 11074183301)) (node (lf 3020251147) (lf 1130537662458789992) (lf 3020251147) (lf 3020251147)) (lf 7449747527) (lf 17249001705)) (node (node (lf 95117487743115) (lf 139652339056726) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638464533) (lf 882786895388934164) (lf 31339638464533) (lf 31339638464533)) (lf 5839167561) (lf 3277077)) (node (node (lf 29139004465171) (lf 1130485978969063432) (lf 29139004465171) (lf 29139004465171)) (node (lf 532541) (lf 130855172161606) (lf 532541) (lf 532541)) (lf 141302345474257) (lf 3375457)) (node (node (lf 3825410071) (lf 16846028880) (lf 3825410071) (lf 3825410071)) (lf 118210990497927) (lf 197919140266056) (lf 109960827043856))) (node (node (node (lf 10134560903) (lf 109961632350236) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 114358336749576) (lf 59926403915789) (lf 59926403915789)) (lf 15101206673) (lf 70927023792239)) (node (node (lf 139279) (lf 116559775957036) (lf 139279) (lf 139279)) (node (lf 31339772796967) (lf 7231871356900223533078) (lf 31339772796967) (lf 31339772796967)) (lf 12765570287955020955674) (lf 3162407)) (node (node (lf 117108525703317) (lf 1130494775330652172) (lf 117108525703317) (lf 117108525703317)) (node (lf 532543) (lf 135256305746036) (lf 532543) (lf 532543)) (lf 133056612319460) (lf 3244397)) (node (node (lf 1302683) (lf 1130537657895387172) (lf 1302683) (lf 1302683)) (lf 4899528713) (lf 15906676909) (lf 109960827043856))) (node (node (node (lf 9740205138888510980100) (lf 100066161770526) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488437388) (lf 90169349013516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 102762974726246480931749908) (lf 70927023611969)) (node (node (lf 26939175837705) (lf 139650057355316) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107989974220161190) (lf 108862791794726) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 794717) (lf 3391803)) (node (node (lf 47830836387863) (lf 1130531059349127182) (lf 47830836387863) (lf 47830836387863)) (node (lf 35738222010417) (lf 1153018270220484656) (lf 35738222010417) (lf 35738222010417)) (lf 16443613413) (lf 3359103)) (node (node (lf 86441664369572064459407374) (lf 1130517867491098672) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 114912455614601) (lf 16309182643) (lf 123155503644696)))) (node (node (node (node (lf 2483134469) (lf 9371846792941266337816) (lf 2483134469) (lf 2483134469)) (node (lf 125356406513796) (lf 1130517868967493702) (lf 125356406513796) (lf 125356406513796)) (lf 14027366541) (lf 16577880247)) (node (node (lf 9597722763) (lf 109963377180726) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 96766955749396) (lf 3691421747) (lf 3691421747)) (lf 103367511432038389123694614) (lf 3211529)) (node (node (lf 936845489248256136) (lf 117661166649416) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1564843) (lf 16509747256) (lf 1564843) (lf 1564843)) (lf 778271) (lf 3244369)) (node (node (lf 118209782210711) (lf 1130511268676403222) (lf 118209782210711) (lf 118209782210711)) (node (lf 1459221260487139332) (lf 9002947965552190685254) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 16577847527) (lf 7822122127965194256400))) (node (node (node (lf 1105927) (lf 9371720694350722990108) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 1130537662861443182) (lf 11611234443) (lf 11611234443)) (lf 7449665551) (lf 16510779624)) (node (node (lf 86321394720901) (lf 7379508371979579588652) (lf 86321394720901) (lf 86321394720901)) (node (lf 93091568025198314593337380) (lf 90170020102166) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 5839069209) (lf 3490077)) (node (node (lf 46732801155093) (lf 1130500272620437512) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009373) (lf 127557308317776) (lf 4094009373) (lf 4094009373)) (lf 1153045214564942032) (lf 3514795)) (node (node (lf 3825410057) (lf 16509747227) (lf 3825410057) (lf 3825410057)) (lf 126457260597382) (lf 128108541542600) (lf 94567664025616))) (node (node (node (lf 11208351879) (lf 117658213859356) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 9002749773083725561864) (lf 130303739125925) (lf 130303739125925)) (lf 5839167571) (lf 14093884494345342271550)) (node (node (lf 711647915559436422) (lf 100067638165556) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424767508503) (lf 96768029491236) (lf 65424767508503) (lf 65424767508503)) (lf 2056413) (lf 3391789)) (node (node (lf 99516339626117) (lf 1130531059214909452) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309023) (lf 9445615761434799013924) (lf 4228309023) (lf 4228309023)) (lf 7047258181) (lf 3195253)) (node (node (lf 10478164998020038606868) (lf 1130511269750145062) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 44535120437257) (lf 8523735143) (lf 123154966773776))) (node (node (node (lf 84122371432583) (lf 7896107270340352737310) (lf 84122371432583) (lf 84122371432583)) (node (lf 7449485327) (lf 81373390077966) (lf 7449485327) (lf 7449485327)) (lf 121510330671253) (lf 141304358772929)) (node (node (lf 10035244958226898321416) (lf 7896161326730020814902) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9076653868811560468630) (lf 135251071254566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 761885) (lf 3350935)) (node (node (lf 30238650327047) (lf 16845537300) (lf 30238650327047) (lf 30238650327047)) (node (lf 11806492703664705601592) (lf 8781541988576371720240) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16443547813) (lf 3473791)) (node (node (lf 999886538786652302) (lf 1130537658700693552) (lf 999886538786652302) (lf 999886538786652302)) (lf 128106595131529) (lf 7852564533) (lf 6715389545532692463640))))))
set_option maxRecDepth 524288 in
private def p22489 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x329e2ad85b497e7167c5f98630994b15a4238839c89630fcc63244af895e138c2584c2b80ce30aa651c46109593286239839c8ea71bfc3a985b0993f323402387510d4701e417ec7350d450bee17d831d05f9327616e822918da16da64dc007034932662c5804f04510b4e03083be85a30b4c18b82d0981f1404550c5230a751d860338c0e8e8b063c29584ac8c33152430c87450ed21d8245ec337068222f20d5c1bf03762a820d3c1ab001e069a23ec62308f9325e0198218992b325455081b7153932560de81b11589324e09481669923140429d4c8f802202ec5eb4c8d8b1216d2645c235050532262c082209183095c460447b88f613c2643c12903492f2e5e58282990b1bfc3a94c83803e095c1084c81825205b263fc163059d1c2604f80e08263075c09884f08a871a042a0c54309b2150237ec78306261c2437e477d85d61df4375c7650dd507ae0ea81ea98fb149c29d4c7b8e2a1d7e3b4875e81bf027c06f4c79847e004a63bc2dd045131d602983b298e7168c2ab4c7180ee1b3e3678c6f8ed21a7a636c5e90e951c8639a872098d71c4c3b3869c98d3003c00880de98cf283415b89928e471dc43b2872298cb00bc1d64c638aae191c2f984f098c30d5c1be4c5f8ece1c4a62ec2dd113d316e02b808e98b3157c1ee839a98af0adc2b08023042531562af83e10b69312e18486d70ece1bb261bc12902d119b629683730cd92f4e1b78bd2985f141c1d0842a982b1914294862f0cd505d60e7835f02ea07ca600c1cf06c603640fa4afb86ae312a57cc33709ee143c560c53307021cf439f87048403075c10049a98a4a191433f892d86da19b21c9c6950d890e4648b8675125905c60e6847503bd05ae0b5800b02e1025e1c983150721025604b800701291a2e34f8689800a1a2c344406f80ca01ba4cbc5330cba1ddc39b40e5800230ca037c4a7183901b62ba85be807f010c0228047008203a4036806f151e2b1c57b803f136a265c2d385a3166e08ac17880e48cdf158410840e581ca07ec0c6866f0bc21fea4cbc03f045d01be0748043008a010401f806f132e2a0456085a901ca0f0c607852b06de0802037c0f901d20114020803f00de2a4462a8af880df26a403780e9008a010401f8afb15fa168461783bf07de2bd257dc03f0b52314c6078c5505e62a4c54b8587077e0fbc6008a8c935303e4022803f13522be42d4822e935303a40228041007e26a457d8c5318aa2a4a57dcc3715f526a64d4806d00de03a40228041007e30545438c2f01ca2bd41f783bd033e063c4064c1581d200fc2d48c1518ab303c2d480e5033e0f0a60ac3bf07de3054546447d86e219a223cc47908fa13c2629c59d045d31462c285b6989f183431f4c4d807205b2625c3370701312661c86ee988f00440d247298ece1d2a347c68f0e5213323acc6450cdd1bc63ac86f09353010c022803f05aa311c4d48c0f1581311e16a8045008e00fc1158af6935303e403780e9008a010401f8c4715f226a454389ab01ca03840fd80a7185e2bd41f783bd0942106c2784c2f807e30dc57d8c49078616946174c49807e30dc57d84a7185f30bc57f4c4785aa00fc6074c4588c213c2621cc23099931061f88c34987f16d461ecc390e991c3e39a870e98771c9c61cc7690d9d30de1fa8c358b360efa36ac037059205b2349c6930da902a60ed80a898671334601839c98471d3c365c7590e511a6e36585330d361d02360cc230d812f3622086970d8d1c765e6871c986317142f14c2f8b0e3002616c6450466168c2d3866e985716a41df42318b4e08c2614c1290345309e229853a976714145d94c25869e07a2611c7790e6d05860b0814f002530860a5815b002507a628481e8983f141c2424c1d8b4a0f0a392c7250a65306e2d483c2981707546054c198a06114c2154c17868e0e3260ac585180130260ea8c088e371de438d46b78eb21ada3abc7630ead304e281842a98231da43854c0f8b5208c2606c6b30e711a5e34b871c8dbf1dbc36f47258eda1ce234ac6950e49302e2858c09869207aa603c70f0e6a1b4a602c4cd18071c2c3b48726819f142c06746698c8a19a2600c00117ff157c5fec39b17f716d45fcc70b0ed21d325fbc5c50bb12fd637387650ee12fce2aa85e297e3152c2a685e297df2ec43b9416582ca0eac2464bed8eee1daa5f5c34707112fa606581ea97cf10442784be580aa024400480de97c72f741bf41018d2e1ac408046bd8e061ace3b786bc8d331a643594131826208025f0c1350bf6121a5efc1cd09fe077a5eec76d0e052f6e1a6815507052f6614c827297af07ac0f3834d02d92f5627f864e97a7075c0c6820097a315f41d646cd8d9a17a63b386d68bcf179c2a885e881c7038c00680e4979f1e0c1be87078d361c1a3a1c51d0cb91a1e34387430a912f2e5e5865c979b1d6c3bf4bcb8efe1b8e3ad86e28dc31de43704bc98252004a101c1d704052f1e23084868edb1dbc3b64bc580aa037a5e1c70117831de43604bbf8f021b2639f86c88eef1de43bb4bbd815609ca5ddc31705ed2ee61a28388976f0e045dac7770ef21c02067c1d5019e2ece1a781ea97631a6435f4baf839a02bc0f08bad82022eae35e876f0d5d0e16288853283d307540ab81e8870707540f4430d870a0c341c14ba9839a13e419a81de974f073c28a835903e5) (ReplayFast.packedGroup 6 0x32fe17e8751197d36c62b08c8c9b5f15846c14dad9a6601ea6d5c0771a670bf46994da18b120f6400c85611b4136a62e682449b4f006c03c4ce38ac2338a6d2c03b0759368e00a858501f2368664280769b3f10542784d9d837e01ea6cdc55f0735347e01c8d1e9b33019c6204d95857236526cbc0651869362e2cd8d8a9b2b15ac1094d938ada0e6a6c8c3fb0b7d363e20785ce9b1b0a8417c4c4998920c2244fc2fb05b6227a6c5c3f505a536260318c529b0f0f442d94d8580aa04143844d83803e093c1084d81804a0adc1094cbd809e32f26bbc027079635dc1094d559aaa1d326bfc4d909590efe2a583be9afb06240994d7b80b2314a6bcc575043935de61c874d191935d62d48d069ae7138c29d4693804e15b465082b70e221a4c1094d71856e315c624830a9adf162c6a64d6d892e0f3c1d94c3f987e19ba6b5c581043d35a601783fd0121359e2c0821c9acb098c10e4d638362358667384970d1f1a3c38b46b9824a026c00e86b919cd357e01682189abb315c6adc561187d35663a685b09aaf01640464d559872084a665c05b1995354e01783ff0121228617d82db114135460aa8d4f869a142c1c14d4d804e15845fe4d4b98220e6a6a4c5610b6933ee013839d042611b467d4433808a33a2216c42d09ba10ca696c5e901c232bc0088d2c9a7f009469f4ce780a2339a1c5c3690715351e2d3822e9a8b173405082449a8718dc2a04d418c1a120a601c597196913462688c03073134fe239839895d70dc41964a8595d62a1264fc31903d52bae64f8aeb150933b60278cec95d7016c573843b07861684575470b8e161caa69ec5a1078534ee608874d0a8934e61b98d378a5a080a69ac503085134ce3a885449a63157c6844d2f98221d3462a4d2d85aa06a262cc02118b105e60bc83b29a570d241c14abf957e2b92694c0590121349e28581e69a4b141c691c48509d210aa690c4e50a7516e602c87688b6f1bec38645458b7215142db4c9f993e2b9a55fc497157d347e2408bd09a3b016c1de4d1b80b61d92679c52d040933c620880a8939f273c4e884f0999f15bc2df4cbf8abe16ca5ddcbbb071517b632185ed0c81327e21c8ae4993b23f440e830311dd2fc62cb85bf0cf62fc2625c0b5002530c61b78bfb8a4e080a5f4c681012d2f5e2cb8c30975f00842af8bfb18b12be633d85408ef30b54318476f8a0a079a3b4c5a3045d1ade2ad85b0800b1adc00247678b520f023b2c59b078105c627c81708ec7162c64e475b87b2327a3a4c67915f11d1e0ea8bd68e7f0cfc5d7473d8b1633ca39ac04518951b6e02986da8e67013c65f473180a6333a0b2c50702c9077e0e681de83df073c0f741f5839e07d2397c50b17d107860e681e083c707340f141f7839e07da0f9c1cf03e507c60e781f08e570f8467846b58e7e1ad2093c73f024d1bfe39f873c8d4b1bfc35246918e6a1a4238fc7350e551c6639a8718813b1d6c04e46b18eb61ac2373c7650dcd1a363b7868c8def1de437b46e98ef21ba237dc7630e3d1aae3b486aa8d0b1d9c34245498e92152237cc7470a91135e39884d68def1cbc26b46b58e66135a189c6fb06251a9e37c83128d1b1bdc18941278d6a049a04ec6a70139001634680048d0b1a1400246918d220012662c1d5198934662828c7c995f014c6574cb787ae32da641c5671905300628f8c00925b19144964bb383aa2eca099c1d9026517e632385f88ccf1914333466b8c8a19aa0f2c1d503c9079e0ea81e683db07540f645cf8c92173a0ffc1d703fd08160eb820483fb075c0fe4bd586862f5266ec5a519b9345e02f8c52982b0dc460a466d8c8a19b268ac46d09a1344e192831f05ed344623084a89a1f06140094d0d81b6004a685c3e117f134262c58c6d045109de162832c84e309c418c82769a0f0fcc1df4d05994a300c2684d0380b60f0a680c5a5077d33c60128cf099ff016c394c5a1077d1b5e2c486d70e52323235fc6bf06261cfc37d4cfd8b46178a67dc2ab02d91b7637f86dc8e27136c25446d78dae1c4c11483b305aa123c0d44cf98aba16ba67bc375061533d62cf85c50aad2fe60128c5517f233c24cbc513132d33ce03e8c6d98da16d235cc6890e29060e35c8182991f142c6474cf18abe3282677c2670535306e0338c1a88ff04b4278447b88fe11ea676c58b197933ae2cf8cb48463018c179823099d3005c0dd807899cf125c1d940a3814613c2672c55f19c716142d94ce181ee01da642c6a5190a16ca66fcc850d49337603284a70781336e283848699b3166c66bc05b077d33562cb85be8eab1da43aa4c4b85ba312c03e4cd38022039a37ac7790dea0c4a36dc4970db533462aa85e48db7165436d8ccf85b632ba666c02b011d332e2cd83f9077d332631482fa891b070404944898912136c24646b98d721bfc3964cc78c5212ba36dc6db0765331628481e6998715342f24cc189d213942544cbf8a8a32f616d82288e171c2c23987690e4e134265dc5c10ba51b6e36d8718884b109420c84f0997306540e44cb7808e164263bc3f10b7d164e04f810701c101f62c98c7680f701ec000807c996b17142f246618cc2179a659c6b30d8531be637870a9963006c6524caf8b2a08a22c8c591092a0eca656c74b0b6532ae1b9852d04011d4e3a986dc9933312c64c46db8e6a1b6a654c4e50851)) (q (ReplayFast.packedGroup 6 0x2f32749c3cb1d913a1e2c58ca69ceb0cdc73a4e85808a3a1273dc3d71d0d397e00f8e7a9aef15b46bb4d878b12361a5d7c3dd175d1c2e1f0870a9a630f846984c8f8012323a63fc60d18fd0e3e1b5838e9c9716146534e09851a3a4a6fbc4611c95372e28e8e5e9b2314846fb4d6d869a382238ec33b0e39328600a8dca88670fb4219420d804608320e9c5731b2101460288d6c83a30094650412783a2049a04ec1d30139196e290865a9bdf0d846f74ecd86863b32763c05b1d8d3b8608780e29b27009c6c94e2389f6388a658c3e3196131de02b8c769be314246f84edf8aea087a5fdc36b17f51cbe0ea872e858b0d240f4412b858a04aa6b3c03b1acd1d9e0338766991300ec6444cf586da24b467a866a9dbb0dac7304edb8a4e14f276cc38303d6027c0b04c7f854231fa32dc3670cb538161a184ff0d661db40ef8e0517a937be28c8dee9daf18342434ed5818a39326ecc1f51bb2040a002c09b003a00120bbc51b02ee07ca1c7c291071d3b4e29683730cd53b4626c84e31c2b183470a4ecf831a0dbc17a4ecd89fe0782765c03908f6386a679c50b03d5108e1b98cf2882f105c21184f09d93006c2af875b0b12157c646801b0e9a1d2c6088c5f073a12e47464db5803215843ad412b825636d2763c3f71d4933ee6088c3919f53b161ff8cd89d87015c09481c10351351e02c8d468bc716842f14ec185b6342275fc05d01cd1a8e6c081b90d461b4a126c56d049936062b68d808f0b1e143c5813d0f2d1e160a1813f0f093af6078807680f706ec03d4ebb8abe36fa75cc74d1b3730446cd4eb798be339a75ac5a10bc909ae019826a9d6711c44784eb18742120a173c2e70932241271ac0371c693abe01d8e349bc309946f04ead832a071a755c1c1011909ae2bd826b04393aa60168e349d4f167c2f24e3584ca38d2745c4811d150b862cd82e08d9b1b341084ea5822600a40484c7198e20842751c52103e93a8627f83430ca13a7e5e1837e9d3b1c0c1bd4da387d615846d1414599be329a002c00502893a6e2d08cb49d3310741394d1b836a125c6c14c07804e15b468d8c070735356e6ad8dae9d2f1674667468987e6370a1ccc2b9111504e6608868902720e6274ac26d0bb13a4e14487be9d2315bc2ec4e51806e39426d0c0471b413a3e01c8c929d1b011c1d94e8b859205ba2e2c5c518e53a262c385b49d0f011c742c1bf00f13a0e16e88929cf739ec6414e81813603b40594e7f8796323273ec3c50a893716023855b07b2371273dc6d305fa372a637c39b18de01da73cc35906fd1a3e24a868f0b2139de2d48067045d39d633c84f717c61942739c52b0c52067c2564e718c92172c2784e6f89f21c72736c199033a004a728c2c91ca1397e11a80d71cbd39ae1b7852b033e0802734c40b080a166c1e14e6789f2394a732c36f031a07f2731c52b031e07fa730c52b031e080272fc28b17970d942f08bca9cbb0dbc0cd81fc9cb711342888e5989f2394c72bcc0d0a65395627484e50959394e19f80af03c139462bf82209c9f1884294866a9c9b055c6624e37869a38da725c157090939260c981c89c8f14145ed4e45976a196a721c0c503cd390623481329c7f1a041c64e3d850e2fa2372c52106ce185c372467f8a0a19fc71c4e3b86ce148432e4e398a4a14f271bc15503c938d62bd821c9c0b04d47024e3381b22a6a2f9c12d0be611aa718c34507191b960c0865f177e07da141c6e5050538be031822a843715ec10d46e58d921b92716c3491bb538ae33e80969c530d241c64e27818a302a348c5250cf614f22a4c6910a9138961ad865a9c470cf4300864e8183115c281853a816f030405b80129c430a841674e1f882210bc70ec42b1c3715e41d64e1997ba194270bc48709d210ba70ac15d090d0b0619e82c10c9d384e37586c49c23149429d4e0f88ca04ca706c36d0cfa305a705c34309fe17443284e0982aa0b3a703c461095538162fd82ce9c07115c2a04e019a4210ba6ffc15d059d37f61b6867d071d37ee1b483889bf3149c5e946fd8c2e0a7c37e4df786ce196c6facbbf03e90eee2d283ba97eb178432e4bcd8a3e06041d88bcd03ed1c7609d81de85832fd416044438cba1c742214df388c2120a6f8c16307051ad635a87808dfb1bf432f4def8c2e196a6f4c5011bd2138c2414ded853e1bd26f5c5230a7937a6280853c9bcf15fc10d4de5806e08626f1c1730c220be26f0c575043530262828c089bbf14140f54ddd80ca0ef26edc3690719376635886c69b0701141eb859500f231ac1d94d1b8ada360a63bc1c1190d30ce0de8473004a30ca367c0d90f0d1a9e2ba840d805a0872172c3f91a350b862b98c76849b06e46c086cf00f509260138d95180e32920bec69f0d3a30e42f48c5f042232bc1d9824d04920b94170817d0d4e1a24206809c9baf0b646e34bc980ba2f226eacd8301ee31c26e9c12b0551334e02e8cd3035937462b080190d3e1a7461c85e90cde084c19c82351b91373e00c80f718e236ba6e6c52b0401372e03c803f00f537262c5804504520a7c1ae8dc785061b8c3534dc580ee0bf43a88c8c9b8701843944dc180be1da26dfc58b0b6936f62c58c5499a3154c6684dbb87d61512106c2b7041936962c08da49b731b3c1094cfb8ada33ea6dbc52b040536d62f882a89b6700dc2bf82c9043d) (q (ReplayFast.packedGroup 6 0x35f280cc3590701405e7d780f101ea295a58dcef906e633741004759862a1d62570cae104ae2c6a78bc02b1e2e024a80ac05b005a02427d7ca891f5e2c1a575c64505422baa809c04f1d8140460e08200a01f0a8c0a48132911b3824446500d9e260cb2800c27f04f62bf2446d0011119081619b82051ec1402e0628cf2a0130a2414687a6a00f14541ac90058a661b040fa50039d3e07d2800c28b0f693ffe27e8cb31dd53ff6007800702dd3ed63028fb49ff730840e54ff997da19427c6c29f1fdd37de2848df68d47006c3514dc780ba0692110cc89044215ec2144c6198d23e320a9c2351b8d0326064815303c90bbe1778c609e1300247844e13805a0232630c12f0beb17d4154422b86be384a0e1c22b1dfa018c0e141e78a16054c0f34bcf979e37ba5eec3370602388c5ee8c609fef18346ff4ff5832601540e44dd981a637627f9c3471bb53fc62958ca28917379c10d8c97191237942454037806e09b20f3c0cb03cd318e2d28c629a6f139469b4fef846a0ce434642b3867a194a12dc6df0d1a0acc12d4fed86923dfa781c3071e061c727e0ccdb09d23f925efcae11f822f7a5cfc3b1173d3f9628384311fca10ba008c011001e03827f5c3ab00793fa63108ca29fcf188c3ac4fe58742116a175c30305d537b61ae8dec9fc718bc65145f78bee11a41544fe197823f2a15fc29f057d3d5e1ad8f569fbf0fdc0474fdd9fa619727edc45b168d3f6630084fb027e0b027e6cbdf17aa04d47e64fd789fa2fbc7114fd386863f4a7eac3071f021c727e9c77b0f063f467e18ef09e7f0a5c79f4f5f86e23d7a7e7c59b0aad0ac618b82f8833f0dbc0cf425985620962335c67d0cd53f362fd8bc697770da433e862317753f0e1a18fc29d9f119423182a88efb0d8430b877d1bdd2eae732818d17563b3a7e5c3670a3d3f262bd8fc7805a087a7e2cfa509d230ba7e1c6b30eda2f7c15d8bd49f830af45ea4fbf8c12190a27ec33b09fa050c0ef4fbd86aa0dfa775c35f1dd53eee0c282a89f7316643184d6b807635aa709c1810a360bac70981f29f6f002c007808c9f6b18242ab4fb389ca10aa7d8c41f16253ebe0798a4e9f5b001c0b44fab8a420d9c0f94d29805234a2751c3671d45122e283843109d2122a7d4cf97005a0b2a7d3c4611f4b0e8460f4b778d062dda7d1c5770bb13d5e7ab865c9beb38ec1b385211be93e5e1658f9704393e8602a80de9f3f15ec2ec4f9d88c23ac62838eb08337066c0cb80129f370d7c28f4c458a0e31127ccc3731e5d3c2600380e09b5302946d44ec988d213c2647c33307011cbe6f8834d03aa142c6a8872f191e3c247644f6b86de3daa0b1c60d0a12058a6f1c52106ce2f043bb8de29f2f0b2c2bf82ce9ddb0a84776416382c62f1a7cac6c906250916122832c9f2700ac0b44f9186b60e027c7c35b0cea0e02112c227044a15227c6c05d03453e2e33e8f6c9f130db47c3c67d1c6108165ee8380833f14ac0cf82049f0b2ec43c0468b8d1601e207fc0af01fd2eae5d582f89f0713ac26f84849f031af41bf44438a3a110a7bfc36b07193df60718a808c0f0d0c5ef45f988ce187430385f89ef70a8417a4f7781563dda579c20100ba080a140caf315120a045864f7984fa2d4a5d5c5a700be08ba07fcecd175603fa7a5c51b06ce37bc0c08f4a8dd31ba435d4f7797623b327bac2a10c460bda7b9c05703512f661a18bd88ed3018c3b44f7186d60e22793c52d1e4d08ce02c82329edf0f142da4f6d8c463b4a7b5c629033e0be27b4c33706b619d41c087010eee2fd230ac6130c2a1a1c6564f678896040a7b2c355060a0dfa70bc5071c2d3d8e2838bc6985b14b41b98c2c9ec30cdc3274f5f8c5e1d627aec60d02ba0b427adc4db09552fd628e8bf49eb3015402e81c49eaf3bc43c14f5583260edc2574f53851e0e047a8c7011e9f2f0428f4f4d86b2147a7a5cbbf03e5378e32d8de303e53d2626d84e908613d1e38183809e8b2fbc7664bd98eda1acc1a584ff1c0a3b34328832517b10906324824106591a6634c81029a1f062c6874f4380aa024232cc5e10cb12f6605585d117b135b62fd8d6c820304043634f41830a383a79fc0e315113cf65e181f29e77072c0e3805701213ce61b181f49e6f1db43284f3389fe0d0c79981de9e6b034c1b18eee9e672fbc5ea4f319c6e3cbe101809f1dfd3cb6031822e9e5714b45e94f279e4e0cb2794c70715f53c9e10180a51dfd3c9635e83809e472f0c1c04f21978607d269bc4111dfd30b6616805f1a6d3c7e57d8f1d8e023c6e5e08c009987152c6614f19864a0c641664f178292004a098c201026206a22fcc2a50bf13c5616682cf006e0872789c2a300253c46305863e9dd3141c1d08ee909050a0e600836305053c3e1a084ff1dca2fbc3284f0d8d663b92785c15d1dc53c260a680128d331a643824245881e10441224f07806a102a019c0331af13c1603084069e071af418641ef830207ba780ce9f02e93bfe100820300ba0382681c40b1a06100a77ec0590455147e06a851f03e93bee7698ea70cd93be629683730eb13bde1468afa9db3142476c4ef58482363a779c35517c53bc6383837e9ddf146c0fa4eed86de0cb26b2c0331ac937c61a68df09dd7060428d81f29dd313a42144ee782ba1222772c4ff1ca53b8e1d084889d930d341c14bcd86be) (ReplayFast.packedGroup 6 0x16642cb84b3038627f421f896c8387070c4d1843f12d1070e10b896b12de070c4bd4217842e09fc4f44217887e282c52081c3893a2282099c323009601fc32486470aae15d410b89f917722232025c3c5005a024419484ef00961cd4752810d0151012e01683c5012606bc04883bf06520c6c19384eb0026048c4c687351d4a04342bd82ab1e2e04cc0c38fa904e6070c20e897113c225744b98a111316012c82c4971879225c44ef827b13e51cd61e2802d01260efc26f84eb0e6a35ac4f1ce151b49263627784df13191cd639a83db0792287a39aca11079e284a1dfc3c509de137c1df8a2b202a1cd44c6cea9022a04442174735878a0efc515802d00b6024c80a832909de1cd4763810d0152004c2bd8d7d1a3915ee194831b0432087c2bd82728e6b17044fb85c10b0240e47d785a107ce278a2e0d05713710efe1df90570c9213bc19584e709be0fb450a85811ad63ebc63189e514721d747578687146617042b18735146d1d7682b85811f5e41444f2468789de137c7578b91085d17061f69057077e285481c85a1146a139c26f864909de0cac2c08c6314723ebc4f28583078a36946b5841d1466170439a8687146d1cd61558db3131a281c0dd87348d0f11b415585eb0c061a1c3ae4a2b877e415c1e28949128635ac6d28a2b0aba18344a74a2ba0ae252482a83bf128640e42c19057129228ac3aa8d58945740e42d0894d1ace091c20e8cbb12950efe1f09057078a0f8c4a4805b077e415c1f18949078a016c01690151f5e087c4f2905b07b628aa82dc2ab012606bc19484ef021a044c4bb895f0152012c0098f170246263482cc4730009415e2ba8fce99bf151466f8da69f5f19243238fae85e7191c32285a705e618c269dcd3b196141561f38946a0a716cc66f8b8ca0a340e42d08a3504fa27e27e7c6490c8e3f3a827c0210735413667b82968eb7156c3ad504b80ba1b5a745c03b1d1541264f38b51008a0fb43b1504787b20114322874b0ea2317c17e83b3091e179c505843f12de017408786b90b2606bc650895a9f3f162c67c42658c9209922f1c6490c8a178a132c2651f3d369e1f28da69d6f3adc3a55045a08a250c1eb8a10a08b0f241f18944a0870f5450249f787c20f9c50949e393ee278c13e8a2ca0831894254503f87aa26d281ec3d507c2284281dc41d147913360de84cca073192432385810aad40de2388396a06b288c20e8a1e9f1f157c2ae8a1a9f0f114c6d2421184a2084273fc55f1cfd3c961ac85151581391606a844d200d1d7e38187338d661db40b88bd48ddf0dcc7c3466b86da19aa376c52706d60802120c34b04821792246c057005612322a3c2db06121bb42a385e90e65151e37786ed0ebe17a42a34e25871a16642df4de980aa023a670c01519c131d600c80769723098c6b34b8f836a125c2664b8d808a01da019c2630065054e1ae8152970f10042df4b858b2a31d22a3c6030a8e32f25b2c0271b292aee15e8aba96c73c945d445bd86b614647228f8e871b16f41c688ac96bf140c348438d871a18dc26084b7117222d452fc5031bd50e361c685730aea18d44588f5d14bd29a618287f894cf140c29e4a5f8ff240d426388b8871b226c2de88ad071a29a2325c11501210e3631a85730c6e16f42b7838d0b3222945338a5f11460c0432586791bd222e252fc38d114a18dc31a85bd0ade15cc2cc86290c4622ec33a8a5f0572192e5c38b9107920f8c3254a5f8ae615bc2ba8b5f16c62d941f182e514bd299e1c688a50ae618d4244861114ce0c0418388a30ff218a43118157116a22ec41b85190cea2f545f68e2494cf15cc31a8a6694d318d42b9838d114a22c43008a6911460c04533cb8507920f8c5334a698c5212dc45a4a678c6a16f42cc8b8b19ae299a325c64b14d2335c5c64a6188b62e3a52fca610c96297a7d6c4e909ba120a6f9cf7f012e34161a382949953148c703454d8a0e120a29cc4711a090e362b9856f0a9a153c2cc86371be60e3429c49a9801e3eb229cc53908ae0a545f4438d8a060d1c4d4838d06d232a24d4c5e5135137ce31a85bd0ae622b445c84c1097622c46f988b4a06b1fe445884bf0a02120c23088b4995337ac31845398a0632a429c4df38a0e37ca5b1cb6307922d7a7c0c009000e02247fd4f418c0e32cc0f941778e3a32cc0bb4dff854237fa3ccce6b0f3139ee27c87a09cdf0cec0ef41f786ce07da696c707061934a600c8e7a83df0d7c0f74c7f822234a25fac14b1e8124261b28bf4914f0d3463f438f868e0e3a37ec33b1cdd05f6029817c8daf014c36b46b980ba34b21b0c3610df9013602686b8914305cc4504813914e24242618812914f131c2608814913b0cd47c04863914e22747a58862a0670d043275031832a331a79bc3371e6d3e067c081e09afb05246be502f86b205da5dece051d9a0c945de502d84fe3a8a79cc0d31e71405e39c8532878301941e04faf8b52155a07ac5150d761acc5e0873903ea03d42994a45846212a22e7cfaf202e291407e8a908487090c2e7502b8a262b02814c3351581409e27484dd090d409666e81fea0470c7418a82cc82d301143b1412d825a05a2810c35b132d0296052832c9f2f002c15181511f2d3bb60eb8eeca03f0cd40f04f8f866e3e3a6bec4691af940762b983aca037145434d81f08187030c0094d7d8546)))) (q (q (ReplayFast.packedGroup 6 0x85c7c38da507f60fbc20f841d1ace0ca418d82730966160c6b582ab0c8a06fc321868306ea0c2c37986f105fa1d3c6508cf9194e225a259ca0512b6282400a84fb0c7d085e08990390b0635ac155804b08da1cd41fe83fb07de12cc4a08a07141a28142ae8047042e283c2cf85a7141627747cf827d0e9627c462f90470a3b339c4ce44fb8b06167c2d38a0b13ba392c8238d1b133912ce089873507de0fec1fe831b1ad60c9c167815102ba11b481c8583009612cc2cf85a7137213ec4a78945129a24f42ae8973087e24dc825893289f706fc3fc44b382261cd41fd8956826704cc089804b074222b224ec34317c63a820b4c3f31a3904ce0b4811320721604324864709ce191427584b1026631cc2d384a9117622d42f0846f944a125452043bf93ea12545004133822616040b484b1026616b481c83bf0b5618443128645116222ec45a84fb0a3a17841b2845f144a24bc32f84350d690efe27381130b0205a425884eb2072167c25481330b5a22c423783bf1b6618fa237c4e7022616040b484b109d612a409985ad09660c8c193846f08ea0bdc32086710c8a22d445188bb1bde2fb432643bf931615fc4ca42178bd6164463d8602826705a4089813307fe26e2099c1690b82044c81c8d6b0076012c19183271b4a04cc5108969140904ce099815d01260154454821682d30efc08990390b0218540b4849d128905a61df8113207205a42d489b482d318541df8113207205a43ae8a2113ea27842cb893882d318541df84b3022640e4025868704d605a44fa8a0513c201143b1827d1452167c51241698b5a044c81c858100961924277832b09ce137c63185a102d21a3c4f88a0b04fa2772347c5450ea20bf40df8ca08d0f044c81c8a2313f6279c2d0827d147518561df84b30226160432484ef0656139c26f8eaf1446252c50490571f5e318c8248a32877f111c0898687075e111c0899039077e16744b143bf8c2a19142f381130b02012c3248647086e28d41df88ac8c2b25ec4b384b30096011c699897d00ee005430a826b0d1d25f625980fd01f227ec135895892f716b425981132072012c2cf897b008e26244f389db04d603f44be8daa9313044c02390390b3e12cc4c689ad009603f44c48b8c931b16b4025897d04d62d443b18a089313012c699497d809600540b4497b822640e42cf804b127a254402987631281127649f8faf0b42127210bc439042d259e21b894c92af313c6b5416992be255c4b3816912b525e67c2890892c7102439a457f892a22d2259c44709ce137c29d81131ace12cc45c844d018e1ee2259c4df09de111c2e8842e8853162c07e90528227044c2238428822715fc08989631442044c259804b00da25de5028323064e25a62cc859d145225a44f04963a0ae26e42bfc11312c615fc50887798bc628622bfc963136e15fc3bc497580ae3aaa3bcc1130096137c27589750a8a1d34608872b131636cc51384830ef125d64ba85e3129925d61fb8cff137515fe2bf806b0b5a012c20388ac8aff258c2f1804b0c92191c4ba857f1b66155c4c8858317f125d669d8a3e92c7191439e493984fa289245bcd2f194922be1fb8115202922a632285e68227044c2144897947a09ac4b2477988e222c2347c4371475185621b89628227012c32386450d1e1624089857f1b663e0c30782ab1362157c7498c551a161d2c3a78987126a317c378802d19ce25f430a89950462260c0298d09170a0b542478bf313221cf62f088ba8c2b1624673897d00ae0ebc324864709ce19142758611092a1cf425488ab116e260c22a8c73011a26440d785dd0c2a0c22089c68f0b1224e41d7804b0c8e137c32284eb09063e3c4ba8a1b0b6a1d2c3a78c5f0de2339c4cf889708ea26240898407128625b465b8e8d0556287424784b9140622bc184854b0ef1225e50d84eb09be120c025831b064e22a420381131312225c50149758d1e3a4c27584df09061624025897508e211cc4a789930226315475b89a492eb13ac26f84831161225e16782bb112d1a3e49c89b88227015c016831b09be07047098c37022607aa072c49501ca1a3a4b9c1b71ac125c616a848f1d8525be0238017037201e2457c6490c8e191445785570b3e178450c496d9152180444a496b9f6e05b24b4c2f718b91cf6029873c928f19243228cfc84cb252c132893e927312cc39ac04b115915ee2f08922896715d43248647077d12764a6827d1279070e194831b03850efe2dd85568097012c1df89b507ae24e2214c4ef09be10ac135842884ff09fc4a283e9143d09fe1eb83cf128d04ce26f84eb1dad012e1df802d00963b7c6b58133207a28820e1c113022a09ca099c3bf009635ac0168edf02660f2c4dc4133a07a2852025c3bf009604cc02a86450bce070c50f8973087628920e1c6450bce070c4ba8217886e25e20e1c6450bce10fc21c8a2c82670efc1e28329063604cc04a8113022a26d40e183cb13623a646b341c3877e012c02a805902660f1404a8115136a192432381c313ca25ac2ba85570b2e10fc4f441c38c92191c0e1897712da15d42ab859704fa25e20e1c9b50c92191c4dc85750aae165c21f89ba8267012c02a8059077e04cc4b989e1038609ec4fa413387aa04cc0e1c04b00fe0f1418d832308b638fc14c413380960154273805700b20efc27581331372) (q (ReplayFast.packedGroup 6 0x158427384eb05b6013c6768d311d821b641ea8c3918ae18cc25689b11a3e34744c5446f891e37721dfc27f00962e441df89cb138e162c23782bd091a266c23ac75319d911be02589cb138e11bc4cd81b705b63262237c04b13ae0c9c18d82cd0b5a13bc27384df09d61234243898108ea23ac1ea863f19ba273a1dfc27f0b5a0efc24682bd0c7e337413f83bf00960c9c18d82cd11de012c193831b059a0ca426f84eb207a0f9c1ea802f143e289c5f1841d0382288c243898b083e11d44ae827511810efe13f83bf00b616b4680863e877f09fc81f89b5135e26ac36d899885f30f5417b427f938a26e431c827f13fa27244d742f7944e0ae4502427f9372271417c86390c6e012c193831b059a137c275827f0ae600bc17083ad090e123427384eb095212cc44c427f864e26e44e2827f05f218dc31c83bf00960c6c16684df09d6120c478832706460bdc025831b059a11bc2388a0d13d63a0c521446f864e0c8c17b8a0313be3a0c50e43bf89de137c2ce8c7f1d2e16fc2b9843085f326e44e2804b0636137c19384eb05f2250449d8e250c720b344a782b9073216742df857309063acc4a1439992a225041918327127a0bdc74142f99372271402589a71c4a0be42b982e119aa0e641eb89b4873313ac27384a911562aac23742f98c72012c193831b059a0efc4de82e78572226a13fc9b905ce271417c863900960ca418d84df09d609fc2b9856f090609bc1cc89ff12b224fc4f9847107c623aa1ccc4eb09be120c0258399077e223c4eb89cd07c625b21dfc4eb09be120c50683bf12d9223e4478251142e28f41f18248911f223c44582b907c6286a1ccc04b128224ec4b08399129d09fe323864919aa18dc7e7855711c2278c74889e3119e09fc20f894d1121233e32289770af6233a470ccd50c72012c32290450af6282c4ea8a3f049228621dfca0307c6250217cc04b06360c9c17c42e793722714025831b064e0b9c17cc63905990b9e4e289b9077e015c31c831b09be13ac1738573005e0eb417c848685cf015c31c82e709d6137c24189b1137a11c447583c9186a26d21dfc9c50c720b9c191831b0712139c26f864509d618dc25686830a76267424183bf11c2239425b88e2877f0b9447983bf00961924194831b08ae27c42b784211d2927c60258329063609bc704499d883e278c20e894d11850b9e1558639057a00ac18d863705ce015c17cc1c11926402c04742e78c720c8c19382f917f2012c17389c9134d0b9e27584e7095a0c9c19182f9133a27741738a0e93930ae44de4959809627c44e482b913fd0af602582bd1396275c15d8980857b319c15c82bd130d2536025894d1392256412b89fa97f316741194bf38096276415b899497c7015c0494bc3808a31d25dfcfef0e052e4602585610aba275a51dc3ed20a9274e07e8da092c3012c49d8251129525360258961129a274a4b0c251049e25824f1c04b06520c6c136842713c527f602589a692ab15940138251187d25361298954919f012c194831b04de13ac27384a913fa25342378a3b07ae233a5c6c5e1125528ee02589d504a228ea555c6450af5290601580570382023a51cc44d070903d61ac833509f2078435980f51e8d268e18389a2946f3bdc5e18fca946b0c9418c82ca818702e40614a33817e312a05ac0b502cd28b60058c9a945724245df8c00944311345604a158a663f8439b4a138eee2422508c331060e0dfa32fc3350cbd281e58b81b9154d14fe26f84e70a7d27e606889f894030da46c649f9a0020a02334c36d0cd127de226853288870d942f080d70885278e19489e293d3031c21549e78cee40824f2cff91c75278e025826e93b70cfc12981e0937704040fa49ad9662125c56449a3a05e2f0c73c499f89f20cd4792499189ee0cdc792498d86da19f471449898cf23d8239fc3731c9d0e2e27c873e85630dc431182b1071505de1b1817692fb0d8c6ec497b8c1a3b9a160c2c10eea0c3c7784283846a03641414969996613f24b3c50b018a07b24b1c3451c41257e1b98e6092b7142c72143cd879a29624abc3731dfd252604581ca92731af40ef4933866e3d92497c76d1c4522a61b88f74912f148c25447f78c1e190a3b1c52309551d761b58db68423159c108473589b20e0a379c52909e11ad621b8b528d1f2a9c0de8b168d0f1acc3b6860708ea2f5232fc35b06fd19362fd81351e6518560558f451d41180e0148f0680e703ac03945ab808616aa0bcc5e918be05e411445c1808e006463845ab803206cc03c459f84e2234227dc565209d12ce2598ac709322cea259c497092a2b42219c433154611c4555443388ea11cc595421788722a5a0e1c0c71acd04ce2b08d868227009c1ce404b826626dc089843307de070c10b81131ad6012c6d9903909ce13ac3069041116222d425c84b503961fda219c04b022610cc6b541c3822635ac6b384df09d60ff420e81c313c60252219c60d1b4909966998432842f044c6b5804b0c1a3e1a025c113207235ac1558d6700960ca418d82171b4a0ff41fd8455083e10741398265140e25244af81bf002a15fc4f28e850d421bc467b829884cb044c6b38217083e0ca418d841d04e60a1c6d283fb07fa091c81c804b096613ec132457f8b4e18fa27dc94f0aba160c67c863f0e9a167c3aa8cbb129912ce02581132072) (ReplayFast.packedGroup 6 0x8a44b88b84934b33643988057011e07044d18b1e8e631cc459d48ab895e12cc455473195a22c7c39883290db1268e3498aac9343016c1f98090933b06ec556499b8b1239fc685874b155a317c4ba8ce715a1266602e8061096526560dd81b5155a00c45684993871a3efa4c7c35b0a263f721c5c3350e021c0c5e086b3174e06c40ef425f889a0e2a025c04b04bd262e19889a293130d147bf42b18cfa0ac24c3c04519c125d6015897483ef14840fb49858aea3f1a4c1c5d51de926061fb8cfe82632bcc0984139804a04e21b0c51906c1228611188a0803f007c6ea497f8a5a2c6a4bdc3331ea525de1b6867d1c9d25b67978e4c82030a2c08049659eba359c4bd49619e6e1c0a4aec5e116a90a064fc8281152a09f454340ef866a0d6428a899f070203bc7904959866a2d8a1c5c28b01ae0e2a33bc35b0cee40aa080c94701a60402311c6230c79255e22b893a92a7149c060494d8d661bf22c8c4f71299094e1298a7704a229e2187c591061e3f6244ec4f713110dee144837a86ff145427c837f113a1c0438280ab17821bfc0fa853301a2111c08d49518a2619724a7c4f704092536382894b8dfe28e2372c5e101b21b924a3c5151e7125163bd890888b31164648494387ba2ff24a0c6811c0524fe2938a66927b12cc5c6493b8a06380249bcaf116420adc49b49398d661db47e18bde926f0ae47994935832a3322498c68d1d3924be19d8fd4924314a47f448e588a61502471c2b718ae06f462448e1836e2922129c25704a62b7a175c29f05d5233e22487d6918311343c848999d3e07ca44ac359051a3c8c79c45178a2e112c1d8844491273c6c35d488f89ee28e2445c34d20151de63418b108ea714b44ab46ed8cf223ea2bcc67b0af11b0627a862d9f961b0451c42bd857a388a159c3490a0a377c15983828c5718b4315855685671bb40188bfa84b7096c15946cd866e38641c046b7866a24e432f44878d661db47e64483890e3a3c24146678bc2265a324cf290f05191e1468f688bc7284c38045bf8cea28da2c8c331060e0dfc49787028b0f2f045d3457f8a52199a2bec6b30eda181c5f0864e8af3141471c426980320114366822884bf097c134832c8ab3229433a88ba8a3b375c65744c98a4a179a237c0890106004a1d9c02107390e6600d83df008a31ba018c09f00622f22193c3e31b390c0e101831503d50be645c82f78cf2229217ac0411d790bce03083bc81e72d1454b80f314b90b362168c8915cd0b2e3118640800b181c0028ecc84ff148c6884275830e064406142498b1601142b08019049208a413a8079060635546df42758ac23212124c58b0ac231b2118cdd11785083e0868f428227016c68340b581fa36b2031c2751856044c107827504fe16b4025864909de191c27384df09d6018c4e78589016a169c2ab8559191a1d2c62f8ce70462266a05ac4eb09de012c27384df139e02d432486470c8a12a4490863f0afa31cc2f089d4816b012c2478495092e2764179899a80c7044c107804b06360c9c0318d1f0596225413f856104ea083c32386490226018c2be85570b0616d43a786cb0e96317c3a68c3900960c9c18d8d1f0596183c23684eb09ce169c25485fb0c8a02d41248591092a000449084c90cde13dc81982bd94261daa124ca05056e262a05acbf3141d018e13f8275022616b4324864700c615e42bf855680c709fc2b08275041e16b40318a09144628f42c48c8d05721d343a58c3918be18fc1098ce7000226841d9848f05e5018e025832706360b3413f856104ea044c107824905ee0af42c48c8d00721d343a587511872317c17e8c8319ce26bc15c8d2912ca26944a780630252070400980b5011d0926025832706360b3410788ee8227083c13a827f138a0be44fe89b1022628142c485611d26323468589410e9a1d2c4c3830918be1472089c5610492044c1cc8e93144e0ca417a43998ac22514646874d065330446c94113822626d217ac74d1d1218cc51441138d2609242b086470b1235dc64682ab0e9a1d2c6088c5f0226339c2368399132618cc194860f18fe15dc17a439986122662194d04f12a50c2609481c1005633ea17ccc2b04e90bd64c78985132a161c4aa420f84ea09fc17a827f04ea0c242fd804b0aba0fb41ea83e71856274417c8945143e10745118947144a161435b874d1872320c107895d04a231fc4fa43098612410c50683e11f5e15f4501430987aa0f9c1f0832906120e642378faf206a40f2237c57d0aee285a1ccca2f2076286a194c3e107aa0ca47d787790afa178c51f43298c92191c81e8a27144a15f4639430987aa012c2c28c2b207a289c4e88d1f13161adc61e8c5685eb30ac81e427584fe012c194831b064e0c244568a3b073211bc17a83ed1276253c1f089431a3e107420f82cb126a252c4988275056e095c445446f87da25021ccc3ed12790bd60258327063617ec166832307da24ec15c83d50732251466e82f5126e0b6c44943bf86023ef2184c27f138a19141df89fd0ac216fc2468633061227b44ee89830b0e315c0de8d0b0da230e46b889df0d961d341ba802f0afa16d434183ad07aa14bc23689e108de132a184c9af0b7e12344fe897f0b16158462b81bd056e342c3688c390de21d341848dbf05ba0f9c3198a31143a107435b8b508b7f26ac4fe89af1332))) (q (ReplayFast.packedGroup 6 0x2d605a8a5c81fb2d1407e8daa816b01a45a683d900d22d34556802300f7099457f402380d22d34556807b16a2156c05a8b530b0a008c59d83d9008e16cc3a882fd19d1008e0348b4d016a2d4c2c2807b16a2156c04e8a97155a16a411881230b662d143a882fd004502d603d8b5100d22d3404e8a97155a168c58f81b9028a2cec1188123016905161ec8589028a25ba091c3ef05a501ee0348b4d00f60bf43a8841d1b762d1203dc069169a2ab40bc802387d603f403d401f813a2a5c0348b4d155a008c091821116a2007c3a68c391b5e109c53e401f94ba2d3400f82071675007e00f8aff169a16a411881d30b5232d2108ca5d003e2bfc5a68023042230e43a68207167616a41188d490b0a093a118c3c505a5081e1ec8db08247007c57f8b4d040e30e43a6823102462cea118c05f1ae9074e6718b52824715842c485b0813b2ab409180170139048e0e9809d94ba027402c8e77024608ba0e9c069169a2ab40dd81d282472cec2d1812283a708c41e281d316760fbc05ac0b51689074e07881d2846309ec57f80f118562cec0e9cdc508722d440bcc41d1689027613d8afe80d3027454b857300d2297476283ff19aa074a034c09d00d205e2039ca970082107c53e80730d3e30e4641823082f32a5c2b9817907f6335417081d396a610fc59d4179952e2d1421c824a80d3027454b806915a2019459d8109821215cc1fd8cd5024710fc5a94069955a06ec04e806b02e60714035812300d2166c1f887f303a605e2091ca970b3a019c0e98b3b021310e45a2409d955a027402a806100be297459d8aff002e26641eb812318d62e1204ec9c3138204245778c411676314c57f803b155a094c52e801703760f5c04e8b0f006635e476f8a7d048e098412e81230d3e1a7435086ab18be1b2c5c284b304aa2d1407c80b30132039c0fc900c84ab043c1fd845b1b4a14bc68a41239d0a2c7a04ec10915de094c52e8c5315fe2ab40dd8017008a26fc4e18d1b1b060f5c568848f0926124403c869d0bd232bc16a8cd303f207ec04e8b45083610540e58130813b011403c869d0bd232bc16a8cd303f607e413c828701a2111c21a81cb03521ae409181210d1602ac20c809d026213cc26b425380760ffc7a18ec516760ffc2b9897119aa2d4a084caad0212345c57f424f9b822d4a084c01f161e042452e825316760fc43b28d8b168a2c7c1f4824e84a7007c587810914ba014c5a2841f14fa06ec1eb8e5f046310745a84053803e2c3c0848a5d00a60f4c0748107178610dc53e869f16a630e46018c8316a1083600f8b0f0212297400c805d00c22b4468d8b3a80a7007c5878053169a042452e83e900a62d3400f8b0f0212297458f81bf0032011403c869f187236545ab820d155a347c1f88b3b01c2027c118420d80a62d3400f8b0f163e042452e8019008a06fc03c86a10de21a7c61c82b7041a091c826424f803e2c3c0848a5d003201140df80790d3a317c2478b850497310459d4231886e29f45a98e5f18062d42084c0550216354a029c05314fa04246c28a5c8213014c53e801f161e041c2138b510ac203444df801907d63a1c3a6874b187217a4337821304aa092c6e4843716760184384405381a2007c4df805314ba01141f580f91b4608c2029c58b0ac201540848b3b07a2014c58f86db1aba2b4455681290dad014e59d83d1163e162c36d8d5d00a50426017801f161e042c02a858b0ac20fcc0478b1f07ce35748098053955a0704568401f80a62cec00f8a5d02122cb413d8a970d123de20bec02f134104260be8109168905f613d8a97003e29740298b3b02fa2d4c6e183c507f235bc5a6417d84f62a5c00f8a5d00a62cec2c7817d180e29f401481051a9a2d341fc89a482fb014c59d801f14ba016c1e283dd186a2d32084c27b152e009c00f8a5d00a62cec6c58981169a2d4c084866f18721d341f08ce4821309441278b51084229f200fc17d165a0f8c1298b4d02fa2cb42b68019008a014c59d801f14fa042454b8d8b168a03f41cc410981e20422129c17d165a014c59d858b07ca255413e8b511d362d4a0bec01900a62cec0be8b4d0ac209f413d8b53152e370c1e283ef08522d12103cdaf042229f42138b5082fb014c59d83f11346014c59d8dc31ef105e61f48b44821315b4084821116a210841cc8b4482131b4c17e83e305e9014e029810907ae2972084c0530212269c0bc410980a604240bcc3cf1689042602983c504f62a5c13e8b5301c6179c22d867b1da5014e0bc8287040e014c52e859f168a10040848b2d083a107c5a8827104a62342084c05314ba0ebc39886d9163d014e0bc805302fa2d140848a7d003e159c13e8b5118062d4a0bec01902f210dc07e8b531786165c34f8c39042232d45a8410984fa09ec5a98a970bce042404f80e301c20174655417980a62d342b089af02fa297400c8429003e05e45a2417d969a26bc2ca859f168a356c0be49af87aa2d320becb4d07aa05e653e85610b2a014c4df89ab14ba00644d7827b152e042404f80e100ba2b440bc817d00f126be2b08cac935736144d1459f8b2a10e454b859f169a356c4d5459f88722a5c2cf89ab9b0a29f22cfc43716a60a1c10380ab180e093c59683ff1806167a4d3c10d134709ec54b4971886e10fc5a2810d152d1b664d182298b2a014c18486d90e2a) (q (ReplayFast.packedGroup 6 0x3a1201dc01707c62cb2019c3290d3d006600b8b2d00322ab46bd8a5d00662bbc68b8a9700822c7c1f186a2806700ec6bd8a5d00662c3c0788d17152d00ce01d8d7b14ba345c0198a9701d629f201dc043007635ec52e8017165a006455680250b3a345c54b8041008e1a7c3508c390d962c7c6c08aef00da0f141fa8b3b08e62e3c21f8ad10ed22d4a023c017165a0f8c03a40439a2e35ec0218047003200ec08f81cb0f11011e00c8aad002e2cb46bd8a5d168a0f7c0218b1f049a2bbc01d80251a2e00cc54b8a7d0082026c03a869f0d5604e405840439a2e03ca01dcd7b14ba00644ce401f8b722d4a00cc0191af6297200cc019168a005c596806b00360f7c6c48ad1008600ec5778c531b662c7c02f8b57036603cc2b4801f00e900ee6c48ad100322d1458f8017165a15b41ef801b0b56007e6a5869e803300642ce803b07ea007a01dc019091e1d9c2ce801f9e5a12ca00cc0191cee2cea00ccd7b14ba2c7c2ce83af1a2e314c796822d152e2b4472e81b3039212bc06c87ee802f006452e803b169a005c6bd8afe802f007c00b803b169a006452e83ff091a12cc2578ad111422c7a01dc03b003e2cec0238aef00a61c643a88561078a3232029c04715de006452e803b07fa2d141e2801f1676162400b8ce708722b4454b8975021604145878d5b14f9011e00b80471b662d5a023c03b078a007c59d8589008e2b4467387190ea233e2023c01914ba00ec1fe8b45003e2cec02b804715fe08bc2d186b4808f006452e803b002e04a40e0804716ae157402b83c5003e1b5c59d404789021b5200fc01914ba3b141f9801e8033011c5a6805315a2006459d80651881006600b8047169a00645778b1f138200e40298ad11b122bfc0228129037e04d44df89c307ae01a454b805d00622f2453e8099014e0054650868b1b061a7c34e848f09221aac2f48caf05aa0b6416b81ad024e07ec23d8da507f62d1407c80b101660cfc11a831280d3011c0848b4c80a72c7c0df806b02e6072402984af09661fd2029c017008e2d3400c8aef00d605cc0e48b1f037e15cc01c83f11882366468f83ad001e2bfc5ab846d0a8e0aac64480cf02cd00660238b4d00a62cec1f88d9915fe365c56881b50032083461a4019803201a40398b4480d3005c0238b4d00a62cec6cc8aff008a0fc468f8b5700320fa403c869f1872365458f405380a62bfc00b8047169a2c7c0348b571a3e0fec5a28d17042d014e00b8047169a0f5c00c8573007227044e18d1b0b2a2b440298b45083e0fec20e841514fa0eb45a8847b0ace095c72f82690b8206bc16a80e901d62a5c0fd8c6080a700640238b4d1a362b4421c8a9700ba014a034c56b003234a415c8db8808f011c57f8069168a03840238aff1cee2cec03d89d3161d01a601d83c5002e107c20e8a7d16a201a45778e5f035e06d403b8ad080d3011c0348afe80ef04a401c83a1083e106c3a38c36808f00ec1e28017163e011c1248b0f15de02d403b8a7d04c639445ab855d20262b44018841f078a01ac0798d9c816b162c01d83c5002e1a7417e85e90ea233b467c8ad116ae04a472880cf1d1501de00a83c51d09011e01d83c5163e005c03b8a7d008e2bfc2c58249130e2bbc17e8db30169011e01d83c51cee2cec0238dcf01c301a4577407780760f1400b80771cee038203bcb1f15fe09245778db316ae1574809827b15a200c454b406980f62c3c73b8b3b008e162401d83c5002e27044e18581163e01a45a980e114fa005407b8dc500ee2d4417e85c50ea233e45ab8e510be217bc20b804b0cca179a070c06b007616b420f8408816b1d4467c8b5680d3162401d83c5002e06fc628874b0ea2317c17e8ce7087e32845688069152d01ee73b8b3b00f62c7a04ec43f152d01ee00b81bf1b6a2bbc2c08d651c6a29f45a880150eb501a60188a7c809b06fc58f403b8b5a007e00b8d1f0c7d005e0348b4d002e297400f8b3b07da2ab473b807a803f2ab400b8a5d00d22d341f68b1f1a6625ba00bc01f15de00ec59d8069169a162400b8aad1aba2c7a01dc01f15de2ab40348b4d002e2c7c6ae85830225008e6158afe802f00bc00b8b0f00d22d341e283d507ce2cec5a2805b0c95007e00b8b0f00d22d3400f83d507ce2cec4578b44803f005c587801f167622bc1f98022803f005c5878ea916a21604017821f055608741238069169a2ab400f8b45163e16242ad89bf037a16bc3a6874b0e9e1d542f486f10ba632ec21c85c316a62a5c6e08aff195e0c2c16b83370a39008e00b8b0f1d5200bc2c0821f1aca3694283842f0c1a409a00fc069169a16242c08017161e359453e802f155a0ff408a820f01222a5c02b804d15a1005e0118017003e2bbc2c0803b013a2a5c03480b507fa2d1459d8aad043e0aac10e80cf169a0f5402a80fd011a06bc58f85450e9e1bc4185837706f218fc2fd87b9106e03ec27f8bd517de0782052c0e103f2029207ec08b163e06f43fc40b580d2007c577858100763694627821e8047005c00f8aef0b02027454b8069169a2ab44e089c30d120fcc2588b5300462d141f38d1d08da123c58f81bd18863142011c58109620fcc02a803b021a10540478d1d038e1294230847919b5005e04e8a9700d22d345568a5d002e008c05a8b3b07da2bfc07e812304fa16845a940fd94ba2bfc02280fd1699) (ReplayFast.packedGroup 6 0x98e22385fb0ba2385a130c173124109763068f9c84af18344b1406f878601bc030842284ab189430e855684a7063c490420d86d614ac106875c849f11547e2424d92c22842125c60d1e1509261c9849e846318ac75a857e819702ec0658012845f0e8422a8fad085504fe09f84a8845b19e419b84f705822272114c72308ed087e2378e490025059e4ad80c50a16079c0a38166842f05546be8e371466064c03f81c48423112429940a38a56118428481d503fe080c1818e6d0646028a107ce6d1fe108360188200804706742d08fb50822008a103c6ff111d059e0f5831503f207f4181818b02ce343a0fcc0dd1a1906e60ab81e903ce06e20e9cf4f0e6d074614783591ea2323a0dcce4d062e02ec5fa8d0f00260c547ac81fc832f343c655407783660dbc28481fd0406065c2728a3300ee05e20d9c0dd1cb906a609e8d3882f30584662416789ca01da09ec0dd0279051671d843b1d4504fe69c8dc312fd04f606d816112b504e6610801307561212034c45703ce01a2093c4990cb5048e03184f0822b1694169411382160722088c74509561894169410d85423daa04cc3a1013217ec7748fad0ba2185461741098bf6194407ec5d11dd103e619b8e7881ef141429d40f38cea12642de40f18a06309a075c5fb1f3903862238540816b0d6c11a8333126102c620a847f1899029603a84d30885027638e86e905d502662838f3317aa04d43b98f771a4501ee19b8ef31ec101e68118f7a80ef28cc64f80a8808319e4020407586ca1134333407380e601d43f28143103501d609d813f10a501ce4208809027a23aa036c5770b8e155a034c5030a76139476a80c51c3a255a02fc5e10505014e3108ef8809b11540904045a046404416840438cf22642020c515112900ee229854280673ed4011c50902c22f1a00fc7611489006e17882ed0659006609280490d09005e00c8b4d002e2cb41f08019002e007c011840b003e006c00b8019080e008a00dc01b161e005c596801f14ba00645a680330b06162c57f8b1f00ce06fc3b083c31cd63b8454b804119bd00ce00f8a5d00662a5c030803b008629f40268ca08087006c2c98b0e8077005c5968019197e2d32019c019169a005c596855f190a007c52e8019169a005c5968041009a369a012c7350401006e0128aff003e297400b8b2d003600cc3a882fd05ea2a5c02f803b01d203dc3848a7c807700cc00b8b2d003e29743a882fd064e2c7a019c0190a8a2d32012c017165a00645a6855f1b7e007c52e8017165a00645a680450ea20bf413d8da7130e2a5c4ca8a7c803f00645a68017165a009457f8dbd00762d1400c8b4d004a2bfc2c5801f161e005c59680331356008453e403b803e2c3c012804315fd009602c80250b0608ba012c017165a00645a6802517fd00ce00b8b2d00322d342af874d18220e74236874b18be008c1fb8b3b116e07446738b57155a2b440e0830902521b545774025802e2cb400c8b4d0abe009c57785b30e9a30440128aad1b6640dc5ab401f802e2cb400c8b4d0abe00cc5a2801f0b66250c5d7874d004a009c53e8c11155a2bbc13183971ca211c45ab401f80322d342c58585003e2bfa019c02300322d3400b8b2d022a0fdc4cd8b3a8047005c596803314ba006c00c8b4d1d72005c5968019169a157c64685b5167600645a6858b004500ce00c8b4d00662cec2c48017165a22ac2468d0b155900ce011803b16a200645a68017165a157c0198aef1d522c3c0218b450b16108453e802117f9010e00c8b4d0b16005c5968baf135629f201dc017165a00645a6858b0abe16cc3a68c1109f629f46c289ab152e2c3c06b81110f6d00ce00c8b4d00761d34019403b802e2cb401380191b362d32019c0171d762cb200cc053155a010c577803b0066297400c8aff002e2cb458f806907f22cec36d822915a101a600c8aff163e014c556803b00662974246889f15a1014e0218aef0076005c5968693163d010e0198a5d19962cec353803b00322bfc00b8b2d00862ab46d9805316ae123c257856908e22e1402b812912ea1c5405b8c1100ed010e021859716a600cc52e8ccb167600b403680690802083c04e406d8086165c5a9803314ba332c59d803b002e2cb4239801915fe16546b18ad1163e015c09a86a7130a0d2c0168b57059e15a415182a11e2630cc2478073035a10fc04880db152d010e0368043006629746658b3b0d4e00ec00c8aff002e2cb458f8073091e12bc5c287150e2e30443658075155a36cc094897516ae02dc2b4847100ef0ecc53e407588e61332039cb1f008600cc52e8401168a006457f8ccb167616543538985069600ec00b8b2d00a62ab40128473037a25cc568806916ae1224167853905460a840d4808b089a1f62034cb1f037a2d1400b8b2d08e6009401d84d10a6218e45ac4053963e006457f803314ba332c59d85950d4e26141a5803b002e2cb44e18db316ae11c44b98ad11d8631dc6898eec808700cc52e8401168a332c59d8055042d00ee0198a5d002e2cb41e283c919b22cea019cb1f0076006457f8017165a006c01980530e2100ce0198aef002e2cb400d8cb116ae01a42b28b5100860b2469f8aac80d3005c1cd8b2c80a71a94742404780ba0294630404380322bfc6f08c031ef22c3a019c017165a00ec019801915fe005c596803b0036))))) (q (q (q (ReplayFast.packedGroup 6 0x1112246c4470acd0b0e27682c288cf1ccc361444589ee10a443443218bda1fda161c4eb0bee0cb2137c2e1111108c644984fc819b0fb41f08a6c8037006c06680ef8cf21f52066c01b019a011e33c8046819b006c33885290c42393c18a831f06420334230850709ae12a41378230819b1884297801b0ce21cfc0678679089a03bc22d82c3019a0e92161c91104aa239c4b4884e84df182431d856f0aea0a6413740ef803619c439f855a808f19cc48c401b81de1f5400d804684ab251c43e415186860b0a023c0ef008e1f52039c0d90acd011e297807301de011c22284f70bce260c12a81510769095612a8253898624420a8c25302a1111639f83b581c6035c54c43a592220c96261881685871ccc3bd425580ea2062023c04701de1f52023c52f00e61a0c2ca80ef0036011c06683a504a903364af8d7d1eaa038c06642558a5e0b0c00dc073027e006a023c44d0a5e01cc192868309ee14a432285950bf203bc02380e304aa05cc06b901b10f6130c3f540478a5e01cc34185290c8a1654023432581de0c941d2c44f12150c9629782c38d061694077857e842b100c017840881df03bc3dc40cd8696134410a80cd02b228d414c826c84ab147472a84af095a16741db83b509a213ec06683a51e91011e1a581d71cd634e41b98cab1df2011c7978299064a0d2c13682730586300c31f42538b2a0954305838d0c8505463a28467031e12bc341863d0c82182c2cd848c81db118425480651945006e039860d08c20d2c29784911f3a336c0b280ed00c605442ca86830a522484254806518f2004c61481db003622a209fc52b03ae18342308f9d19b6141c2a6816500c611ec26b84d281db01cc306852f1f3a11347ed40a586b60d5443c407380e603b42d880cf014a1e82076c0cf014a03b43d08fd70fb103b63e380a580e602942a2858109f228e439c86b31cde04d47d340a58a8a03b406780a50a22113409f84f914721cdc39c8bc10e361acc27e85af0b5603547cd8913203623e4294817304a504fe288844d109a20bc27a80d50c5a28e42b3901b10a21cdc1af81730a521c6c1298848814b033c07685450a2211342c084f914721cdc39c871b0d6613f437e8815088a029409f4581819e03b4427454581da239a129c62f04a63d7a076c073019e226c2a2858109f203b451c87390e821acc3838ba909fa1bf41df81351f4e1fb475688748b633e743268fa68b0313dc722882a8a8b13dc44d8a390e821c1c1df8e6b1145111669c80d1031e188477c8253895e176c1d7844480e7033c0398e7b04a61f443e1879b0892144429987390d6613f43e9833b0a0e121a129c073119e033c03982531cf603648034253819e01cc3e385b11cf6144429987390e821acc3838ba90dfa0efc09a82530f0e3ab43d44253877e1acc27e854508c239cc3c682531f86197c3e745458b021f2c0c78545198d16c673d87970f2a144429987410e0e0efc3cc45af90f621c427e882e80e7113403945ab8c5a21ea039c0730a5e169622d855b81c6156a269c4111cda3fc431284d2827f244c47484fd10a104460c7852b022101ce226852f08b614ac039813f168d15fe4af881280e71134297845b019e01cc3418b4680e739ac4af857f02d62a9c03984c1098e20822cfc7390e821c1c20b43e58d862f04380841687b30f643ed413f88c21a0c310813e87b31e8c7eb87c8879b0f641f283cb07990f9659983e514a90f665918b2707b2294a2cec1d91d91165631086828b271fc42c2c4c31105134626880bd002516063c2879f0f1e04ec3e2457f889e23bc48d8c9d12160c3c40e4577869e0e0a2b3c5152009156e06b8a908a9316ec31f4547a062151661589348a73111c29945318f26130c3ed451d89b635fa17fc2a105fd13ee2eb85d50aad134626880128857116c2158ecb085d0b3e31982ce89af39c44c144d388c23ed412a83a90a99134663c8cf0877f0cc41df448183261202266c05b1fbd12c649484c11245074e28a81d30a65129619b867689270c7c5798c78892311842838e14891b155c2f389828903062400944798ce6222223bc3b7080911960c48147038d0af615e87e0888731e4196443f8ce61f8221dc673105110d615e88208853145434d894682db003c003816c884f00ac4b5441d889e247a20cc4530742101212cc4f91c89082e36f833106ae08d412c8fee841308241058548807f00fc345414f88ca053a20bc3371f8639e2012c185028e00920f0c33b03c1048e281853508a6048a1f8c05703590fbe01781ca87d718f4712864287bf17447a443d38d023b6a1d9c3151e5d0e661d2842c81930d3c0644397888e10ba1c9cbed1c450de63598bbc86ef32cc733433f8ba23f92194c63905a10c9e2f28ef88647174c3ab86f8862701c47b3430b97820a8a184c6b3037a181a17ecbad1d990bd620185a51a050bc639c87411f8634b2176cc0d111d0bae33c891485c3113405242d9860a3c02084c1090c9d03ee27b8a1481eb19e4077c5911ded010619b804081db03d407780ed01f6401a16bc67d1fd90b4e1ad833312120a245db40fd8bf603f2160c2891e3d0ade1a2827d8542381413e42a389fe1aec3b589db1d41053e0a78fa484fb1b0c3bd865b1f5618440b98a0084f31a046ed4269874a39a2132c50701860eac691406f8b4a01ba107c62b041d) (q (ReplayFast.packedGroup 6 0x11e03d8165008e05641b58bb905223b744b288b5096a22c22d9cedd11690566297868302b1067e6f788fa82b305640cf8563922a0c5e25a8910808f011c45d87b906d638c433882e0808f01ec0238918850b2444113c24b1215011e023856282cb01ec0b28227050a0c5c2d987e70b66218414285b306d60d141c482910bc224243bf86e30c360d141b58389050e0d943ae80d1191620d22d9ce27050b222c427422782ca01ec1138671131201ec0b28047044f089c142856385c21f52142c919044f0d1411388290fce08343c888b51be2033c6e584b51001089e1a28227050a37c410688b505c212e43ec4285844e0b843d04227868a08f4430820d8a1634ac10681ea82cb05943388989008d059603d8165044d088e111828482cb05943fc437182122072122c4ef048905960b2891912121dec26184bd06132444342891482cb179c0b285e112122c74184877a82cb16cc1b8834506d60e241488f970c1a1d740b281f8844f158c21f85630876097c11385d28ac7158c3f083650bc21e4427c84bd0986265c45a87d904ba233a2b1c2e110520b8412f822711b90c8e2b18322841f0eac1d4820e80f701ec44d462b908a12d4421426581ba036c5fa8c2104ca07e2312c4c311e11796296864503ae1184622840f0c42014c2f285a1095118661b9852d0c49067e4b2834b033d0d56224901680f701ec1aa852d06e61864312cd3919562bcc06d81490c56343a30dc4bd10bd186630c823d0ff118663fc805303ae191429686210b02130c45845fd88aa02621ccc45501ba07e406183988b03311412e80ed0aab1ca4660446b85a620f21aac375008e0d5445d4371897a24aa1aac3750a5e1a0c2fe41598c4a0564312818f010a0712193c76d02110b8e65581851a72257c296864503ae142c0dc8753014f029c278846b0aa6155430d832680f701ec3dc42a5896a1f620cfc60d1fee37fc321863d054a3ee203dc07b0b4a0d5c07ac28d089a1d2203dc0f50f8e03d419b835700f60dd4077888d070213dc10285fb1aa21e842888ac10b02233c78587d8821b18347b1407b80f60cdc33c84f7033e202c3c8810d051a3bdc1ab88b50e921c0c223844f0eda207425a81091041067e03d819f05c61f1a0cfc3570cf20a3477b87010eee1b8425e8677116a1694086819f0a56230c47b80d106e2176c64542e3821a08f625e88b480f701ec07a879080f701ec4514227897a169203dc375097a22d42d28297111a1a2432a8c2d0c4219e44998355060a39d427b807b0ac612f4381833713de2d9c5ba822705c617ac346823d0c311a261ba84bd0b4a223414b8679060a14bc5bb46858a0e121a33bc679121104e62838138886309d430e80c2859b325c218421b95ce086c166466f996a152c5fb425b867a1db412d4665874230bc207842d1f4608ba089ce65031a044a051c13d014506b60058007035917c60878d388217042c69c40cd8cca03342f8466587b60f9c1f48a6e80bb01746238ebe8cbf2a740da8a468c9b29d41ea8a708c9701940d2463b99a2330c307462f810e0204009462b810a072a312ce631afa07e2304c339046a182230ec2a70296383a30ac4610905182e22a8ee88863322410d8430856b0ad47f741118222398a304c5e106c117fe1ad8bce8bfb179c4ae437186e23f9a174c07f00250aee0b981c8829305240ac8012844b0d0c14f81370bfa0aec2ff868d05d208f411245f9867a0d0c3f145f7813e039a2fac23505122f2a2bac575102d15f61a1857c83370d5c180829f177e066a05ac28906020a7c05a45f197320f8c53a437b8816166c2024125856619fc1bd4005824a00122f7c35b1fa638ec19b841707021b0c81645ed8cea205a1bdc7f1145620a218bc6711311066e199835706f502fe339886080ef06cc03b80db1db205e40b08317017e28cc0cd8e0e8baf06dc58e42a38e020a8c64742d986b20b622eac6710e7e0e422e9c67311b90e2e19a85d3071639e435d81b70b0d174e5d48335071606f473c45c782e63d022e2c1cd0d7e394a2e1c6c3180117061b28f8c8b7b0d1c1488dfa8b77178422489968b731784444445d88ba1bda2dac8290b67130c49441238ce2048a117c507045d16be33c894e871713e41c5430f860e0c3a209c28d082516ae22688ce8723011c1c840a586b202922d2c01b1169168e1a18938890f0d0c243459586b22262072c3c901c916061a1875e85ff0f8445b42418afe1ce20d0c30706623d5a0afc1d506e218bc2948f5f05422bac0af814d048231e42d181a105fd01ce1b180728aff0d2c1bc45758512200a2b7c3570512323a181c5e11231028e284852b014602fc18144a589ee1292209c28b1199090e20982428ab70cf445e43798eda382c1bc401b80361ee2221c5f50885151615c8aba89f7191437944ab89b6136425544ed9e92153211fc46109ae12b404740a9847e02a226bc02f00561212256c05700b6381a1dac4c310b501d633989228037006c4bb84d300ea12b41da44d38ce622ea256c01b06d601d460b44459b2e12a203ac44500ea038a1c3cea1106101d600d836b17d6111400d807500aa038c7848edd011904fe0a8865c80eb006c1c384450ce2033c4bb80e31e1214ac76e820109ee04fc0d58074827f324c09f8c36835706ac52381bd14a101d603a87fa888b006c3ae8671089a) (ReplayFast.packedGroup 6 0x57e0af85c7054e396c46b42b79cb62362153c5c7016a1f620cdca390fa9057614f835d0b8902d629882a702ba02d448880471e560734480819b11ad0a9e42d815d816a05741bb804709fa1acc3818f2b12be12d42da891482bb02d44af859281fb36a466882a906a20cb205ac0b506de0a9a05ac5c702be0adc0e68047016a057407e891282bb011c0ae85c906020b4a2e4ce61063a063c73184f90d6e04d472081f9038905760e688d90336240a05ac047039a02d4489815d119502d60e685c9124e23fc05a88d48b9324a42e482d385a623122e4cdef176a0efa2e3c0471fae057a0fcc08503f116d61df856f118d161e18085fe82a73cac3e58d3901a219f404b866d050e176c0a9453191620dde76e8345896a22d215bc8b1008e3b7415b42a79cca06340e48bab010a0a9c0fc42b78a220adc1b284b5171a0e4c32e42b7896a24aa0afc85b10c224243bd876d1c46011a07ec0fd12890576487860911f103f646585c111f1001600282ab027e011c0af896501e7123c2d340058556057c6a884f70556057c09f815d01e612d4002896510b50016155813f096a057c1a18965035e001448840f39f1205741558363027e143c15b84bb096a0d141a085c705123c9407986cd040a111c42e80fd10b10d16155813f096a12ec1b1850f02be06bc1a181f317aa17ec00282ab02be28ac4898f0b121900162b786bd00090ade0ae82ab027e14c425d84b5068a0aac0af82a11fee04fc1bb885b0556057c1a282a11fee0d8c09f850f056e097c48e43778fb20ddc42d4531855604fc25a84bb02ba057c4b283630a1e0aac0af853106ee246c12f87d882bb0aac09f815f097616d40ae860d1dc623421bbc3771e6907ce3b5877317822ec40f9400589ee0d6428a82a3000a161a0f9c1f3000b2f0400245c39dc616aa2dac4b511ad169e44184b5110d164e25a885e8b0318b446e454f8c5a2182163c0a50701074e22681d284ef0b1c13b453190ba3d2c42544fb889222b2248c455185d10fe3b082330b4e12ba210cc691b8d0de6155815e84fb11343dc4217823e108408b420f88c2075c28384fb081e083a0afc37902be10ec7c4821684af153c2a5863082bf011c09f821706f23e2412b815f1c4e0d143f8882904fa1f9a0afc43f02be1fc43f384bb0bfa207c7a5880c887f37c40afc4b502bd095e7c487f1087e0da415084910d7612d44108257114e04d430387e6887f1fc4287843f178213dc39b88c10a6512465e08de31e6a1e4a23cc0d70d9d057e0af87ec887f3bac4a3878c885317242ec4379897a04fa079c357051215bc0798f3c842f04fc02384bd04ba205c10b87f10fce09643c884b5064b12ec184c82105f317f440e429d896a208212ec679102d085e25a8df11041058e775881082bf203c7a5882282a30604408413f916a017e07c805f00eb19c4718836d09a5017e07c805f027e01d44bb8491042e0c940b880bf9456218203ac0f9027e017c6a88977092213dc03a8171064901d63d08073889a10a202fc0f9027e017c03989770876131c05f825d00e902fe33985b480e7389c4bb84f71456300443086c30b6a118417c405f81f2011c4bb801b00e610fc2e985151e721b0c3598e6700be37c405f407392ee14bc071815f02a209742d5845b00e62a440698e7a80bf0a2c02f85b482bf058c0a8c4f702a228ac2984151885223042618324827f03e40238309027e085c248897708f216e4444836512a220c40a88882827f3544248801b12ee11e42dc851102be0de414e87b10f2a0d9409f446b92921154045804d023e119e01881c8861303e4023846712ee11e471383091061119e4bb84790036119c1bc829d0f5d119e0b1859286f31e9c170886e853b14442268e5905c220ca0b8cc010686119a0afc7ad05c2221207cc2f701f1043633c887c81f322d4023829d10d203e4086834b1e3a2bec143883706f2170a086c337021a124478e856f107a235c60086c30d661db40b8889c821b0d5c342810d0b0204d40af8959071615d20afc46b10c103e6023829d10d2058c1a68677042e259c3428163069a28ac60085b51782057c38088a314d203e2342cf1f051215d426188d68cef14541ab801b1c1203640fa8bc10e022bea192ca2b12510c2627c87f10986220c23085070b0215f44a28888853b21f414e884f18020d0c27c86c30d661db418481710c9d0a7643e816312220a7410b8324853b058c48884f506c614540e7801b0faa233479c823506821b0c261868d0eda205c14e8d6d0c9d186e51589188c33052416845c7945621422c0c5290c42097423080ed095230d4627449388922202221c87d051221b21efc44d0f5d0d3e199889485f3141c2be404d8116013212fc949011604d42e381c883bf10f437b404989ee18b2002c1f5009200140ef41e5911a0a5c3bc4047808e226a064c4bd101500960eb80c9069e00945e98af31f32124c22181e5065a3be46688dd283d312f43ee407ba0662f5441c4047808e0f7c30c80470dde097c03d804707be1f541a5861b03d2257c45a850f0a5e0be4226884f09f21604299461b92be158a2c0cbd90e71097e02386ef07be011c03d852d06e63cc442787d504be23321efc04700f63e2440b8f8907be12f448a43df9f12094c296864503ae014c310858082cb3b3475080ab07bd056600b84951609))) (q (ReplayFast.packedGroup 6 0x13d41ec87a1028a13f212ac005016a21cc7eb8830840f01ec05a84c1040e039c4c684f504aa220431684b084ab13043eb420781ce02d403d84c1096a1f5c103897711021b04258420790aa107443f85151cb1081623381ca83e30a7c451407b81ce389c03d41e5856a220203dc8b100f63f5c41b407b81ce02d4002887300f614544bb884711ee23c41b384c104be23ba03dc005016a039c439862b068213dc28a81af03ca19f41b1825f07d617ec03d81f3096a23ca0f2c8f10a2a130425a88ed11ea0d9c12f40fb8a2a03ea0c5c2070ee5039e0c581e501ce223c3ea41e5816a062c0f28737178209520f2c18b01ce1f520c5c18b111e07920c5c1e5031602d439b8bc11e9a21b20f2c18b01ce1efa0c5c1f103a2062c0ea82050c8a0aec2948621057e248423080ed0312079215fc1f106b2039c00287c70fb2180444685ae857707c40c580e7116a12d43ec8157111a0d6402185af0bf6170a104c2bf0c260822102c0e70a5e0b0c3f041f1816a062c07387af051e0f7c0ea81f1040a129444486450a52220c6fb8921188a0eac2088480840b02d407387af051e0f7c45a83570e9107c600280b501ce1ebc27a88731c46252c3b94119883e1212073c18b1daa039c27b80b50a22402c18c895b028e079c0628005122221f44738e230ed61dcc5e086ff0a661304223890b0232022c06882bb03e1045e260891081cf062c8058319065e256c0a381e7018a3b5428580b5040a14541ac84f7022e03440fa85671782111c3808381050e0134090807f1c3e039a08bccf10232004c223807f15820a1c08b4205816a062c76a84f70886001444188730c020d5c102411999e20ba408c42ef816a21b212cc4491106093c440418d86ce13e40e689970a66159c39b8739087a11742be41458d761acc0a29016831706340c582ef109e062e0c6818b0602001412c87c71fae1f6412c851509f2167c29984470132233a180c0b510da0b8e72d87ae83170b8c0c542ef919a396c3ea42e3907a07443d042a9853e3e54775424584062432110c3650b7506361548221031a213c16084f9122a186c122820312150b0625d85fd12150aa605a887d0443063411082a9058228ac46e84f905c6236c122820311a10b8e25d85fd11a10b061608220856b28ac49142a9858220f2122c08b08aa0e84202864508c214a47d38245076e052c13ec1db03c9091604583a108aa3e9c20283b71841088605a8005088621cc436883106ae0cc40e684f90702256438182b50409080e1b180d90892159a0c6c18d04062442093cbc10eee049c7d54203831a213c00282019fae239a0ecc3e51801063644882c1016a0014439818b110613f435987030ade21b20c5c0b5106105165e08777028905be0b781d908fd059e1d384891bce00f205ac18b031a02d40b3852f03ae1914296837315e632ac0c281e508c613a433e866b132633d47978fe4831b02d40b3818b0a5a0dcc4b6818c83f73d2460f418d83160634002835102ce32ac1b9864503ae0bbc793418d82ce062c05a80050a5e3be41a883730c8a075c3378cd103f6063421180111e560aa20c6c18d1f7507ee19682451a8a3f920f2c50709e2104409c418b831616cc0f241b9853e0c043be418b816a06e40c541e389d20cfa095cecf0256307a0c5c42909f2143c0b3818b0bf609f43928bd4831710a4023816703ca0dac05a84f9031608040e384e3026a15341d085ab03f5062e023816703ca0dac69b852f016a0b8c21484f9091e062c68782031ee20c6c0f183a11dc604d40e08e69088e07ee2988e6e83c70cec27c850703ae0014297845b0b560884573853103c607ec04f842b0a8a2d0a101c1670529078e10184e319b6153409a83a903c602ac1bb453189f2143c72b41e582ce14bc0f2442982ce1e844308dcb10790dde7f2842919e10b8e004800702b60eac7c08ffb08b600a469241eb82b60eac24441b3995634e406d8d0f010a0dcc2968af31ff5059e0b38cab1a72036c687808506e614b45798ffb0169059e00280b5036607ac132890502ce02d402381eb04ca24ac1b28b8d12a21dec46d85c1039a217a132c2e308aa09920f5c377016a011c19e81670a6207ac05a8005036612ec2fe88fc83d702d40b38047067a0ddc29881cd09ee37bc3bd876d0b822f5432885fb0ba2182c0f5453189ee24243bd876d0ca2193c2e885fb0c1610c625d885686ef001405a81b3120e02d4023837711ba0d7414f81cd067a13dc11a86f50ed62f5432885fb0ba2182c25d892286ef059c43041b38a0e2f4c73281b3031a139406d84310c3a0b340098c21010a3faa132ce611cc60c7413242e388c204420f5c4bb11a1054e1988586816b02d40f5815285a72f7445141eb82ce0b8a0a9c1eb05c2054a0f5c1eb1251054e0f581530fb10b0e2f3888d052e1a0c2f08b8083d7054c05a850b068a398c7308011062a07ac0afcff50195054e0b380b582be001405a850f058622d205ac0b502be0b4c023837702a614c4465883b0cfa13e45908fc30e7227da0a9c7bd0f3e1f4c19c81cd1e561f2c14f815286ef057c002837705870b0c69c4377808e0cc416980b5116a143c1bb87bd107613e42dac3570b270a345104531816a0b4c1bbc7d906df396c42d42d3868a057c69c800505873b741b9862100a60d443a28da91e560b0a153c0051185) (q (ReplayFast.packedGroup 6 0x1fe2037c4d305ee19c40378077106e19c41b6809705220a1c7188869113613e44488363039a08d460082830d86176c3598fef04b624b47668607055a174426c84e5059a2b82037ced30cda34e4655806f19d606141cc84fa80df0db4718848f071e011c769866d1a7232ac0d9806f012e33ac06d8107021e061431d8197085a086c1cc80390a8a2e7c45640f98cf2233206ec679109d01be0378ed280ef01dc71384bd04b901de33c8e271daa0c5a036c4bd007f011c01b803f00da06a414e406d80da00fc1b9852d0c8a123c01b8817096a20842838f8b0262103c33e8efa80db13dc28780370fce3f5c036882108920be201fc0f9096a402c18a80cf1c4e143c247803701ba07f40b9882100ee00fa07cc0370fce12d401b832481bb034409e8801102a17d441140b381b2400a04dc037102d01b629983570321012601b87f0807f209440b88290372228a01ec379008e1fa201bc07b02720064148834707120c7418f8353018e09b413980370a2a00f47e4803f088e047406881f51c0a1b0a01fc07b00320a441a38e2b071200f42de8efd027200dc1a984f90ace179c4fc403d827200dc03d801905220d1c1c4831f018e09cc1a984f9042e0484068848c806f01ec00c8291068e0e2418f80c704e617441a98e2b1ee204e4750876b0eee16e44a88888803b08044884019803a006401b813902e2244200ec07b018e044401b8019027213e451582450096006409c82c11229006601b835902720cd428a84f9009203a400c8049027200dc03d801d088e031c1ac8515007a01b4045803f023603440fa86c31f861a1c2bf88f0807b00dc024813900f6007422380c7007a01b627c8203028e3004477805f8afe1b0a00ec51509f2017a00cc28712b20e04380870317821acc5d381f5203e026c00e80190165017e803899f0a661cdc39c8bc10d662e9c80f8ba901360074740801980321aa201ec08b00d900de01b8287007a21f409c851100be04e427c8357205100f603d80c7006e075c02382ab01f2044c0a28d391956257c1b985f10216036c06e8d0f007a09a408b41458a5e179c341830316a90446045845500db0e841178491085a0dec302806c81f300dc03d80470556075c06380f91a7232ac1b98f2b0216036c0ad803d02720a1c1ab8959028622c207cc139006e011c19d828706ae25641c081430e021ddc0268139006e0a1c03d835712b204d42978683018e09941278110809b24244944037806e013443e851100f604e407c805f8926051409c88730bfa017c2d341459fae17f444140f989f214cc07c824110e503e61ab84f9016f0644299404d80f6075c0238d3919560dcc79582ab01b603740c28d0f016e021407c803d009a045e08b890a81f302140908447008e04e427c835703220e1201bc03710fa00dc288807b018e04e427c83570b7222244f3865d0ef61acc0a28ba9031a03e409a84b504b105162dc8145111100de03d80c70272077429780470556013403180370d0604462f38b550af612ec5c640378222398c01b846903f100de0888e611cc614ac132816709b613a42348315063e03740b780b7006d064619d87391fa21d020c6c04710e5059e0c781c482b7343c75f4147866a0d8c28a8c0101b21b0c7e19002827320dc095c0cf00f502fe05f8830809719142948461124206240c9827d027100f60ad83ab03d600f40fd812b0095051633a898e80bf123c02f413f86920832024c2470091039e0d7837881770aac09f40b1883602c201fc33506fd005600a803e816b0a24105407b80f605140c88167016a06440a380bb028a13e40738049000a14bc45f8a39089a1ce47e1867d14c102d605a8147028a13e403d8049032206340b3c3a109f228e428387390d661db40b34191817601243df418d8c5a234a0a3c07b028a13e428384bb116a144410884870e7103ee05581e2817701ec05a8515028a13e402480050bfa230c46880bb06a902d605a804910d902ee28386b30eda15f40a385a2809302ec02484f900f603ec28a814b0a661ce4359876d0a0e0e840b3c1650af9052e2238098809302ec0a580e700f61454162804910c219f422684f70a661ce40e9876d06be40cc45185fb0c45012605d8049029701ec073814b058a1e820a5c07b01f6022c4a481c9029611541d08665080a019406141479912059207dc0fb01ce051c03d800512ee19f42458167097622b20b3c93711e503ee073807b058a051c4bb80fa828f02ec03d8145115a145445d8507089206320a2c0e700f60b1441b40fb8862217a05dc0e700f60b1405a80bb05c620c205dc0e7028a01ec05a8005028e022c07d82c50cfa02ec4a48b2115e204d415c8f331055051e0a280e7016a25dc43284bb10cd0516073807b058a02d441885fd016a2204073807b058a20c427c8221111103ee10c8c971bca059a05dc5fd105901ee03d88d7017613d403d80e701f626340a285810f7d051607d8e2701cd03ee03d82a71fae20f205dc2ef00f701ec12a814501ce081c4c68349125203ec28581e7181602ec22783831236051c10f846f019622d40e48f4b0322240212ac145016a220a103c14506de01ee0a2807b0fb105160738145040e12d445a846503ce302c05d821e828b039c12f81451cb609540a284f50a9d0516073814504bf25dc1a24145800a01ec12a87c70a2a) (ReplayFast.packedGroup 6 0x39ac07e40238046006400a803f09f20e2c25e8f030b4a402201fc0190046006c00a803f0b4a20c428a8101021d00fe00a898b1061008e03a8019002a13dc01286fd0d661ce40cd40198032008c29681d70c8a0054025803f00863f5c41088250c42014c4908c450b6206742aa404b80960064011837303ae006c15580750c8a00546558d39008601dc14682f1013222d42d280531cd6066407e4099802a3f5c27c850f097614cc40e84470132208203bc0190f21010e00c80428097006403a88168033012c03b801500ea0064056801506ae064444740ad802a01ec2d284b509f2143c3ec8357016e026e00a814b0b5501de00a8075003201ec2d284f70662143c00d85b50f41012e03a8025067a13dc00a80190a5e012c3ea8507111e1ce4359876d0afa078407d86508097005400c807b062e1692012c0750036213a011c015004a00dc3f884f7002a0094011851500963f5c2cf85330892005401b83088097005401b804380361f9a012c023002a13dc01285a500f61e44722804a804b008c02180250fe1010e28784f70662005402183df0a661ce4359876d0c9e19442fd85d100ee39bc0f08135015602b203bc01b1061010e27b80151c8a143c00a84b509ee010c2cf85330b56052c3ec404380361e82012c0410f21008e03a8015013601d443e80730fa9006e00a801b018a00dc07682ab09ee008c01281a91956256c64083570072284412687050ba2144437f8539085900960768023003600940218511060e13dc00a833106ae284438286ff0a6602cc0644043897a008a012c023098603b401288830046130c076801b0a1603144928621060e13dc19880150a2a0d6473c8595049a1c140b985d10dfe39541cb8532804b00544c580f28047006c00a80370ff1006e067801b0a5a03b40ea86450086008c18384c3004a12f403b4025802a03bc0894023803614b40ea8645015e142401288b50c421184622892100a639c401184a8804b02bc00d8025019e03b406e80430662005427b8ef706ae1c0c3a484bb0eda111c1b840af8036009402180151042062c71140438036009429680ed03aa19143c8830709861f640218077916a11846228411015d010e00d802500ed006e00d80ed002a033c02187af00960c1c08881138b220c32088c28f10d9010e00a807b01da145408080dd1182010a080c331060e262c2ca82611169006e080801b01da043c2c2804a821f13dc00a835903a6005403d87d9061e1e42080c8b501da12d406780f3002a01ec4c5882081db0404088810f0067188429481d50c8a118462284a9081e1044076803302c216843ac8966821f01d40808253021d04460808075122a01d400a80370221043e00a809a804b0dcc29682ab0c8a0054012807a820307543228101021e14a43108461188a03b4208816102f2109460f410f80ea22d40878111897a205a087c101021b0054612807a820301d4080801b002a01ec1d2410180ea158a07cc015025503be3ec828f11ad03763c8828f1005036e451885f0a523f8a064c0c5088e124c2488411110e3e9c1d0814f0c5e11dc0b040af83ae14a43228c45041e3eb460f81350bf608b203ac07512ee08f203ace0d00e902b600a80370a5e3f04079407389ee0054039407580ea0b5c03a8047002a01ec00285f910061f9c0568791007e25dc41240ad839a08d473386bb1bda19f47b6881080eb19f44bb801500f6001402580c9046a02b41a088251c5a01d440540ad802a01ec002880b002a01ec3f3804b019202b42ed80ae8193005403d8802815f30041858282815b25dc334847d0c22005403d87e70676012c412816300ea1b0c18882351f8608ac3ff407586c60324451404b802a01ec3f84015809601d400a80470219012e025844d01b5012e33c804b015a0de403a80ef015e0d34067850b02aa03e40f680ab020102be02580ad06f201d406e80af01f2169403a84b509760a12057c04b00ea03bc057810080eb01d4056c0151135027644986fc802b134c00a82f680ef12f43c840158ce200540258df2802b263403b804b0b4a027403b83471bfa20dc434804b01b6169406b844d035e0a1c17e80ad09f20a1c287897d128e1b0c25d86b31cde04dc00a410b8d863c34401407792ee22d406d84f7067a042c0878877106201dc436410f8222043c46488d71ffe20f2088c1cf067a13dc287894706c61b0c36286b30eda1bac08788c9107a06040648f4103c208ec25d8135028202ac11288d10ca60e842e881fa821f251c3618363039e07c47f7410b8ce211f402582cb0b2e0a541588f2d1775041e02b81a481b7012c3dc40c9839e0aa203bc23502b901be1b58dcc8097134c025897700de22d2025c06f009602ec03b404b8cf214bc03782eb0baa043428a83910ce2393c18a8c150dda1884294804b04ba05d426186c312221acc49080ed0dfa30a44b380dc809719c4297839100de0bac72783150baa04340258911201608c406e409781ce239a03bc67911cd01be03b806f097a10ea03bc2f700de01dc3388ff3097a19c423e85db1f161fc4401823505060d8c60080d9050e1b1c5dd86e3044501de03b806f06f2032203bc09700de01dc04ec83709f21fe40bb8868812f0bdc1b6864500de01dc24786710a5a3b4c3368cab1df618440b985cb026213cc04b84bd1021025e1ae8837013a)))) (q (q (ReplayFast.packedGroup 6 0xce7e187030bdd009628189e8803332e41fb90308023033c01288cd00320044012803310f9004600d8011116900ce00d88b50082006429180f10a8e142c29e86710af200940e788e7067224641b388a3053e035448886011c461dac3b88bc10eee1bd437381f70cb638ec11b823902fe05ec16f858d0411006600c8025803622d401180250023398c7308011062a057c6ef4025803622d40118505154200cc29180f10a8e033c29e83370ce215e4021811110e60094163403388c200ca021c0230af2006c45a852301e2151c05280cf0a0a14f433880431ea2230c1df88a28087008c2bc801b116a148c0788547014a141429e867112f501060ab8e4d08ca071c0c980ca807f0e4c32d403d8902004c10f84af03920ee466b40378c0208a2019c50502ae0464726401d89aa092200dc0231c8e007400d82b3069238fc1b4803310e61b9446f401b80461414723801d0066006c76d80cf0ce21f1c6e588c28037033c01b80330046391c00e801b0cea16fc6e5886a806f008c723801d0f8d00ce01185791c8e23dc00ec0230a0a00741598df9091e00cc067803d007e3b6c338888d006e055c4948153120100fe01e80cf003a008c28282b31bf23b6c338888d05a500f600e8023056600f401b8157122100f6011801d0566149c25b80f1121500de28285270ede0ecc1c14033995606141b98d390c8a141429381d51e5e3bfc72680a6803b007443440258e061db47118882803b0cf400e8023004a15e401e8033003a008c6128375052e22340ab876f01560cf4012857906b2073c54f83810e021c0c09380b50f8100ce19e801d0066008c012c3590a360dd4069828d004a02ac5d98f3e806700740198037007b19d43f0403780660af43ec4033800a15e43ef402581a6225414689bb0ce2038200ec023003a009416288830d02239425b8880804b21f400ec01d0046073c0698363004a0d2433f86811bb6033c451829f03de1b0c7f786e511b9009601185790036246200ec7af039e008c19e87d5069219fc3408ddb019e1f842f0801d046a0d843e64023800a22e200ec6e50f75006e067888d052e195407185e70bc22a6c06b87ab0caa179c2f08e328033001448b401581aa1f2a002c01500320b8400e80190036011c00a8023000a0124289801512121dec3c0876d0dfe13dc00a8533098e111c42b833d02110016002801d0036011c00a83b50dfa1aec3bb84c30099008e00d8023003a04fc71381e8804700142f38019002a14bc341895c803b006400a82e10036011c19e84f7002a006400e8023004a144c48487e70ef61e04359876d0dfe0784737864f0ca214cc055813504c5009601180190036011c00a84348047007400c83650036011c00a80371cf6009419e80230136199a012c015006e005403d82a50b49008e73d8365002a17844848221132e1dec021879c803b006400a82e10046389c00e40238032005400e8037019e005448488170aea192200ec0f90f21006600d8047002a0074261833d003203a401184bd0b4a22d4012803305da1bf2019c4f7000a0054447883f0e721cec06b828b0eda1ac4189864f01d62162012c005002a0adc42e402380360074011813f0479008e00c801b008e0cf427b80050046246200cc033004a005400d8047003a130c00281af055624a42838019007a04ec79985fb007e1854037403f800a24aa00cc01b002a01b400c4033804a006c023801d09ee0054002803306ae24bc4304025804a001400e801b097a0064051892a804b0074261803e803b007400d804709ee0094155801500f600dc2d2850f0082141c01e809b0a661ce4359876d0b4615f46b581648083005401b807b0b4a12d401fc00512510096012810d0039009600d8047000a005407c8823096a388c4138775027e1c1c40c856f019e2012011c51106ae00542c9401b8046005400d803706f221cc020803f004a0d940118005002a16e44a8877b129a20c2024c9790df9010600d8015006e0de4011804110e5010e2238326808300fc01285130046005400d80411c4e21f2020c5e1034100fe00d8023002a0122012c023000a2222011c0151456005400d803706f20094011809d000a23da012c025007b00144304025802a28ac00d8e27002a00dc1bc8005004a00ce0028918804b008c47b801506c6145419883070165008e00a8037003b0014414401b800a005400d826f0f5e006e0398015145600663f08005803200540238005006e0de44398015000a00dc1bc8019003600741c58847097a23cc0198624803b005401b880a800b0064023800501ce21cc00280e70039001600c801b06ae011c00a8005007a01ec2d280f50f5d001600d80410032006c002801d06f2169425a84bb0fb2092c3eb401d8036006402087c6800b145400a800500f61ff41a7878a8037006403a8015003600dc1bc88e68037006403a80970036123c00c8075102e239c25d82270ac5006e00c8075002a02ec2d2807b100d006600d80230032005427c8357125d006e00c80230276005425e81af00360aac03a8f330bf60074283891508c2120c490401d802a0072011c0250046005400c801b0986216c2f2806d10bd009600d8831003600941988019060e0054261885b0a2a262c16c859502e6036a011c01b00ea006401183731a72075c1558645002212f445a85a500a6) (q (ReplayFast.packedGroup 6 0x1a4011422b9276008a114c27f0045089e2648022844b239401142239f0e008a110cdeb0045087e6fc802284372fa4011421997e2008a10bcd19004508466078022841f31f4011420d8a86008a105cc19004508262808022840f149401142058a4e008a101c67b0045080629e802283fb14dc01141fb8a6a008a0fcc505004503060608022822304445988147164904460a78111164507de0fb8b3102822cca0fbc14f02aa2cfa0fac897004507ce348802283e3308c7b741ef8c6612ca0f6c58b1edd048e01184ef065613ac27384df024614f206fc02300c619c429f40438086037a0f5cac5092e2c520f4c05b1a79079e24c8ad683cb1ed43d2898b0f6502de20380b683c706fc0ef41e18832008a03cc2d118ee01e201ad01d01fa00bc01a41798012001c014817883bf29240db80dc837f01ac0df80dc82bf057c0a7811114d500d601a81208073105401c847b2039077622b802283b304ac68e41c581fa04820d9c1b3006e055c59141a785ba005a0c8c027073d06360c68a6d02ae2e4a0c6c037028e29c20c5cccb162905860328c870355036606c8aa481fb03f405241539abe1a9c086840c82a3055452a414b838a296208dc105023505160c585370322063205dc0bb02962c9c0a28b32829705840a98b2281772cc4592814b167d00760ba801d102e02ec32387b882172f547508ee5064502ee07c801d017605d200ec0230d0205d4011801d0fce06a43f88e030f7205440858fca82a3140c07d8deb116a07641a385e701c611e46ed81a7152a3df40a885b883b320a405dc5ed0175074e20a847a82eb03ec414417182ea058c0b841cf821e2c120e6c499092a2a0a01fc03f113507160b18a52837322ec4518f4b10d106ce52a814714a506c60148f3a8037006c45a41a5821e2cc20d1c1a3034906a649f8022834b0a3445241a39c7a008a0d0c18100720fba008c0110045067636e872c8307060c025419b8df60122019c033004503c60788022831b063459341999a3a0bcc08f40dd81ba2942070c0e10199065e6b38d3504d6304a0c9c343068220f203bc077095d03d607a8ace830306045998147164d06460b18141164906360888b3e83172cbc0b18b4e830b03543dc418182aa058c591417f892e2a020bdca8f028e2a320bbc499159502b629185410a7a0fdc7ad409b815a026a0bacb7b028e2df20b8c15516f1014e0298aca80970f140254049878a01220b3c3c5073905961e2839a806f0f8c01b416387c200da0b0c3dd006d057e1f4803682bb12fc01b415b896e00da0abc3d7006d05561ea803682a70f4401b414f879e00da0a5c3cb006d051e1e48036828b0f1c01b414387da00da0a0c3e7006d04fe2c584748137115c04d40db87ba036a012c37500490046074801080df15cc037413d8a0a1dbc0158746827728b4649411187b600da064c111019104de65184610889029614980a5053104a62628036824b150401140d388a6008a062c50304e23e1c21740998252068c3148c8680e7148c069407180e200da00ec0730a0a026409b8543088e114c01b80c50fe2148406a81250ce237ac45a8617076206045e6801d03dd031660480c50f7104e62258036826f19fc414409981322042098c517006d04ae2818aa0824f140c0114067804616a403385230785046e01881aa8233015c7b98c310349045e1de8ddd039226a2088c1bf0221044e1028120819b03342058036822306dc526410f876200da07fc28b01fd043612b8f10816b102405a8036816f0f3401bc0b7006d042652f8022816f008c2a1850308ae2d7c1e9857b0bce038c05b8a9482031a040114037806e242a07ec941004500de01b80fb96be008a01bc9230c8e1ee432a8375006e19540f280f992a6008a023c047004503d624b8b3881e72a8401140af815e008a076c53b004503ae291802281cf2be401140e1811a025402d840281bb06d4562403f90d222ec01f88b081b731642db804881b306f458a40d38e2614f2065c0cb15b206d453140cb836e06fc525405588e60152064cadb036a299205dca2b0fe102de06c8880816b02d41f483e7079e29ca05ac64d07da0f5c5cd40a5814a008a059c5d7159902be26d8d72815b386c4ab40a588ae150433d867112a60a4414380a5114902ae0558aed0ad22b8a055c56d0ad62caa053c65f037606c452440a59e3e2bec2f18888814721f448a89190dca23ea04ec4dd1a41026e2818fb3018102661a48278812f149c22c407b86b23c8c77740778a3a0fdc5504075820a0812039c2b3004501be1ff8c6480db06f4002405587c230143954053892e2cca002c0050e15013600284ca809700142674049800a1142023c5230181010e02a8f04808319d44884037921619d449140118a0a2f6c00840338a4603c2012c00511722d7c45d8025106e22d4019835b039a0ccc1238675006e254c22189090ef61e0c3b68fef0e0e2f54157837c806f254c43940338a320d6c0e684ff0cea0a8c5e087771f563a8c32d8e3b0936077a012c8b5106e22ec22b85410ce2254c01288c303b221b2012c50308ae14ec27285410ce2254c063802512ae0e542e88041008600cc441838709fe050c22f8036808728ac4394041818e255c2e884570a0614ec1ad850d0a8219c44a981af08da0104434803386b600cc24e4041866a21cc27f81f31d41) (ReplayFast.packedGroup 6 0xbec02185d9030e1342009c447024e083c0448083091e006c0928671041a039c04e80af00ae07040c3803d183e004c10582310806028405e8bd704d63a4431c83290ab610cc441804b1222061403d40578106123c2238125041a12cc0f5823905ea18cc1d180f500ae12cc313861f0aae049431981c7091e006c07382a10292179c3dc8127041e0494338898304863c5420985d1065e021445280d700f5026e1fe8125024e083c33880e7037222d202bcd6b05ce2afa01fc1270742083c01e83f1025e070445a82030ce2015c00b863301360b4401f409b840635ac0a9834b059d015e45d8617114500f6093820f0382015c08083ff005e0b540c387b9007a038c268403d813a065c14d841315be2c0458488e3153d008e09380f3116a008c0d2809b006b00d40238d1d007a07740fb403d807a022e0ee8127045a179a037c2e5096500f601a8025003a0774093822d01f2011c01e8c7705ca049431b808a807b00f401a806f0182138c66d81dd0c720492048c461025900d60ee80fd023e00f40ee81c5024e024405a8035015e049407e86390226336c00e80310196053c064403d83ba02ac01e8127012102ae0ee81111996077405d8125012219c40a240a383ba0492048c1dd01fa03b40758198811724f4059407582aa26ca039ca5902ae2cca02cca2d18b500de0a58143006e2c9a02ac14302a101360758209047d00f60af818c805b029400ac03d02021664039801501fa06a45f2802d1fe622d40268057035a0242026c019039900f60d98101007a0fac022cd1f039500f607e802f1e76347c1f5402d81fa0a5200ac599002d002600183af01d6049c0788201001219c423084d7046e08a403180548013002400183af0212011400640098212011407580c10012063c0e08003075e060431c8433110618dc00b854717f2062407580c1035e00f45e2802d02f602ac00a80e500b22c4a025c9831b1e03bc2e880750fa5011600f812701d603cc20a82010ce2018c2ce841f005e386c060806b009a01540e380450026022c0258ffc8117354405280c5106e1ee406b80ff112101160178da517a2049c079841f082a03ac100867100c6007c0268055038e049c07580c1008a012c0b7404581d603040228f1901c633c202ac0eb0902128c045404d805e0132027c101040101360378bd10c7d012e00887b8803f0404084401981ae1ee2001c019000604aa00cc01f01d6015c02d8083046a136c100800d801a0602001c01f035e000c044802b0032012c55c8ab71996058c55e404b891e012c02a8b128097062c58c4019800600ac0e380890a8e00b400f848f035e00643b084a71996012c02780a31b021b4436584730099028e0278b2711c601660d38af4809f2aa40b18aa28097012c55781631561012e571805515d100660168ae500562a9400f8b230ada11cc6c086d30e1e0642001c0eb018202441fb840100062ccc00f8b23035e123c0e0819501d60304048855f00aa012c38f87511b7a2acc11985831edd000e00f80eb0182024420083f7035e071c02c8db3009e00640018b14803303ac06080190121013e0278b950ad22e8a027c55f0aba2e5a001c48f15ee028c5ca8add1746013c16d84710096060c39380031822059a051c58b0185016607580c1012202b41fb84af0802123c0d7805901722e2456e80a300322db2051c0a3197a163c3308ba0817302b41fb84af003e06bc00c80b917062da4013858b05fe18cc5c540b98ac212bc24786330186012c2c5872716d62dbc61c8b6480b30fdc200848f035e2d845ae8ad501722d6c00cc019087d007e07580c1003e08442568d68803f007c111812a803f03ac060817d15ca007c07580c102fa2c5200fc06f01d603040be8b3300de03ac060817d005e123c0d7856100b23cec75681c707fa012c057871f003e1d440f6810c80b3158407580c102fa070411a80af1ad20164563813f15ed04365b68ab316b6315c61d804a818707c402540b999da028e0ce804a801b18dc257400980120034048409b82721ee2045c12703b62f9a042c8311e1e21b203fc335203101d64278f0f119901a607e829a804b022c03480c1040e03f403a802504360c0a012c09b00fe030407584e3004a0214061900f04ea38ba042c08b013601fc06080eb077a028c0c081c3004a081410380851da20eb45e880790219028e0608075014603f410d82070605028e06080eb01360774092807f09ca009431c80c70172065c30c40758136077409280c101d6081410384e501fa028c10d808b043219c431c807500fe022c1de80c70172065c54281410c3200920a0c0fd0326213c43e88cd1232245427f89e5021e09445bf40a383ba01fc04580c101d60ef411381408137026c0ee807f0116030407583bd040e13642718227014605041068e15004a0c0a0a0c1d9028205545ce41d99742053c5d240a3813603f40ee811d024a03040758205040e1364271821b0c6e18e468b8e1519b600940e082fb0145026e04580850135008e0ec80228473350c0114145828a008a056c0ad004508de654802280ef01dc0114197832e008a11ac763004500ee01d8022827b04f401141198232008a062c0c5004508c669a80228137026c011407380e6008a07bc0f7004504ae0958022813b02740114097812e008a117c3d3004508b6708802280d3))) (q (ReplayFast.packedGroup 6 0x3e4c6348a850ac23dbc3a6874b187217a41098001004e015a010c01d007e05ac64a8021006203ac032803c807f007401f81ab000a00c402d800b011900fe010803101d605b401ec3c30aa6152c3074021806203ac01e802102da0f0c60e854907790086018801d01d613642bb8021014e00ce68e8ccb02d20fdc17a863e80430014018801d01d622d410284211bba034c112802100d219c4019403d803a03ac102816b192a00d601081aa8067173c0f24031806203ac45a803503f60114019801d040e12e40204035806203ac45a803503de049201ac035024a03ac45a8031096618dc0198671003a325420182150746001405a80eb116a07ac1028207084e02346ab89a9019e087403c886314d2228a01ac03101d622d409284b30c6e07da019c03101d622d401984e30966049431986371d6207da019c1fb01d622d40188045040e1562018c031006600d40fd8205003a03ac45a84d909c600f409d860d1a82190c1fd815c807b0014075820509c6307c0d583fd00b100d60198205006203ac516801d007a18346498034807b03ac45a84e31d620572019c205006203ac516801d186e00cc01ac005040a03ac21080d90d1e00d40de8439151500d621c8a7e8067034c019403181d6081401080310066034c00280eb040a108406780690b9e001a019c00501d6081451680590366407402a403181d6009410280eb09c6078463b8fa4804300147db8106800f1ee4002c035000a001c026808118a6022c02380f901fa008402e8280804300d400280a3000e0fe431b8047096622d2003c00703ba039c39e400783ba03f4002808b008e03a45868b411696001c59480db14f6041454a843904f62cdc60d8afc800f00d4002808b03ba2d0402380f9009a0fcc59b84390b1239f454a874b00ba317c0288acc800b001c00281dd01fa047c52b802100c2295421b8a5b180602d2010c0f903ba03f408f85f70241001e010806b000d008602681bf0039001601e8021037e001401e81df00430014003c04b0079001601a808103ba02740028007007d001601a80fd03ba008408e8005013a03a402480330462031c0cb872107fe2244542875104a22d240998169166900860ee804e800b077401a80fd01d22c1c5858053161200141ff83f9160615940188a89020a29e4010816503361c32018c0fd160a077421c8b06800b03f40ee811f0242293c01e8005037600c454f405381fa00d402681dd0b5a014c08f8121149e027c301801d000a06ec5e48a9e80a703f40ee809d006a02040298b05000f001c118405381fa077458384391512013e082822a8097077407e811f0236048201fc1dd007e2b2401e81b700a500fe01e81dd007e012c0318b16809700d4043804d03ba012c04b8217186d012e01a8087010201340ee8c8701d603dc04c804a807f00fc027406383ba06f4553405383ba2c5a027c1dd14ad00fe026801d007e0774564806b03ba03f408f81210062281a01fc1b5007b013400e4029802a0072005c00b005204f201dc1d5083e33cc693834d03a602c2012c07b00390026093804e800f05f41f9802f009a024a002c1b51585000e0028447004a00240018007011200f41de8170801300bc001c0250036023c026801b1e7601340048005088e049401f8002800b009400d803b00da009400d803b035e001201dc03b07fa2c1a01dc025001234740394025804a002445a4025804a123c17281ce804b100424782e5024a18dc0ac401b8382000a002cb7116e6001455a40138392000e00180830036002460e8025116a034c00989ac80470cd403f8f911111006e012800300ee22d425983f70035000e01183af00063472011c009116a00ec0378009116a12cc0e3803b0046002445a81fd03f619c4031818100a601d420a84f103a617ca037c6370965011659e849715a500ee05180850412138426f8045116a04940e3803b130212cc03785e719863a9c33185cd0c8609dc19040858402089c01dc0450352038c00a80a5116a00ec6a3828080df10047124045800608841d784aa807701bc3204015802a083200fc12701d9005610d803b004a3414080803b002a10041fb83fd004a007c45a80451efe038c04281c101ae05fc547408580763dfc01280e3003206bc5498a7f000a2a3200ac127045e005401d802501c6007c68e8019151e05545494015843600ec00f82e5010a00545c34045807600943dc403b820200ec048801f0089024604d8091020218f40e5803b1a3e06ca048c6350076024204dc09b07ea083204dc59b003e0f040e4409182020faa036c06d153d023e54f8b0100db2c240368b0280e72c140aa8b0880ab0154039404d81fa11ac01a402b958a07ac24c8ccb02d20bd400b400f824e057406e8035035e22d407580ed009a32540158ccd099a003c4d48b150e8e051c7d840858ae20e34080863c80fb08146f4808f03fe003c08c4041808224a203dc15d1169015e03e81e6809702440fa40458c82190c1dd8045016d010e01a81cb005e3cea01ec0cd01760ebc0014013891e111c009809b091e006c093820f041a039c04e820b0462100c7d08bd719de2fe4140401b824e083c0788083013a0fe41f98067078607a410582310a96154402185d904ce0a02009c447024e083c07880890106123c04e801307f20fcc03383c305ea082c118854b0aa2) (q (ReplayFast.packedGroup 5 0xe0018007000207e40768011003e0084078803b003a002400280371b2e06ca002c007000a00440058c5a80130004003800500e207e407682010022325400788e10016133400680248007002400a800301f62462001c0150046000400b801501e20cd4015801902ea00bc0938001000a001c001806b004e00a4009801f001207cc10080ed003606040d0841f082a343c14b835701520e0406886988037001400d802d0c72010c66781b1086613b4459402f8002009c01481d7003e00840e580550366049c01c80ec8033001c00081d7003e00840d78071024e00bc0f9803114a20574094830511c222d47358019026e240a018c005035e025200ac0150346001a017c001024e08040788637005e0454812402f800a000409380ed01e2075c02a8181082a00bc2788de900fa128c0ff40158002005c01980f1000e000401881d7003e008401a806b00e2049c0768015007a009c0e5802903a606ca01ec00700e2007200ac01d004e00540ad88b4806b00c400f8009006a001c06b800702061ab43bb801d043e009c0cf88b4806b001c002801f035e00d408186af0d66181c09a8095035500d606b800680630d6c19a8f910e021c0c3bb86b30eda196401887428067001c3238032803f0004223801e806700244274017802e00cc32a80be8067005c01980070012191c43e4033800e3f2c06a86c31bea3644359876d0063177c2ee800717aa17ac0854017802e008e07d8860802f002407d8007123222241ac851f03a22f0446e8701002e0a1c0114029800200a200cc001024e03b400c8055006e12846cf402b851a001a007c007000a01c45288a41001d00a61798ddd03fd009e0c78012801705e40054015802a2442010c123136d006609180de8023005400840098012000607588b5000200a40ae80d3041a000600287b9040a000443e82070c8e2222000c00500420d8c07588b500323bbc36487811212001407588b506c6006477786c50d2a1b1c34b80070002008610388ba802f2f0438086c3082e017c44d4001800219c4092844701d622d42868225021e04c4220865709aa127c0b980128003001400b8001006203ac26c84e3004234740b483f709ae0382010c031003a03ac102816103c5005e018801d01d6166c66583c300ca078a000c0310002005c0108001004e00c400e80eb0356045c4d483c3183a1522013c031003a03ac1028d4f029a192c0f1801781d600ca000c0210062007407582050002353c0a6864b03c6016c3974001804200c400e80eb116a08140008a2d186e00d2000c1e3000a0aac03380eb040a3474665816907ee0bd468180170b0605dc64a802b0592) (ReplayFast.packedGroup 0 0x619c409380010401))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22489 : (runProg 6 (evenMask 217) (s22489,get4 s22489 0) p22489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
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
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h56 h62 h80 h84 h87 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4297 u20 20) u56 56) u84 84) u120 120)
  have u81 := (R (R (R (R Z4298 u20 20) u56 56) u84 84) u120 120)
  have u33 := (R (R (R (R Z4299 u20 20) u56 56) u84 84) u120 120)
  have u97 := (R (R (R (R Z4300 u20 20) u56 56) u84 84) u120 120)
  have u23 := (R (R (R (R (R Z5336 u20 20) u56 56) u84 84) u87 87) u120 120)
  have good : Claims4 f s22489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4959,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z773 u80 80),Z6488,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1863,(R u62 Z2965 62)⟩,⟨⟨Z174,(R (R Z5273 u56 56) u120 120),Z174,Z174⟩,⟨(R u23 Z1167 23),(R (R Z7053 u16 16) u80 80),(R u23 Z1167 23),(R u23 Z1167 23)⟩,Z2182,(R u124 Z3309 124)⟩,⟨⟨(R Z377 u16 16),(R (R Z5689 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1414,(R (R (R Z7423 u16 16) u80 80) u92 92),Z1414,Z1414⟩,(R u109 Z2356 109),Z3614⟩,⟨⟨Z531,Z6180,Z531,Z531⟩,⟨(R Z1630 u16 16),Z7684,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u113 Z2558 113),Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5038 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z934 u81 81),Z6580,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u102 Z1966 102),(R u124 Z3031 124)⟩,⟨⟨(R u65 Z226 65),(R (R Z5357 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2230,Z3355⟩,⟨⟨(R Z405 u80 80),Z5778,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1491 93),(R (R (R Z7443 u16 16) u80 80) u92 92),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u45 Z2398 45),Z3694⟩,⟨⟨Z558,Z6276,Z558,Z558⟩,⟨(R u102 Z1749 102),Z7783,(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u113 Z2613 113),(R (R Z4764 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5117,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),Z6696,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u39 Z1999 39),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨Z285,Z5436,Z285,Z285⟩,⟨Z1330,(R (R Z7294 u16 16) u80 80),Z1330,Z1330⟩,(R u44 Z2253 44),Z3460⟩,⟨⟨Z476,(R Z5988 u92 92),Z476,Z476⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z7464 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R (R Z2486 u80 80) u108 108),Z3764⟩,⟨⟨Z593,(R (R Z6342 u16 16) u80 80),Z593,Z593⟩,(R Z1815 u97 97),(R u49 Z2682 49),Z4812⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5189 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1132,Z6805,Z1132,Z1132⟩,(R u109 Z2110 109),Z3242⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z5598,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨Z1374,(R (R (R Z7400 u16 16) u80 80) u92 92),Z1374,Z1374⟩,(R u109 Z2317 109),Z3536⟩,⟨⟨Z503,Z6084,Z503,Z503⟩,⟨(R u29 Z1566 29),Z7533,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2526 49),Z3852⟩,⟨⟨(R Z695 u16 16),Z6416,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u44 Z1832 44),(R u39 (R u23 Z2807 23) 39),(R (R Z4900 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4981,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z900,(R Z6516 u92 92),Z900,Z900⟩,(R Z1869 u108 108),(R u124 Z2986 124)⟩,⟨⟨Z182,(R (R Z5309 u56 56) u120 120),Z182,Z182⟩,⟨(R u23 Z1203 23),(R (R Z7070 u16 16) u80 80),(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R Z2186 u108 108),Z3319⟩,⟨⟨Z383,Z5710,Z383,Z383⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z7428 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2362 109),Z3620⟩,⟨⟨Z542,Z6196,Z542,Z542⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z7699 u92 92),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R u49 Z2578 49),(R (R Z4735 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5053 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z960 u17 17) u20 20),Z6596,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,(R u102 Z1971 102),(R u124 Z3035 124)⟩,⟨⟨Z244,(R (R Z5375 u20 20) u84 84),Z244,Z244⟩,⟨(R Z1304 u81 81),(R (R Z7196 u16 16) u80 80),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R Z2236 u108 108),Z3372⟩,⟨⟨(R u65 Z434 65),(R (R Z5849 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1497 93),(R (R Z7449 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2420 109),Z3729⟩,⟨⟨Z562,(R (R Z6298 u16 16) u80 80),Z562,Z562⟩,(R u102 Z1755 102),(R u113 Z2617 113),Z4772⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5127,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1096,(R (R Z6764 u16 16) u80 80),Z1096,Z1096⟩,(R u39 Z2035 39),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z290,(R (R Z5450 u56 56) u120 120),Z290,Z290⟩,⟨Z1353,(R (R Z7299 u16 16) u80 80),Z1353,Z1353⟩,(R (R u44 Z2263 44) u60 60),Z3465⟩,⟨⟨Z488,Z6008,Z488,Z488⟩,⟨(R u93 Z1529 93),(R (R Z7474 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3773⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z6356,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,(R u44 Z1820 44),(R u113 Z2714 113),Z4837⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z5204 u20 20) u56 56) u84 84) u120 120),Z139,Z139⟩,⟨Z1139,(R Z6838 u92 92),Z1139,Z1139⟩,(R u109 Z2122 109),Z3259⟩,⟨⟨Z353,Z5607,Z353,Z353⟩,⟨Z1381,(R (R Z7405 u16 16) u80 80),Z1381,Z1381⟩,(R u109 Z2322 109),Z3572⟩,⟨⟨Z507,Z6108,Z507,Z507⟩,⟨(R u93 Z1580 93),(R Z7579 u92 92),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2530 49),Z3868⟩,⟨⟨(R Z720 u80 80),Z6436,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u44 Z1836 44),(R (R (R Z2838 u87 87) u103 103) u120 120),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4998 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z906 u17 17) u20 20),Z6536,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,(R u109 (R u102 Z1906 102) 109),Z2999⟩,⟨⟨(R Z190 u84 84),(R (R (R (R Z5323 u20 20) u56 56) u84 84) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1241,(R (R Z7074 u16 16) u80 80),Z1241,Z1241⟩,(R u44 Z2191 44),Z3325⟩,⟨⟨Z391,(R (R Z5734 u56 56) u120 120),Z391,Z391⟩,⟨(R u29 Z1477 29),(R (R Z7433 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3641⟩,⟨⟨Z546,Z6220,Z546,Z546⟩,⟨(R (R Z1657 u80 80) u92 92),(R Z7726 u92 92),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,(R u49 Z2589 49),(R (R Z4747 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5069 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z6624,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R u102 Z1975 102),Z3051⟩,⟨⟨(R Z269 u38 38),(R (R (R (R Z5399 u20 20) u56 56) u84 84) u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1315,Z7209,Z1315,Z1315⟩,(R Z2240 u108 108),Z3395⟩,⟨⟨(R u65 Z447 65),Z5956,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1501 29),(R (R Z7453 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u44 Z2452 44),Z3738⟩,⟨⟨(R u44 Z569 44),(R (R Z6312 u16 16) u80 80),(R u44 Z569 44),(R u44 Z569 44)⟩,(R u39 Z1770 39),(R (R (R Z2650 u20 20) u56 56) u60 60),Z4783⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5147,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1108,(R (R (R Z6782 u16 16) u80 80) u92 92),Z1108,Z1108⟩,(R (R Z2056 u38 38) u56 56),(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z300,(R (R Z5469 u56 56) u120 120),Z300,Z300⟩,⟨(R Z1357 u92 92),(R (R Z7305 u16 16) u80 80),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R (R u44 Z2268 44) u60 60),Z3493⟩,⟨⟨Z495,Z6024,Z495,Z495⟩,⟨(R Z1552 u126 126),(R (R Z7481 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2511 113),Z3799⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6368,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,Z1824,Z2734,Z4849⟩⟩,⟨⟨⟨Z159,Z5236,Z159,Z159⟩,⟨Z1144,Z6848,Z1144,Z1144⟩,(R u44 Z2150 44),Z3264⟩,⟨⟨Z359,(R (R Z5634 u56 56) u120 120),Z359,Z359⟩,⟨Z1403,(R (R Z7410 u16 16) u80 80),Z1403,Z1403⟩,(R u109 Z2328 109),Z3585⟩,⟨⟨Z511,Z6132,Z511,Z511⟩,⟨(R u93 Z1592 93),(R Z7633 u92 92),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2550 113),Z3876⟩,⟨⟨(R Z746 u16 16),(R Z6452 u92 92),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1847,(R u113 Z2928 113),(R (R Z4933 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5011,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z930 u81 81) u84 84),Z6556,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,(R u102 Z1957 102),(R Z3020 u60 60)⟩,⟨⟨Z194,(R (R Z5346 u20 20) u84 84),Z194,Z194⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R Z7081 u16 16) u80 80),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,(R u44 Z2199 44),Z3337⟩,⟨⟨(R Z401 u80 80),(R (R Z5749 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1486 93),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2394 45),Z3649⟩,⟨⟨Z551,(R (R Z6236 u16 16) u80 80),Z551,Z551⟩,⟨(R (R Z1734 u33 33) u38 38),Z7742,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,(R u113 Z2603 113),Z4756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5089,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1051 29),Z6668,(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R u39 Z1984 39),(R u124 Z3089 124)⟩,⟨⟨(R u102 Z277 102),(R (R (R (R Z5408 u20 20) u56 56) u84 84) u120 120),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1322,(R Z7239 u92 92),Z1322,Z1322⟩,(R u44 Z2246 44),Z3430⟩,⟨⟨Z466,(R (R Z5972 u16 16) u80 80),Z466,Z466⟩,⟨(R u29 Z1505 29),(R (R Z7458 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2482 u108 108),Z3759⟩,⟨⟨Z579,(R (R Z6328 u16 16) u80 80),Z579,Z579⟩,Z1811,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R (R Z4795 u20 20) u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5156,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1116,(R (R Z6787 u16 16) u80 80),Z1116,Z1116⟩,Z2074,(R Z3233 u61 61)⟩,⟨⟨(R u39 (R u23 Z320 23) 39),Z5493,(R u39 (R u23 Z320 23) 39),(R u39 (R u23 Z320 23) 39)⟩,⟨Z1365,(R Z7344 u92 92),Z1365,Z1365⟩,(R u109 Z2313 109),Z3500⟩,⟨⟨Z499,Z6056,Z499,Z499⟩,⟨(R u29 Z1556 29),(R (R Z7488 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2522,Z3823⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6396,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1828,(R (R Z2782 u120 120) u126 126),(R (R Z4885 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5257,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u23 Z1149 23),(R (R Z6934 u16 16) u80 80),(R u23 Z1149 23),(R u23 Z1149 23)⟩,Z2170,(R u62 Z3280 62)⟩,⟨⟨Z366,Z5656,Z366,Z366⟩,⟨(R Z1409 u92 92),(R (R Z7415 u16 16) u80 80),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u45 Z2333 45),Z3594⟩,⟨⟨Z522,Z6156,Z522,Z522⟩,⟨Z1624,Z7643,Z1624,Z1624⟩,(R u113 Z2554 113),Z3881⟩,⟨⟨Z767,Z6472,Z767,Z767⟩,Z1854,Z2942,(R (R (R (R Z4948 u20 20) u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4962 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z774 u80 80),(R Z6496 u92 92),(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z1865 u108 108),(R Z2970 u60 60)⟩,⟨⟨Z176,(R (R Z5294 u56 56) u120 120),Z176,Z176⟩,⟨(R u23 Z1172 23),Z7059,(R u23 Z1172 23),(R u23 Z1172 23)⟩,(R Z2183 u108 108),(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R Z378 u16 16),Z5692,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1416,(R (R Z7424 u16 16) u80 80),Z1416,Z1416⟩,(R u109 (R u102 Z2357 102) 109),Z3615⟩,⟨⟨Z536,Z6184,Z536,Z536⟩,⟨(R Z1631 u16 16),(R Z7688 u92 92),(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2575,Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5041,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,Z6584,Z936,Z936⟩,(R u102 Z1967 102),(R u124 Z3032 124)⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z5359 u20 20) u56 56) u84 84) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),(R (R Z7192 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2231,Z3357⟩,⟨⟨Z406,(R (R Z5785 u56 56) u120 120),Z406,Z406⟩,⟨(R u93 Z1492 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2409 109),Z3710⟩,⟨⟨Z559,Z6280,Z559,Z559⟩,⟨(R u102 Z1750 102),Z7784,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u113 Z2614 113),Z4767⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5120,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1088 93),Z6704,(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u39 Z2001 39),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨(R u102 Z286 102),(R (R Z5439 u56 56) u120 120),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1342,(R (R Z7295 u16 16) u80 80),Z1342,Z1342⟩,(R u44 Z2255 44),Z3462⟩,⟨⟨Z478,Z5992,Z478,Z478⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7465 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R (R Z2487 u80 80) u108 108),Z3765⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z6344 u16 16) u80 80),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,(R (R Z1817 u97 97) u103 103),(R u49 Z2688 49),Z4827⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5197 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1133,(R Z6830 u92 92),Z1133,Z1133⟩,(R u109 Z2115 109),Z3255⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z5601,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨Z1375,(R (R Z7401 u16 16) u80 80),Z1375,Z1375⟩,(R u109 Z2318 109),Z3540⟩,⟨⟨Z504,Z6088,Z504,Z504⟩,⟨(R u29 (R u23 Z1567 23) 29),Z7538,(R u29 (R u23 Z1567 23) 29),(R u29 (R u23 Z1567 23) 29)⟩,(R u49 Z2527 49),Z3854⟩,⟨⟨Z696,Z6420,Z696,Z696⟩,(R u44 Z1833 44),(R (R Z2834 u103 103) u120 120),Z4908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4987 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,(R Z6520 u92 92),Z901,Z901⟩,(R Z1870 u108 108),(R u124 Z2987 124)⟩,⟨⟨Z185,(R (R Z5314 u20 20) u84 84),Z185,Z185⟩,⟨(R u23 Z1204 23),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u23 Z1204 23),(R u23 Z1204 23)⟩,Z2187,Z3320⟩,⟨⟨Z385,(R (R Z5713 u56 56) u120 120),Z385,Z385⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z7429 u16 16) u80 80),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u109 (R u102 Z2364 102) 109),Z3633⟩,⟨⟨Z543,Z6200,Z543,Z543⟩,⟨(R Z1654 u92 92),(R Z7702 u92 92),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u49 Z2579 49),Z4738⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5057 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z983 u81 81) u84 84) u87 87),Z6608,(R (R (R Z983 u81 81) u84 84) u87 87),(R (R (R Z983 u81 81) u84 84) u87 87)⟩,(R u102 Z1972 102),Z3037⟩,⟨⟨Z247,(R (R Z5376 u20 20) u84 84),Z247,Z247⟩,⟨Z1307,(R (R Z7199 u16 16) u80 80),Z1307,Z1307⟩,(R Z2237 u108 108),Z3373⟩,⟨⟨(R u65 Z440 65),(R (R Z5859 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1498 93),(R (R Z7450 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2421 109),Z3730⟩,⟨⟨Z563,(R (R Z6300 u16 16) u80 80),Z563,Z563⟩,(R u102 Z1756 102),Z2626,Z4773⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5131,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1102,Z6770,Z1102,Z1102⟩,(R u39 Z2037 39),(R u62 Z3169 62)⟩,⟨⟨(R u102 Z291 102),Z5457,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1354 u92 92),(R (R Z7301 u16 16) u80 80),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R (R u44 Z2265 44) u60 60),Z3467⟩,⟨⟨Z489,Z6012,Z489,Z489⟩,⟨(R u93 Z1531 93),(R (R Z7475 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2506 113),Z3793⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z6360 u92 92),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,Z1821,(R u113 Z2719 113),Z4842⟩⟩,⟨⟨⟨Z141,Z5209,Z141,Z141⟩,⟨Z1140,Z6839,Z1140,Z1140⟩,(R Z2133 u97 97),Z3260⟩,⟨⟨Z354,Z5610,Z354,Z354⟩,⟨Z1383,(R (R Z7407 u16 16) u80 80),Z1383,Z1383⟩,(R u109 Z2323 109),Z3575⟩,⟨⟨Z508,Z6120,Z508,Z508⟩,⟨(R u93 Z1582 93),Z7588,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2531 49),Z3873⟩,⟨⟨(R Z721 u80 80),Z6440,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1837,(R u49 Z2895 49),Z4926⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5002,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z907 u17 17) u20 20),Z6540,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,(R u109 Z1917 109),Z3012⟩,⟨⟨(R Z191 u84 84),(R (R Z5340 u20 20) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R Z7076 u16 16) u80 80),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,(R u44 Z2194 44),Z3328⟩,⟨⟨Z392,Z5737,Z392,Z392⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z7434 u16 16) u80 80) u92 92),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u45 Z2385 45),Z3642⟩,⟨⟨Z547,Z6224,Z547,Z547⟩,⟨(R (R Z1658 u80 80) u92 92),Z7733,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,(R u49 Z2590 49),Z4750⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5072,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z988 u81 81) u87 87),Z6656,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,(R u102 Z1976 102),(R u124 Z3079 124)⟩,⟨⟨(R Z270 u38 38),(R (R Z5402 u20 20) u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1316,Z7218,Z1316,Z1316⟩,Z2241,Z3397⟩,⟨⟨Z455,Z5960,Z455,Z455⟩,⟨(R u29 Z1502 29),(R (R Z7455 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2459 u16 16),Z3739⟩,⟨⟨Z573,(R (R Z6314 u16 16) u80 80),Z573,Z573⟩,(R Z1789 u33 33),(R (R Z2651 u20 20) u56 56),(R (R Z4786 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5150,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1111,(R (R Z6783 u16 16) u80 80),Z1111,Z1111⟩,(R u102 Z2067 102),(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u23 Z308 23),Z5472,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R Z1359 u92 92),(R (R Z7306 u16 16) u80 80),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u45 Z2299 45),Z3495⟩,⟨⟨Z496,Z6036,Z496,Z496⟩,⟨Z1553,(R (R Z7484 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2512 113),Z3800⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6384,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,Z1825,(R (R Z2757 u38 38) u56 56),Z4852⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5243 u56 56) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1145,Z6850,Z1145,Z1145⟩,(R u44 Z2151 44),(R u62 Z3267 62)⟩,⟨⟨Z360,(R (R Z5639 u56 56) u120 120),Z360,Z360⟩,⟨Z1406,(R (R Z7411 u16 16) u80 80),Z1406,Z1406⟩,Z2329,Z3586⟩,⟨⟨Z512,Z6136,Z512,Z512⟩,⟨(R u93 Z1595 93),(R Z7637 u92 92),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2551 113),Z3878⟩,⟨⟨(R Z747 u16 16),Z6456,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1848,(R u113 Z2933 113),(R (R Z4942 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5014,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z931 u81 81) u84 84),Z6560,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,(R u102 Z1961 102),(R u124 Z3026 124)⟩,⟨⟨(R u1 Z195 1),(R (R (R (R Z5348 u20 20) u56 56) u84 84) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1253 u84 84) u120 120),Z7114,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,Z2205,Z3339⟩,⟨⟨Z402,(R (R Z5770 u56 56) u120 120),Z402,Z402⟩,⟨(R u93 Z1488 93),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2395 45),Z3680⟩,⟨⟨Z555,Z6240,Z555,Z555⟩,⟨(R (R Z1735 u33 33) u38 38),Z7770,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,(R u113 Z2604 113),Z4757⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5095,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 (R u23 Z1056 23) 29),Z6676,(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,(R u39 Z1987 39),(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u102 Z282 102),(R (R (R (R Z5414 u20 20) u56 56) u84 84) u120 120),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1323,(R Z7240 u92 92),Z1323,Z1323⟩,(R u44 Z2247 44),Z3451⟩,⟨⟨Z471,Z5976,Z471,Z471⟩,⟨(R u29 Z1506 29),(R (R Z7459 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2483 u80 80) u108 108),Z3761⟩,⟨⟨(R u44 Z580 44),(R (R Z6336 u16 16) u80 80),(R u44 Z580 44),(R u44 Z580 44)⟩,(R (R Z1812 u97 97) u103 103),(R u124 Z2662 124),Z4801⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5174 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1117,(R (R Z6789 u16 16) u80 80),Z1117,Z1117⟩,(R (R Z2081 u103 103) u120 120),(R Z3234 u61 61)⟩,⟨⟨Z328,(R (R Z5495 u56 56) u120 120),Z328,Z328⟩,⟨Z1368,(R Z7345 u92 92),Z1368,Z1368⟩,(R u109 Z2314 109),Z3505⟩,⟨⟨Z500,(R Z6060 u92 92),Z500,Z500⟩,⟨(R u29 Z1557 29),Z7492,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2523 49),Z3830⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6404,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u44 Z1829 44),Z2787,Z4888⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5261,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u23 Z1154 23),(R (R Z6942 u16 16) u80 80),(R u23 Z1154 23),(R u23 Z1154 23)⟩,Z2171,(R u124 Z3296 124)⟩,⟨⟨Z369,(R (R Z5659 u56 56) u120 120),Z369,Z369⟩,⟨(R Z1410 u92 92),(R (R Z7417 u16 16) u80 80),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u62 (R u45 Z2335 45) 62),Z3595⟩,⟨⟨Z524,Z6164,Z524,Z524⟩,⟨(R Z1627 u16 16),Z7646,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2555 113),Z3882⟩,⟨⟨Z768,Z6476,Z768,Z768⟩,Z1856,Z2946,(R (R Z4951 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4965,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z776,(R Z6500 u92 92),Z776,Z776⟩,(R Z1866 u108 108),(R u124 Z2975 124)⟩,⟨⟨Z178,Z5297,Z178,Z178⟩,⟨(R u23 Z1174 23),(R (R Z7068 u16 16) u80 80),(R u23 Z1174 23),(R u23 Z1174 23)⟩,(R Z2184 u108 108),Z3317⟩,⟨⟨Z380,(R (R Z5694 u56 56) u120 120),Z380,Z380⟩,⟨Z1419,(R (R Z7425 u16 16) u80 80),Z1419,Z1419⟩,(R u109 Z2359 109),Z3618⟩,⟨⟨Z539,Z6188,Z539,Z539⟩,⟨(R Z1632 u16 16),(R Z7694 u92 92),(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u49 Z2576 49),Z4733⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5043 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z953 23),Z6588,(R u23 Z953 23),(R u23 Z953 23)⟩,(R u102 Z1968 102),(R u124 Z3033 124)⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z5369 u20 20) u56 56) u84 84) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),(R (R Z7193 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2233,Z3359⟩,⟨⟨(R u1 Z408 1),(R (R Z5839 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),(R (R Z7445 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2411 109),Z3719⟩,⟨⟨Z560,Z6284,Z560,Z560⟩,⟨(R u102 Z1751 102),Z7804,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u113 Z2615 113),(R (R Z4768 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5121,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z6733 u16 16) u80 80),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,(R u39 Z2002 39),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u102 Z288 102),Z5447,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1343,(R (R (R Z7296 u16 16) u80 80) u92 92),Z1343,Z1343⟩,(R u44 Z2257 44),Z3463⟩,⟨⟨Z483,Z5996,Z483,Z483⟩,⟨(R u93 Z1527 93),(R (R Z7466 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2490 49),Z3767⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z6348 u16 16) u80 80),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1818,(R u113 Z2708 113),Z4831⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5198 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1134,(R Z6831 u92 92),Z1134,Z1134⟩,(R u109 Z2116 109),Z3257⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z5602,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨Z1377,(R (R Z7402 u16 16) u80 80),Z1377,Z1377⟩,(R u109 Z2319 109),Z3542⟩,⟨⟨Z505,Z6092,Z505,Z505⟩,⟨(R u29 (R u23 Z1568 23) 29),Z7560,(R u29 (R u23 Z1568 23) 29),(R u29 (R u23 Z1568 23) 29)⟩,(R u49 Z2528 49),Z3861⟩,⟨⟨(R Z718 u80 80),Z6428,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1834,(R (R (R Z2836 u87 87) u103 103) u120 120),Z4911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4992,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z904 u17 17) u20 20),(R Z6524 u92 92),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,(R u45 (R u39 Z1886 39) 45),(R u124 Z2988 124)⟩,⟨⟨(R Z188 u84 84),(R (R Z5316 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u23 Z1209 23),(R (R Z7072 u16 16) u80 80),(R u23 Z1209 23),(R u23 Z1209 23)⟩,(R Z2188 u108 108),Z3323⟩,⟨⟨Z386,Z5716,Z386,Z386⟩,⟨(R u29 Z1468 29),(R (R Z7430 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2382,Z3635⟩,⟨⟨Z544,Z6212,Z544,Z544⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z7704 u92 92),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u49 Z2586 49),Z4739⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5060,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z984 u81 81) u84 84) u87 87),Z6616,(R (R (R Z984 u81 81) u84 84) u87 87),(R (R (R Z984 u81 81) u84 84) u87 87)⟩,(R u102 Z1973 102),Z3042⟩,⟨⟨Z249,(R (R (R (R Z5378 u20 20) u56 56) u84 84) u120 120),Z249,Z249⟩,⟨Z1310,(R (R Z7200 u16 16) u80 80),Z1310,Z1310⟩,(R Z2238 u108 108),Z3392⟩,⟨⟨(R u65 Z441 65),(R (R Z5865 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1499 93),(R (R Z7451 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2424 109),Z3732⟩,⟨⟨Z564,(R (R Z6304 u16 16) u80 80),Z564,Z564⟩,(R Z1762 u97 97),Z2628,Z4777⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5141,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1106,Z6771,Z1106,Z1106⟩,(R u39 Z2039 39),(R u62 (R Z3179 u61 61) 62)⟩,⟨⟨(R u102 Z292 102),(R (R Z5460 u56 56) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1355 u92 92),(R (R Z7303 u16 16) u80 80),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R (R u44 Z2266 44) u60 60),Z3488⟩,⟨⟨Z491,Z6016,Z491,Z491⟩,⟨(R u93 Z1532 93),(R (R Z7477 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2507 113),Z3794⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6364,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1822,(R u113 Z2720 113),(R (R Z4845 u56 56) u120 120)⟩⟩,⟨⟨⟨Z146,(R (R Z5218 u56 56) u120 120),Z146,Z146⟩,⟨Z1142,Z6840,Z1142,Z1142⟩,Z2136,Z3261⟩,⟨⟨Z356,Z5611,Z356,Z356⟩,⟨Z1400,(R (R Z7408 u16 16) u80 80),Z1400,Z1400⟩,(R u109 Z2324 109),Z3581⟩,⟨⟨Z509,Z6124,Z509,Z509⟩,⟨(R u93 Z1583 93),Z7599,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2532 49),Z3874⟩,⟨⟨Z722,Z6444,Z722,Z722⟩,(R u44 Z1838 44),(R u113 Z2921 113),Z4930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5005,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,Z6548,Z926,Z926⟩,(R u102 Z1951 102),Z3017⟩,⟨⟨(R Z192 u84 84),(R (R Z5342 u20 20) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R Z7078 u16 16) u80 80),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,(R u44 Z2197 44),Z3333⟩,⟨⟨Z398,(R (R Z5739 u56 56) u120 120),Z398,Z398⟩,⟨(R u93 Z1484 93),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2386 45),Z3644⟩,⟨⟨Z548,Z6228,Z548,Z548⟩,⟨Z1712,Z7735,Z1712,Z1712⟩,(R u49 Z2591 49),Z4751⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5073 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),Z6660,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,(R u39 Z1978 39),(R u124 Z3080 124)⟩,⟨⟨Z275,(R (R (R (R Z5404 u20 20) u56 56) u84 84) u120 120),Z275,Z275⟩,⟨Z1317,(R Z7227 u92 92),Z1317,Z1317⟩,(R u44 Z2243 44),Z3408⟩,⟨⟨Z459,Z5964,Z459,Z459⟩,⟨(R u29 Z1503 29),(R (R Z7456 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2469,Z3756⟩,⟨⟨(R u44 Z574 44),(R (R Z6316 u16 16) u80 80),(R u44 Z574 44),(R u44 Z574 44)⟩,Z1799,(R (R Z2652 u20 20) u60 60),(R (R Z4788 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5151,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1113,(R (R Z6784 u16 16) u80 80),Z1113,Z1113⟩,(R u102 Z2069 102),Z3211⟩,⟨⟨(R u39 Z309 39),Z5488,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1360,Z7311,Z1360,Z1360⟩,(R u45 Z2306 45),Z3496⟩,⟨⟨Z497,Z6048,Z497,Z497⟩,⟨(R u29 Z1554 29),(R (R Z7485 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2515 113),Z3811⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6388,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u44 Z1826 44),(R u102 Z2770 102),(R (R Z4855 u56 56) u120 120)⟩⟩,⟨⟨⟨Z163,Z5251,Z163,Z163⟩,⟨Z1146,Z6857,Z1146,Z1146⟩,(R u44 Z2152 44),(R u62 Z3268 62)⟩,⟨⟨Z363,Z5642,Z363,Z363⟩,⟨(R Z1407 u92 92),(R (R Z7413 u16 16) u80 80),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u45 Z2330 45),Z3589⟩,⟨⟨Z518,Z6140,Z518,Z518⟩,⟨Z1606,(R Z7641 u92 92),Z1606,Z1606⟩,(R u113 Z2552 113),Z3879⟩,⟨⟨(R Z748 u16 16),Z6460,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1850,(R u113 Z2934 113),(R (R Z4946 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5017 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z932 u81 81) u84 84),Z6564,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,(R u102 Z1962 102),(R u124 Z3028 124)⟩,⟨⟨Z218,(R (R Z5352 u20 20) u84 84),Z218,Z218⟩,⟨Z1254,(R (R Z7173 u16 16) u80 80),Z1254,Z1254⟩,Z2209,Z3351⟩,⟨⟨(R Z403 u80 80),Z5773,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1489 93),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 (R u39 Z2396 39) 45),Z3684⟩,⟨⟨Z556,(R Z6252 u92 92),Z556,Z556⟩,⟨(R Z1736 u33 33),Z7772,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2605 113),Z4758⟩⟩,⟨⟨⟨Z87,(R (R Z5098 u56 56) u120 120),Z87,Z87⟩,⟨(R u29 (R u23 Z1057 23) 29),Z6680,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,(R u39 Z1993 39),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨(R u102 Z283 102),Z5432,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1327,(R Z7242 u92 92),Z1327,Z1327⟩,(R u44 Z2249 44),Z3452⟩,⟨⟨Z472,Z5980,Z472,Z472⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7460 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R (R Z2484 u80 80) u108 108),Z3762⟩,⟨⟨(R u44 Z581 44),(R (R Z6340 u16 16) u80 80),(R u44 Z581 44),(R u44 Z581 44)⟩,(R (R Z1813 u97 97) u103 103),(R u124 Z2668 124),Z4806⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5177,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1122,(R (R Z6791 u16 16) u80 80),Z1122,Z1122⟩,Z2083,(R Z3235 u61 61)⟩,⟨⟨Z331,(R (R Z5505 u56 56) u120 120),Z331,Z331⟩,⟨Z1369,Z7364,Z1369,Z1369⟩,(R u109 Z2315 109),Z3506⟩,⟨⟨Z501,Z6068,Z501,Z501⟩,⟨(R u29 (R u23 Z1564 23) 29),(R Z7513 u92 92),(R u29 (R u23 Z1564 23) 29),(R u29 (R u23 Z1564 23) 29)⟩,(R u49 Z2524 49),Z3842⟩,⟨⟨Z671,(R Z6408 u92 92),Z671,Z671⟩,Z1830,(R u39 Z2801 39),(R (R Z4890 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5264 u56 56) u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u23 Z1155 23),(R (R Z6944 u16 16) u80 80),(R u23 Z1155 23),(R u23 Z1155 23)⟩,Z2179,(R u124 Z3297 124)⟩,⟨⟨Z372,(R (R Z5668 u56 56) u120 120),Z372,Z372⟩,⟨(R Z1411 u92 92),(R (R Z7419 u16 16) u80 80),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u45 Z2336 45),Z3596⟩,⟨⟨Z528,Z6172,Z528,Z528⟩,⟨Z1628,Z7654,Z1628,Z1628⟩,(R u113 Z2556 113),Z3883⟩,⟨⟨(R Z771 u80 80),Z6480,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1857,(R u62 Z2953 62),Z4953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4980,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,(R Z6512 u92 92),Z883,Z883⟩,(R Z1868 u108 108),(R u124 Z2976 124)⟩,⟨⟨Z180,(R (R Z5299 u56 56) u120 120),Z180,Z180⟩,⟨Z1201,(R (R Z7069 u16 16) u80 80),Z1201,Z1201⟩,(R Z2185 u108 108),Z3318⟩,⟨⟨Z382,(R (R Z5704 u56 56) u120 120),Z382,Z382⟩,⟨Z1425,(R (R Z7426 u16 16) u80 80),Z1425,Z1425⟩,(R u109 (R u102 Z2360 102) 109),Z3619⟩,⟨⟨Z541,(R Z6192 u92 92),Z541,Z541⟩,⟨Z1641,(R Z7696 u92 92),Z1641,Z1641⟩,(R u49 Z2577 49),Z4734⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5046,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z954 23),Z6592,(R u23 Z954 23),(R u23 Z954 23)⟩,(R u102 Z1969 102),(R u124 Z3034 124)⟩,⟨⟨(R u65 Z233 65),(R (R Z5372 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),(R (R Z7194 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2235,Z3366⟩,⟨⟨Z429,Z5842,Z429,Z429⟩,⟨(R u93 Z1495 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2412 109),Z3726⟩,⟨⟨Z561,(R (R Z6296 u16 16) u80 80),Z561,Z561⟩,Z1753,(R u113 Z2616 113),Z4769⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5123 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,(R (R Z6749 u16 16) u80 80),Z1095,Z1095⟩,Z2030,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u102 Z289 102),Z5448,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1352,(R (R Z7298 u16 16) u80 80),Z1352,Z1352⟩,(R u44 Z2260 44),Z3464⟩,⟨⟨Z486,Z6000,Z486,Z486⟩,⟨(R u93 Z1528 93),(R (R Z7467 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2496 49),Z3769⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z6352,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,Z1819,(R u113 Z2713 113),(R (R Z4834 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5202 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1137,(R Z6836 u92 92),Z1137,Z1137⟩,(R u109 Z2121 109),Z3258⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R Z5604 u56 56) u120 120),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1380,(R (R Z7403 u16 16) u80 80),Z1380,Z1380⟩,(R u109 Z2320 109),Z3566⟩,⟨⟨Z506,Z6096,Z506,Z506⟩,⟨(R u29 Z1569 29),(R Z7567 u92 92),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2529 49),Z3866⟩,⟨⟨(R Z719 u80 80),Z6432,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u44 Z1835 44),(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R Z4917 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4995,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z905 u17 17) u20 20),(R Z6528 u92 92),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,(R u109 (R u102 Z1905 102) 109),(R Z2997 u126 126)⟩,⟨⟨Z189,(R (R Z5317 u20 20) u84 84),Z189,Z189⟩,⟨Z1215,(R (R Z7073 u16 16) u80 80),Z1215,Z1215⟩,Z2189,Z3324⟩,⟨⟨Z389,Z5732,Z389,Z389⟩,⟨(R u29 Z1473 29),(R (R Z7432 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2383 45),Z3639⟩,⟨⟨Z545,Z6216,Z545,Z545⟩,⟨(R Z1656 u80 80),(R Z7711 u92 92),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u49 Z2588 49),Z4744⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5062,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z985 u81 81) u84 84) u87 87),Z6620,(R (R (R Z985 u81 81) u84 84) u87 87),(R (R (R Z985 u81 81) u84 84) u87 87)⟩,(R u102 Z1974 102),Z3044⟩,⟨⟨Z261,(R (R Z5381 u20 20) u84 84),Z261,Z261⟩,⟨Z1311,Z7205,Z1311,Z1311⟩,(R Z2239 u108 108),Z3393⟩,⟨⟨(R u65 Z446 65),Z5938,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,(R (R Z7452 u16 16) u80 80),Z1500,Z1500⟩,Z2435,Z3733⟩,⟨⟨Z565,(R (R (R Z6308 u16 16) u80 80) u92 92),Z565,Z565⟩,Z1765,(R (R Z2649 u56 56) u60 60),(R (R Z4780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5144 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1107,(R (R Z6781 u16 16) u80 80),Z1107,Z1107⟩,Z2048,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨(R u102 Z293 102),Z5467,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1356 u92 92),(R (R Z7304 u16 16) u80 80),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R (R u44 Z2267 44) u60 60),Z3489⟩,⟨⟨Z492,Z6020,Z492,Z492⟩,⟨(R u93 Z1534 93),(R (R Z7478 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2508 113),Z3797⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6366,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u44 Z1823 44),Z2731,Z4848⟩⟩,⟨⟨⟨Z148,Z5221,Z148,Z148⟩,⟨Z1143,Z6842,Z1143,Z1143⟩,(R u44 Z2149 44),Z3263⟩,⟨⟨Z357,(R (R Z5613 u56 56) u120 120),Z357,Z357⟩,⟨Z1402,(R (R Z7409 u16 16) u80 80),Z1402,Z1402⟩,(R u109 Z2325 109),Z3582⟩,⟨⟨Z510,(R Z6128 u92 92),Z510,Z510⟩,⟨(R u93 Z1591 93),Z7602,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2549 113),Z3875⟩,⟨⟨(R Z745 u16 16),(R Z6449 u92 92),(R Z745 u16 16),(R Z745 u16 16)⟩,Z1845,(R u113 Z2927 113),Z4931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5008 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,Z6552,Z927,Z927⟩,(R u102 Z1956 102),Z3018⟩,⟨⟨(R Z193 u84 84),(R (R Z5345 u20 20) u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z7080 u16 16) u80 80),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,(R u44 Z2198 44),Z3335⟩,⟨⟨(R Z400 u80 80),(R (R Z5743 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1485 93),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3647⟩,⟨⟨Z550,(R (R Z6234 u16 16) u80 80),Z550,Z550⟩,⟨(R (R Z1733 u33 33) u38 38),Z7738,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,(R u113 Z2602 113),Z4755⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5084 u20 20) u56 56) u84 84) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1050 29),Z6664,(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u39 Z1983 39),(R u124 Z3083 124)⟩,⟨⟨Z276,(R (R Z5407 u20 20) u84 84),Z276,Z276⟩,⟨Z1321,(R Z7238 u92 92),Z1321,Z1321⟩,(R u44 Z2244 44),Z3417⟩,⟨⟨Z465,Z5968,Z465,Z465⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7457 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,Z2475,Z3758⟩,⟨⟨(R u44 Z575 44),(R (R Z6320 u16 16) u80 80),(R u44 Z575 44),(R u44 Z575 44)⟩,Z1800,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z4789 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5153 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,(R (R Z6785 u16 16) u80 80),Z1114,Z1114⟩,(R u102 Z2071 102),Z3216⟩,⟨⟨(R u39 (R u23 Z310 23) 39),(R (R Z5490 u56 56) u120 120),(R u39 (R u23 Z310 23) 39),(R u39 (R u23 Z310 23) 39)⟩,⟨Z1362,Z7322,Z1362,Z1362⟩,(R (R u45 Z2312 45) u61 61),Z3498⟩,⟨⟨Z498,Z6052,Z498,Z498⟩,⟨(R u29 (R u23 Z1555 23) 29),(R (R Z7486 u16 16) u80 80),(R u29 (R u23 Z1555 23) 29),(R u29 (R u23 Z1555 23) 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3813⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6392,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u44 Z1827 44),(R u102 Z2779 102),(R (R Z4864 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5254 u56 56) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1147,(R (R Z6932 u16 16) u80 80),Z1147,Z1147⟩,Z2161,Z3274⟩,⟨⟨Z365,(R (R Z5649 u56 56) u120 120),Z365,Z365⟩,⟨(R Z1408 u92 92),(R (R Z7414 u16 16) u80 80),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u62 (R u45 Z2332 45) 62),Z3591⟩,⟨⟨Z519,Z6148,Z519,Z519⟩,⟨Z1617,(R Z7642 u92 92),Z1617,Z1617⟩,(R u113 Z2553 113),Z3880⟩,⟨⟨Z750,Z6464,Z750,Z750⟩,Z1851,(R u113 Z2939 113),(R (R Z4947 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5020,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z933 u81 81) u84 84),Z6572,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,(R u102 Z1963 102),(R u124 Z3029 124)⟩,⟨⟨(R u65 Z221 65),(R (R Z5353 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R (R Z7190 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2215,Z3352⟩,⟨⟨(R Z404 u80 80),(R (R Z5775 u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1490 93),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 (R u39 Z2397 39) 45),Z3691⟩,⟨⟨Z557,Z6256,Z557,Z557⟩,⟨(R (R Z1737 u33 33) u38 38),Z7773,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R u113 Z2612 113),Z4761⟩⟩,⟨⟨⟨Z88,Z5101,Z88,Z88⟩,⟨(R u93 Z1076 93),Z6692,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u39 Z1996 39),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨Z284,Z5433,Z284,Z284⟩,⟨Z1329,(R (R Z7293 u16 16) u80 80),Z1329,Z1329⟩,(R u44 Z2251 44),Z3456⟩,⟨⟨Z475,Z5984,Z475,Z475⟩,⟨(R u29 Z1508 29),(R (R Z7462 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R Z2485 u80 80),Z3763⟩,⟨⟨(R u44 Z585 44),(R (R Z6341 u16 16) u80 80),(R u44 Z585 44),(R u44 Z585 44)⟩,(R (R Z1814 u97 97) u103 103),(R (R Z2677 u84 84) u120 120),(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5179 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,Z6803,Z1128,Z1128⟩,(R u45 Z2084 45),(R Z3237 u61 61)⟩,⟨⟨(R Z348 u103 103),(R (R Z5594 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1370,(R (R Z7399 u16 16) u80 80),Z1370,Z1370⟩,(R u109 Z2316 109),Z3528⟩,⟨⟨Z502,Z6080,Z502,Z502⟩,⟨(R u29 Z1565 29),Z7530,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2525 49),Z3843⟩,⟨⟨(R Z694 u16 16),Z6412,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1831,(R u39 Z2804 39),(R (R Z4894 u56 56) u120 120)⟩⟩,⟨⟨⟨Z172,Z5271,Z172,Z172⟩,⟨(R u23 Z1158 23),(R (R Z7038 u16 16) u80 80),(R u23 Z1158 23),(R u23 Z1158 23)⟩,Z2180,Z3300⟩,⟨⟨(R Z374 u16 16),Z5687,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1412,(R (R Z7421 u16 16) u80 80),Z1412,Z1412⟩,(R u62 (R u45 Z2339 45) 62),Z3613⟩,⟨⟨Z529,(R (R Z6176 u16 16) u80 80),Z529,Z529⟩,⟨(R Z1629 u16 16),Z7656,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2557 113),Z3884⟩,⟨⟨(R Z772 u80 80),Z6484,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1860,(R u62 Z2964 62),Z4954⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22489 ok22489)
